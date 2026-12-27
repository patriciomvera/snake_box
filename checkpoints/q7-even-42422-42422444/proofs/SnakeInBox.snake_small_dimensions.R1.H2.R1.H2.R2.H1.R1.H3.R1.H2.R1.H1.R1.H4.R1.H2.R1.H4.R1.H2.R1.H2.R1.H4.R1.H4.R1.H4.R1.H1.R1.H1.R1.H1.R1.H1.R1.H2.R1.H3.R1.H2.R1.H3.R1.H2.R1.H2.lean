import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s37091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 57349) (lf 57349)) (node (lf 12819112095) (lf 136349911810076) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 999895882152001584) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806307) (lf 7969759136447480545306) (lf 6778806307) (lf 6778806307))) (node (node (lf 9740205152083120300038) (lf 3391859) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 30239321546787) (lf 125351037075496) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 8191210127429340741640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 7231916400593078714404) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 9731940489) (lf 123151745089547) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 12885524544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 7453250294686092181516) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7305793455477668479024) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139169) (lf 102259682131979) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091735) (lf 864793388137316410) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 7969876226739257507860) (lf 16711885001) (lf 16711885001)) (lf 3244303))) (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 10805829789) (lf 8265042150715703230492) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421873) (lf 8191020976244990836744) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 7231862355198526914592) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 6863008545114027376684) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528713) (lf 6051198665889813790732) (lf 4899528713) (lf 4899528713)) (node (lf 892973) (lf 8191327236412815376420) (lf 892973) (lf 892973))) (node (node (lf 14161191059) (lf 1026915279751708679) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 15033172044) (lf 11879702699) (lf 11879702699)) (node (lf 630857) (lf 127555697999884) (lf 630857) (lf 630857)) (node (lf 141303956054201) (lf 891820490707484740) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407194837147) (lf 1026930675263766600) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 8412616123096857378880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 1044923084546768918) (lf 122060489244826) (lf 122060489244826)) (lf 3195163))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 1008900880973791272) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595480224) (lf 7969714090555602108424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012121219142) (lf 8781442900588476366880) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253963) (lf 85770966990876) (lf 253963) (lf 253963)) (node (lf 12550774955) (lf 94563771973676) (lf 12550774955) (lf 12550774955)) (node (lf 128107668906121) (lf 7010438364923710062604) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407076245678) (lf 127555698212902) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220741) (lf 1106006) (lf 1220741) (lf 1220741)) (node (lf 3288703017) (lf 126459138850916) (lf 3288703017) (lf 3288703017)) (node (lf 14497235140) (lf 8781650055176219508748) (lf 14497235140) (lf 14497235140)) (node (lf 210014640521278) (lf 1071975470918910040) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143888187405) (lf 125353386082390) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1008916274136924232) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054863) (lf 855785094336987158) (lf 6376054863) (lf 6376054863)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 100060658843688) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7231916385199915925512) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 8191246169420499304480) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 327687) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 12214435894) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 7010483400919983849484) (lf 5167996997) (lf 5167996997)) (node (lf 2023603) (lf 7453340383171314171946) (lf 2023603) (lf 2023603))) (node (node (lf 10134659209) (lf 16644104312) (lf 10134659209) (lf 10134659209)) (node (lf 12550856883) (lf 900819986133090358) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 828753600833699860) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 8781541999571487998020) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228684) (lf 900805692213231644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356244527) (lf 1117012562409111638) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321753) (lf 8781559988681230073878) (lf 6510321753) (lf 6510321753)) (lf 3506477)))) (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 8043600157037493141532) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327646) (lf 122058139672670) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 891813891624452122) (lf 15369789603) (lf 15369789603))) (node (node (lf 900799099506311300) (lf 3375481) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 1035953265466703912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007083520195) (lf 1044942874816839688) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040878283) (lf 8191147092427720228900) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456905) (lf 126453166161960) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 125357211287616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 7010555458514021908492) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1044943977012838448) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320429716) (lf 105558217064459) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642841255) (lf 8412580091001303466042) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905995) (lf 1044943975133790228) (lf 52232909905995) (lf 52232909905995)) (lf 3178773))) (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 15100813471) (lf 1026906483658948636) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744825) (lf 828744803935240200) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474179749) (lf 6494001599448057430048) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 1333091880732508196) (lf 7084387488397454164012) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933166948361) (lf 828743704692031500) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 7010555472807673069606) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 12214951990) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 14630469718) (lf 11745452199) (lf 11745452199)) (node (lf 12396644405983100600336) (lf 8191210129628363997196) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1153058410315055288) (lf 1071964475802632260) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 102815008776339) (lf 5771984907) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 1035933474257207360) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 828753600967917590) (lf 6241869901) (lf 6241869901)) (lf 3326235))) (node (node (node (lf 4630618117) (lf 3342681) (lf 4630618117) (lf 4630618117)) (node (lf 6644097059) (lf 12482723880) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 7305649318299359805448) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 972878685319921696) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647215) (lf 819740897712504843) (lf 647215) (lf 647215)) (node (lf 6862972516324592599178) (lf 1116987273641558060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8560262138234951729288) (lf 8781325796003048243212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 202317522370608) (lf 7969885243834116915238) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 47832447049751) (lf 14630871130) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362477585) (lf 837769591349788726) (lf 4362477585) (lf 4362477585)) (node (lf 14497120404) (lf 8191029990041315360788) (lf 14497120404) (lf 14497120404)) (node (lf 17248821441) (lf 7305793463174249873470) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164982626875817996) (lf 1008926169741606923) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 855787295844155546) (lf 9150593976835685220424) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160269373646) (lf 127555698081814) (lf 123160269373646) (lf 123160269373646)) (lf 3309863))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (node (lf 55528088969221) (lf 864793387331960872) (lf 55528088969221) (lf 55528088969221)) (node (lf 97926681079912863791333380) (lf 8191147077034557440008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 1044953871543894048) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 100064618266664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 125356540198966) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241755205) (lf 6493992581253686394892) (lf 6241755205) (lf 6241755205)) (node (lf 135255098540210) (lf 882806693846089776) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12416458903) (lf 864791193073483830) (lf 12416458903) (lf 12416458903)) (node (lf 12550824083) (lf 981884780365316150) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510664) (lf 7231916391796985692180) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227913) (lf 1044953874094030918) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 4362592287) (lf 8486511200076538052698) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 6272613645666841002010) (lf 141302345490649) (lf 141302345490649)) (lf 3260721)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 837755297698627612) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 7305541231908302716936) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 127555698114586) (lf 1859779) (lf 1859779))) (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 109962706092076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 1044943974328483848) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857723248842) (lf 891813892295540772) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1543675923) (lf 11543863340) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 13422477384) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 8191147079233580695564) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161204) (lf 8781623053369664536624) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269787) (lf 1008911878707740736) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 981886979388571706) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955624935450) (lf 6272586621870053474326) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326229))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 8486511165991677591580) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171377) (lf 6493947543058389352456) (lf 106115557171377) (lf 106115557171377)) (node (lf 1044961022799544484) (lf 828755800662294560) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90067113590792198824411146) (lf 8043645201829859950636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147973) (lf 7453151215494289850380) (lf 128106595147973) (lf 128106595147973)) (node (lf 909415) (lf 1044931881713664038) (lf 909415) (lf 909415))) (node (node (lf 1243008891726479364) (lf 12886007872) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040452263) (lf 16643981398) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 7969885229540465754124) (lf 1794259) (lf 1794259)) (node (lf 208914994790492) (lf 127556637884486) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 8043492070650799079562) (lf 123151745384459) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 8486484164185122619456) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6241755165) (lf 7010555464011580047382) (lf 6241755165) (lf 6241755165)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 704552) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 828753600028393480) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 7305766425083811184672) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302673) (lf 85767007469579) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 8412697176895033917484) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 828747003226963980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958515) (lf 7305703380186586021930) (lf 958515) (lf 958515))) (node (node (lf 10256777044239291965446) (lf 15033524320) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 864788446912544912) (lf 8486340043499488362550) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 828750302298767380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 1044943977952362558) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 1117015861950873696) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107373) (lf 1026940568519524428) (lf 12685107373) (lf 12685107373)) (node (lf 123160269275294) (lf 8191210135125922136086) (lf 123160269275294) (lf 123160269275294)) (lf 3162411))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 105558888153128) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543875) (lf 882806691161735176) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 6494001601647080685604) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 102258474024971) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511141) (lf 109963645616186) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 6272640659568023879692) (lf 51132458639373) (lf 51132458639373)) (node (lf 991351) (lf 999900284157935664) (lf 991351) (lf 991351))) (node (node (lf 14564139159) (lf 100061329932299) (lf 14564139159) (lf 14564139159)) (node (lf 11437512784544503578662) (lf 1116992771199696950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 855785094202769428) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 1044957173836922968) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 666609718516678668) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668568) (lf 6272631660065350516762) (lf 140752589668568) (lf 140752589668568)) (lf 3522871)))) (node (node (node (node (lf 548899) (lf 3260741) (lf 548899) (lf 548899)) (node (lf 10625756967207516225564) (lf 8043645193033766928412) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1441187619047604256) (lf 828743704423596040) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382426180) (lf 8191327230915257237530) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 1044957168468213768) (lf 4899528773) (lf 4899528773)) (node (lf 130857051963562) (lf 1071957877390688292) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812127763) (lf 94563100622859) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (node (lf 647245) (lf 891813890684928012) (lf 647245) (lf 647245)) (node (lf 141303956299961) (lf 972881985465417790) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85232590831888008332066826) (lf 109956263641095) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 900825483691229248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 6493974572352735019030) (lf 122610245066907) (lf 122610245066907)) (lf 3277079))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 900814488306286632) (lf 15100813457) (lf 15100813457)) (node (lf 141300197630113) (lf 6125039683181291503624) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808365639) (lf 7231916398394055458848) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 105562176487435) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 9150449846254446313516) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147913) (lf 8781316788803793485836) (lf 128106595147913) (lf 128106595147913)) (node (lf 909359) (lf 891813892429758502) (lf 909359) (lf 909359))) (node (node (lf 1220755) (lf 13422878792) (lf 1220755) (lf 1220755)) (node (lf 35737416622121) (lf 136354072559706) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8191264172823892541452) (lf 14698569875) (lf 14698569875)) (node (lf 17181802684) (lf 127556906319946) (lf 17181802684) (lf 17181802684))) (node (node (lf 1286173) (lf 119855827861590) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 981894675969966152) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338135) (lf 7969786155846221561878) (lf 6510338135) (lf 6510338135)) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 15435874344) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 1044926382142177288) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7969876233336327274528) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 981870490002604060) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292772) (lf 9150611975841031946284) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198019) (lf 8191048000041778364428) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 909828291207708714) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 15301959780) (lf 12282224791) (lf 12282224791)) (node (lf 105564995960976) (lf 8043645207327418089526) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151174) (lf 8781370836397368541204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 1071984267414585406) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 10469310492) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 1117015860944044108) (lf 12684992669) (lf 12684992669)) (node (lf 53332690051105) (lf 7969885235038023893014) (lf 53332690051105) (lf 53332690051105)) (lf 3375405))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 40134926016521) (lf 40134926016521)) (node (lf 125355399856260) (lf 1116998268757737512) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026930679425286276) (lf 127555697967112) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 7969741127546529169444) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139273) (lf 9060401192) (lf 139273) (lf 139273)) (node (lf 130304007577741) (lf 125356808634426) (lf 130304007577741) (lf 130304007577741)) (node (lf 647239) (lf 8191102043237306908684) (lf 647239) (lf 647239)) (node (lf 974951) (lf 7453340386469849055280) (lf 974951) (lf 974951))) (node (node (lf 14563844233) (lf 1035927978913873974) (lf 14563844233) (lf 14563844233)) (node (lf 105015777091763) (lf 8412724203990356328502) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040025) (lf 127555698065428) (lf 2040025) (lf 2040025)) (lf 3293453)) (node (node (lf 6375596055) (lf 119857237147676) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405495) (lf 101166210785318) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589619360) (lf 828753601236353050) (lf 140752589619360) (lf 140752589619360)) (lf 3506491))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 6863008536317934354460) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 127555160940592) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 8191120065332397817882) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731907717) (lf 3424627) (lf 9731907717) (lf 9731907717)) (node (lf 56628003282983) (lf 126450682921000) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768226848774) (lf 7305793433487435923464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040960227) (lf 7305703376888051138596) (lf 16040960227) (lf 16040960227))) (node (node (lf 10805715085) (lf 125353386082344) (lf 10805715085) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 12885606464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 8191120057635816423436) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7969876242132420296752) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139145) (lf 102260353220619) (lf 14564139145) (lf 14564139145)) (node (lf 101717107859607) (lf 864793388808405050) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 8781532965983954173972) (lf 1794139) (lf 1794139)) (lf 3260687))) (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 85767678951452) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421857) (lf 6051207670890045292552) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909316706469) (lf 7305649331493499338784) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 7084369473998944649260) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 6124985642184786214924) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 1044957170347261988) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 1026915279751708683) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 15301640268) (lf 11879702695) (lf 11879702695)) (node (lf 794701) (lf 1071957875780075532) (lf 794701) (lf 794701)) (node (lf 136904835801273) (lf 909834889216999492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102814874558611) (lf 1035937874518523976) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 981890277923455040) (lf 12953526455) (lf 12953526455)) (node (lf 122060489179290) (lf 6125057705276382412822) (lf 122060489179290) (lf 122060489179290)) (lf 3244315))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 1026915279751708712) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933327044768) (lf 1044923083607244808) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13208400242012121219110) (lf 855785095008075808) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385035) (lf 10470088732) (lf 385035) (lf 385035)) (node (lf 11745452195) (lf 981879282807177260) (lf 11745452195) (lf 11745452195)) (node (lf 1044953874296258756) (lf 7231799293808627335180) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 909421) (lf 1071957877524906022) (lf 909421) (lf 909421))) (node (node (lf 10537312389) (lf 704523) (lf 10537312389) (lf 10537312389)) (node (lf 4362477613) (lf 136354743648356) (lf 4362477613) (lf 4362477613)) (node (lf 14497235092) (lf 1071984264059142156) (lf 14497235092) (lf 14497235092)) (node (lf 210014103650366) (lf 127558248497246) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 51129505521685) (lf 126452897726550) (lf 51129505521685) (lf 51129505521685)) (node (lf 102816351084699) (lf 1117002666804428872) (lf 102816351084699) (lf 102816351084699)) (node (lf 105784551419033653416149022) (lf 891813891356016662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528088969251) (lf 100061329932328) (lf 55528088969251) (lf 55528088969251)) (node (lf 42336097181763) (lf 7305703361494888349704) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407143297191) (lf 1044943975939096608) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 1105960) (lf 1433759) (lf 1433759)) (node (lf 103915728511147) (lf 12214517814) (lf 103915728511147) (lf 103915728511147)) (node (lf 7315497035) (lf 7305631306099873546252) (lf 7315497035) (lf 7315497035)) (node (lf 1859795) (lf 8191210146121038413866) (lf 1859795) (lf 1859795))) (node (node (lf 12416376981) (lf 16643981323) (lf 12416376981) (lf 12416376981)) (node (lf 12282388643) (lf 900819986804178998) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 7305658332095684329492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 8191327254005001420868) (lf 3383707) (lf 3383707))) (node (node (lf 846763051944411276) (lf 85767007567900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592315) (lf 1026943867054456918) (lf 4362592315) (lf 4362592315)) (node (lf 6510321697) (lf 8191327228716233981974) (lf 6510321697) (lf 6510321697)) (lf 3522861)))) (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (node (lf 12819095703) (lf 8264961085922410414108) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 5460866824533992112136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892579) (lf 909828290133966874) (lf 1892579) (lf 1892579))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486189767) (lf 7453376393276635529224) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040878251) (lf 1044931881579446308) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879587985) (lf 136348502523944) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7231916387398939181068) (lf 13893198023) (lf 13893198023)) (node (lf 136356019617974) (lf 8781541988576371720240) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 972878684649324680) (lf 105562176667712) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642841239) (lf 8486367067296275890234) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 8781541973183208931348) (lf 52232909840411) (lf 52232909840411)) (lf 3195157))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 8265123215508996046876) (lf 10805813393) (lf 10805813393)) (node (lf 106115691323553) (lf 7305586267904576503816) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 828753601639006240) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 1333091880732508168) (lf 7379535393577343860780) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5973286921) (lf 7010429357724455305228) (lf 5973286921) (lf 5973286921)) (node (lf 1941677) (lf 7231916401692590342182) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 15033172054) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7969876222341210996748) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 909835988728627270) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120409073901723) (lf 119852807847947) (lf 120409073901723) (lf 120409073901723)) (node (lf 136352328261814) (lf 981890277923536960) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 7305658333195195957270) (lf 6241869853) (lf 6241869853)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 3422904355) (lf 12885426216) (lf 3422904355) (lf 3422904355)) (node (lf 5033730115) (lf 7969732104954111623176) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 999900283084193824) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 981879282807259180) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 6051225687487578062860) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974965) (lf 8191246172719034187814) (lf 974965) (lf 974965))) (node (node (lf 10256632915856606773254) (lf 15033171975) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 91880723694654925561987088) (lf 837769592020877366) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106587207) (lf 828747003763834900) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303889002688) (lf 7969876249829001691198) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10478164980977407000588) (lf 1026940571136852058) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 846779546229620890) (lf 119852807929932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008928926708908190) (lf 1071957876451164182) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408169))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 10773096719422698307588) (lf 102260353220648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11953940559313576148996) (lf 1044931879700398088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 8781623044573571514400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 100059182333963) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 126456051843126) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167947789) (lf 7010501415318493364236) (lf 5167947789) (lf 5167947789)) (node (lf 991349) (lf 891813893100847152) (lf 991349) (lf 991349))) (node (node (lf 14563942551) (lf 864791188308672523) (lf 14563942551) (lf 14563942551)) (node (lf 837769598262853778) (lf 1008906378532192310) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900407449987498056) (lf 7305703368091958116372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 8781623065464292442182) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 774704902915325980) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148527) (lf 9150593986731289870426) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179297) (lf 828750302701420570) (lf 123710025179297) (lf 123710025179297)) (lf 3309873)))) (node (node (node (node (lf 548875) (lf 3178821) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 8043618171436002656284) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 7969624018563054534664) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859747) (lf 8191210137324945391642) (lf 1859747) (lf 1859747))) (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 100617059360931) (lf 11543347244) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035941177416278150) (lf 8191327221019652587528) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857723248810) (lf 972878685588357156) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1812111379) (lf 819749693805658123) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 119860189937736) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1044931879968833548) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144792) (lf 1044957171152568368) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 50031738724379) (lf 1008911876090232843) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322647) (lf 1008908577555447866) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765561280206010400794) (lf 7010456384819777716246) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 11543085096) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 7305604282303086018568) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062975421309026468) (lf 7305676353091263610912) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 774704907479523466) (lf 3539327) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10994466657705893576714) (lf 8265006130714777223212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 7969660049559096819724) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927759) (lf 8781442903887011250214) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243008891726479364) (lf 12885426187) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 8191246158425383026700) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 1071965575314260038) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539944263818) (lf 125353386082380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629402) (lf 9150566950839874437184) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 7231916392896497319958) (lf 1826911) (lf 1826911)) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 14630469672) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 7305658325498614562824) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 7969849211738563002400) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433745) (lf 85771235721244) (lf 1433745) (lf 1433745)) (node (lf 59926403964965) (lf 8486484153190006341676) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175202411205714526218) (lf 7010456379322219577356) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974947) (lf 1044931881982099498) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279781031942) (lf 15301640199) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105564995961004) (lf 7379562420672666271798) (lf 105564995961004) (lf 105564995961004)) (node (lf 47834326425623) (lf 7010483405318030360596) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 8191327250706466537534) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638235) (lf 1117015860944044043) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107357) (lf 1035947767908483148) (lf 12685107357) (lf 12685107357)) (node (lf 122610177917086) (lf 8781505945485701529622) (lf 122610177917086) (lf 122610177917086)) (lf 3195179))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 94569074278532) (lf 981890277923356712) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369576645) (lf 891813890416492552) (lf 15369576645) (lf 15369576645)) (node (lf 136904835916005) (lf 828753601907441700) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 139277) (lf 102263909990440) (lf 139277) (lf 139277)) (node (lf 97318390243469) (lf 12482871354) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 828753600296828940) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147495) (lf 127555698294832) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747849) (lf 981884783653765174) (lf 10805747849) (lf 10805747849)) (node (lf 11437512784544503578646) (lf 1008906378532274230) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843417) (lf 882806691967041556) (lf 1843417) (lf 1843417)) (node (lf 3195149) (lf 1071984269159415896) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 4228309039) (lf 909808496441638932) (lf 4228309039) (lf 4228309039)) (node (lf 123709958062240) (lf 6493992588950267789338) (lf 123709958062240) (lf 123709958062240)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 8412580074508629049372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1441187619047604256) (lf 7231790284410349322248) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382426148) (lf 8781650062872800903194) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1663115) (lf 3375485) (lf 1663115) (lf 1663115)) (node (lf 1035927981061849222) (lf 125355869110316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 5534689831825006821388) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 8191210142822503530532) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 94563771711499) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (node (lf 6510207049) (lf 909828289194442764) (lf 6510207049) (lf 6510207049)) (node (lf 136905775456441) (lf 999903583229689918) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590957989897477251082) (lf 109960223178824) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651925142) (lf 900825484362317888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 828750302432985110) (lf 122610245001371) (lf 122610245001371)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (node (lf 15101075617) (lf 94563100622888) (lf 15101075617) (lf 15101075617)) (node (lf 7121298999747529801888) (lf 6493974564656153624584) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 56631493189671) (lf 7305703374689027883040) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 9060401163) (lf 385041) (lf 385041)) (node (lf 11745468587) (lf 900814488574951468) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 6272568601973985820684) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927759) (lf 909828290939273254) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537312403) (lf 13422362635) (lf 10537312403) (lf 10537312403)) (node (lf 3288719401) (lf 125359358771296) (lf 3288719401) (lf 3288719401)) (node (lf 14564352197) (lf 8781559983183671934988) (lf 14564352197) (lf 14564352197)) (node (lf 7449862207) (lf 1071967774337515594) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236565) (lf 119852807929867) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 1008916274136842312) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001951) (lf 8191147084731138834454) (lf 53332690001951) (lf 53332690001951)) (lf 3326241))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 16643981352) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 7305676339897124077576) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8191237162221244547104) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 1008892084880637963) (lf 1695883) (lf 1695883)) (node (lf 90673421184014633310388236) (lf 102266795671606) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698537163) (lf 8781343810401557757964) (lf 14698537163) (lf 14698537163)) (node (lf 13651122103079349665842) (lf 972878685991010346) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 100615985488019) (lf 15436144742) (lf 100615985488019) (lf 100615985488019)) (node (lf 105564995944592) (lf 8265006136212335362102) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151126) (lf 6493992585651732906004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 819740897712603164) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044787617948) (lf 1035953265466703948) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510338137) (lf 8191246163922941165590) (lf 6510338137) (lf 6510338137)) (lf 3391789))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 109956263641128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1071957875511640072) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 1044926384021225508) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288604689) (lf 5771689995) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 126456320278586) (lf 103915460010125) (lf 103915460010125)) (node (lf 778319) (lf 828755799320117260) (lf 778319) (lf 778319)) (node (lf 974935) (lf 7969849220534656024624) (lf 974935) (lf 974935))) (node (node (lf 14564139157) (lf 1116992772206690358) (lf 14564139157) (lf 14564139157)) (node (lf 101717107957927) (lf 8486511180285328752694) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 7305766418486741418004) (lf 136904298930377) (lf 136904298930377)) (lf 3326221)) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 101166881873968) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 6494019610548032061466) (lf 1859683) (lf 1859683)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 7084369465202851627036) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 1071953476190060592) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876195) (lf 8191147086930162090010) (lf 1876195) (lf 1876195))) (node (node (lf 13490004101) (lf 3506547) (lf 13490004101) (lf 13490004101)) (node (lf 56628540153895) (lf 123151745466408) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 7969876220142187741192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960203) (lf 7453277329477995986980) (lf 16040960203) (lf 16040960203))) (node (node (lf 11879456909) (lf 125353654517800) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 119859653066816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 8781415867995595816972) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7969885249331675054128) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302433935496) (lf 900825483422728203) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802102669479) (lf 8043645209526441345082) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189259) (lf 7969885233938512265236) (lf 52233044189259) (lf 52233044189259)) (lf 3293455))) (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 981870486714155036) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 6124994647185017716744) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132933) (lf 7453223284083444187168) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663433) (lf 7379517379178834346028) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286981) (lf 6272559594774731063308) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 828755801064947750) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 12214919222) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 15435874380) (lf 12819243183) (lf 12819243183)) (node (lf 794697) (lf 7305766414088694906892) (lf 794697) (lf 794697)) (node (lf 1153058410315186392) (lf 972885284000301124) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407060603027) (lf 1117002667811340360) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 1008911876090331200) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410617757850) (lf 6493992586751244533782) (lf 120410617757850) (lf 120410617757850)) (lf 3277083))) (node (node (node (lf 1409392645) (lf 3227993) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 1116987273641295912) (lf 2886000675) (lf 2886000675)) (node (lf 9445602263833815416992) (lf 6493992579054663139336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208400242012120989734) (lf 891813892027105312) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 385055) (lf 10469212171) (lf 385055) (lf 385055)) (node (lf 12550791339) (lf 1008900880974053420) (lf 12550791339) (lf 12550791339)) (node (lf 972888033719779464) (lf 7305586270103599759372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 909361) (lf 1044939578295173158) (lf 909361) (lf 909361))) (node (node (lf 1237015) (lf 14630838362) (lf 1237015) (lf 1237015)) (node (lf 4362477609) (lf 136354877866086) (lf 4362477609) (lf 4362477609)) (node (lf 118761350267028) (lf 6493929535256949604372) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249018081) (lf 1071978769453793374) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 136348502523990) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221098) (lf 8265123239698251857992) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195727) (lf 972878684648833046) (lf 123710025195727) (lf 123710025195727)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 24741763391493) (lf 1026920777309929512) (lf 24741763391493) (lf 24741763391493)) (node (lf 55530505183301) (lf 7453277314084833198088) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 8781541979780278698016) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 327691) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 119858981978166) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996941) (lf 8191075021639542636556) (lf 5167996941) (lf 5167996941)) (node (lf 1859763) (lf 8781541985277836836906) (lf 1859763) (lf 1859763))) (node (node (lf 14563860629) (lf 16644137080) (lf 14563860629) (lf 14563860629)) (node (lf 12282388627) (lf 8265042165009354391606) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 828759098391920660) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 1044953873959813188) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413179532) (lf 1008892084880736284) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592311) (lf 1117015860944044118) (lf 4362592311) (lf 4362592311)) (node (lf 6510288929) (lf 1044953870872805398) (lf 6510288929) (lf 6510288929)) (lf 3178801)))) (node (node (node (node (lf 548871) (lf 3506497) (lf 548871) (lf 548871)) (node (lf 14966579351) (lf 8412535038512355262492) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 6493884492663606050824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 972878684917268506) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 102266124582956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 927851487757353094) (lf 7969885227341442498568) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040681643) (lf 8781442902787499622436) (lf 16040681643) (lf 16040681643))) (node (node (lf 792721505079361672) (lf 11543085063) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 7305703363693911605260) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 8191327243009885143088) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429704) (lf 105558888153099) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 100617327796375) (lf 900822185156345914) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955625001034) (lf 8191327227616722354196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3227925))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 12953329821) (lf 8412697168098940895260) (lf 12953329821) (lf 12953329821)) (node (lf 141300197744817) (lf 7969669054559328321544) (lf 141300197744817) (lf 141300197744817)) (node (lf 1062977070778040516) (lf 7305658338692754096160) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1333091880732491784) (lf 7379562415175108132908) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12101460469257547055112) (lf 7231790286609372577804) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676909) (lf 7305703377987562766374) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 12482723851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 15301640278) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 8781532961585907662860) (lf 6107619411) (lf 6107619411)) (node (lf 1153058409375531192) (lf 972886383511928902) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073868947) (lf 119856096297036) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8265123235300205346880) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 8191102048734865047574) (lf 6510321741) (lf 6510321741)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 13422362664) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1044925282630533128) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 127555698163744) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187979) (lf 837755296490422283) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 1026915279752052780) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296242312) (lf 6272586616372495335436) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 958563) (lf 8191327237512327004198) (lf 958563) (lf 958563))) (node (node (lf 10256777031044682629126) (lf 15033491552) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751783085) (lf 8264979114614571089974) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 7010456383720266088468) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 7969885257028256448574) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875768844) (lf 1026943867054456843) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 855786745484361882) (lf 123151745466444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269373598) (lf 7305766419586253045782) (lf 123160269373598) (lf 123160269373598)) (lf 3457321))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 1008908577555300392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512800755716) (lf 8781442887394336833544) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 1044957170078826528) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 100064886702120) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059277) (lf 136351656640566) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241755149) (lf 7453223273088327909388) (lf 6241755149) (lf 6241755149)) (node (lf 958565) (lf 909828291610361904) (lf 958565) (lf 958565))) (node (node (lf 12416376969) (lf 900819990092513334) (lf 12416376969) (lf 12416376969)) (node (lf 1499191) (lf 1026920777310109750) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297288) (lf 7969786154746709934100) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3293449) (lf 1044957172628963398) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 8043555121041219354652) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 8486529217773582450784) (lf 4228341815) (lf 4228341815)) (node (lf 141302345490593) (lf 7010483408616565243930) (lf 141302345490593) (lf 141302345490593)) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 7379562406379015110684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926223028272) (lf 5534689829625983565832) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 8781505947684724785178) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 11543429164) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 1044953869933281288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723052202) (lf 999900283352629284) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3422724115) (lf 837764092583575563) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 855785093665898508) (lf 16040845519) (lf 16040845519)) (node (lf 141303956300009) (lf 891817192172601406) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 50031738740763) (lf 1035933476472012864) (lf 50031738740763) (lf 50031738740763)) (node (lf 135801968320663) (lf 1026922976333365306) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 8191048005539336503318) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 819749693805658152) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 7969687068957837836296) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070777794724) (lf 828759099197227040) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 774704907278172292) (lf 9060024331) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 10994520702001000833034) (lf 8412580083304722071596) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128107668906183) (lf 8191020978444014092300) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927727) (lf 855785095410728998) (lf 7449927727) (lf 7449927727))) (node (node (lf 151734014066692) (lf 12886040640) (lf 151734014066692) (lf 151734014066692)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 1044943974596919308) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 972888582535184458) (lf 2105533) (lf 2105533))) (node (node (lf 8043618171440365453450) (lf 125351037075467) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814563866) (lf 8412724209487914467392) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 7305703369191469744150) (lf 53332690034775) (lf 53332690034775)) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 15033172008) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 7969741112153366380552) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 8191210140623480274976) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695889) (lf 85767678558219) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500821782538) (lf 7305604284502109274124) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 974899) (lf 855785095679164458) (lf 974899) (lf 974899))) (node (node (lf 10671546515) (lf 15301927012) (lf 10671546515) (lf 10671546515)) (node (lf 97318457409680) (lf 864791189114060854) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 7231844334202947633172) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 1044953873557159998) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 1117019160485757030) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 1117012562409111628) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 7453367393773962166294) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 125355869642914) (lf 1008911876090232872) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495621) (lf 972878683709308936) (lf 13490495621) (lf 13490495621)) (node (lf 128108608659657) (lf 7231871364596804927524) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731785) (lf 109960223064104) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577765) (lf 119859250413626) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 7305658327697637818380) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1071957878195994672) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 1008906381149601846) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 1026920777310191670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 891813891221798932) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 1071984269562069086) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 109961632350236) (lf 6375596059) (lf 6375596059)) (node (lf 4228309023) (lf 909809595953266710) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564909216) (lf 8191093043734633545754) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225552) (lf 900805692481929244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926222913568) (lf 7305577260705321746440) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604253569890156580) (lf 6125057710773940551712) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652230) (lf 126455380754476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 5682263784414951669772) (lf 40136939708425) (lf 40136939708425)) (node (lf 893029) (lf 7969885242734605287460) (lf 893029) (lf 893029))) (node (node (lf 10403094675) (lf 981879282806915079) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 704588) (lf 7449468967) (lf 7449468967)) (node (lf 647241) (lf 972878683977744396) (lf 647241) (lf 647241)) (node (lf 141303956185305) (lf 127556101013566) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590957989897410068490) (lf 1008916276754251848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 8043681241621995257920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 7305631311597431685142) (lf 120410684874907) (lf 120410684874907)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624773776) (lf 94563771711528) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545776) (lf 828750301493461000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 7969786161343779700768) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 123154362793995) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 8265042159511796252716) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502109321) (lf 6493929530858903093260) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 972878685722574886) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312389) (lf 622603) (lf 10537312389) (lf 10537312389)) (node (lf 4362477615) (lf 126458870415456) (lf 4362477615) (lf 4362477615)) (node (lf 14161584277) (lf 1044953870201716748) (lf 14161584277) (lf 14161584277)) (node (lf 210014640652382) (lf 999917876880851032) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 123154362794070) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 1117002666804346952) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087639) (lf 1044931880639922198) (lf 6376087639) (lf 6376087639)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 837769590141796392) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 828759097586614280) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 8781532972581023940640) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292748) (lf 105565330604086) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698504387) (lf 6493974566855176880140) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 999900283755282474) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 15435874315) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 8412580088802280210486) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7305649324896429572116) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 8191246189211708604484) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 837755296490520604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 1117018059967332428) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1044943975268007958) (lf 53332690018337) (lf 53332690018337)) (lf 3440941))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125355869642884) (lf 1117002666804314152) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687899719) (lf 7305766411889671651336) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542600) (lf 828759099465662500) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 270353) (lf 119856096297000) (lf 270353) (lf 270353)) (node (lf 130303739076749) (lf 136351925076026) (lf 130303739076749) (lf 130303739076749)) (node (lf 909391) (lf 7010528436916257636364) (lf 909391) (lf 909391)) (node (lf 974903) (lf 8191210149419573297200) (lf 974903) (lf 974903))) (node (node (lf 12416458889) (lf 864793387331960843) (lf 12416458889) (lf 12416458889)) (node (lf 101717107957911) (lf 8486529194683838267446) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 8191210134026410508308) (lf 15101272265) (lf 15101272265)) (lf 3162383)) (node (node (lf 10805829787) (lf 125354795368476) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 891809491094913072) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 828755800259641370) (lf 6913040483) (lf 6913040483)) (lf 3162431))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 819740899189112860) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327662) (lf 118759604789336) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789635) (lf 855785094605422618) (lf 15369789635) (lf 15369789635))) (node (node (lf 13490069641) (lf 3252619) (lf 13490069641) (lf 13490069641)) (node (lf 56628540203047) (lf 1026943867054456872) (lf 56628540203047) (lf 56628540203047)) (node (lf 113812943986883) (lf 8191237149027105013768) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906463915) (lf 7969786163542802956324) (lf 15906463915) (lf 15906463915))) (node (node (lf 10805715081) (lf 126452897726504) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 828759097855049740) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 8191246178216592326704) (lf 16712130743) (lf 16712130743))) (node (node (lf 972865490509791368) (lf 105558217064455) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135802102669463) (lf 8265006138411358617658) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189211) (lf 8191246162823429537812) (lf 52233044189211) (lf 52233044189211)) (lf 3326223))) (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 12953329823) (lf 1008892084881031196) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 6493929528659879837704) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307766132901) (lf 1044925284241145888) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 8043600165833586163756) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899512329) (lf 6493920523659648335884) (lf 4899512329) (lf 4899512329)) (node (lf 7315497005) (lf 828759099599880230) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 12214255627) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 16643981388) (lf 16040468655) (lf 16040468655)) (node (lf 598033) (lf 7453340366678639755276) (lf 598033) (lf 598033)) (node (lf 1153058410315186360) (lf 127556503666756) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120409073885339) (lf 9060401228) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 1026926274868248640) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 6494001593950499291158) (lf 6510321755) (lf 6510321755)) (lf 3293467))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 3422871587) (lf 12214255656) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 828752500516749320) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 909828290536620064) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647199) (lf 10470121500) (lf 647199) (lf 647199)) (node (lf 12550758563) (lf 1026915279751970860) (lf 12550758563) (lf 12550758563)) (node (lf 1044945627757707400) (lf 7453160222693544607756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 892977) (lf 8191237165519779430438) (lf 892977) (lf 892977))) (node (node (lf 47830836371475) (lf 14630469643) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288670225) (lf 7379535399074901999670) (lf 3288670225) (lf 3288670225)) (node (lf 14094467220) (lf 7305586274501646270484) (lf 14094467220) (lf 14094467220)) (node (lf 17249018049) (lf 130857454469230) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164982626875818004) (lf 1008926172358901850) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855787295844221082) (lf 8486511190180933402696) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 999900282413105174) (lf 123710025195679) (lf 123710025195679)) (lf 3260711))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 1035927976698888232) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953832472922519257092) (lf 7969786148149640167432) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 8191327234213792120864) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 1138728) (lf 1695919) (lf 1695919)) (node (lf 130304007577771) (lf 123157516910646) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 8781370831999322030092) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 855785096081817648) (lf 1728691) (lf 1728691))) (node (node (lf 10805764233) (lf 837769590141796363) (lf 10805764233) (lf 10805764233)) (node (lf 12550824099) (lf 8412616117599299239990) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346977352) (lf 7010555462912068419604) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3211529) (lf 8191327255104513048646) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1026906483658653724) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 8412724223781565628506) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517664) (lf 8781623039076013375510) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244337)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 7084387479601361141788) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 828739306377019400) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 999900282681540634) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 105564659515436) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486430125394151096454) (lf 8191246156226359771144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15235375275) (lf 855785095276511268) (lf 15235375275) (lf 15235375275))) (node (node (lf 1204243) (lf 11543085067) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 13422395464) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7969786150348663422988) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 1044953872617635888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972878685320413320) (lf 981890281211904064) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642742935) (lf 8265042167208377647162) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 1044953870738587668) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 8412724189696705167388) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744801) (lf 6272586614173472079880) (lf 141300197744801) (lf 141300197744801)) (node (lf 1062977070778040484) (lf 1044926383752790048) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 702640716170477700) (lf 3473791) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1400875) (lf 864785692227010604) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 7305577262904345001996) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 12483387450) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 15435874390) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 7453376395475658784780) (lf 5839151123) (lf 5839151123)) (node (lf 893021) (lf 999907981276201030) (lf 893021) (lf 893021))) (node (node (lf 6862900449933387776138) (lf 123154362794060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 8412697187890150195264) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 828759098526138390) (lf 6510321693) (lf 6510321693)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 622632) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 6494001586253917896712) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 7231979448788838760480) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187975) (lf 864776894657298443) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 8265123224305089069100) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 6493947545257412608012) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 1044957170481479718) (lf 958547) (lf 958547))) (node (node (lf 10256777044238822162438) (lf 15033171979) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106114751766673) (lf 8412553067204515938358) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 7305604288900155785236) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 8191246185913173721150) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 1035951068658057312) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559227) (lf 1008926169741606988) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 7969849206241004863510) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522857))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 105558217064488) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495683) (lf 855785093397463048) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266164902) (lf 1071984265401319456) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 102263641554984) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 105565599039546) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315496973) (lf 8191093036038052151308) (lf 7315496973) (lf 7315496973)) (node (lf 2023543) (lf 972878686393663536) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 100064618528822) (lf 14563860617) (lf 14563860617)) (node (lf 34638307581975) (lf 1035927976699068470) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1044931880505704468) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 8781650087062056714310) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 100066027552796) (lf 6375612447) (lf 6375612447)) (node (lf 4228341807) (lf 891787500862357512) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441441) (lf 7305631313796454940698) (lf 141302345441441) (lf 141302345441441)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 10625756950164884652048) (lf 864776895462899740) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 175926223028256) (lf 5903624711100845686792) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 7969885237237047148570) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 819750800901554310) (lf 119858310889516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8781623031379431981064) (lf 1646665) (lf 1646665)) (node (lf 129757540335786) (lf 127555698196516) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5570207763) (lf 864785690750451723) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 125357748158536) (lf 4228243499) (lf 4228243499)) (node (lf 1071978770998051014) (lf 882806691430170636) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956299993) (lf 909831590682116158) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85231410240267290920763402) (lf 1116998269764829248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 8412724206189379584058) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 6125039690877872898070) (lf 122610245066955) (lf 122610245066955)) (lf 3227927))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 12953329809) (lf 837764092583575592) (lf 12953329809) (lf 12953329809)) (node (lf 141300197695665) (lf 6051252706886319079432) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 7010555469509138186272) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 100064618266635) (lf 139275) (lf 139275)) (node (lf 10994520702000933650442) (lf 8486367059599694495788) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119310502125705) (lf 1044916486805815308) (lf 119310502125705) (lf 119310502125705)) (node (lf 909391) (lf 882806693175001126) (lf 909391) (lf 909391))) (node (node (lf 10537312403) (lf 13422362631) (lf 10537312403) (lf 10537312403)) (node (lf 26941189365801) (lf 126458467762266) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 8781541968785162420236) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 999910180299456586) (lf 1941693) (lf 1941693))) (node (node (lf 8043618172539877081226) (lf 136347495530507) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559979) (lf 8486511185782886891584) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510338139) (lf 7453277321781414592534) (lf 6510338139) (lf 6510338139)) (lf 3244321))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 15301640232) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 8191102041038283653128) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7305793446681575456800) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302667) (lf 981870486713761803) (lf 1302667) (lf 1302667)) (node (lf 11068262641749675245580) (lf 8412724198492798189612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175256455500754599946) (lf 7453178237092054122508) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811091) (lf 891813892698193962) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 15301640203) (lf 12282159251) (lf 12282159251)) (node (lf 864788446912544912) (lf 864791189785149494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907479) (lf 7305631310497920057364) (lf 65427317907479) (lf 65427317907479)) (node (lf 3285391) (lf 8781623061066245931070) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 774704900767809564) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 1026943867054456908) (lf 12953559197) (lf 12953559197)) (node (lf 6510338141) (lf 8781532967083465801750) (lf 6510338141) (lf 6510338141)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 1026926274868150312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 999900281473581064) (lf 15369543813) (lf 15369543813)) (node (lf 136904835915977) (lf 7305658340891777351716) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473609) (lf 9060319272) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511117) (lf 123157785346106) (lf 103915728511117) (lf 103915728511117)) (node (lf 647243) (lf 7453232280287582666764) (lf 647243) (lf 647243)) (node (lf 8121147447) (lf 7305766433879904206896) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416360585) (lf 1008906378532012043) (lf 12416360585) (lf 12416360585)) (node (lf 93696104730988573316399126) (lf 1116992771199778870) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777865) (lf 972878684514615316) (lf 1777865) (lf 1777865)) (lf 3260685)) (node (node (lf 4228112407) (lf 10469605404) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 909815093511405600) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589668512) (lf 6272640667264605274138) (lf 140752589668512) (lf 140752589668512)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516209168) (lf 8043681221830785957916) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691421881) (lf 7969660047360073564168) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134604257418382180388) (lf 6493992592248802672672) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 24740957888517) (lf 3416479) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 5903624713299868942348) (lf 5973286983) (lf 5973286983)) (node (lf 893005) (lf 8191246171619522560036) (lf 893005) (lf 893005))) (node (node (lf 12013707411) (lf 1008900880973791243) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 14630469708) (lf 7449600047) (lf 7449600047)) (node (lf 6510190665) (lf 999900281742016524) (lf 6510190665) (lf 6510190665)) (node (lf 141303956185273) (lf 1071961177267748926) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008792731) (lf 1008916277022687304) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 8265042170506912530496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 8191075027137100775446) (lf 122060489244874) (lf 122060489244874)) (lf 3162395))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 981879282806915112) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 7305631303900850290696) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 65427854647335) (lf 1044931881311010848) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 90119) (lf 136348502523915) (lf 90119) (lf 90119)) (node (lf 11611234467) (lf 8412616112101741101100) (lf 11611234467) (lf 11611234467)) (node (lf 128106595131529) (lf 828744804203675660) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 999900283486847014) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286293) (lf 1138764) (lf 1286293) (lf 1286293)) (node (lf 35737416605737) (lf 136354475212896) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564237461) (lf 8781623033578455236620) (lf 14564237461) (lf 14564237461)) (node (lf 210014640652350) (lf 127557845844056) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15944730714125) (lf 123151745466379) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 981894675970048072) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087631) (lf 8781442895090918227990) (lf 6376087631) (lf 6376087631)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 864791188308672552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 7010555456314998652936) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 7969885240535582031904) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 94567060045864) (lf 1433735) (lf 1433735)) (node (lf 11068532859376786243596) (lf 109963377180726) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981897982089117834) (lf 828750301761896460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 127555698245674) (lf 2023635) (lf 2023635))) (node (node (lf 10805764245) (lf 16643981319) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 8486367065097252634678) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 8191093040436098662420) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 1044943978355015748) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413228692) (lf 864776894657396764) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244535) (lf 1026940568519524438) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338081) (lf 8781541974282720559126) (lf 6510338081) (lf 6510338081)) (lf 3457325))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 123151745384488) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7969849198544423469064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 7010555471708161441828) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 401425) (lf 123154362794024) (lf 401425) (lf 401425)) (node (lf 6936768500368374268044) (lf 109964048269376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 7305676342096147333132) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 1044939578966261808) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942537) (lf 900822189115768890) (lf 14563942537) (lf 14563942537)) (node (lf 105015777091751) (lf 7379562422871689527354) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 7305793440084505690132) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 10805829783) (lf 126454307012636) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 972874284387729456) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 7010528444612839030810) (lf 6778806339) (lf 6778806339)) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p37091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34406a85d28fa71f4c15b505780de014c04447838a2219c2065c78301953e7627b9056941f12e4044475b8eb6029a501ca0307ca283a3cbc32706b11e3e439878e8f03019c06580670f02221c3cb90b50295162620982148b0b16242c28f9ca1d3024482c50e7903a1d923acc06701261d6486050e58afa17c2843d0870439438e22684d6a0270c5480950e1903e20b644c882ca1bf026419080e8a1bb019c065877d112e1d9403f8007215d42f603390bca1b7019c86d503b819640ec0a650db80fa002423f50d9820a435e039832301d143562538528a19707cc04790caa1a703540738354a1a3104c50a50cf86de1f22866c5150ba5432e08c836f20b1432601e80a6a18f03541ac50c58ed21f52860c4f700ce113486050c380ce43062508480a17f032c3c0876900fd42f6004807c8f0f1e1c06550bb85960d5285cc067029942de1ef8214a16b0db414b50b38ed220e2858c77d019542be13e828a9103227c44086daa15b0f8c52e50ab80ce0a8c020807a8fcf1da43f350a9a022020280ec41106b11f26033904110b21f241448015000e4072820c0670eda1e6c82050218196408410e50a785960d423ebc8590fad205e4438816a14b093c18248279006209a3adc75b0195428e12782728eff1dfc065502b875e032c81581969f53032c2948fa90ef9428601f806701ea06ec03e878b8f1604c284fd079083942760828350a137416c10a5035849a40d284cc06701da028c03e90978ed21dd2158c3af056142562d3852d0b6a163a806c0732019424e1038325081542160719084a1230244158508fa0de0aa43e68890a0df1bac837508d867e1072845c3e30829422645587f5913e1fd2843d03d0f6d42160688358a107042c1ac5081907a200c3bd507f8fae21643bc507d86460d6283dc23b0bf141e64468808a0ef0c8c14b50758e2241ce398888b113e22723e6c87d0f9941c62b98542a01b0c8c806506f8de21c42836c8ab109b227c426506b8ce618ba834c34508292236447888c8f0b1e1406550678df616e43a05065840e103a831c35f07da0eca453c8a9114e3fd23c5c78b11321d9a830c24d04e5417e0c181770a8540a615987d3819640a43e947d1912e1f4282ec2450c7a0a423e2c8870f89416e3db8769910e1da282ac06b054a415282cc069019640ec0a9505781fe032a3f9c8a90fe5415601f807a8ee722643b94f9d8db61cc47ce887ea0a71d8c3a050519f122182822c09100d6091482282b3209f1f0c826c8990fa51f0603590448f2707a40de80cb014a1d6e3be88970ee11d6641380cb0eb61e1a3a7c7c10f921d3c3ac8765104a1e4a825c78101951e4e3c9807ea0931124823c0cb09021e04410c88710414116122828aa08704643ab504180f600140a5503fa076032a3abc757019540f64438796a0771e5c44387808eaf1d5c3c147eb8eb21faa3c9c009090109a644b879284cb09941348a9aa07301a402080f5206f01ec808c0cb20221d9281ac32f00e60dfc14b47a590e61e923ccc4bf098215023abc7570f32052a80cd0190f8140ce0f8814aa06319d413c502f912e1f023d0c8990f4140b628685d2903b225c40e502b8f4240a644c877ea04f10ac20550258e9e408e3d98216a04340443d941b3812e06ca80fc79910e61f1a80ec14b00f6406e3c99019912e1d9280bc8990f1540563ac87c884fb1f2406587590f0909d613a802304f906de04b81b6a027091414441b7824606da3f2c34b01961f94808c8970ef9403e039832f201b093414b500b915e21ee364875f8ebe21ea804c6f10e7e3e2e7c5870ea00f01d42278490a00b009401b8272a0071cfc3b1c8a70ec6226e44d8730a00311cc2a04fff812e06da7fec5110ba53e363788f8c88130e9c39444078812038c20347f181ca102a3b0c7610fe13fee12b82590dd13fe62ba8ff78cee1c927fac6f10e811d76446875d101210527f9c5310a853fc63838747074a1ca27f7c25300713fb6127805904ed3fae37e8740900b20143f6c8a90fd93fa607385d09fcf08ac09f81de9107220c36d4fe590a2217c3fc484b9152212a41fc8a9107d3f8e19582c89fc315c43a287249fbf229c45488749fbb094412783ca9fb714447dd4fa588ae3e927ecc7450e593f5e1e883ca9fab034406a85ca8ffb225c3fe4fd387aa1ce27e8c49f1921123603a848c9f9f0024002800109f2127c2a8847f029a3f364118fcb90e61e627e4c48f1f8f192432986e89f8b036c07080389f871bb430f8fc18e62219444788a084a7094412986e89f7f01d4285848c9f7b01d439287050929361e28a80e89a9336346a485511b0d3eee10185ca9f731c143954fb7819e037411e4fb58af61cb27d9c3591f63038c11e4faf80de04240444fad80de12fc0444fab821610d41ac4fa9912e20d27d3c3270d813e9604d850b09bd17363a487388b93173407285c89f471cc420a889d113e201a7d0c3d90e713e7e2c6873110963e76454889a9f3709541644f998dd61c4430d8f979116218e44f88629f2b0b647c9c7310fbe21f44514f91824204ac0ef4f8f8dd61bc433886af1f1b1c4439f8f8b91123e2645488a69f0f1d141d38f858afe1ca27c1c12b03613e06299853500713dfe1af83df07613df612a8329053d3dee2d385b50a5a16327bcc3430d420b62387c6eb0e1d3dde290852517b1) (ReplayFast.packedGroup 6 0xc4c18f8d08a34b14440fe91a50b3208cc2e551b9808a01a407791b5112e46de1348770a36b070405151b38622104c1fb51b18c161a428d7c0f109ce012405351ad8086127424091aba1ce01f2098c04b026146a602780aea34f081409181aea34b16647c151a381aa182c88d51a18afa17ca8cfc0a322a6085a8cec1091f5b01547d6519b83ee0dbc0a55199807e41540888767202e04d28cbc62908f212ec2a15195823a07f40e781aea0ff0c54122907ea32703cc02484eb014d452e354914aa323014c2608088a1ff184c87f465f806a047c09084950cb3196432f86e8a31f160c2e9518d8a62169222dc45b08b21ba2815c091062e40aa3e9c091062e0ebc3e94439a0320a2a219d01f029510b621c84330e711086210842d0e71462e192810b08560d428c4c36d0819461e12090ab20320a228c2c10b22d9460e258848ea30313ec415517f80e2082c074517d88621ce28bdc03d094e13ac03e9179a12e0292402c8050829408e1349022a2ef1814316516b881610341e9916aa2eb0c9c1aa517389820622877c07121dd45c61929082a2df0c64825516d88560d628b5c361079545a62129167864a0d621fec3fd01d145961078d86a2c71b048b0c60b0d2d457e2f28528a2bb112423f515b8d560c1a8acc11b02b9455e01a848ca2ab085c05291538ee61ed28a8c5152235453e28884949b0f0ccc6c3514d8a22124a8a5c6050d2d4526305866ca28f42cc294514589561794040905b042d450e22791418a22123289fc03d01da41fa89ec4eb014944ee1b68404a27306fc09951378bca085a89ac4b1091944ce1298278a2630534897d01f0521006e0a68fcb003544b631487230d0144ae2d285d285fb034c068840a85f70bf417d8738a2531c8c31b867e885310a439c5127889e1232892c03708f1448641587870eca209c890512389560202890c07f001211fa88fc14d04d21e220a9c55502a5447641590229fbb3f74139511b86661b02420c841042d446610785caa22f113c24a5115805209ca862d0c50565444e31b8494a2230eb40cb427b84a609ea887c76900fd4436289844f091d442e0dc8132a213415401f878aa20f112424043038d560c0217fc3030e6e0bfa87bc69d10bd438e199840aa1ab0854420d0a10f6d1b6e42086daa19704640f487750ee21ddc81e879f0f72052c0cb821506da43261d6841108090e7e051839f0ee9430e3b48080a17318a413a50b18d560c1283fc0a320fe0aca857c77521431e3409950998e62203c20b445588aa114c374505d80b20bf4058504583ea20aa81cc07b203640ca7e8c33308190e7e3b4807a872f0e5c370839e8f0301cc3c0475b811a1d6a7e4c06b215d1e4e07787929f6701d47e4475989fe1d623a7c06d0e9d283e0f590388563024415848a981f24352452c09321c5228e18d90ca914301b482e489f8226428244ec08d213122660858fb2912f07ac87b488f80ea283a443c1eb2171220e27c90c290fb02348644873862a4112438c4ab1fa101fe033807e80f7019c03d407d80ce01f2040c06701011876376861c832f023c0cb428980d60a22053c08d014d0ace04882b28333023c0cc419d811e0672240c06d0901028e04680a289a7024c269447f80da11fa242c06d0909120e03684828337023c0cd428d80d60a32148c06b05210a2e035828a851f01ac147415380d2054a0a6c0690299053e034814e82a301a40a8414b80d2052a268c09309a1135604984d4814b023405242b781220ada26bc09309ad1c4637587108e271bac38942b581220ad230fc6ed0c3d186637686188c371bb430d486f911e220a435c88f10dd1fbe44787ee90cb223c432485f913e22723edc89f0fb51eb644f87ac8ea7221c3a94845910e21123c6c8870f1920ae44b90b08e9b225c3a64811912e20aa407c811101d1fee40887fa8fc720443f147cf90221f3a3d8c8110f61217642f885c90a3217c428484190be2102414c85f10511ebe42f87ae90cf21f4438483390fa20ca42dc87d10cd1d56454875490b322a443548039006216a424c803109120f6401883c9037200c40d47bf90b21efa423c873108d1ee643987b88ea322643a84815913220523dec8990f791cc64528730913b2274398488591461cc243fc8a10e611b6e44286da8eab21fc36d401b8eaa006a3a9c75300351d463a8801a8e9b1d3400d509b81ea019c84d5105875e07cc18b83f6a02701ac8095033823201a4819510183d2440283bc07320ed3fe63828ff89fc702647f1510380c23eb226fc09b09bd02d604a80b481630254058429780e60a5a14fc073053d0a6e039829a853301cc14c429d80e60a72164c09905913e6e04c8f9a891f01d4247415d80e20572057c095015d02b604a80ac81670254059408980de02227c1c0971f0506c604b81b0835f025c0d741b5812e06d2248c0750921124e03a84929f7f115c7df4faf80a63eba7bec0731ef9426e84d807aa203023c08981bb032d43fe30880388fbf21f43ef505581ee415287ec31101f6104c1a550fb8c5211e224ac075092943e610185d2a04b17ac7cec2030ba120061e883c888872164400443b88861cd421d4831900620c23cfc8970f3d1df607d80931f3a1794812877ca1ef04440a550f5860e43ce0828358a1e30e8c1ac50ef83fe03a2876c157025943ae1268276a16b)) (q (ReplayFast.packedGroup 6 0x25b414289a2a5f301d403992f78c0619b297ac07500de31cc979c2a51dd54bc600e802904f1436e3b588230942436a8d9c1ed23654bbe3a7828aa5db04a408f81dea5d70f441e352e98892126c23f52e784824b9618e828aa21f14a48878838a5c700940158031006e3e042a252e1902e20ba96fc513091d4b7632b9292a5b71af43058666a5b30ca41738354a5af114426f52d58b323ffa969cffb052d4b461e98738a59f162c0ce52cd80d207e43c252cb88be1ba2964c0cf019a114402f8038a58f166c7d252c5862a0a42961c12702b94b060ea9222a57f04040445231879e48c295ec073053200bc07452bb9116218c30c52b78d464ada7e9c7491fa54ae62a4853308f14ade2328618a56b080492a52b380ae02c2675c60319d54ac61f28416a55f15cc7f952a580b602d28b0c09b0132458290ac8690f9e0aa283ac86510f137ee1428ec08e4f1d1c3934df18e8e15e43944d5188e6132221cc43900fd352e76f8d21059e3bca678c83f0ab533ae33a862c999f099c30f4ccb8136025c2d14cc389ca13846614c2fa2ea11124e5c36b0dd125ce7c4873e92931b0434c492f8d5e1cfa488cd511a9606f465448c7918e2442494c6f723ed244648889290d560f5404a801f013200bc13c8306925324a421b83d5242524a61ea88fd812a026418282ff0d5a3532476c56f0a81231e463892e91b3025404b813f03c5234e37583ed1f19232e90a8730918f4ab4165809b003e026401788cb086a109c0be88c711a6333c665914b04ed234e06c802f052e026404b8d911bee37ec6ff8c2f06de234a463d2b1118d234e15288ec918f109c21a80d9005e0a5c165809b012a007c04c8273118e24a446983af22964acc4a448d3812a026449f80a119e232ec1b78cfc91970ea44b292b10596007c01788fd04e633ac16580d9019a0d546f888d30dee25cc46548d3813602648a588d911a526b68b1869491a7234c0c989ac91b31a9c83a88d9139537c606d80d70136025c2e885a299d70b2c00f802f19d64a946678273199533ae06c82cb019a025404c8097199a4abc6f882d506aa37ea667c095012e0b441668cce929333ac1678e7e91fb4ac446388fd08624ad46f98948a56b0b2c00f802f04e6026c04c81931996452c959c8e704ce256247ec7490596036406b80cd06aa103c22048d9812a41d446c88fd01420d041338ce8a0eb1bac2d49074a54b0b2c9524973832625ca6f9c09b012e4632665c0950132025c6658df1059e37ca958c3d7012a025c11681e0a55f007c0178272a55b035c016815c8c8f191c374487b90f62212955c88510b61862706c3051bdb036406683589a9b007c017827899c333846a64d538dee4aaa670ce0d1aa606fc6704d4d9a9a37b2955c3730e1e1d863b08894a55300f403e909710f94a9e04a8097045e0782952c0d9019a0d52951c75f11094a8637591cc9a9b35340e08cd29c1b06ec0de8caa9aef35dc70681bf1a394a7e194825505314a7680d814aa5370c8c949529980b602c294bc25b04ba1ba294ac091061a1e12949c24d0531460e2279182a523042c21a8350a51f18f4241528d823240ea945c31b03f6412a944d2890bb6179472d52899ec6177c72c5287820a0b940585285840e0f040d752838df21cfa940c10b24ff0804074527d886a0d4a93dc10b24f3080c07452778a26124a93ac32106a949ce19082e124e3093c164526f9c8a3bac78a8201064a10ac202526d9a4201146bc526b8d3a48b2453c8a711113e5e30f8f970e2149a627284e11959499e1a18fa2a4cb1b243af8890a35746ac23f5263a0da163a930c4df0d31497e01e925d89ca029292dc58b09a149660f88119032d495e0268132a4ab026419580e8a4a70cbc14b52518222046464e524f82523ffa81dc0692075493616782452121492e03092498c5209e2923c0610071491630692438e121ba2920c30d04860b34159523f81ce035414c8023011148f6102812302b9485e2859216a07f07ac81f8150a477081c1e0832b080948e61e08fe2a46f102c1df916aa46b0be4919c10501610d6e2f585a086a70d6c0698352a4630fe41b083c4a45f1ac4364522d8bfa186a915c6b11d8548a642c8860a44f15fc2fa52258e8e1ce2911c11d035d488634e889aa43f1b8c316521d8656103290dc5310a81486628a86c0a42f115c24752158f62072a909c6ad0e7148463548738a41f0f64906c6ab0e71482e39286dd0c5d4826445906e8b2b16f42ca52078a62151a902c3e30769480e397808d0122476a900c69f10fd47fe2398548a3fb0b047eb51fb8b6616828fcc6f123ef1bac83a51f58c0a1a428f9c3dd078d47c62308540a3df069c2d045918b6e16428f6c32b081547ae40a8836a3d3050c2a351e78c12181c01c51cb8b5e472a8f2c5310b3d478e0d391e18a6216828efc6dd0c6508ce83c8416844b08cc11280e8a3bb04fc2a151db86860b728ecc3d10e71475e2b79000a3ab0b0434951d390a2164a8e8c3cf0e71473e16083c4a39b41cc38751cb811e02348e4c2130391471e84a884f111a1c3a832c32b078241928e2c095020603a28e1c02104e5470622784af0919454e10a9153014546fe02d80ae9b2b017413c4d939b2607c48df4d939b2a364c0fc8e129b2b07dc0f981fb1b2946fe0fa81f31ba146f63b9881ea3771204873807e9a13) (q (ReplayFast.packedGroup 6 0x5ec2184c1780ea09f42508f21086205ec6bf4c158c0618b245dc8910e2509f6218853f183222ec13e807100de15cc0c084a1182a4d6460b4d5d903e351e41684d2983f4cf460ed2ff086f10dc8be4c19917610c413e8c190a4a01d40378c1d1b12307c27d80711a8e01cc6b18497005600740c08d5708f24d1c31488bd1aba0a8c5074d7584820a2260fc07300ea358c187831b1ad635ec21292fe983314fc21846418d6219024dec6b107ca4a0a45dc43100ea01bc29f8c19094235d2337c6f50e1d10c613e85b300e601c4037802908624d5c60f9365137a1414991936718ce30b462a80ff061e12642aa8c85117619bc9668c4b202a0904150828906da0dbc63f935f26c217c29afc17526bd4d9e24f89bd80ea01bc2d98071191a30ac2ed854f26c626f29b2d357094212ac03a93491d9216cc03880291e0a376425384fb054a0c3c7ad866f26964d8c0ba8e5f0bbe22f4507536382ea17ca9b0c0df01ba1d24206534581ee0a94187882b20761d94002807a886310c460fc075183e12842558d84983f01d40378c1f183910c69a2935708624bfa9a2d34526af01d49ab84a109563cb2991c4a1093e4c8a9a2c27d268a10dc97f53458b661ce40ba85f525fe4d14250849f26bf01c40378c41185a4d662ef855513794d1624b8075268a4d241d4933ca68b01d4038806f187e32342f28c2b0a9e26f2991c06f192922fe1228fc884fb09f425088be984309b430a8478917f3084991934504fa22fc255807526b23cb29aec3150f814d4e1519186917f1d2445f84a100ea4bfc5f7c4ab1e0922fe2508ec9061e0a9445c80f7117e07dc86748bf8e8a4d6c48548b980ea01c42558dd884fb4d149918c2100ea01c4037802926a64d5c45c8c8d1d9230ac64884a5190619bc624824126b21d243a285ed25fe30fc63180fd054222fc28e827c917f01bc03a92ff18c62fbc48586c51f1922e69ab806f26a600a424f8c95093213e4642866f18964d64039806f18aa09040388c2d01be037403287490e8a17b497f8c4118ce07ac07e830f054209f463f840d06da0a243e2904b117e1b14804427d861e07ac032836f08260a2445c827ca6b7229c837535982ea17e29abc07500de31cc24f8c74a6ab07ac10e535380ea01bc649849f191d4d4606f80cf06a94d360d38361078d4d162b99323a68a308429f9323094201bc9a6934f893231c29a6d34502f630829a2d3230942038406e806f268a17446495323a69e30849a6932300ea05ec73b534f98424d3403a806f02f631ca9a6d32301c2037403a93451ece4c869908540a6471494610807500de00a429f8ec926464d16292856913a2158c4de5323991a4d24337934526953b2603a807326463b229a5c4ab1d394d262558f689843149424b807500e601bc015801d1842358c60e8c1b1b124d2423c8629268a35729a4cc21268f01d40378c1d095615cc6c24c218942308247fc2a511fd4d1615188fe8eab3fcc2e942478492091c3aa4c2180de30646108c170302307e24f8c1e984301bc0388211030e15cc0378f7518414d0e41188211f96412c007814ca607180c3174c59a6063162414c82911254d0646e8213132d4cfe340867f0c0618ca99ec0df019e1a0435683548f27023c3c9533b8bfa186299cc31b219d19be3148d948cd719bc36e866aa66f128c79853358c524bc2999c62905e609da6f7c1c12649335666a8def037e338a66ac1c103763352998c26902954cbe45a882aa65b1bc439e532b86de0c6c81f532987a6102a993c44d09a14a360f8928ca64b42bc052531f917640ea98bce7718e54c4e0378c78a377006400391baa6030f4c98045698af215a297dc04300fa11a440a8766999f1a946674c1b80ea306c25084a71afd306e03a806f183a126460d52378b4e414a73bc4a1094e3c82393c707074a1c9a4e7c07500de324c2508f668ad33dd42b4807300de00740148c931d9a39dc1518f3d1d423dc41d389cf04f115a62b48e7791fe148c47b456980ea01cc03885690e8e3fc41d48f751d7e1ca47978dc70e0a4bea2b4c5690e0e037c06e807300e201bc1d3818d072e0e747db840b077a48da2b4c07500de15a473b84cb0cee4c7a97dc551262539de2b480df019e01d4037801d005239dc13c8939093e12ac62482a106b2318a8d6c345083939de03a806f139e21c44b6828513461c1497c49cf8ce64bec29289ce9b4715446d1499d889246b22b4c70d01be033c03a807300e201bc00e8029133a132c33c827906b239dc2b48c25189e154498b45699cee13e4991807300e203e49928da30aa215a442390daa64b01cc03882a70082369c03e85510ed6211c2b44e7780ea01cc0378c531b2f39dc1538eac933b4c8c07080dd00ea01cc4ce85e51b2e3ae476593251c59365e07080dd00e601c44cd85511b5236b46cb93258b9605d47f9532380ea01cc037849f0956314a990c5310b954bee339867925f525a61a28968a63f2494142895aa63b0a841518c66a637112423349cf92ea0a144e753198ece20542335317868a262a98ac67904f14c4e4e1896f050a23e27bac0e101ba17427b6cecf1eda18f47ba53119e5e18f47a2530f80ea01cc3829148a61b1ac439e530b88224bfa984c3e51fd64c1e20a9305901e22ca981c2a118d54c060d381dea5ff037c0678358a5fb0a941518e7ca5f7) (ReplayFast.packedGroup 6 0x172c0378071185204440398c5101ba033c09981b90ae608f4215839718de0dbc4b748b980de01c4614807318a20c3c07f931e8ef3172c218806f26ae01cc0388c770bd614942b489d10ef225d41cb83dd26b51de62b489d100de01c4614807318a20dbc9ad45ef8b9610c403780ad26ae09f40388c29022201cc628919b077231dc2f585250ad24d6c4e84431894202b220dc44d09a50fde038818a877307e41abc555029902b603a84310ef239dc03a87791e6201d43bc843100e63ae400e802901f202b43b290ab24923a42056c779086209f403880751b86044424b83f7117203e420d85eb1e5e07e427d88ff07ba17bc10880cf003a09a43cf814b06da2644775926f08560eb41ab873907720f4c1e88e09015a49640df8d18932301d40398eb900ca0a94187932e883710c43bc807504fa01c46e180f900e63ae4032841b1e5e07e427d89911dd630ac1879055265e1d924c8c779086209f403880751b8604441fb80f908363cbc0fc84fb11fe037c067916c91ff01c403a8dc300e63ae403283971e2a0c6c1b788b70ead106e3bc807507ee01c46e188b90aba01cc75c85b30ad214944e888ff08360f741b7839712e9106e03a8eeb04223c54215899108362fbe83c871291ff10c403a87790a4a01cc47f8eb8917309f4038877900de04bc0c5477987ee10c403a851b19162fbc645877904fa10c401f88b90222308476490550ece405c662c0cf003a442c0574c2180ea4d2401f849700ea3b2415290550ece1ef499a934b184212ac6984c21848200ac00e82d51841322e0c083f6983f0b540514c1d83f2052a3bcc3f7086201d40c0877898370d0c20e47c1894e3d7a1abc0df019e00ac00e83570d5a11e23bcc4ab094e3d6a28dc43525fd118e0fb933883b7076c39c43f7886209f403a8c1b1c8a1f0471d83f726a20be460e43f780ea01c46ce811100e638b401f8ce301da0fdc231877501460b2c28d8e230f1642aa231c3f700ea01c46ce8111007e42821fbc07519c603b40388d9d022201cc716803f01be03740678027037233540d783ad0ef239440fb831b06de466c867879b0546110c71183f708220d4416582e108c638ca3bcc02701ba06bc1d680df019e01d421292851c66429c231c07300ea38b4122831501da023424b80650056007484887d50fae1da43a98779215621f471184631cc643ec72b47c184fa01d40388c1b1b3a04440398e2d086203740139055061e1d943e882692336394460f81b90f82338c66a9285035e38cc1d6924c8f8309f42188c1b00ea391460f81b900e23674088812f00e638b482a876504d2466c728876d0fd640bc18782a501ee125c067801d015a0b2c1a584111cc601cc03a8e2d00de01c46458e2305d238cc0c391290f81322e06f80dd2312461a60fc07500e236740888073221238b260dc27d086200fc03a807300e2306c60f8c8b018a07ac0f68dc31b5636d4255852520aa0a946ec8ddd0eca1d9c391902f202e04cc00a81150512354c2b989d0991710c413e80f5007e01d403980710a4a085c3db87690f1a322c82a8c5b1b55322e03a80711b6a316e0888132985701d403992f51d71307e2e5849704fa10c460d84ab183e04449858c2a983f01d40388dd9183e3772615c0f5007e07ac86a4c1f8e46307a60dc27d038206e403a80cf00e2007460d80af1989306e0dc827d038201d40678073003a306c0578cf4983709f40dc84310956070403a84971836346469a8d310e46307c8cc8d0c9837033c00e80ae917b15cc2fc45cb84fa04bc038806f030914761518e828a37007488a443180ea01bc13e8c730862172c61f851b0baa01bc03a8071185607ac088814d207a1edc067801d01fa085c0dc81c1015e304228dc06f00ea01c4615827d18e610c42e58c3f03d604440a6903d0f6e03f429282170372070460880fd00de01d40388c2b03d604440a68fcb00e6314c0678065003a02b4165851b18b60b94292851d18c622f418780ca8a3703f4037807500e230ac0f58111029a40f43db8795209a01cc62980dd004e024418a82452076424428d83ad042e06bc0dd8c32982f070407780a48b9701d403785cb030232322e5c06f00ea01c42ae812f01ba009c60b8c1b1822172c61981b103a2061a2e5c06f00ea04bc60b8c1b1822033c00e80af00de01d40388c2b022207c40a68795202e1e8460d8c110aba04bc07081b902660664026804b1906312496b8c8b0b16323c0c380cf20ba038406e81db0e7217b42e54c1b80de01d40388c2b0222306c61981f1223e306260dc04500de01d40388c2b022201cc62980df01ba009c0d88fff037204cc3c4878d04d21dd48cd814d18fa02e40f583c1014630fc62d82cb059e4a446314c178aba3fca218c27d00de01d40388c2b086232342a78c17191d306602291388773037401381d3077206ba60bc12f01c203743aa49c788c2481a218c573086120a60e091548aaf1b7c2a144ad808a03bc6f7443180de01d40388c2b086232342bc806f00ea09f46398071185610c46468181187e20a42ef8557025e274425684610a8e14c42de89c6905301d40378071185610c413e812f01c2037464785690a4a172c4e885310dea151c23084ad8e1e20a425644318a9e157c2b1856913a109f660b827d00ea01bc218934f18e510c613e84311835305e2538c168863)))) (q (q (ReplayFast.packedGroup 6 0x4f342d485a717b14f365f585ad17a94f2e09f8546a7931c2430786e897cb16f42db8be4a78f2c842d48b32a77f1b8c36f93bea78b07542a353c3a78627ec2d58b32a787169c2d789f8a7832f5c2d48be6a77f0a5433853bd81ca06c29ddc6e507894ee602f8478a76f3efc33553b58aee150a517ca2f0b5a16bc51453b38b622792517cbd70b6228ba9d8c7091aa54ebe10992b0a75b4eb459085b113f54eb62d685af13ed4eae59185b113f94ea629893a780c201742a351f39fea06448f953a587ca3e8a9d1c33f1f454e861b087070dd14e7e1d187d88ebb1d74388539d86c20f329cdc6a510bd4e6611681e4a72f16f45f153958b721cf242cc85911114e4e2fe86f31f314e462ce86e8a71f084420e538d8de61c429c5c23b0be945f61e9917ca59711749655389879e0d841fc83c6a70f01944b6538580b202ba8e4c335060110663d8880f04260f447eb83c503220f748e48419013a0cd418253838d461d529c0c36124894dfe7eb83c5040e06c29bec7ad100d3f067e0861aa6f71c143384e678426399a9bcc09b1f0215042a18451027600e29bbc5bd0b194dd637d85bd20a543b609c90eca6e703942064bdf8b722f7a912c3d524494cfe37586ed1685269603289a48c6b4cfc31a51cd8dea47329b8c32b26df081c205536d8e8a1ce29b5c3350839427e84f870ea6d31bf41f2873ea6cf0884074445f88be11443165365a61a4bd697a88aca6c30e6c9afc205024606c29acc6730c064d1a9abc5fd0d3a4aaa60ac673182930f63918c3ca61b1be4986534ba4d61b249a4c2a10c854d1e3828666a67b2bfc1f28ade898716042614bef97de107299ac5bd1e354cce01282789f173e2c0c6532f869e0c22453c8a70e1d4c8e33886690cee123298fcf8925dd4c4e33b8668a61709c431952f5911a41ba977c6b125054b960fe80e8a413217c904503f80d240fa96ac6b1116d4b3e1d18396a58b1a74398493980ca24e295fc32106b1071e10981c6a0e741cc38951cd8ac24732887c0f9221d465e0309196a33f03bc8cf52bb841a0572815c1f32055451607c91448fa707cc3e94135809a04d247fc0fb11fd20a607788288c831be432050db81f2436a945c06b25154a5607a82168cbf144c32f475981f21d626c3c0951b0d30a63558c289833044c60c529183ea4b3a913c22f244d4a3e283928ea27b03cc89e5281864a4a028dac0452369165629685948b23169c2c8517b81e645ea158c317056149be27f88a491430c64450489d807a22727c6c6eb1f19445612b91149b1301846c44cf589ee33d263bc20918ed493610485ee982f011460b522d864e3eaa6f8c3a91be147d61f28feaa3d7083c7e8489780d2225a447c109111d21f6076887c9f6b1d147da51a98d5247d26d5c2091b55307e3258c1ea333013c95f4f9b86523e6a8c4c63d1d91461e0d385a2a2fb069c8b6c5a10dce0f2a8aac51522a70cb407451398a2247023eec24d052d1f661b0839885b70b6c355890f0682239236bc6df0e490b6e399869b11ca0b6c4b186ab0d521b5c4878957127a1f741338865245a187c4ae84651ff224ea16dc2db11c91b5e34d808d0122454a16dc69b011e024c046809122721aac354890f12ae24f413382db0fba1f64446886510961c3c667861b0aba118427486d70b26486c4a351538d561aa4487895704ce0b6a89cc6f5128544a613386a52459447e191829ca23300cc0108278a22b0dec14d510b849a0a6a884c69d0c3143f630286a90c5d43ee0648482a14303dc76450758dce0e72830d01b00f9415602990609f1745640c74f5f859a43f2764d1bb25dd398e28a91189caf091496247c189421f02719c7090c06199a716c10906b121c67168871192938b62509348873f00f41cf4e238d3a187c6f7d0750d9136ae09592d49b0f01bc0808d869b2f04048d44d8985c218a413bc24f04ed35ee10492229ac703cc27e875a9aa71ba422a8d358c1e00e245bc6f1116d33d622584e109a1338e207840d079e0f2a662c64f25bd325e38e8738873f03b41cf4c8b825616747ff451d9b2e0a9428e4c778a1a166c2e74c2d93b227a413389fc9857026c0388395071a3fec374845f007130a6160830098431ac439f88ad0fde21ac1b886d90c85307e36e86e31ff627461918298939f119c8f58528935f1a8c30c47558de617f495d8710815b18f497240658eaa019405684a100e201bc24f8c2c93231dc44bac81109a523fe0e08c1e9173074405748b79f161cf2414c04510511de63ae871280cb01943aac5730a4214944d745ef8b3606c22e5d0910fae4a5228dc36d247510c60e0827d81de454a032c0ad094202b424f827d025e01c40378187086202b413e84f90ef2146c2f785cb022201bc032814b0eae1e540468003202e331460945ef80de037c07f85ee8b9709f409780e101ba07e43aa89ce8a3701bc056843104fa044427c85cb00e6315406e836d06de31fc7e8851b116e319a28dc51b086122de03786c5192d1de6039806f18aa037c18785ef9f56319a2e5c07300de31540328435084e319c63f830f01fe0dbc0fb8757074622da218c0ad04fa01c4037801d005210c46148111093213e49898c710ef207e42aa88b918ba172c022804b181e4ccc62345cb80de10c413e8071185204449ab80ad09f21de40fc8555117231742f78795202e) (ReplayFast.packedGroup 6 0x3172a4ac36b08a9524e0d085a4a9231fbc45652f98e0e4be2a44c11f02421ba25bbc6f116ed521633987050cd94d9e2a1818103c94be61b28398a5db08ac9b345ed8402102a17dc3a707310896355860505f618bc137862d00c21a5c22882250a1e026c1ec913f29121ce43a585ed0c0a1c1435f92f90dd200e408f92ed0252078c2d08203238917b611286ab0c0a1a5c17d862d0c5e0184137913f08a25224287809b0d82037c0718039034a17b2a3fc345261144fe2288c158a1e137a17dc6ab227e089435583d90c520bec60a874b0e710bee30286ab0d2e143c360827104de089430286ab0d2e143c04d80df01c60c9c17d84dd0072069429c85ed8ba2168217dc6ab0c0a1a5c26f845d0d560f6418286290bda0bea4bfc3e325dd17b6a3f873885f71d2c17d42258c0a1aac34b850f01360f6439c913f04de09c44bf85ed0c5a114426f94850e121afc97c8224a90b18b4228850f09be522404d86c101be00e40d285a10bd24de22f6c6ab0c0a1a5c287913f005609c413786af0c5217b43608ceb2909522e03880dd08160e5a112c3d9044a00e4a4581a5291f02a40f048f5868a23d2a45d48f01d1521635583d926da521459385211635521649c809b07b21aac837948b066a0c1405480e9290a1374a47c1a10b8e00e4a46c5390b41522ea458b010d3e4fa2a45c891112a1d7c40786c90d3e521e20a83e315e55216a43834514a252145295487a9164bd22f6c6ab0c0a1a5c28783d90e7244fc314827104de4db406f86bf0cfe17b4a43548b960a16f4581548789be117447645ed8136137401c81a50a7216842f6948aa90b16f497a513f87b20c1c18080a90f2d25fe01584070d560f6439c936d0c0a1a5c28781b904de09c41d5897f0c5a114426f9489290a521c35f8297227d522e09d81dea27f0b2c7608edf1e3a3bcc122831b05e638b4690913f18f15226287809b0dbe14e401c80df25f21b02a43c3d90d560cd418280a90c0a1a5c28782cb00564db439c826f04e225fc316845109be0eac04d94850c6e1afc14b94871d823b7c63c82a510e5521e0378089044a03a42e391a0a2db2b741f68aee92ff143c04d860522da1374a4386df0a7200e4039807501be01943608675134a25b44bf83ed1f1d521e26e850f01361814a4286bf0c9a1ba41b592ed004e0892a42c50f01361b0406f8039034a16842f6870b25da1ba28b6c50f0c0a137c01a845d06d61ba4326870a9eeb1a7c8fb402b87b2181435582c10d2600ac7ba81a722da0f24199820f22d55206292852317713dd67ba802b0c0a1aac16086930d2e143c26f845d08a218b41ec87390e9651fe38e85409eeb1aac30282c10d2e1a4c28784df08a211747ba53c5961a0d1452d52f5a5ea4cb27bac5730a810ff63e887b28057181435582c10d261a5c04d94831eea0b0430286ab0d2e1a4c287947f29021b9c1ec809b09be00ac22883fb0792067c074834d278a0c121fdc3fb07f93dd6a3f83d9034e45b41e48f7522c9520e3558fd2a903026c1ec8fd7078a067c0d383fb01d200ac26f547f87b202a41a78304a8fb144426553d388c24f4aa3dc1a70b4951e616a839ea8ef1b7c2a054759dde1b147a0547381a603442065471845e17e2a37c325081951b637a875ca8d70f9420a5437a86e226a5bbc6fb0dfa2ddaa34d3050e7d519e38287450af63fdaa32c6fb2005518e2328cce8993118426451cd8dd64732a30c55d23b94fc6371853327cd34d63068d348b1f0f749f8858ea3e716f44458889109a3e248f9858e914f1bc445351c78322471a45dc8bb0c3533c66788888a8bf0d0c2f1841ca8bb11842a451c78ac2471aa2dc27f0ce151663ed8806a8af420429448bb90b622ea2e5c30d0b950b6615782d892e725cc43a52638df614b42de92630e815156432926aa8a71c146f85451868a1b22a27c8071835513609f944b8af2150aa24c2850c85511e41f889aa88b116c24a544386624b4aa20c62d00c209caa1fc75f1015471e37a91c6955b0d14556500b8d62402c986543d86860d04539543b86821b22a1cd017103d50de425858ea86b16e49865433868a28faa18c05b03c550be1d3872aa85b50442d2521d879648741e3542b86861b22917c877245d2ace53a8ab3068a290253ac34314e950a619f930894eb0d0453a542790be22ac39e46318c0618c2a12c1df03c6040c05852438c06490aa11c3430eb9508637e873ea83f0d0416c4c218dfa3082a0ec33f0829506e73485df1ee15066a0283c4a82f148ca0ac525161d3f9e7f3929903c5504e2b08b10a82314342e8521f8a821ccc90f540f8b7216dc594540d8dd641caa05c5ad0b4e2c7aa04c3c707920264a025407812e02641e44e558bb6179472a4e539ca6177c7a9540586ce0da401c5403845607940808186a803182412f53ff86364d4a9fed0170efd4fee1a18414a7f31bd437b8b72a08701a482153f78ce61caa9fac7471ff14fce09f85770a914e6609f9398a7e306441e353ef8af215229f6d3070e7d4e7e1fc939ea7d716f499653e9a4ca41ba9f3c66d0cd24f96289848ca7c716e42b088b6a7c3094c13953778a5a4dda9efc57927a54f762c08fb8a7b7201c20e53d98d5e1b229ebc03906ce354a9eac74723a14f4e09f8548838f16bc0e353d18d4a1d525efc5b717bd4f3e2d685a717a14f361f2906697b3)) (q (ReplayFast.packedGroup 6 0x7a40cc425d85920974348498b8bba07bc94a442f82464932211c42f08461ce20a9c1f902a525ee224849b08cd251660b91b7112d217630286928e170a1432245e79d7a0dbc78c456981ee01fa123d545048d154e30591d4848f179c07080dd0ba2253403a807300e215a437586f110ba1c4c4448f890e1616e48338f671d9a378c6a490950636154caa1811103ee052c123912e91bb4054148470b8ad221742f380e101ba1744385806500ea01cc0388f671d9a378c6c688b7114e550c2838483022207dc4118fcb029921762b486eb129a01942f3807500de15844cd8ff31372169c2628473134e270435192088ad3253442e85b90ad2258242ec5e7138a15a4385cff32a7d179e4a0870b2a7e038406e85d10df615a44a6807312c225142b0852d1d9a33c449285e7027e230a2f3c945129a037401381b9036238640c9892b2712179a385c94d01c203742e8807500e601c429885a1132a15a44a086fb12c215847b38ecd1bc6154c678892523ba230c76585e79f6e399c498455b8dbe179ca26870b1f6e25342f385690ab61574038806f031a1c6c032953b2a79179e4a6855b0bce15844a045e78ab61c2c36f894d0bce51849a045e78e16156c2f38fb7138a253407080dd00ea01c4a9c85d11b3e154473045e78ab61b7ca30455b8e16156c4cb8569134a15dc07080dd0ba215a44a6898b0dbe01d403980711ece3b346f1897b116221742f391dd11b9265e385855b1316253406f80dd1b5a2714383840d2a6a0f94032953d0aea3c6438d8f54931725344cb85690b72262a2adc55b132b25342dc8940912716b442f455b929a1c2c37780e101ba1c3c4448f8925aa156c38485d111264c344ca48938dde1c3c449885d0bce1b8436f88c3114e0f8c1ee892b07a647bc1e391c71289156e377870f11123e249da91f5124914be088852f0ab54ed63858930a5ab1c2c96a86ef0e1e22247c4898b23ea25ba96ac70925aa270a9a8cf1f0c7a3c52967c3d3078d425603980711d9a0dbc6f14ecb81ba01c4037802707463b2c1fc81af045a04fc0c24ecb80e601c49674ec783264252220d3510881376e09f93b49b5b16e44a64c5786be0dc2385d541129a25042b080e101ba17442dc870b00e601d476580711bb6229c797836f07462492385c94d128216e407080dd0ba255042b0870d00e6551c7668ecf116e141c03980711b5a01bc62b8941127254cc25d83a31d8e1c2c07c954b8c6e2672aa3c6ef2a86256c384892519e2154caa355498d5e22daaa3c0711bc655162bb8938aa8718f445b4cf1914e0dbc678866eaa8325344b089410b7215a282dc0f5042a416c03e497b8dde1d0439e836f0c7a25ec38489d4aa7f25342dc85b7137154f62dc899aaa7701d403784caaa7316e44e2553781ba009c8e8873907ae06baa9ac5b912dd54ce03a80731d72155475f55258aee5492a98c07300e21b9436e839caa5f314431e8c72aa5b12ec2a3552b86be0f7c1b8552980ea01cc038870929f21b941d051cf87a2473aa42c60300ea01cca42534b8bfa1a7445588ad115e218c435875f2695549e8ea82c12775475635591d4aa4b11cc90d552388e633aaa90c663295d23fe02288fea1b713e486d4d87841e361a614c3d11851489e3a29226a36b03bc8da54f38d5a53ca7c3c7071f0d4cae035932a8eaf01a43ab551f8e9241ea9a1c069268554760f594d0a357129c021807c910f436c2508fcb110e005c00291aaaa37014c7f7539b8dda4e6aa8cc6ed10bd545e1a7834d01d154562d4887e846708cc3885513864e49ea9c5c5732715179e10985af0bcd54462db8feaa65f02a4997550f8d263e6c338550da9ba0d52a85c3e327d954260ab839caa0f0404058540ba8164f1a303c60708e218b2a82d4d30b49540e0ac818caa030f8c57854ff8dca1b741cd54fd8f421d9a13ec04503da09f2330c6610dd153ee107840aa9f31c2433654bfa80a52faa7bc5ad239953d629885351ffd52fe7c094bf007153ce304826f0c5d53c60fe8ffea9df3ad41518c6ea9db00e40d19408a9d702240c352af827e4abaa74c73b1d1d539e04b80990795539639a81e4a9c70f8ca0e54d38136534a2e7c5cf18ee538610783c695430f941f18aa0a9bf0f8c1d9548d834a5232a6ec321064e1a4aa5bc605296d536e7738d1505aa3a3aa5bc62f296e5366030862ca9af1a9c839513d809244f2a20c6e504a25102a6ac2071ffd470e01991c2a9a7114401c54d1822205325f5c45d09bd2f962b98548844b18141124be197ca2f842dc8beaa99f31d477782a51d7953361978298a99707440ea818ea993155494654c787c6105aa62c4dd2351530e78c8f3d0e763d02a60c1a10b4152fea51813b07a652f60d1812d02d6077aa58c6df27cd525e38494b30dd12d1e1f18b46a15b00fc03e4a5fa96242b452f52fda92e311c97e8e72a9770e7409386e8a97352cc1cc54b78c0a1a5c851862ea9670d8ca59548b80e6037ca4554b5841a0632a54c1fb1e31525ea549496844b089434954b386ca00e2a58c3e507da29a2a57c33105314d160359344a95b0f8c3a09089076952ae105840aa9530a9c1508c50a94f31e477994a5854a3b02a51cf81007204ec2a154a183ca078c1108ffea93f1b9c1cc4b4b87c60f945a5549d845e17caa4dcf191dde104c724549987c60ec2a4bcea725fa) (q (ReplayFast.packedGroup 6 0x5884b22c49f2c1d58864cb85550a9a326c0b78cb2ac3f024c27c806d2c465884410904b03f2587ab21d623194e03fc153804100fe1d9440e963f197214542878cb51962265c2aa854d193659060b58cb2ac7f1b14653563d820e302cb1182a70082589ab1dc255049a0f448ad5639884a32a2b1bc15d193558d627e8cb8ac6358c40119633011158c606a96312c6712e465b5631806e1232b17c48d01aa0222b16d0832c5710d465456298d8a32e2b10c9972c3e1544b10562781f201fab12c17d1951588e250849f181658860bf8cb2ac3f059c64d561d870632a2b0dd3b52c330dfc6545617a0663272b0ac4b32bb922fe04888beac270db4b08cca524763272b07ccb32c1b060c654560b81fe0c7415296098942462221cc003002210e2b03c64f196d433e8678c9aac0b0f4c0f25603a44632a2b00d29f194957fe65495fd82da05c460584a31965488e0b48c9f03d248f464e4e3182da32a21dbc3b707b23f8a323c64d0c8d337e2588cc4990b0f6405481e49713150c8ee9222970f12642508c8496bf179470f4b518bbe38c2488ccdf12212d3e5a78b5d07da2e225a7c3e507c62d3a554cb5f07ca0f8c5a84aa195422a8c1f68aa896b72d6c1f68b86abf703d410a55e787a2579aafcc4eb09c232c2afbc5132a42198c01b8494abeb07ac2a88150abe704443ab52a981da4aa2af8c513092957be94f929b060d57b681d93432bd7005c23f55e99d2e3b041518c78abcf3f5c10383c4abcb08a42f95441a88209d29bdc60b26f52d361f183e51699578e09481ae968f0f945a350b7874e0e5a0cbc1190eea1dc43bb903d0f3e1ee481990b7032d578625084991911577e08495dd80aa0222aedc3e31f45576604d8099012e0f3437385a4920b56cc48255d7812a025caac55d58ade47faae9c6f120054ac695891f4a88f511c2ac55d1812a02643998735060d539e1e794e6ab9f1aac8b045939fca164aae6c0310929572e37086e50ccd499e3509266ab8f025400f8099005e0bfcae38278ab930d84a734d4f8132025c1b08fd699ab33546a755c7812a026435683d1060957161f690529293036c06c809b01322522ae1c1bd042d57064108480ab7f036c06b85d0ab7b026404b95ba9003026404b8800ab770f3c1e455b986b20bfa1b5c037006a0daaa9cc5a52a72167aadbc3d1035a0af4a0c41ad807206b4a0455b58c0a00d4160836923aa452c7eb850f035a137aad9c0990136452a985c6ad08ee4c2aad8c2c107a230a4ad7c3072b5b0414057546987c651a4a6355ab8b5e217aad4c69d0d91569e287911aab4b05ac1cd55a381f22672ad0c59b1f75567e088814e851b0904151828cab3b295459d826715313e5e34e8f96ab3720744215599834e4e22873d0e7132d565e1609230ab2b0c3c1455593903a204aac8c1f729a1563e07c91aaab1b0404265497b809a25eaac5c7090741562635595878c161a4aa24c701289156167608dc906de3c728e4c3df1efe105415791c8a913522401c55838b4a35ec2cf557f8dd219c47fd957eab030af47eb512580464492abfc32f07120a5aa89c0570169315e28a95128ec30fb437b8c570ec241baa70c5150a1a46c29d8c20929c13166a5993b098af0a1462b4c4daafe3164626557faafe0a941518e8aaaff39ec1538eb0aafb177c10d557b80ce03dc18680ca8fcf551c15387e6a1db14c41b081ad21d955e62db932c908304440f58840a5c3112c26992e108d1541e0279506aaef017c2a0556d87da0d7c1d85391a7220f2aa4fc6f70e21337ea4f956d19bd527e0e08cde97171b7ca4f4b5f97160fb45af5253849a0e3c92951898a0e4622abac0ed00fd55ce0f680fd0f0d55c638082852a5555be74b8ef305423b02958d3052561353e6a78caea29345243604d4f9aae06f46a74cdf99be06ec668556d837e37aaab5c267168555a657482671515551e0209546aacf010403e47e98f721fa2ab2c29d05320e147fd5563806211e2ab0c03d0145557e08c814c9b2b094c6ca555d82320662161c6bf05861a4aaadd0b501d155661eb81e0aaaf4a5c16455558a1a166c96b55538a1a4b5aaa8c2550ca20a62aa7c5c3021e55362c181b08fcf1f9c1a5502186224082aa3c2a700f5550e8bf818caa8315442b3553f889a13fc240553d807a01f255fc6a10d3a2afaa9dc20d258554d6010953487670d7c1d95539841206ba666c091011e3332a9ac03508f1525601b80352929421e0f59087029554ce048830d059a1f92a7eceb906de3c5240dc81b0ef55276029827904e61ab4316513787b23956355936c9ca71d142fc4a3181fa44da505ce551ca5279650589e5050a28c2835c60320d54ed612a8329052d4d06084907ca60f142c22b8494a5ab4bbc1a29306a4d70c9c8638fa6a2bf127c8af485d8d522172904c33105392e5e28684de96f32e5c1f68b78a38f3e042a051b7844e0ffe1ff843aa25f219c457511589ba167a85fd2ef20a249aa850c3a3045a10ea84ac57d293941ce37585b12411409e07f84fb0fc93ede37585b120e53d5603094d29d9718f47984e67861e42826f1c1fd035d36b610090269b3f019c85f4d8d9ff60a6a678c6572305270601f8113037603d40cc94fd00f926e688a8495288a00dc1c2829a934f07e42a794d0934b1414974499b89f21544974499789fe113423f49958226) (ReplayFast.packedGroup 6 0xa5c12b9631195e26e464d8ca9030632cc2a89625193e32d42ee85f3150926e6652820b040a08340b78cab193a0f3465a8cb3075e153453540799372326c71880789373586c4dc8078acd31e744138482ac37038c14b803700f2586cb24d669196d586e071829d2cda32bc07182970046034403c8089276a329404881e71972141c18c8cb7092e589464f84c12d5e32ca4dcc9b90c6e32dc3288657197232bc81fc0d11f5a32b41b69625193e141c22480fd093240fc2408cab1046081c1078fcb24a2054c65a49b981a2038c14c829d004600dc1b68089196e589464f84c11f5a59a46598cad195e57d47e6899a80f3079c0718c0b00f24a4c94f829d19425acc652836d2c9232e40488319193632a41bf89b9193e59dc07c81fd24a21d5a03cccb71816019c0f380d101c618dc32886570caa32e4657850700f2326c105820503fe32ac64e8c9f063e023c07a899d0efe32b4826961b052e4ed411f8ca505620b2c1a08355194d586e06e80d7052a59241c6815b248e328203cccb70ca232e432b8caf0a0e302cb5c8079196a083c101961aad73302c06880e3052e093465082a7194e0d646058ca9054e329c21a84252c3726e464f4079995e155465c863703ce0db40a8879d104e5ac424280790026005c3ab831f0632586c65556b79f9a0542b5ac0e32cda0a62b59cca1054e456e65b915b194d5ac62aa8482941f0db49da8ca5063202440718297049a3284011829d03ce03446548a0f011258c40c18497195e32cc28396af8aa203f4af64a0f9816283c65b85070cae32ba4dcccb7181603d465581e701c6019c4dc836d0fba0a5c9da829d1942096412b8ca50c6e195c32a86510dd232bc65c85072ca226743b48cad2ace128c29d8cb2937332dc60580f519560394b558ca1054e329c654915b197240fc65786571371456e06880e30ca245d41ac929f07aa456a81fc1e7063e141c81f8555196a082464e92512d5b023c3ab503fa68640fc0488013194a121431b929ead5732dc60580f501c6093496e9293195e18dc3288cb90a0e26749258cacad534ed40488ca4ad4f0b841aa56a586da0a5ab50c0f91b3d5a7632b8cb6828f09546528091049a328464d969d065e155465a820f047e18dcb5096a5028e32c2b52c29504aa095c197820f216a166c67156a38b2e4982b50cca1193615446598555196a08fc017802901d2143465881470ea358346054147889a01b402090c10eb2207c0a38750ad3f59b412a8ca5049a328401b802f005257c465785550aa232d4659851522ca4324812810cad3b0954652824d194200dc0178029063232e4b4d9165196a155465786632be15a6e18c8cb9061a329cb3690c8ad33082c0ae561bac363292b4bd0f127695a569da8ca4ad2715440a58cb303d6060464f50f182120c8c8788ca8ad230934924568f86464a6c14e964919415a3608590eead170e34b44cf810dd15a1e27b844b09a55a161998cc50a2600c4074568388260872b40c323194e59fe1989628acfb07dc034836f2262412c82c87c5002a0a42898c00f002244c2b3cc41310561ecc3c2844306da0e0c8d9910519360eb464e87572bf6043cb2d438f83d607b464d838f1955406680c807ea19359dc07581091816042c64f90c91946034cb3e8caf2cf20a62b3ec10b193e042460581eb0122019c07584a1110e1554ab38cb50eca1da44159651063232acb3dd151197159e601b80d5092959de27b84f92ceb32c49838caea19302440f5831505464d4c507933906da13ec27e8ca9195632d465c87e7884a47aa166c30d059a1f9c8649090ace71554b1b567183f207bc64d8c9f02ce590c605566fac323df4b36c651196d44ae107868d225559ae6549035194159a625c8657247e123ab33c01f013603346588cb7011212e480e8caeaccb18dc360566380de04240745661993e52e41b6806700ee03ac0c7838307460e046518cab063607b4415935301223284b2fcca52cbb0b841a955ff996a57fc2a6964d1965596e0dc81aeabff32d4aff881d297203ac23f8013001232a403e838307021da4651928b195559660f68311105559460488317209552e6a5c964d2ca2595e0b48ca8acab13e427b84fd195e32c4b29ccb92c0e4c1ab26c171195152e60b6807109f213dc27e8caf196232e404d8457260e3efcb2687090cc60214a5c565189ea063c1c3837d196e13e427e8caf1972193ca22564f85124064040564d89ea026c27c84fb09fa32bc65a8cb908ae12340439164ac930a8cb10cca90706328a923c455248d5816039954700f6328401d824d008600e422a8caca03b591407e8211089a01b427b8093203a329caa89649105e412c0f381eb03d2326c64e84f709ae160c9af9605036d407607e844d09ee01bc084919d24d2588465a901d03da07ac0f48cab193632740b78097196645948af8cb910722084240863d247a0e3c651501da33a49a4084960f01fa01b427b80930bca457c41a883b10561ee4185901d043958868ce926901fa13dc2ef852910722084b10564b8d8232e2b24d64903d638c464d5649aaa201b404984f701fa20ac41a844d1042120431b960d01fa13dc659915f24d21b1425f95dd1972591e06980d50d815546185830d061e0c4c6528ca32aa232e2b0fc30f09f201b407f85150a1e32d465880932c3e327c0f7904b1042))))) (q (q (q (ReplayFast.packedGroup 6 0x220a824c28300da58948ce8c9f195a07bc24c9048a26b0c8c1aa82cb0d5e307c23d850d14da32c4860881f209a20b489a8655228e329418c926f0eb20ad41d683f1032a32ac64e8dab2afd451e19182cb0a1a32c4860881f209a44d417394e0a26b4a7c14c8ca5047e418618c82b294db18dc5368ca30646447c1ac835507aa57bc356867b074a32a2536c6370c7a32e428a8fa693334d0c23f42d3a28232dc0e6c025111e329caa89625193e03ec22b8cb10126113c6568459006a01e4afc84f72c1a32cc2f284a50a52266441b8835105a20acb2c8cf503d607a46558583193632748a6815d270253520adc07906160c4cb318ca680f3056c6058079092e03446548183196657742528cac82b701e40e68caf01ca12ac2538a6d196501e614181cd195e01e4651815b09fa13ec27b8cb9196a32c4106820f0412115c64d8cab193a0dbc1698c0b20663f2c65b876b19be283e8d58cac85a7056c27b8cb1039a32bc1698cb30ea312dc7df42d380f2328c0ad84fb196a083c655820d19360dbc1018c9f0412494414185e52336421a0adc1e705a6327c0ad8cab0416081c1078c9b24a232d42ef87511966153c507814c8ea341843a8415b8506056c8308c0b226a0b4c64f8079194601ac0f3831b01961ee48a38c9b041a32d42ef821d23370344071841108260d64653514780f2328c0358283226a079c18d904b0f8a0dbc14880150ead44d614181cd195e01e465180e50126023c0618cb1193a115c10282070412326c6558cb52cfa153c24684b7196541861418079194644d40478003001e32741028207193632ac830919aa26b32dc1698c9f0506073465780791946039489a8cb90c9e460c656936b06360c546558ca5041e1a3465a91ab2bf2177c8a3536b81ca073465791351972193c8c18cad050601e4651806b03ce4a3e825915b8ed246aa89ac283039a32bc03c8ca300d6079c072831d20961da48d58cad1ebf113c89a42d3850601e465181e703fe07f4100936b19350a0e07c80fd05a5056e31b81cd195e056c6059625193e0a0c25984b7195a32cc2f281cd195e4c1c65895f9089614a4534cd47106d0a0e0e68caf01ca124a0adca6900f2328c18d8287050632ac7af815a94d318dc0e68caf01ca29a4656912da30632da534c079194601ac0f38043235629a43b2828504d220ac047800f193a052c1028c9a839b01e4651806b03ce039407184f9039a326c1058205041a07fc6558c9d196a327c18d808f01fa412c410915b18161284947912d0a9a32ccb0b8cb92cca12042248cb7097632b2b0bd15b1816128403c8ca300d6073464d81ff193e03f427c8205193a023c0f3820b19560c6c8258769104218f4af2c07d00121202896c0791946073464d820b19560c6c0f38205193a023c0ff8c9f01fa01ac8ad8c0b094213e482588212bca44b431e9617197144b67648481054611246508ca9196e44b4656561781ca038cb32528f80f2328c0e68c9b041632ac18d81e7040a327404781ff193e03f4035915b1816128427c904b10420394071928ea2b7073464d915b02de57928aec49922b957960e68c9b03fe327c1068cb50bbe32cc2f9849f0a9a2f028adc4f9039a326c1028c9d011e079c03c8ca300d607fc64f80fd041632ac18d904b1042083465a80e501c6125c8ad8cb30a9a4a3e241928f217718dcb2541cd89f201e465181e72176327c07e81cd0aaa32d4107820926d732ac64e925106360dbcb56515b898232da0e6d0bb193e13e407e888718160734b0750bb89f201e4651962503fa080c1008c0b193a32d465580f90aaa228a0e6c4f900f2328c2a881cd193e58940fe82011816327465580f9114507362a8849f0bca0734507c79d1092159a0e6c079194657d40e68a0ea07f38c460545098a0a32bc2848501197232c422b8cc49ebf406c0404a6da38232b2535c68d194929a603c8ca300d6079c81b808f193a081410390cf1955283e1b78caa93731a34658435781f603dc169cc9f2c4a302a0e6c1e70416081c1078c9b24a20d5c65a415b8416081cb0b8c9a80f3073403c8c0b2c3a26e203cc15b039a07fc64f80f5040a32741058cab00f20344071807b0eca1db43e887eb05a60a5c9da823f049a32946508f5f056242ec65342d3ac3a07320adc1cd01c6037406b804100863284656824d05320a5c384838d02b6491a0e6c2d30399199e32b8298839b326c50781cc85a7583433341cd993e08046558203196a0734b5a82278e7632e20e6cc9f040232ac0fe8c9d00f2039407180dd01ae2fc412b824d04aa328465283cd075e08a4976822714da277453485af039a1ec43d78731101a0b4c51b936b05fd283e605807901ea283c65c96b5049a09546508ca5008201ec3b2876d04d21fac5358cab1ebe456a535c1e7040e5a7c928814c941f302c27e8a0f00825aac6504a0f80f2283c07a81e714d601ec007929c94d7019c03c81e701ea283c81c9037193a0c7c1038caa8ccf26e4b12818906f60e14333845b2c91199eb1281891966326c64f8079195e15443338cb50bba57945424667995e26e41c2837b06fe01e45358255253e5ad431b860b197240fc3334a6b841232746558a6b194926e603c80e3052e4ed412b9631194a32bc4dc8c9b1952060c65985512c36083c1048cab193a29ae1e683af14d5586e03c93b501c6) (ReplayFast.packedGroup 6 0x32940fb809120920a0c825501fa03e395a7d9c665193602ec0878035004e00b403c80e92cc603ac0858c0b193e07ac0a587571f96023c001876b193a01f4094812b092e3ecc65b514789fa32e43318298a2270c8c01996a4a0931f148898e56a07f0db414d47a78f4e110c3eb87a30f8a09141b782b105120cfc8824665806a412465c91472c0219948248cb9064e329c1988ca3207e048c64e833319560cb465283af048a0d5c05d8ca902da302cafe80810eca1f4415b503f854a40fa8a3d0491972049c092961aa09353843328123193a023c093812501761b1465383232c2e41247188c0b196e451c7e38caea28f328c03585070efe03d48a38c9ea093585c33286c5194e0c8c651806b02463274a70808f017657dc3bf8e311952302c07a9048ac2f048c64e86650d8a329c1928cab064232941d783231946091405d9616ac1b020424b848ca9c3199407380d3024632740938125006a009c01681f503d207cc65a8c9f19564594b129281065e32e46058ca719465384b058caea9c332dc7e38494a52332c431b9306a4470eb49484665805a009c03c866501d25384655922319721b146538ca907021094a3952238cca32dc09381250c8e1b02452c3811951199614194e11956199465483812445199627a80d529c232ac3328ca300d6048c64e808f01761e1c41888a519721b14653963906b1229627a85130a2a143c6578cb5114a32c2a70c665194601ac0918c9d011e02ec0f994e10506583427a85130a2a143c3c38caf196a32c441888a58b162292b06d4e1024e0494b06961b8c8e32dab0bd04d056d583636094e0ac0357c465754e1850632e4a7096010e7632d2b00d5f7006a453c6578ca90cca328c31e806b0246327404780bb03e6412c3b4882102da57f4af28c0aabef141c2819674a9c332e43328ca300d6048cafb86dd09fa32e464e81f307ba023c05d80350042009c01980cb0f4a1ee439d8cb52c021434a7086990e6e1aaca0482c8ac0307cc0878027005a01e407485d30ba2160c2ea8239033a327c1f1821cabef049c092860b0dd11996b0e95f68cbb197433286e88177580465c80bb2cda02ec18580330531580605d830b00660a5c18f8cab2c3202eaafbc033052d57069488cb09fc71284b228c0a8cc3196c3304dad8ba632d205dcca3062a329418d8cab1b5a0f0405d831d197201e47f18cb5210f44ac29c85d29fc7328c18a8ca5063a32e43468cb1063632ac6d683c1193a0eb41878ca700f200b418580bb2cc6302c0139281193e032408780350b164a443d187a90ed220c426b8009089a32bc9f2849722e136b6651830f194e01e4016830b01760c6c655802701d20c5465280331fc60d3c8f640bb99460c54652830f194e0c6c655831d197202ec185810f00f2145465a95c1081e36b4205836d06ca327c20884250d16177ca5d8393210e326aae0c31d1972143c6588513195e113428a8cb5062a329418d8cab0192043c1d683c1193a162c94887a91062135a947c1fb24460e04655526983f207bc64d9657193d42ae03384fb05064a3a534c037092a4c1c2488cb10a2232d427a8cb7096a12e42588cb3181632b493485db089629a4454488f8d5e08fc01186370c1e57041b68709052a19a4651888f063a0a44605902f0eca0a0c8d590ab195a328431484b122495706019807902b94efe33d8cb6a4a30d8c9df93c8a13707ac087800524a2596c84d554f83ee1da403482832ca232943b2881d001e005c415831b0622328c653969718164a7c31b8663110632baaa5c1f700d20a0c9b593810eca1da440e82690296003c00b9343197257dc65784f91106594431b9600a7030a0c8d58cad08aa01f424b84a1195e32dc32b8490a6d707dc0348283000600240028041029632843ce903d2536209c31b8883195e198c65c934389fa0c7c825532b80d632940488765105632a4864ccab03ee326c0f6904982d2327a2b4c2a50ad130ae35885df042216cc65784f9196e130465985f30a9a1ae44df9048898f32b4657844909f201b404d8497050601e4286932b19724d0c64f84c700de0424b3190d721be0c946518ca5195618f40f695c12ca1131e04d850d265632e46578cad00f2302c263936b0c6e18f4651929b0646435c60f8ca100c64a7c88f8299194a00cc01b90c92d4630ac64d536b89f20a0c4ce5343995e13e4656828300f258940858c0b21ae328c31e899ca65732bc6568327265658b464f532b80f214341939663181613e4141954b09f201b4141868d22a23294655809103da0c5c94752e9904e32b424b85e505064cac657806d09f2112497486c50902153465c8637196a1a348a88ca5195602440f6902188264082995c6c52ca54a363279306a4fb0a0c65895f909ee14a28cdc51300f20c9cb31801f111e32da3bec09309f60a0cb128c9f00de01e42a7932b19561df465381092d0a32da3bec54f00d6024c0f784fb0bca0a0c03c830f0efa1e1c946903b0372200caa78c9ca2e303d403e51478d5e32a47d5927d0642562285ed0bd03f607bc6558c9f2c7245c285ec4a10506141c03683190122032c41587871f961d944139147217a18f4651929b223e32841b6804100fe5a3c64d85552bd6054a85ec0910632141c03682830f0e209c4158765094242f28a3c06d05061e1c413882b0eca128431b90bda17a)) (q (ReplayFast.packedGroup 6 0xa7e14086c5194e05243328c9b0256328c14180bb0ad232bc31e8ce2850305240958ca30ad232bc3328c9b01760a0c1408cb90c7a59f465583252c7d0a060a4812b1946199464d80bb021e0ccc1968cab194a07dc1b790e882930a0c2b48caf0cca326c2a88cb30256328c0a98cb5025a3274087828103d6052464f96250bd6421c6059059197232c431e844d1106208c7e5969319510a0681f8cab05020c941999629194d0a063c08665193604ac651829f19520db481f8cab0ad232bc2a88cb302a632d40968c9d00d202ec03c877f209a43743f282810f4e329c212923b080a32941d6909105960d4a3d3c2a50f4d1f960958ca3025a32743328c9b00d202ec01988bf1f92329412083c1247248ec6509273059610443f28ca6a1bb18dc31e967aa07f199464d812b19460dbc14fc29f0cca326c05d810f0eae1e060a98cb5025a3274013802d00f2024c658850d0b36556a14fc153196a04b464e807901ce0a7c0498cb10653166c2e9429f8cca444c64d412b82a632d40958329194a024405d8323194e0d5c3328c9b00d20cbc65581f70f0e20c414f80e700f2174a14fc12d193a15a465785830b3649bc658412b850604b464e812b0252199464d80bb021e00cc3c08c0b2c4a327c0f5903f197219843f3829f06da1d5a81fc033052e43c4b1f47818cca326c14180bb021e00cc81f878103ee32ac01995fca10f145481250598a1a568281fc153196a04b464e8035012632c44dcc50d044f166c26f4153806626e46518227065e5a944dc8ca3044e0cbc3328c9b03f215a46578555025a327409581290176043c01981530f3a209c14190590122024c0098ca51962121431b829f0d1e0e4437442278506089a80fc6370531089e6558569195e043c3328c9b203e07e42aa80bb20b21f9c113501f9372328c1b6803313a35a0414b49b98cca326c4dc836f13a232aa4dcc569195e26e465c863d0cca326c0fc85550176043c141913120b127464e88ca70ad232bc4dc8cb90c7a407c03c836d2c3632a280fc569195e199464d810f06420c946528cab06de407c0a94ce3acfa32ac6548425210526e63328c9b03f215a465785550176043c14189b893a3199464d81f90ad232bc2aa80bb021e0d5c3628cb9137340ec3f3c091012626e4652419d8a0a5322096c12d03391e9e0c18c0a825b274465c812d1946199464d81f1011e15a465780bb021e0a0c27c8ca929921d5c65a836d06de1f9c655419d93a232e43328c9b03e2023c2b48caf00d202ec6538357207e1e1c413819d0a1e14546588cb5089a15547f1847e833b329c3328c9b025a328c3d3836f19560db40ce8191006a0084013802d00f2338c3328c9b00f206444e88cb9194e06743d3836d025a328c1b78cab1952421c65a835703e202ec0478069207e1dfc3d0810f00f2103c34683ad2b81421e0168027006a00848f5840f083e501484383caa07f199464d812d19461e9c1b78cab06da329c0ce89d1197206442b48caf006a0084013802d00f213fc658868d19c7103ca028ce28f4f1e9c6534dada2a232d23d3c35724c215a427c8cae833b0d5c4e88cb9025a328c3328c9b03e215a465780bb021e01e40738333065a32ac652836f075e1e9c930819d0a0a160c6d649d1ac7e27440968ca30cca326c1928cab06de0a0cafb49d1850658fc3328c9b025a328cafb8ca906de32ac4e880792c3527462b48caf0a0e199464d81f1011e02ec087836d05061d5a096c03321ba04b41ab89d1194d04b60c890dd025a00cc81f9260825b15a46578665004e00b4019807909ea141c2828cb9196a0cc414f80e906ca04b429c90b4a1bb00cc86e832f2bfb586414b50dd850632ac65b86511972192c86e95f78ad232bc28392618cca326c04781f12227043c05d8756a1bb15a46578cb90a0e199464d81f1011e01a405d810f006a00cc1b69113194e0d5c14b93b50efe039c65287a1075e0674824c58324c115a6afe8c0b209218dc2b4836d0cca326c05d8035004e00b4b008ca306de32ac65490dd017207e40f581f1196a327c64e8511084e48ec9408ca5194e0914152828b205e1d94b0650dd8cca326c2b49601194632a41b78cab2bfa302cafb90490c6e0db405d80792c2e4374653961b884a103286ed5fd181657dc8248637017600d41ab82a52c52144c246849708724372b0bc3250656329c6528357054a22fab00d69d209157f6b198035004258baafbd04909fa4ba6b038cb8a09300d48248494a4fb1b14b3d514787823292824c665193602ec08784f50a22142c65a8cb103f2024c141903b0506199464d806909ea144465a81f90176142c658809310561d9401a854f092232cc25784b7195a46ac60545698ad2144465a8665193613d40fc8283021e02ec2858cb101261d5a2b4c0350ad21232507c07d000e0a422b4d0491f961dac93e8c0b0ad2328c5078ca706ae46ac6568fb399e232da507c0331f660c8c8a34569a4fa302c8248fcb0ed61e6c80a8497017615a45078ca7017a3eca93ed0490f3a20f424b9625096612dc64f8cad1966179493e92e9194e3ecc8cd9634941f32dc2588a0ea9c3538403f4569854a15a4a70c007051141263328c9b2092031c0f88c9d025204ac7d98ca7006a125432c9628a093199464d810f02953ece3328c9b00d202ec01a8fb306460c941908ca31956) (q (ReplayFast.packedGroup 6 0x32bc3fe907d19451ff6031815b1816430440f904d048a0c543ac8797195232e48649061064a429a173ccaf09f2056c6058283015a019c05d80790136435c65182e70f7e32941ac879719520c9465c8cab219259443e288a106da0dbcb1b47bf80f24bfc86f42e7815a01e404d90d7194632bc03182e719720c9c0748071193629ac3a7c4f902b6302c14180671952109465590c906de10d6b2887c51cad0b9e27c815b18161284141806300ce0c7417382a3194232a421a8425193e32ac0f6877d194a4cacb2888212bc90e3eb1c8caa85cf056c60582832c110ac69da900d060d02b607380ad06aa13d4073815b1816019c05d807905961d3c39b835905ce0bd46528ca10122090c1518ca319523eac2128c9f03ca32ac07a81ed071e0c5c3c290770fae58ec15887fc8e9f039c4ba40ad80c632bc0ad8c0b015a45d43cb850f19624304413876f0a06010465082f50ffd02b627a8caf02b6302c031828309421d3c8dd80e7197202b465187bf1962143465a90bd194a4b644bac3590fff10dc65447bf89ea32bc031815b1816128414191bb0e9e32e40568ca3196e133c89a85168a071284b13448f894e57e42259627076f25d43b241498ffe32aa031ccb700c61e5c65c8999194618f465786370292485c658815b18160edc8038cac876f140c02184a72bf24b8430a867c829332dc0318797197212c46568637260e13f4141815b181632c4afc844b09a6456c41740639332328c31b8cb702b6302c031917506aa32e4073830b064a0c8431e8caf230632b402181490cfa485c8a5414982b6302c24b828309fa4cac8b8814880c726646518637196e01e41a6848f076e32bc03a8063194a024418a87bf196a1444ae680e88f7f12c4656815b181649a48554063996e12c403a815b017601e417090df00c6121c5348fc4876f123c24b899919460a0c1658637196e056c605863d09f229b465c8cb5076e4efc3df8ca50d1a0b846588ca10546010403f8765103a265c2a6858119651efe65a828302b6302c0338091062a0914b1c8cab03f640a21dbc4f908f6125c14182cb196e056c605861504da328431482e1195a13146528449012258e4655928b104232a41db847e891f2664651834d059618dc65b815b181619f430a848f195e18f42508cb904da32841708fa70a1e452a136c2a304820104b13826d0f7e1db2247ccb70c6e19f403c9217091e30ac2898cb898571abc8d4448f80ea03a4018848e933318dc65b929f194a30ac65c8999195e056c60590bd14da32d2615c32322ea0d641ea86ab2bdd2666191844291e70a340209018917f3fec14c47ff8856327a0adc15b196d1e9e6538ca10efb0c84b5344c78626412a0e6c355059641820adce3119361e9c65c815b195e12e43278cc5242e00dc0e68cb12a4232d4651877d2c1d056e0ad8ca72aa238c464d9625193e0a0cb07801389f207ac24f8551098e004caf647a782b658fa263c49f0f4d0b4e25c8657247e124a0add625193e599c1698cb902b632a2169d625193e01e48cd87ff195e4074658415bac4a327cb33815b233a589464f84b9195e30ac80e8cb5098e32c20add19d195a38c464d81831966056c2a8854f195e0b4c65a415b99661294b128c9f0bca13f41418e31193607ac5e085f305a632bc80e8449133232c4286815a8fff143c19396628ffb06bc64e47a783d615444cc466789f212648834153995e328c0a98ca10cce58a20a9c30f00da0a0c27a80d5017601e43628cb90a1e14546588cb5012611347f181530f0a20ac82590150eca208465b847f2ce615341b68cb329c24644605415383de07e464f8c9b2c4a054c6058997104e1dbc0404667861e0cd42878cb10a2a32d47f18093050613d4b0f8c0b0082590c6cf81ef193d142619a8cb90a1e32c428a8cb5012601b414184f5049a09546508ca5061a59c43c287d72481110e65b8a690ccd0e563f38511194e125401b94af2c510e3e654838f0f4e329a1c7c317055e02441c780f506da01cc03380bb00f20cd41ca82a7195232dc6509679049a13d422187ff00fa142465680610ff91ffe27a8073017600ec0218cad0ffb534c6788cb109fe32ba221c4130eca110c3fe83ad2365142624b849d0a1232bc65a86572299110e05d80790eca1dac3fe87b9220a57ecb2d8c9c872b0e3c1b68ca706ae02ec03c96191956104c221839519520e0c1c2837b1936581484d929c888732ac6528097193a4e741d788f2872b0e3c1b6835701760eb41b091b30ffe110c3b490412c0a0e5464d47e7a23e1f9665487a786da0e0c1bf838506f6326caa58caa8f030a941ab90c28ccb326c0fb90ce8ad3181431943b78aaa05c464d429f83da5a0a140c3310ca24af2113c44f19bd054e2a69640829358ac64f412d864657f2095d28524720edc3558308817700d42b48caf025a327405d84f50a0a13fc65a8227196102ee05d829f193d02ee2b48caf0256328cb11802d004e0a0465c8153196a315c65387812c4a302c73386370cca326c05d806902920a0c3f3912103ee45446554781850232e40958ca302a632d4013802d053e327cb128c5718160a94653429f850232e43f382830292199464d80bb021e07ac81d428182a632d41408283029215a46578665193602ec087802d00f21b14653829f193e07ac4438c0b2cc6143465880932075) (ReplayFast.packedGroup 6 0x20ac8258765104246ac0e68cad001200143ab828511063d7c6574149815a326c031810b193e07ac048808f2c2605220e6c06301d603540ad8c0b235601f465684ab02a7128465991c1195d00560568c9b00c603ac06a815b1816019c65581f7039a329c0a98ca306de4d4c65b80151941054e0e68ca702a632ac12bc15b18164034650804100c61f9c0568c9b03ee03ac0339077276a32dc12b8ca50caa59443b49380839b054c0ad8c0b039a0a9c152828f1942093465141cd80c603ac0ad8c0b015a326c65581f7039a4ce465141cd82a6056c60581cd00823284144c24d13a10a060698296839b02b464d8cab03ee056c605806700c603ac81b8153195602b464d806301a602440018011194a0734650824f051e0a043b2902f05121f74651428986de0a22147c06301a6056c60582a5052e328a140c06301d6056c03d8c0a839b054c0568c9b1956056c60582a7039a328c1b788ea839b5aa40a9ccab02a6328c0e6828f195a02ec0488ca504aa024c6588063019e3d54650800f06da02b464d81f701d6056c605828106ae329a1bec5eb20b10d5e0a5901b2a8d0a3e0e6800f00060db40568c9b03ee018c075815b1816129c94e807c839b02b464d81f700c603ac069815b1816019c415904b0eca2084140828f194e32b40e682a7196e328496e9293195e18dc333428f815a326c0fb815b1816019c03180eb10561d9406a80cf019a02ec1408ca7021a32a41bd838505063284b1e8fb3195d0a0e12692468503056c3f28c0a82a70db40568c9b195607dc03180eb01aa056c605806726724d4c1528ca1196e329c00ac1491056412c3ab87650f8a001400a91ab00fa0a4465684a10c6e460c657414980c602b464d80eb02b6302c048800f194a052c6c48fcb195a1dac8d540ad817601e40ae96210292329c0568caf017601e40ae806301d603540ad8c0b054a0434250823901021d942e895fe829302ec03c815d02922294655414980c602b465780bb00f20574a5c836d01aa034c0a48ca302a618f485d415380c603ac0ad8c0b06364d4c650810b193e07b4033899d195a32dc6c484351949052605d80792c3a0572056d64d017601e40ae806301aa056c0a48cb9015a329c085818f070e0df4b039444829305240568ca68293056c6058cb3095602ec03c815d00c603ac06a80cf019a042c0c7838706fa5984a22845b0eca223c01c803b00f902b60ad8063066a595c0864063829232bc14080630a2249a465a406385020524657807500c602b464d81f703e207e46558c9d196a025c8b29628815b054c0a48caf00c602b4651830f02b6302c15280bb00f205741b682830eca40bc144828f000e18dc98391171962123c6564283829232bc0ad8c0b00c602b465182a506ae07340408cad092e449a140c153029232bc03180ad19460c3c0ad8c0b054a0d5c1408cad0086129c6cf843901264a42140c153029232bc03180ad19460c3c0ad8c0b054a0d5c033844f0502412c0498cb1050618dc21c82e7892e3efa141c149195e024c658850b22590a060a48caf050212340a48caf00c6144cb14428182b6302c03180ad1946125c3c041cd8086129cb13419583d6327a0a9c4fb196a018c0568ca3061e0d5c0ad8c0b054a054c3328cab029232bc03a84fd09ee32e4658809b22c9054e05d8079297205720a4c47b00c602b4651830f02b6302c152835700f2582c0a984a109f232e476486370292329404c832d01d201c464d8195116a07320cac1f7050632aa0a4c0ad1946056c6058063054a0c3c27c835709423b2431b960b197211ec0a98245029232ac19982810506326c8bf809701363274658844d0f021f5441782b7032a135a141c1f91b590a060568ca3012213e40ad8c0b0942018c18782a506ae073603390a8829302b46518245012213e40ad8c0b0942018c18782a506ae019c854815b1816128403180ad19460c3c15283572c9e07dc3ff40ad80c659fc65b8063015a1944b1440ad829232bc031833500f258fc14c85092579018e6538cb7015a018c65183230293195c2214063994e02b403a80790502018c27e84f7197232c4193809b01d1018e17382810292329418a809102b6302c6548283194e02b403a806300ce01e482587c51cae0db40e68cb9064e1e5c07488c7084a56f20e6cca700c6052465283150506056c605806705ce024482587c51cae1e143eb8245039a0c9415b83ed19550b9e6548ca722d24322140c149194a091418a815b181632a41418ca7015a019c07384f50a22144c65a8cb9039a4a3c0fc8c9a839b02443c287d7039905260ad8c0b02920a8c3d341498506329c056807500c601e4654828121be052427a85110a16144c6508cb5196232e4120809325ce0c7480a838f1f910a066548283194e02b403a8063196e056c605806700f23294048831526ba1f1480a82e7050203a427a85110f0a32d41c7d28f259a326a140c09b05022422173cca501220a0c0ad8c0b00ce0c9c1928cb9195643249a142818c92193c34c41498efa329a056c0ad195e018c03c82e719620a04652809921be435c65187bf00e2326c0ad8c0b02921d6418d838e829307ac0fb8148850332bc031815b18160b9c65890c1104a40543fe828119460c5472b874f0eb21ffe1b6960319350a0615782e7015a32dc03c8c1f05021a623fec2e71962)))) (q (q (ReplayFast.packedGroup 6 0xf8c833440f83ca07741e994f483c30ccc10781e10a2a1ff420787c90666083c0f087e707ae0f7428a86af0b660fe46d5815b0e92454439c87090d36468c3748379088a0cd436488751f121d0a207c20f0a2a17448a887e70e920ccc10781e107ae033ca9b86ab185e0ccc10781e10fd614542e9820f066616640d3864706f2103a3fec5d3034e103a3f5d15100ea01cc10783330a2a174c0d3840f0e1245223f3c333041e078428a840b034e174a3f2c4f9110d1f5e0f5821683c30784aac93288f93083c199851522ca495404b955922d51f1632892088f7f06bc0da82090b3d1ea66618dd488b7116c24640b3820602ca063c74923a102f62b38843108a20743db847f018e02f410b47a78a0a17742a6847f2b36159a3c2c50124b51e0602e805903c5035e06680d704791df61e882c12b6a00ac9bf476d8d5648923a7c11d0361199608e81fd03611976081865580ae02ba2e3d5490ce1146e5a58b568a132f543538ad4898f44fc34b448f8b8e5302221c443091e30ec1518e28891f0a9c1508c388887387c61b82a51c3910e635086b11bde44a221ac6ab05820f441834427884e389c2ef8ea2884f109c1518e2f0bbe3b3a213cc430bbe32621fac5810e0e1caa1cdc3d903bd0e562d89200872350fc364438f8136143493c43878e661cdc21e4385879e10fa1abc6df0dce0e6a170d4af0d250a3e23e864485172e1c2538c8c850701cc14142578d5a18ca12ac6df28c218dc36f86e10dde09541458b2b04ae0a3c0e686eb05c2535c5e742e18dbe1b8414581cd278d0b36357885c851f0f4c29685bd28c21c4c45388b71116222414783dd07ea0fcc426883f0b520f1c2ac819100da141c2ca8093089a134c417883110421e1c293848084af2cac36f86e10516073412b8acf28c20f4c3708713051e16a456242578dbe1b84145946104ad0a3e29691f284af0f4c12b428b96560a2c36f8ddb171e14845c9428b84aa1b7c1f6828b23ba157445385bd16650a2e36f94610dbe0954389888b0fea0a2a0e6c3d303990a2e83183ed032247ec453428987ca507212ac6df1bb6095212bc55305821abc1e283dd201109563848b650a422daa0e6d1ef28f64ec4a0841958d5e133c8d4415b841e17420a9c6ab05821a5a0a3c6e50dba0e62096c4fb03f620aa095c33324fd02ee07d84c6815b13ec07984e50b1606643d487a510621ddc2688009014901e607e918080c7016ca69403b8d82143c34b4015820a0b9493a400580760db40a38ca3015a326c0028063002a4034650969b2d2900560ad812b002900ee0ad812b00c604340a38ca3000a02b464d806302a632ac01d8ca52d363284126812c8077054c6558147194601e40568c9b02b6302c095806301d602ec12a8149193a40e401d804119420b84139415380c6051c6518079015a326c0ad8c0b000a032406280eb063e4dac65c807b0eca553c9984149a50a321491c4147995202b464d815b181604ac03180eb028e32840208005063632ac1878ca7084a0c54652807901760d4c1718cb702920db481c8c9d03ca4a120a4c3ab0e46061a0a3c005063632ac1878ca7084a0c54b2f4079800a056c605807919460c3c18d83150546329c6558ca5194232a4212965c80f30014064815b181601e46558311194e1f9412b4079800a032403c412b800a018c0858ca7062232ac1868ca5062632e4187966f194500560868062800b595400a81491946001403cd619015a326c03180eb01a6056c6058297053a403c65082a7194e32dc0858657193e32bc0a38886800b02b464d8005032a00141ab8765103a1f440568c9b03e2327400a8149194607340a98ca7017601e41c48391051232bc1458ca12482329412a812a8517018c06980cf019a02ec1268283195a407c333428980c602b464d81f9196a07c464e815b18160e548d2865c80f3018c00283570eca1f440568c9b03e2327400a8149194607340a98ca701d6034c0ad8c0b017601e41458ca5051259aa145d285046248ea144c2430599001600a8149194607340568c9b00c603ac0ad8c0b00ce40dc00280410eae32841b68288839b02b464d806301d6034c0ad8c0b017601e4048808f0182000c0078ca5193a01ec12a83c1250a1d9491c82690d56052c6428423227505260a48015015a326c03180eb02b6302c0338bf1039a329c147841105161d943b5876d070a1ee43f58c9f069607acafd821d0d4220ac2d7808f11950a2e0a4806301d6056c605807b06ae000c1454385884e32a2147c1cd194e052400a80ad1936018c069815b181601e4147828b03e207e464e8cb506ae1d948178385195e582c65c91eb06da102c8099146870b02b464d81f9196a005436292e924f90d5e03180ad193607ac64f81f9196a03ac0ad8c0b235602046569623095632bc89c8cb2851707346538149015a326c03180eb01aa056c60580671056412c81b93450eca1f1400380810516125c23e8637092632ba147c0ad1936018c075815b1816024404780c1194a327428d87c8839b052400a80ad1936018c075815b1816042c64f81eb0f9232a41b6842502a60244047961082a702b464d80630216327c0f580eb01aa056c6058067105640dc3b280430102448c0a98cac829300540568c9b00c603ac06a815b1816019c15282a3194e32dc6508ca90216109464f81eb0292) (q (ReplayFast.packedGroup 6 0x55fc0c490d908ba111c2298de10f521dec8d78dd6a40305bc0c18dca9eaf379c9298f56a3ff014c661808901a656249494ee59dca3c2c18c8ed09dcb0c341898ee4a3f715448add15b02a140260fc85552d6e40228e8c0ff23a1335e046809319ad410e047904288bb026c374845d21b1165e2cb850d17d53d867b084eb1a6d47ce72e84eb19cd29e653c8f10a3a303f471d51bb8a0e120a8dbc3d1078946ce2a785db1655420627b84e50a52420405349d7868a0d0c4eb51ab8ade15228bfcf810a8d411e77d85511ded3906224904694f329e47204f078aa2153c783419d811e06728aec6c51e093d4e7a985550a9e3d327a9cf4f0aa23d4a661d15d049a330c8bf9031049a014c037910b0532055c13c80d923ce52728bfccc322ba09348bf910b299a46cc0bb91aaa367330c8bf910b049a53348ae91ab030652743718544a35753fca4e517f998645fa823c06d0a0e411a661c24d00a6330c98a824d295e4a7c42e867aa34b01bc0b0815725c600e28d1c04d08d5330e0298cc2a33715346e151918dd2460629c8537007145fe8ae824d2063014c13c86032939330e12690308f53330c3d484eb198d1dee3ba877b104220f424085291bb217946ce517783d6052a8bad1b91ad545ae100823c9c670934719827894f3004c7854a45948a0d0c53c5169808a06fc92e515d80a609342398278a2b7141cb345155859641528a9c05304f1452600b846aa28f17e410185f0940b181450288caa277054c28791d4a26b016413c512f8b5a4eca66ac47d19a944b612283150565327606a8c9ca2471aac30982bf0d2544861e882c12161444e8de9192a20f02648aa5045811e4112882c207077e578a878c0ed231143a62de8b2aa1c30f3c1e24da183de07e46d050dd8bb6506a140c28101114366037805129113b2e7a38ecb1d81435e0b9817f1fe5168e06d84db0b4616948b286e30d31433e048830d20954326399947099ff02440468cfea1873ecc8708996a17b0b0442e4d7b9b5635ec2a150bb8a9a153c6e64ad9a1762f743538ad8a1771a943518ac8a1571a7c44d50a988b619c212fc2bf0c26097a853c5fd2211426e37690f6900b0f7c40295709fcb3f942c85091889e1502843c10720ad32ae3518caa803f007cab1507d9d263bbc1508ebca07f03cc81f50798756062283bd14b182a217283ac417208341e48374a058d7e46c2501c70d07551fa65028a02869703ec1a587e9043928161f183ed140940fe27284f70eb52b6e1f283e315b540e61f1889b20a61fcc36a94dea05303bc053501f87be0eca80ec213298d406e77386c51e3d2f3e18d83171d490de61bc8406978b0494b4c4bc3825206d25bbc3ed20cd20fe1f68fea8ab315dc7df848d0a22479407393e50af215cc2ae86e50dc21b9c23d8bc50d221aac34c91a90d36555c1b0933f0ab22f6441f8f77179120fe41f852d16ee2f3a41fc525178515662ac8b2b0a4a2c422acc6f50a5a1c3c444883f0b7a15625e7c5b5288d2f162bb848d1f7e14448f28573179e406c5e24bcf8aee12347df851123ca15cc5e7501ba3ca52025e7c5250a422f3a80cc139028200e262cc15718b133160f48cc4a01f1a84a1549c183d22702804c5052d61004e07e80129fdf07ac0a84fed8df64e527f1c0912af53f261eb932e9bab1b8c6ea4fb389fe4c9a7d5c4e12d0d30be2bb8c2e9f271d249c543f5874e0fd27afc4f922b93d6e1748fec9d9f025486c42c38c1e0b0a764c0ed2a793a8e01e9574934b15344d2499583762652733c3a3236d19760ec865c8ccb073c3324e318d5245da666c08d199906de10281b69c5f01bca8d45cf8a1a173a714c3d329d9389e1b294ba9c3b1c149914def8ae6547a6eac537296136b609f93669b130d8c9e44bbf977e16e45e24cf18d221a5c289915299c7040c8df48b9820622e266fc05d1fdd331607795c2997307c4aaf4cb7859e558265ac05b08a211e2641c20724a92e1e36f907485170a2c24f8b8685170a2c25284ab19050a2e1458f5a996715c4658c7450be132be0a1813b1a6932b6197829c99571bac43f92a110ca1b4c95b4ca98aee47fa36bc5790dae5132204c5790811329e1d9819123c132962dc95c499471c149ac92f726060cc43ee4ca1863a0a4264fc4cd222e132a64ec0d10ba1326e413866699330e9c4754c8d8a62513261dc5311bb530e610992b0985f050423a854498570a5412f470b8ae23fc2381c70308fa1c2a60fc22f17e1302e358934b26192fc62b88e52971f1bec1f1908b260a1d025b5c5711f0e2d5e96191590a852b563a485f894db11bc2a04a6b827e063a534c57323b927462d58193286d2666932871092eb1bc43888895125f203ca3549098bfa5122475c67727b9228629893a904f51f0e350941e8f7b1b9c1b08363035e5412242cb1915fe2b7c143c8a1149901ee076803d00f61d94134881d011a019c0fc85050772155481b801702a20a1c242426b8542090416a80470f861ef413540a1814216c47c982de88730d0421c46418bfa4c34897864091971a5c34888c7865a1b0245bc091205122d6163825e914f189433e4861a63e2182452c3451de522861f292d4911f0a14753488790be17949ed45698d5215a2418c3870d251ffe2d9930c8ffb0124233881b01491fae2fd86d3125e1a4a3f3c5610cdd1f2610685d08e87) (ReplayFast.packedGroup 6 0x35a6a7e8dcc92db01946b4896c9aff3ed41234d738c7a3a626b4c07300e256126b3c07500e23dac2aa8de698ab0a9c62a4d599ea6373a6abc13f030d08c6118948e9aab1b9c8c082c7079534b602f94309a570b048fe83c90dca0d841078fd123a9343637693569a1714c47c14d09a34e4e7c91e4ce58dd20f0caab4c918dca1b84373866d2886572a1fbc06f07ed0cb63488697065a555a3e0c7c12bc23242661c35f15cd32f673e87231d0d326e33c84730aea487c39244098e0e10224a2c10702fe57742a447a98dbe15d4800477b8c120934317475789ca21f232dc0510111192e04b92e488bb503c8748b32871b03cc07f8d0685a734840e08e4c8503179473641519f7e46c2064c053049a330c04480d301aa4a4c06482d3224e40c2064c06f00a6093466182810112033406992930e12032432d8651206209e431596890c0e52ca064c24d00a6330c140808901a64a4c31b80eb01aa03447d79087233238cc064969102a21dec1c6864b0eae11743628db288bb11743628cbc8eaf332422e8dd68c9713e424f836d002615448048483104220e432585290eae47ca325c55d0baa192c672845d25111d5e36285291c7213ac66e464b8aba4c821c6ccc323323ebc1c68d370d8a34321c6c053198602240699293049a0a0471981510ef63ebcb489087071a36746ef864b0bca1b143ab477b8aba014c661824d05020224b4880cd23491d5e6da8f0102c213ac4148d6a8c970e346618faf0c9607b43628db524a63bda325c05319860224069929300de033412682811c66192c38490872d1636721c6ccc31f5e421c1c68e650d8a38ea1c6c0531986466412682810112034c9498e332d2203241b680eb0ef60e346c581771e650e36661919900a60224075824d05020db40648faf01a64a4c71996910ef607ac034808d09fa20ac3b8838d0d8a35aa1c6c05319860934140808901a64a4c719969102ee415416591931e4105461c6815102ee05e47964151871a330c8cc81511a62060c68c4151871a0544064805319860224069929300de033412682811c66192c384836d01d6421c04687a91aae399408884fd0eae07dc0fc8e51193639823d4c38d02a201a40298cc323320934140808901a64a4c719969101920db407581eb0ef6362c6bf84fd09d601248aa875a8ef707ac0468111128a1d5c27e8f60871b014c661824d0502022406992931c665a440a880c900a6330c04480d325260934140863701d63ebc8439199071a1dec3d4866710463f2c684817702f23472684c36d000a225c3628ce68f531dec66191991a56060c68b477b849a330c0298281210e022407580d3252618dc064815109f201bc0668e330c961c241b6808d08ba1dec0bc81830f523554088875703ee07e47278e5b19370e248c890b48f5313e40f58757022235ca3bdc4f906da39640f58757022236040bb8f2488bb199c175881f0c2a1dcc87582cb23250e36029838d02f23c4471e8d0f1e0607ac04684991c810e361b682790c2a0e340028cdd1a16326c44b438d89f202341758e391ad209f60f595f282a3014c661808901a64a4c12682811c6618dc7d790872332054413e838d1b3232f46dc817904f2351431481c11b6644f48de8666871b014c661808901a64a4c12682811c66054413e8637233209e430a86290d8a33246eb82eb89d6012424c84490cce564c234427d99863ebc0b6816f28e905468aa81511bb2060c6e1415199863ebc843919924a605840b6816f293636146988f4d1cbe070413e40c980a6330c126828106da3ebc843919901924154165815105d61174929816f1e9a0c4478242eb85d60c4c69b8f6b1cca46e40bc8d8a85d73c1471d8d0d02f245d20a8ccc31f5e032477280530112034c949806f019a09341408e330c964154175870901aa0344843855d071a1a440a89689296613742e985f30ef60c7c1898ef68ef746cc7b7445d9bbe0c4c6da438d8aba330c7d780c91dca014c04480d3252601bc066824d050238cc325905505d61c2434881512d120e346ef831f1b990546126805319860a0404480d325261c248439253206a0e2422e8188819341540628053198602240699293049a0a04719863706da421c3bd87a901920544735817904f2356431481111cba326c0a54151998646640298089049a0a0416580d3252618dc0a8817702f23d020a8c36d04f218a40a891b9112e34b464dcc9b0f3905460028d832226199a064c0c9018a0db42a881510f3a209c24f84828f531dec0298cc30112034c949824d0502031431b836d0f52154424f915a8f531dec0298cc3049a0a04165836d1f5e421c8cc87a900a6330c04480cd049a01bc0699293050238cc32587091ba51ea6189831f1a1238dc77d91b902f2359a3bdccc31f5e1dec18f83130f5236c4929816f1df536c60298cc30112034c949806f019a09341408e330c961c247d78db11ba73e04abf47a98ef60c4c18f8053198602240699293049a0a0471991ff05d60b2c32587091f5e421c2ae87a91b6240d41c4818908ba1a423d4c313063e03146618faf210e466492981611a1238dc6b385e5008a07048cf477b99863ebc3bd8dbf02da3bd23bdc2cb01920c44900877b24a605b478f477b9eae014c661808901a64a4c066824d050238cc32587090c6e03ac84391991992374c24f90350712))) (q (ReplayFast.packedGroup 6 0x2c6a56ac3ed1f121fcc7f585b3194d161e2db923687672bc458b8adf07da41bc9ad888b0b661fd4831819123c24d6c1d9869d23f2161c5894235846a2b525bfc34328d52d4e35e86bf01d12d1e5a38b53168e0fb45bf4e598d7a4b6c28591b0926324c48d84e51860a094c89a4e4f8dda4aaa5ddc9410a852ee62d585b1177128762d48a1c942b28542d78b9e944328842d885af1775288651085ad143939060698fb09c7306fc44e4e378ae608f2719c19f1aa538a67f985430a6a52826f0c6c518f5345e6f084e509c2345a6f0cf2309d6346a123cff30a86152429a853308f2378402d82469bcf348401e80ed20fd378669684789bbf280c1ce4dd9962a16b45874dd7857e1a5a6e9d0f5060137461a1899886d70dac22d4dcf8dc61b9c8544dcd8ae651c26aac6f523ed007600e8d549b8700748bf4db1803a441a325c01d0c95367600e918099bf007466f4d99803a40622d1c01d0b45316600e8c5899e300746784caf803a32ba3dec01d0f79320e00e8c82871f00741c74d35803a34d2031c01d00c5362e00e92469b0b00747aa412b803a04aa6c1c01d2b6d35fe00e9496835b00740d64d73803a479a6b4c01d238d359e00e94189aa70074a8b4c57803a315a6a8c01d1c5134ae00e92ec98430074a5f4a79803a534a1fdc01d07f528e600e94a294070074a5949d5803a50124e2c01d2811270e00e93d6936700749bc49a3803a354a4d0c01d256925e600e90de92df007493d4961803a49524adc01d2501255600e91c4929b00748b240e9803a03a201cc01d0071250600e8f809273237c8ea49319f7e19c2495c60b2a1d249607180d106aa399a485c3d11a55241e16093bb02a5240e34783ca816b02d495280570a8d23e605a92a500b215a247bd4dd213923be00e9181222a00e2474d18725a21a1c8be48e38dd2237e00e90fe91870d0c51c48c18d5647622adcc1b287e403a166c2af0599091ea7881e480e30dfc9da402782164afa00ec01d004e0ea400e8071048d155e18e90f0803b007447144418e9208ec21f421f9e5a3af431e8f4081bf1a8ca8a40cf89c21632039cea119260a8c766401d803a091a037c285184100a63558692803b009c10f83a3004e1d2400e83d52419007606f80cf00e601bc00e802906aa09cc97e421f8882249210cc3d70e92484205cc21f01720862220c4410b663e4c0134441804e1d2411d8961293e22247c486f7004e4d947fa873d07ba0fb4357895b12560f3c2a9844080e315fc013807100de08ec0c644c98546369a1fbcfe10ae2155a1f3c3d32699037608c80dc874313e423f40e18b06137a06ec583033101d605881dc80cb1ab47d0402780ca01d40378027074e24e406e80e12a8a0e844858903120e1a7433d84c90ea90e86014801d00ca009c070827901ba0e9c06f80cf00e601bc1ac867b1899038646083a101be037407089390ab615f4360807500e20f9c48388f926ca1ac46b3854d0a9e377a1f3c8c1074224e42ad857d01be037407086c1019e0d64377893100ea01c41a28711112a203c1fb89c30eba46b435883e7042229e46df43f7874224e42ad857d01ba0fdc4ad48c19272019401383a10ab615f406e83a7121627544e283f781ba24c406f80cf068a0d641fb43a180ca009c1d3896101ba256c49888e3068a4e3444a880f1272009c0398071082a0f741d086e7088715dc800441788e615a206ec931082e0d140328027074e258449880dd28da250220bc065004e0e9c48580dd0e1201d4039860b1f1d0376013893100e601c41ee958b06c203741f188ee81bb24c41a28073004e1c2403a807107ba562c37286710d5e24e4a94867500ca0e9c4b0895512821a7437a8998804f24e4013806501ba105a013d2f1004d0f7e7a98dd0804f009c1ef841780ea01bc2bb8d5087bf009c03280dd8cf20eaa013c065140601bc2bb8075004e118426240279342009c06f80cf06b2037401389a100ca15dc1d588c31262084c729894c81bb01cc03784431182242c47b890312de16c46868906804f01944bc895b134201940ba80dd019e08f483886e711d208440c08ff32baa46ac230802703620f7c4038863082e4cec4aa44178d3a1a7c4d943df9262306c20e8417068a0f741ef88df25d623ba4d0c07100de15dc09f8187045e091a207c577081e47724bcc3ab12df19dc987496987b21ab49b648f58aaa36e2474c8e907560192474c24728ce25e4474896f0afa037c067835912d20fde07080df00ea01c435886c11afd0196032893901ba033c038806f0aee0fdc0c6813f047901964a0806f00e224e42be818d042224c4032807311ea24941cb83dd20e90196032896092db07bc10b48f59262037c06e836d07ca103447a45e78bce371247ac0711ad237042a88f1880cb01cc0388065170e54c49d0948a869335cc74840658692360c4b6893100ca268434e89a326d222bc3af88f50d91268e03a80730d5e1ac49bd89a29ad301d403980711ad10d266c180df01ba103449880e1019e52141ac86c107ca01941a44d8392da4e1a6c0c7050e5125b64b6867701be038436080cf06b236044bc88e90d6225a477a4d81926225b433b80df01ba103407086c1019e0d6424b83e5069135fe6df8f0b0aa23c421a4c07500e601bc7738f1f1e2a31bc75a8345067a0d248c4496d9afe037c06e840d12d9) (q (ReplayFast.packedGroup 6 0xf1410383caa21b485c8868690a52741cc5a452918a861b7c9f8525da4ba304a6f1cfb5204a378c8f092d6970307fc5ab46838c261a0a5aad4b51f152d265a483ed07ca2e025a4cb4907c62d52947c155234e49ba7e2c9490a8d33563f48b470a363354554468391be1a0c04c8c549b27332c6ce85a0970750945a5cb4b294102b66c98dc11c0e04640564b4b816203447ff4537834e14dc26e85a48d17039c9b9468391be1a2c34180d91f89146e28d83ed16962e0a7a7cc8109423d3a945c457090e232a7bbd5af06012ef67bb8bbca5131a7c34e8bdca503174c2f949498dc625244a0527f8e8a1ca27e0c6ed1f8149e601a9278a4fb0394465527b866600ea93cc4dd2a713f163088c551f8a1b02939c50d0d2949bea1685a0958f1a8434f869d158d45f619192d29ecb485c96f91a899134b5c4654bc9979212942558c88992b14942908a7e97933d942538c94977b2ef42918bc894fb0a8c8be49e194f629f483989e08143099c0504c7998f23cfa92ec4ab094234c27b9cf7324b949a67df9277235149969da87c510b9496e92d8c509b031d1c6c052619e4e13ac690525d9e5a128463a525b89423ae292ac03b0d25494e7df864f2351321e6438499191d491e085950c9cf331547d3803b0c223f1262ac6930d2a026c46f4c4b98aa4c7462582a51d0d31567578c551cf13a7662584a11d3948fe2508e90988318a462042d19ce633cc1688ea4a4773bac774849d18b948e678d8dc706de3afa90ec65308b5001601f803d000947fe07a821c98f34cdc63c4c4198824c5a7b9c4ab093e31ca73bcf730d8a3c3a621cc7909423cc2620ce77269d30f66218c3d18812f2e1a283431475216642c871094472f2c2d58a22a2b74a6485a85f2974716b42d485b11455284e8ff85b122b527ae4f585b10b5227b24f5c9eb0b562b0a508ca110b6216a45094a11972216ac5084a17a43a2e8c2d58a16a3cf04fc8f34a2da48a34d46bf4a098d4647e2503ca2d140e16a4504523787da4bba8c4c711111a4622706c099012a38324e3c12f138d48ce04c8095060d487e8cc8c50990b08ac642521d8b6216a450c52118b5a47da560c56315814806386867ea3ff27dc2d489f8a3e71d2c7d0502d8b3608248164ca9995247a639a8dcca3cf08bc1ec81e5015629a42b992b8995308bc09f85731952077c2a4923d08ee500ca7551c7868a422a8e2c4c1096a12ec62e8eeb2b463ba2557c341155d46f61428b0aa3670a9477351af9496099c54751a588c24f428c8c525158906a624884590a8100b601681a894d715cc535423187aa08c28b4c0f322d1302e37c8c0a996f03b465b5131818644c28afc0fd22bd45d607e91748fcb03d43f24e619be63982483c3d1120d335e0478cd6978b0e2c5e244c7898e1a4a8c4c6ed10fd40de0339036883316bc20c47bd86ca1ef2895c5152255065e0f98196994719cc6515131818244c28c3c0fb2cb101e60f78078a3030c6cb3e48f3854623ca5c4d4f5171106b6aec81aca2ff1aacad8517d863a46228afc4f922bd45d60f7957c9b071aa4a5b42258d560892400c8011b05359ea038d66a2cb0d7c570515b8b562c7a8aacf2709323cc26e7c6df1b9d44be9e793c0a22b14f4374492f868624ba03ac57d045e01d211ac56f046941e609f839a810b1ccc39a830080eb41e40c7923d010a021c1cd8074a227069c90e4bd185e648ca4e8c52d0b7a2742514ca290b622f42883cb6d0b62283287fc6f50dee2dd27c0c18f023606325efc2071fa129b64a089c58aee150c2bb8a6d1b310ae65ef8f80815b3c5c78d8e07015a34520d4c3d1006a00846b389c5057206a407449e3a25e29fc2d789e2a1eb017401c50f187b252f27facff5060143ae0818304957f1c3455f4f619ec23fca589cb0f0b522c4a516c5b10b562da2514ca2d0b5228a25e8c5ab17a143a652f873ea1bf2c1c2d68b00a1531bd43798b2e88534a7c214509f80b201740f2505588e241523b1c5ad0ec63fb2848c941206941ee073849488530a641918300883f107c21450558c0611dc30750359b3241c271bc0e50a2a17c471b85f6a0632bdc1f18b0685c34a7c170501988e64fca804c299028d05660ac8396a003081c8714ff5a70a0c127dac0d501ca08f27d8c3e326e939862bb8ff31cc2486a7c9c46f14713e0e3518892917f0f5c9cc435786ae22fa7c0d39717cd097612e86949edf15cc83d4f6b830a06242a385772bb938660df8e189ec314c4ac14f5780b607927aac5310dd1183e4a08d7e880711d426680510a911006200840301d11836307860c9ea71b8c65785428c1b1b8c3068d990a853c8e29990909e23084484f4efb860244d41824ee5aaee150a766c20f01d11cde39b83c694d708bc5354e6d86c20fe49b093889ccb11d48f4440f827e103a050c6a701410e161fc83849cc311bc6cc4e5d86ca5422653c69f2a292ee63058d7e96ff0f44a934abf994e2afc5bf8bb913ea47e42d88b0e977347e46ec8a1f8ae608d250ecbb9143a287a72dc4dd02a5329e653906f11162c5c5bf86eb0d3a217c3558fd31441329e1d98b7f194e1aac0634ca7879e08b409f95d72602077c0f28bbf034602ac97a86af12712dfe56f83b315fe41bc4448f8926d21abc44a880f137a329c5bf8a90994f154c58c4bc189ba1a425dfcbbf0b6e16f45e043b38766) (ReplayFast.packedGroup 6 0x31c2388477140606d42ae83a3052646740d692930e12183c88a80ad248e063a0d6c3a3035a10b4a81429380f615a423980c70c0a11c4ad98477140606d41d1855d21fa1c3473381ad25261c243078d7f25e244540199251015a0a5445a8b8b0d5e0d2c17683dd05260e3637595d285272e8c1c641ad8a6206b45c4926e836b15a423895b300f611dc501860505264a4c384860f222a00cc61580ad058e06d4176c3d7170506d6949807b0ad211cc30284712b6611dc501860f1afe14ec61582c7052602b40198709222a031c47c81b505da0e8c03d42938ad211c4ad9807b08ee280c298924313c506b61e783f924620b1c0d6415985264952063c56921fa01ec38683a30c0a11dcad9847114061aa40638fd308e61d2433f87090c1e35fc7aa892b052a14ec35e81590be1224e4498a4e91a716b48fc470f93aa28e44a080390a7e43c231ac8d30c630b34ab643bb88e60eea03dc56908e601ec6548417a82e284203dc41700f50eee33a863080f70eec03d8ae115ce147c56f407b87760b8c38786ad00f60f54386863508ee3ddc37b871111161fd44f082af058255b457949e18776287434f851f13c128761dd8a119642281e2908b148e1f0eec17183bb0e1d277655e85211589276e290892fa82e2c52387c5d313c2505c2908b208ba71a7c3508a928b8f1a7c59043bb9bde01ea1c6ca230ac628721a5c69f0d424afc55d42ed8b923cf46bb8a27177d0b8e5038565282509b61888413069501ee03d855d0ad20eec51090fd2b661c342398471075649941368ff31572101c386867f0c6e0b8c15f8d9885c73ad416585c71daa4c3c439426d80f615a41dd8a2121fa1c341d5856908e62ae423886052616101cad9867f13ba3c5405690910b923c6c24f8bbe815b0afc891914b0d7a137a03dc70d21fa49941d580ad0a6215a4238860507764c2c1368a21080e56cc33f925305c60bb41c685d30a6214fc947807a871b101c8ce95dd01a249bcaf1864720362d1c2928b4c80f7101c0c28ce311323ed497e838d204a28443878f1b1d6a3c5403d8dc08e1f32545a342ed9442101c01c82bf0b8e0bb42e9cf191e5a31d42508b4685db14c4a9c853f1bc60bb22e3d199233a0bfa176c185234e4aec8f042e3877615a42388605261656cc1718033212101ee03d8c6e85c71c341dd826d21fa19fc92992650ad211c4302930b0d5256cc01c82bf22463ddc32687350ae617c42d985c6815b15a423890770ad211c430283bb26161c345108407057e02b45c685c907563c6479e851b0b722d32056c6f10ad20eec510870d17260abc387888b0fea174c95088891f1209b429f84710c0a4c2cad982bf0072250420386a921fa1d2c90982ed05c624bc1d59265015a46a426f80d501ca3ed4aee81b325fa276a056c5c9080e1abc34686471786049466a894512221fa40564cd5a5fa43a2497d10d191203947da81b319aa24ba5c9c3bb057e1814985856908e22e36ad99090944345fc02d843484db0b2c87e85690c2a125c25d84bf075649947498ebd04da31d2503cb2b0ac62c524f1c473240243f24f0ca21281924be34f892f22ca0ec2497cb8d0a4a2e4a1ddd29321fa499449783530e1a0eac33a85690c0a56cc23889e125fa5774a398a07077615747f98d99262a2ae21ddd0fd252619d42b492650e1a0eac1a989e125fa5774068892f0a6211dc3548ce10e9649bc39c83db07764a0442e49e18ad211dc23892a5252643f41a9870d075619d430295b325be278474789e30ac64c5c98a9090a62f101c55c94db14793a3e87e92930cea1c3496f89e119c23252503ce8f1d6a0a84773492fa52643f41a992650e1a0eac33a8569125e4bf4aee805501aa4b5c503874b23521aa494083db0e714a062b4847121fa1814ad989d5262a25043234a07a1fa4a4c2b4867524ca1c341d58353125e4bf4aee80d501a233842ae8239250124be96f906f23f222545038a17125e27aa670c70d075615a430295b308e211dc2b9909119c24c561b3931493c7278c8fc52e5831e062c0ff815c8ba7174c5034ac18d421a7c5608abaa52743f42b4870d25c9338620392931e31277e94f82931ba527763278fa52351276e52f8ce113ba276c7bf89dea62b43f493288b4a5272a843f48b490d4e4a4a987d4ef1d1d2ae628d8563168d131e15f84c6948b2ae452253058132025406680d92b71404e809904fa09e44b2059c0b30bf133b627584e119d9314e28e8c530542318a498c60b12612ae61a28ab8a5ef4c1c97b53018d424b8297fd5e703614bdeaf8869497a301645e84bd78d3e2f5a55cc341157121ee375887aa5e3494c34052ed8d421a7452152e98cea494a7e0c2671f8124ae35491a91256548c7df52e78d520a6c932877aa5cb11cc33f52e3928241c2970c34113312b26350869f15914b7e350869f14752d2ea508b4b1fcd4ae616092b8a5b7515443f4c9fa8fa327a969c33325a5289e2928521144d4b6615f8f76997f19742fc4c0f8d261a5430884de80af45fc02b84348a0701042814a119a2a33cc65f8463181d174e5088f7f142d056685a85d3129a0562969d36f29f616825e0cc550132237c5e08038a5a327ac8078a16a57b37cc95e52cd8da63f025adc51511952d2e02d8b4a969b2d345ad52bf8aca2b1295ec8df1ea94ae61e5929d0e9d4ad61e2840d253b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c39a87331be2512c2a491250a6a1b9c4a08d8b00b601541848307004e063a71bc6152b3a169c2d78d2d187630b2696ca5304ce2a5a1abc70706ae0e5a09dc13b11c50fc60a18d2d0a8d0fbe1f783f1204d218643090a69bc71bb434e8de292e725cc807438586c20fe4ad283849c670d848e74de38dfe1ac46f14df3a0a2429a6f1c5b9284d374694b8f769b9b2d4c3344d778d5e46c2095cc550d2e143c0954d69857e32aa6a8c2090651131e35593f31876376c23a86e3098e25020dac0ab03693386ac486970d7a2faa642c13f190933567c98d6891f315bc9f9813f11f1332e16392b496b72d6c3484caba91a23ba654c671096a19a2652c2611f2d326e244928a985725044714bc3a1a63e9a056c0ad0aba031c13088930d3a1bc4388888b10c64f4c30f4bc1806e4cca056c0c704c21c34389888b10c618545c988930d3a22ec30f86ab0bf6118409f88bf27e6152490382e9157e1a040568fa50d2d2e8ea418b9295732ae46a84b9384ea031a56ac6a51f812b067a8863d1d892ae61638d6694471abc2a94a098582154c35f92b4940b0b0420c4893940a224c9d68ae10dee1bac38890f71115224e34e8a0515c21bdc4f582611f2e11844f5826111262782502c6a313d609844f085b113d60984351906f1116218c30f846508c254644fa8ab9275927ae03d893f07762c8a49fc07b07764eac1ff48b586ce22d2494c4750a9118662988d891cc10eee30c83bb0d3a4eb459091cd16390eee494869d0776015c50285311be60d842b990ed1dca28b451143bb8d3a47e430c80c716020eec49f8af314260f8c29889eb1f1a40d43579122877747e41dd906f112a203c1a194868c3324a45608361141216c435193ad142641bc298888b10c62b543aa861913fe17ec3848f5495ab118423288ed13e92b0656086a315aa41bc1f188951f1a203c362908a95ab41cc4f84ac1818e1a8c4f985b123ee1bd458149ef8d622422494cac1172627bc4948a1315c21bdc3888889112a203c56a83e515e6507402b8a92972724a457086f70e22222c03d8b838dd6285c42f4ad78b063e924f7c929018e2c02494ca090b622b044948a1313de41bc1f28889112a2b5440789f1283a015c4f44929818e24a42d889f2925324a40638adc958b0abca4c4ac19582293a494c6a312512b0650485b113b12af637591890da64aaa55cc56f2436284a513c3611ea915962b28caa942f1a7450b49318d5e24c2050c3410141288e50291f924360eec8d289ff964a16c44ff4a178d3e2c8a502ca1323f122d630988b493d714c493c48d38d52234a3d4c7a91935278e37d8ca49367035471b424787b2091a477cccb11dd25160f8904291a7039c502460f82e625122d1c0d50b4513662d990dc886f158454a43898d5630a421a8fc9012a02ac1c483fb22761b9446f81a323f9015e160917f1442015c0108025240e108437292ff23f910860a9913b09bd0ffe3788f7484470e8c1c240c7942e031c4f189eb0de21aac111893f16421a741ff8335084226641c486af15e626cc21b43ff818e278c4f58a1704462c8449f8a4f0d563f2483788891f120f5403d870d18520c041848af305760afc0558941086e2ae41ff86af0d1a2d4cabc9493163d0ffe4a0860b0c1e491401a870923622f0453c8fa509b2370c33880e90cba0dec1ff4437a0de22247c48ae116ee2c72111c0c70d56285c4f189eb20de22443af807b0d463e84ae88223066a0d3421b84210712234c9ec89b38d56108421b834d224622fc17286932b124022469ca230a461abc3588a5515ee2b9c4ed9123167a0fb414b860b04aa3e3c78e84b9261d0e2616089072b762dfc2878e3284471aac7d095d10d463f241ea8c2906020c2415d82bf0156250451382230d5e1a3497a85b30b3e1172111c8d312821c3452a8ab90c6e182c3078709236226cc37484d906f60e24074822308752ae694f867b074655ba513c6a3276a288c35786b111a626ce59e82550c1619c433491b11f7e12d44d94a238a463e3450ecaf707da2b9a50bd483018d27aea4193ad20de426c44549e3818e01ec59194830a462cea4f0d2cd23ed224e50985732435031e6f7807b0dd6031c976906f1126222a063c07b1bde2784375906f1116218c06389e3199e11844f58b212b5627dc9f9941693d71bc44f0906f1116031c4318ccf08c2518c9088b1527e64eb49cd49e3952601ec6f789e1018e1bc49088a9893c32c8c37889e10d4e484459d49e195ae16b456391f89127224c52a49df82ee1522495d1f9077727a42d88a9285c70f7496740c78d4a1a8c54940ad8f82060c8aa407b80f6031c94982e30c06095c9828603261611c449580ad20a90b8e94983bb05c524ae6f985311afd23e6117915b03c90b8e03d92930e12180c06386a921fa56cc2b4905508ee494c01982c306c6362492892bd222a14ec35786bd11f22b048fc82e3125627ac50b86f11ba123e6949860300f615a4ad9905506c611dc3848033257a031c87e925324a21af43578d890a76445435482c30e2622443af85d3281a23e4968892b9a5637348ad94e491f3502ca0647f193be10a22e2c0f321010f5e09e8f568697171426d91e485db165c348429581ce1fc2149c51d18a631220d6d23127124a7c0d641b58042050ca5041ada6be0e5a063c07b0d5243f4ad985690c0a) (ReplayFast.packedGroup 6 0x470c11181b1234e49f2111c3cf045a088a162c1ad2b2e2e4a11bc38714b5088e84f8272835b48c4162836129ce565c1fc83cf074624941118739117e0e14850843b035a08dc26d80e8870b4e241e7836107f20e8c220959724620b1411188bf18ee0d5416383c5028e2e2c1cb8385002a491c477959929ca2f840b294611e7923be91882c52b2e0d8411183f9079e0b1c1aa83c507464e2422088bf18ee0e141cb8123171606b44778c2f1779088e1d183f9044522fe1fc83cf24620b1c1b08355078a0e8c0a38b8b2b2e2d6c465859f21a642840d64355a4620fe43848355074639b48508015117d22660a18940870f55ac54f43558c161c2451342238e660e1c1aa82370445219638293f690b71a84a1d43858e0e1d1c1d283851fe11e0e0158a210ad117b637e837129223faa1fac6030ce61c149f387dd01ce0cc4246935887df1a749b286b11f1a0fbc9f442b997821082123d47322cd05462a685551bc9035e2bc81510f0641ac06b82110a62091c7fc86770e661cd42a483f51c52118423a889914da4f0c15c8f6b049e3f2215cc5c9158e26cc22e86ed110a216c20382b91542333c52f42b984ea3a6c84c9164848f14c43c185c90a6a0544a78857920d6035c10885330dce1b8c36f8865048e3ed4720845b0bda2d8c5ce816902fa290c15c8b4f1e9e2ad2521ce410bda3ed444c82cb0b9208443768a4304c20bfc9da8e1d0d5e29ec22e8b471e9d290e44c85c908ba39042f68a43210e2d1c7a78d7d190234a471c8e12968f2d1c3f48b4d0a36157c6a48e1924b92d8e1d38df096c312840024a439abe3a246778e9b1bea3a7c07f808d03e60c4460c806d09f24ff24d9c40706a6172415c8b4f11863bf2432c9b3173a05f483585790f0608444328548936741ac0a887830af214c437386df074e102452187350c1e38a47da845b1ee505463c1857920d6035c29886df13660e9c204872b11d61ccc3078df10a92290c7b9822702a1290e13a83530b922efc7788e951cc2230a4d9c9b30dc647549f78a430a621b8c7fc86770e664d1c7d291b094871e0c2bc906b0422183c432c53108c22d8443248c39486230a5b0c53108ba0d4c2e48b6316c232525b1cc6909563c325b0c34121d121965638bbf10ca2ad24d9c0d720d61e0c2bc86af13662d843738ff90e6a152423a89410d7e332a5b0c2110a622efc53b8ab514f72efc5b38b6314f651fc5b04b63977e1a8c9588b650ec62d8a5b3cb9917362e7c3518762956b2d9c9588ba094ef1bb458b49b3892e2e740be853327ca1e0c2bc906b0a621724438828b0ca248b46d18ab514ee125c5ce906b0af214cc9f287830dce26cc1e88a08973b15e429a860f25c926ce0be82752b3a26ca55acc4b192929de255849f0bb6323a4d9ce9d0956127c62447838a6232cc36f8745045e3e1c37190f90a1a26cc3c193b50d31230e53b8341156921963768e610c3e21a4432880f11862e646538b9c918746b4461841ca0d7035c2bc85330dbe1b8c3d4867327ce14d437387250a921ccc141906a81af026404d914b01b614c487c8cb301ae23649ef87351ff2007a8d4c1071f59469e80291c3277a137a8d2d50115fd4676138826f007130760888c1c800b001403e51918b722e3a1e6c9d50799462628e8f04a2ff1ba412981291b09198607a808086f70cc4ab286610ca20dec648517380da024c27f904a9aeb0c3c1508d7484d7090413582a12b2945968d78b08a2b71cd43998353210a25e41834b4b9fe6150c2a48535169539867308a4c8aaf3ad46378f151a2a155c78f51138d3a4b6a6f9cdf326192b168fe86e502a51fae36c8ac50fd543c645987428d4f452c469927089e31bb435388630fb6217c66784f105bd42ee15182a118e64674775436b86d61232783c13f23d208bc0f24dbb827e2f92247c48f2225368e892924a85c3193c93b40f181e2433a0acd29f02b20b82629c26100f530962bc944d0dbe1caa236c4e908d9308e27b84e111510efe1df924e955f09a440e85550a0a57ac1dc4a719e1a14767838dbb0a9a36d2264c4c90a3a29c41508c530aa23092538cc490aa2308a28ec51d054e0a946d144c9a1e215446d284c9184d0f7e85d83de85eb0bd41a945f78bee116a51ecaaf147a0d0c5384aaf868a2aba863c0e7218d45569da911f05fd445696584dea1ef25042a250f198a63a0a876c70724fd43ae8938f2ca1d314848c850dd8d523e4a848d52d0a851e0e28a8782a10301ac18a4a43868a0d0c52145f78a2217da737ce6f0d8a38fa821c2bd28013dde821900911d93dae7b58f76862b091418a88b6a0a30c1c7b5c0270611321633f94f320a21ab43039009007204e40ab822d190a3daa83bc5751fe10f1694f94cd078941562a084711b3106168b98184a0a319fc13890fc9ebb19e43934c87990e12842538f5ca0871ab4304826f0c654026371930b12813f268758ff49f83473436193e29ba3094c6e84fa18ae642444a084710a81342e685874f20e13e4e30292549f1f14c49d493e09f071a843588f829f0b1a847c1d2a3287533c62858cf09eaf09341704ddf80a605bc6ef443f9fe21d1c21f816b216d39e6a6e8e789cb7184472d92b89ea319ec7454ec586a63b1247cd1e9255e23e2762c6811d153a3e3768f82835b06b43848e6c9ccf1d147c24e6184ce2a426f8c4090af2)) (q (ReplayFast.packedGroup 6 0x1b147618ec1097613b475a91510a76191a276c3dd0826461c21d89848927040c71581051d4e04046288eb909f201b45df80eb0086267403e86370eca1da440886c51d86454475a81ed2ca23eac6ac8ea4844f029c06a82271d810cee2ea8c9c844f12d490e914c814f035475f80a70bb63af41138eb91d8212d417084931b9e3f1a113cebf0a46089c75d80d101a603542ef8e2b12aa33cc0858ea706760b3c5a6433b81a2034c06a85df1c562554679810718a200f4033810b1d4e176c75e84fb177e03ac43e877510421da46778ea30a060cec3ad85bb1ebe120c75b86370c5212ec33e42278bbe38ac0858ea701a2034c06a895519e6041c62884fb177e113427282270eae1dd43b888211022265c2da84d0844f13945df84d3105e1da41a08ea2814f3afc27d8bbf014e3ae41138cf309da38ac083810b18a23a9c01e80f11d76139464a85c5066e443a078c10718a2042c753865909f62efc07580f10a5220dc3b98b6310f903c60858ea7020e314427d8bbf01aa13ac3468eb71d4a4b5c0788539968e1f52078c2cf061a114403682b3248208fc00c8e731b0a14e43c280f103ea07e46fc81231b511e16410876908fe33bc2aa919702be36a2276c659011a01b427d8bbf01d607bc276807920961dfc41a8ccf209a14a462884e509d6042475d8eb71d4e015476084bf174113b632c84fb177e13b462881091d4e0c441868eb51d4a357c41c8837104220b43468ebb089a13944cb878509a215546fc85831b520f040db4d5f977e03ac29484e51ab31a3475d44ed83de196435784fb177e03ac06a8bf9199e20e442b852909ca13b427784eb1d763adc96b868d0b062f3ca3285c28cb33b0c3628ea70212042c03686b90cb135262c192d6999f2efc5a3c7691d911966715808d177e01e43b28b46844f029c75c8ebf020a3a9c32c822719971b1476142279d7604046288ebf0eb2089c75b4759984620dc4168faa844f3aec0818e2b03de0414753810118a2332c752830d044e1d62665c05b1d7604140808c511996140c17482770c52360a281cc5125fa140c7394ccb8eca207411390c08cb3040c71581ef020a3a9c03684fb01d619643b490cf169b1b145a64659820638ac0f781051d4e01b427d80eb0d8a3b0c3468ea5219e332c41086589997040c715810118a22efc00491708cb3041475386c51d8604046288883044f18dcb2340a79d7e333c1138ebb0cb233cc08280a71d4d196675f8ccf044e3aec32c8c5102123a9c189830d169b2d34761498b849e43d232cc2271d76029c753810b044e3aec27d8bbf01d603547158ccb0ed61dbc3dc883d0a5213ac7d28eb70d724c1c8e08ec30cb23af42ce898b037a37e2665cbbf1d91089e27d8bbf199620e441b8769105a089c753810502122d1c67942278626089a677d4a51d45089e7608ec3044e3eac75b4ccb977e03ac29484e509c233cc75b81051d4e0c4c6654ccf9d7e00346798101020a040c6288ea7199e1b140538ec31d823aec1138c231d6d333e6288e2b177e03ac0338839106a1da403c800300f9029e3628ec3251a3b02006cebf09f62efc07580d5011a00346d4806903f220ac3c38835100614a427584e51d6e3aec7d285830b86153c03fd1c11d7900360468ebf09f62efc07580d501a603340068e2b020e5a346288ea700ce00f403f9045025a37e475a80a7221e13ac75b86c519973b0c1138ec0814f048c628803d1d4e2efc07594a51d921d9c3b980a70d8a332a03fc03d177e03ac3b2883500fe14a436294a5199713ac76182271d6d3256628803d00ce3a9c04684fb177e03ac06984e50b8a14a488782cb059e20d497e8ea5208a04b49388df907823ad2006c08d1d7e13ec64a881100f200346658ebb09ca134a665c06718a2021c7df4c95977e03ac3b288350a5213ac2728eb71d763efc259953d18a12efe06a8497177e3af4252849f1d6e449c75c4c819ac231262f78eba977f3b045df849705c22efc06a8ec31892470475b4c698382408ca8e4c49894e31440848c2f8d8a3a9a5dfc49701d6496c75c81090202041c03684f909323a9c6798e2b1d6e3b040468b9d0ee6106c761831317dd106e0848ea700da13e40838e2b020233cc5ce877110221f443b98055177e30bc20d8eba985f042475381071c560404679808d01d61a34752830d17df1dfc0f58be182de36a25dfc4e51d762e86228868d08f23a9431492411ce52e7602a8b9f09ca3aec2288b9d15692e7e60b81791ac12e7623c88ff0c5239ca5cdc2771d4917be0dc81bd1bf204742f74b67a49a37e25b2d2a916c70b3c5a6c68d1d492d1e7648c50814f029c05282cf03724a147524ab58a7e3582543c6ed244129ee3d980f70bca0d1410e4a6d900e538a380c70107ca1ac49f64a43a42a44a2513c5e30bc22fba510c7231e090bee38382fa86071aac1ec8309060602ac6b449b384ea0d4c74549258e0a1c92485d4dd1fe923be73185cf0d2922fe0d3890b23c513261ea86ab05822dfc483850f2c8e3e9c7fa44418d56473c16086e524a9028637680a087f32a1c2918a8087bf03d488e43c5a2c22d4a1d1c4c918950e5e1ef8d58870f49b479c85c51a410e16048916e86ab361c0f042c58b061722111c1bd1a4106b60d69231058e565c11180c7275209ca111d231058e0d540d682c50c0a1aa4acb9389018e) (q (ReplayFast.packedGroup 6 0x3a9c2ea84131faa3ad42c18bc5033204646d440078372000475b801d04ee38ac13d86e50dc21b9c07580d3000e3144033958f22f61da46798105092602a47538ce5258e3a9475d84f7219d001e0dc80011d6e007413b8e2b04f603ac08481011d4e33cc89e87770f721b1476183550b123ad2000c01d04ee38ac13d8bbf01d6018c628810902023a9c679808d00023af489c84bd1d7201b427c8007056a05e46b081dd008a089c051877109da20ac75a831303c23b0a15ac2771c56018c628810119e6000475e8007097a0424753801d177e03ac06880d3008e2f148828da91bf2432c5ce8ec0808f3a9c7158eb508764342003c1c1156900060318c51020233cc0848ea7003a09dc715827b177e03ac06885e5008e06e40de81491bf23aec11395e309ee17141d683c30002001c2e58ea4808f018c628810119e6007413b8e2b04f628c43dd883d056a011c22784511d723aec272915e856b09dc715801d04f628c43da87730bca018c628810119e6042475380eb233e029415a84e508a23aea13dc1ed03d63ad40b2cbc51b51011e0808cf3003a1b8437380cd008e01147398d61023e38ba031c27700ee0594031818c829307042dd410d8aa21f92031c2771c5605946d481eb00ee019c00e80eb22723ae427c810d020a016c753833b0ed2433c752825b0292024c0478ebb1bf204a40314149803a01dc13b8e2b22723ae408681051d4e019c0b28da903d613e4075805b06761da48678ea504b61b9c068827b1d6a02ec76183bd225604a49608148867701dc00e850303360944924427b80ee09dc71591391d7204340828ea709f205946d481eb00ce104c8c387b3067647fa0b2c07700ce09dc715801d177e03ac0688bc5024a057475a836302ca35840c7803f227201f475c876509f2043408280631d4e3aec049918682cb0074068812502ba0d8c1b08bc51d6a09dc715816525923af475d809309ee09ec0dc8f61216909ee0f69145146216643db8ea7199e0414679427784f63adc06680d501a625bc75380d112aa33cc0838c51003a1b843738bbf1d921d943e8827709ca3aec22889b91bf20ad444e81bf1ac2047c02f803919be096c73992411d490ad600e80d3019a0b2c16a82cf1ce63a94128806113aa0b2213dc0cd01aa034c4b78ea701a22554679810718a2007437086e7177e03ac27582b51bf245ec95481bf05960b546b08e73023e017466f827b088e185497d42b581a2034c06a895519e613ac066896f1d4e041c6288bbf044e4aa214fc583053d089e00e86e50dc21b9c06982cb059e089a14fccf51d75089e6728ea4833731445df8ec90cc233cc08294a6814f314401e8ea7011a00745df80eb1b3e529497e82512495007615a8cf3020a3a9c66585ef1d7213e415a8cf3075e3adc02d819b1d7a089c62881031c56041475380a7177e0a7c8b88661000652942cc801d1d69166603381ed230e29ea14fc2b519e60ebc75b805b03363af40818e2b0bca041475380a701d61dac3dc8ec1003a0a7c75a401d81aa034406690b502b6446c2fc86470e6a1d248718599003917be1d78eb701aa113c29cc48d07c312c476043af83363af41138c51056a33cc0818e2b0bca041475380a708c2124cac7876f107a1b146118ec31d76115c7df914f0c9e133215ac3af1d6e0ad406680d5014e034c1f08e2b12de3a9c1138c51177e3b249548765059e204475286c51d861a347d58eba875f0ad406680d5014e034c1f08e2b12de3a9c1138c5104ef2efc95482cb05aa0b3c7398ea500c209dc3148ec0856b033406a80a701a60f84715896f1d4e332c05384e51d7613ac75b8451137237e4aa98597019a035406983e11c5625bc753822718a22efc34686851d4a0c3416783af0a720ad21d7c3ad075e3ad421192d287c3089c628803d03363af40538bbf0bca45c43b3876b0ede1dcc3dc883d198a37e42f78eb70cb213941f04659977e03ac0688c17014a14a46b084f7189117be1138c5103363af401e8bbf22e21dbc41e87670ee6179405380d109d644f46118c17190116ee2f78d60844f089c75c81091d4e1b147618ec109720b82113c10119e602340838e2b02123a9c0cd8ebd014e03ac1138eb70b76139475d84512aa626e42c18df9037a07a443e89950332358408c865890fb13e403685e50f4a1e7c06587b3067a086a2ddc4f9020e38ac0808cf303363af40538bbf22be20e441b8821105a1dcc60b8d610b76002423f87858aa219660b08da88b77040467981071c56305c6b080eb01a202943c281b9037a160c20dc74f1bf1089e0838e2b020233cc5df84eb0092457c41c88172635066e05382271d7216ec679819b08363adc27586588837066c25e81091d4e089c75c86c51d86106c7604659820e38ac27c8bbf01d632742ea8529106e1dcc5cf419b8b76089c75c80a701aa04348128e2a821b33cc628803d09f22efc0758211199e04343ba87a30f6e20bc41c83351d921d9432c8eb7033614a466284e509df37e41f0d5551d75066e04684f900da03ac5fc85d50bc63f542c1878509ca13bc75d859b1bf206f40f48215033620ac1f08fa28f0b03ac0688c17014a3ecc64046599d921d9c40a803d09d64c6a2ddc227014e2efc075810118a2124c75b85bb00fa00fc55a45bb8eca029c113810309263adc71581051d4e3ae427c806d177e) (ReplayFast.packedGroup 6 0x308c7d28eba814703740b2921b1d6e3b0424b8ebd01463ae425c8c512b1e1dac42381490acd028e0b28eb7092e037475e847b1ebe131441188470ace179405141659d82125c06e8ebd000214f423784bf0962314475c80c519e6376c32a40c59d921dac3b787b9107a03142a685511d7e36a40af8e2b0bca33148af8df909ca26e475d40c59d921dac423876504d2029c2b38ebb0bca176c7158ebf02be26e40628da8829317942ed8e2b1fb63afa06ec57701b9047e7df8eba81bb14fc75b80dd1d7205e47df8c5102173aec082c4a7008603c6ac784e108964c6206ec53f1d6e000424c8449027e05e432a8c5119e6010cac784eb2631032e2a68b10814f128c05340c5997237e2053d0e71d91028e0b98e2a80ff104462880f9011e01fc211842d1d6a3a9c81583111d4a5a84a5392fd0c523d6a03fc05b000241747399299246a0bbc75392fd2a663a92031c6b51d85011e193850f21dd00760b58da8801b13f427d8ec318ae3afa003c4eb0ff900060238cf30202314403381051d4e000475f800d1c5607bc2ef800709f600745df80eb01a201fc752806305960ba497e866104da1d943b58eb50f720efc10e8df9067a411203fc06703de177c27d8fe3219e1ee43b4821d068a1982031c04719e604046288067020a3a9c0008ebf001a38ac0f785df09f6007437286e10dce03ac069825b059233941de8df91d6a023c810404780023afc0068e2b03de177c27d8bbf01d6011c294883b0f72085c0318d61001a38ac00380d1037206f420d404789d6011c75b406380023afc0068e2b0bbe13ec5df80eb008a070406e8eb7008e515c0524047800e03542728062801b000475f801d01aa03440698955021633cc753800d1ac2011c3d1807f05960b3c1138ea51bf207d412d82c9037e044c888407f808e1dd406880d301aa2554679810718a2001c8c987571d6e018e96b8eba808f034406980d512aa33cc0838ccf18a1003606880d301aa2554679810718a200f4085800700023afc00e86e10dce2efc066811f0cca37e40fa800d008e094466f844700c6529c13c82730c2a18a41658eb709d6464c40d846880c70074023825101a2034c06a895519e602340838c51007a042c75380011d7e13ec5df8ea32d421d9c1888313061a1dcc75a8ec31d4a0ef4164868d05961d5c75d404781a2034c06a895519e602340838c51007a042c75380011d7e13ec5df92fd1ce63a8cb5082d50ece0c4c18687731d863a943ab8d58801b042c75380d101a603544aa8cf3020e31445df805d00be4bf47398eb71d460b5484b9192800f00042c191e1000e06e40008ebf09f600740688129220a06bc75a83c303f63a940068cf3020204140818c511d4e38ac7f185df08261ee48ff400d803a001c0dc91051d6a04a406881af07863a940008ebf03f613ec075800d1d4e04246288067199e5942006c01d000e06e409480d1035e0f0c7528091220a3ad45e780011d7e07ec0758335059e003462881071c56177c0239682801b000475f84fb003a1b9437086e7177e03ac03b8067007a5a8481f875b25fa3aec275917f1d6d001e0008ebf09f62efc075800719e6018c715810702163144753800d0bb63af403f816b1b52028caae80a71bf1028e01e8067011a1e8c3d287690eee032c75183370145029e0858ea7020e31445df8227113901fe0008ebf003a07d40fc81fb1bf236a475a838b247900360318e2b0216041c0038cf300023afc03f80c5001a325475c80f11d7501fe0758bbf00023afc27d800719e6018c715810718a2042c753814901ba3adc00e85c300fe36a45e28eb50622029a0a4c03d10ae21543b487731d460d040514063800e33cc0008ebf09f600745df80eb0bbe07bc0318eb5178a36a406e8eb700fe170c40187bb042d01fe0008ebf01aa15542a7807f1d71037627594572279018e0008ebf03de177c0038cf301d6085c023c0011d7e07bc2ef808d09f62efc07587b30f7620f4294873b09ca3b0c75d868d179e0034415806d1d71001e0008ebf09f600745df80eb020204140818c511d4e38ac03385df000e2f1475a843b08260c448ba87b309da04b48d08992800f000475f81031c56177c0828ea7020231445df80eb01aa36a43eb87b70f661da4557958f03363ae43628eb72306193c7614001803a2efc07582771c5609ec0008eb7008e3144ac780430eca1d9c3b5879f0ee61ee40038df900c644f482d821719e617540828fd51d4e160c20981991d6a04640b24063a16a018c679801d00023adc023849318a2563c3b288110b0633d475d84570ab2486a003c0011d6e011c628958f0eca2044003801d01a204a40d8924d053d018e0008eb704ee011c628958f0eca20440038e2b003a03440de81491bf23aec09481b10b0633d2023c007000209dc715801d01a204046798047037a07046fc8d61025206c40bc921a808f000475b810119e6001c00e82771c5609ec89e87710f3e011c5e29105216a36a406e8df8808f04240038277177e021c023400780023adc00e82771c5609ec5df80eb0372001c6fc8063021204047538cf3009213ac89e87770f721b1476183551d6a10ec2098311130e086c5cc87930bca13e475e84b71d71018e0038df90372000475b801d04ee38ac13d8bbf01d63144ac7804322f61d943b5905b19e61e7c3dc8105042e)))) (q (q (ReplayFast.packedGroup 6 0x484074416581da33cc2678d970139057e0768cf3099e02740dc8d96813b314407c809c82430c2c027950700720b2c15d823f22463a9415983fd024102f62ee844708a2115c75b8eb90936153405e40ed81da079471540ed801a35840768df9037e011a076c4cf02ca065c75f859b18a23af40af8eb909461434076800d1ac2011c0dc81c5085e3eec10e8da882bf133c0b281971d7e314422b82e702bd05960f982c91d6e142c75e800d1ac2011c27581bf1bf2059c6d48165258e3afa0b2c0f309f6153c0b242c9800258520f9cebd1d72127c0f9429f934e3f344d241f39d723af40068d61008e03cc0dc81bf038a37e40b38da9043a416475f85db03e508762ea81f31d7e166c9268035172d07ce2a884f9155e20d4421852907fe15aa0f2c00d1ac2066e0e08046832f3144076809d9d7a3aec0068d6118a200fc255807d0eca1dac40e8847014a027475b89a505de3ae2052c5db1d76142c75c854d0acd02760068ff325ad011e14f819700c2079462880471d4e0274a53839f05960c3204ec0471d4e0794628829f032e01840068d61014a044c6fc81111b5218a404e889d05960b3c5cd409d98a2018404b849724b612ac2278ebd092248f429d8c58808f079414f809d0596011c24b925b089e434c246404783ca02741658c51053e065c030800d1ac202940898df9012e04446d4800b021e03cc0228001043a3b2427287691d76114453c89b9049e3afc75284fb033638ac023918b1d863ad40fd838483cb0a7c0cb800122063b020cbcec1032e0a7c0008fac832f07cc168809d98a200346b080a5022236a40898df9053e027444e849724b612ac2278ebd0922123491e816b0e12434c8638d0907b20792052c00d1ac201140528ebd032e0ad41648c510f163b22186c2cf21463a92168c2cb013a00040f9927505a10b2614f80012c2a0b22177cff31f490b2614f80a51d7a065c15a800d1ac2011475c81330f121e443cf884905923afc2a685db0acd0b26228800d1ac226e4aa98df90b06265486b8e2a856b127c1738eb8832f03cc0068d61008a3aec2729324814b03cc0068d61008a029462881971d7642bc92f4197814a314414f80f3001a3584022809d04ee3ae43c58b60814b03cc0068d6102fe38ac0b78da9056a3ae427c82c91d7602940228840814b026c07985d50bbe3afc2868c771bf2148c034800d1ac2011400080a50f26065c1858ecd1d690b2627284ac856b0a7c0bf8e2b02de36a40f5800d1ac244e475f82770bbe3aec2728828853f00346b080451d6e45ec89e8c510eea1e3415a84a51d7a0a7c09942b59d6e00340038d60853f00346b0811117c1001e89e87750f1a03cc92b8017000d057e04d8ec91f4a26e42c1815f1bf109de2578fbe84db113c29d85590dd107ce6288e731d4e4bf4a3c419b801a35840e085df03350596046800d1ac2000408881f92076534418587950c961dcc60b8e2a82bf00346b081bf02261d943b3879f0ee606640068d61037e00040fa81f31d7e3ad428689a112b609b20a4cfa51d71048619383331d4e3ad407d8588823f2694a1c9256823b36a406ec111077103162a6855517c23af2051c00d1ac2083410182091b5238ac6fc81bb0fad017e04984f709c23ea2006c0a301ba017c0628eb9001a36a490d815f0be608347fe400d823a314400680c51d72017c75b827709fa197c761411d801a031475c811f018a3ae405180dd02e617cc2889156801b05140628eb900be0374051800d023a31442a086df0dce17cc288845b023f12e4760411d81ba01dc0c6400d80be3adc09f800102ca05cc628800d023d031602f8eb701ba3af409f80a30baa126c2a08121018a36a42a89541108620741348aaf132e32e475f8b671d750316051805f01ba486c75b8ebd093604fc2ea800102be4d7c7158df902c2314402180f500fa1dac3dc8cc5023d017e02f813f0002031401a84511d7646fc67984e5001a047462840c59d72047462880dd1d7a127c14f80c519e5047675c80dd1d7a127c3c2811b962212fc760405f81ba3af4227811b18a212cc0b08da90292017c588411b853e33cc08d844f001a139475d850b0a71003606e8ebd09563b243b7883d0ed61ee4076813f0146175429484fb09fa13dc75f8ec31d76493404d8b651bf23a9c662800d1c55046e08d829f19e5046e22783e1023636a408e8df903e2043c06e8ebd014617540a4814d207a3f2c3db876b198a38ac0b98c5109563b2214fc001027e195213bc13f014617540b2958f216622a20cdc0ed1d92066c3b58ebf0f7225b2136cea5196e3a9a12dc1f104d21e7c415903324b20c2c1f5836d075a101475a42278966450a10ecec901da45e210dc7b3067208720f0c81d04d211fc00b814c833703f476487670ed61dcc3dc925f198a13ba0b2c00109d6047e32a8cf28147037475e80a300be047c58a41498a9e052208fc1651d72047c22780dd1d7a028c2ed8149a2823afa08fc19b18a2037475e80a302ca3ae475b921b0292563c3b7883d1846047a0cdc0a30002196a02fc001094a12ac75b8c5100be02220b2c0dd1d7a127c0518b110a9a154475f8da9028204e409f815f041a456471585e5133e172490d85310f7a28b45e385d10a2a48aa051c0dd1d7a3b040b28eb72436066c75c84c50f0a028a0cdc4b918a2563c3b7883d0292) (ReplayFast.packedGroup 6 0x3af4101817f18a2496c01f807d00fe096c3b2400b801a3584000800b03de079407e85df19e6029475b91bf0372085c3db903d009a3ae400e811c809b002c2ef80fd03ca33cc0528eb7000246fc0dc805b0162013404a85b3042200140068d61089e11e48f2839b00c636a4420803f243d018e0db812313aa1c3c8ce9042803b3ae4031925b093e0072031c0051d7611343b4882101fa00346b083a100c642b462840a5809a0794679800b0bbe001475d8759243d013600585df01fa001475d8501001a358424b80a51d6e013422584e1139d029605283e11d71029624b81e519e6002c0f780051d76000422680a51d6e03cc75e854d0742208c3dc8117146102960028ebb089a002c2ef80fd0a0213843ac852918a220e403188210741028e273882880c70314005401d82de3af2005c0051d7613dc00e8ebf00c603a476180a51d6a07b400e8ebd1d7e001475d8093001a3584000800b18a200fc07a917102361dac5e787b91b621794051400b81d23b0c0528eb5003a3afc108800d000203f4005811f179e04846d8400b9d7e001475d8069001601b46d48eb9044e3adc270810e824308340c4411f814a3ad400e8ebd00020794679804f023e06e4057411f83da001475d809310561ecc51840e981d20794679411b80ce046a074c01d1d7e018c0528eb5063e07b40028ebb012600346b080e918a2019c01f80f5023740448b840e981d23adc0528eb5063e007475e8ebf044e3ae403681ed000a3aec049800101fa179488e8117837246fa087c0051d76112c0068d61009a119c409881910221e3c26881330b0606e40dd935f1bf103a600e800d28b9029600e8ebd1d7e001475d800d1ac200040f285e519e602544a68ec3014a314401f8759095645c475b87650d8a016c3e88ea701624a1c5e882cb1d4a39cc1219060814b0794679801d1d7a3afc0028ebb001a35840528eb901d23adc2708121021d03a676084bf01d1043e270897a81d3079408740a5800202544a68ec3041e14440748325185d018e75e8497094a127c75b91431d71007675f801d014a018c0f2925b021f46646794063801a358475f811b18a200fc07a807d0eca1e7c13480051d76007475c84ff00da024c0f28cf3021e36a408881eb029620ac0318209041e37e475a83eb2201043e75f810f03ca33cc02d8095014a2c4400e8eb9000a3aec27f844d001a358408d8c51007e03d403e8765103a120437f806d0aba024c0008bf9041a018c0f4827b03da37e475a8123247a25341c98ec308aa18e401c823f0e9a045408b86db0a5d018e04a80051d7613fc226881d090201b4049800110560c2c074851500c5046e08780a500025772087c0051d76007475c84ff089a3adc08f810f0ece046c240806d0126563c07e8c5117de18dc18586b524323b0a08fceb7000a3aec00e8eb909fe00346b085d501fa13843ac852918a220dc41d87730f72305c6798d97037205bc3eb8da88237001475d801d1d7213fc40f88211072043c2ea80fd09c214a2087c0051d760276416809c814b03cc05280f31d6e001475d85d50eb231442608ec081e712ec76040a59d6e001475d8ec109823144ac78765102202761628cf4803b001475d91391d6e112c27b84e1003a12dc62883b72b1d0076288848d08b2003489c8546800b00346b0801d1c5600140cd8cf2800b007471580051d6e03f404e84f50a1614342878eb91d7e03cc76181ef0bbe085c0dc8d9718a21ac44ce409d821e0074715809d001a3584052811b1d723e947df92c70b0612dc6fc89c118a1046e087809d023631446cb950707b2047c2f4920c823f046c62895071b2e043c00e800d18ee0e6a08dc0a5021e0074715800d1ac2046c2ea8c77113e37e208dc0051d6e563c3b587b909f201b4087801d1c5603f404d800d1ac2000405180e90616046c1948df88237023c0f481bb07bd043e00e8e2b01fa000475f81ef0bbe03cc10b81b9015e009426f8005001a481a079c0051d6e02743db87692b1e314407987511d7103ce0028eb70f6e1da4ac78c5110423afc0628f5e814b001475b849709323efc75c401d813a007475c8fbf096a3b0200ec09d003a13e404e80ed000a3adc0528c512b1e1d94134876901f2019c00083b91d7e17ac63b838f1bf20c2c04781f1209503b60068d6102220072052c17f0139001604e800d1ac2029467982771d72011c07981c1037e38ac6fc817f18a2496c002876502d636a4557837d1d7d029604e857700024a6402d80af08a232d4032800d1ac20294628803f0372027413b8eb90136128407c807d0eca1d9c40e90170266043c00b8111022600e44418da91bf253cc31b820502ba1c745358c850e95029602d8001013a12f4044409d801a0bbc0768cf3013a013c00080af02923afc75e8eb90a9a02740068d61014a37e408981b9023e3adc15a811a813b052475f84cf013905262cb80bd801a150a052c0ed19e600040528ebf017a06e49268021015d02f675e80a51d7e14342cd92d71d6e00346b080bd1b52044492b8789103a266c0a440bd814a3afc0768cf3085e02f4a654121902e20e48af40bd81da33cc02780a51d7e166c0db81230412026ca8390cd127102960768cf31d7a133c0068d610bb602740af816503a238ac0f780bd01fa085c3db903d108a269c6d4820502460ad4052809b0002)) (q (ReplayFast.packedGroup 6 0x1e6c3ce8241202a209c87d8290812b18dc8b888f30eca09a404a86511e1657d46df40959b4e57d475640678c6e193c32b8c6d11e63aca02fc4970082058c31b8067184e07ac8fd8c63096231840f580690422125c32b848b189e179427e831d2b3a017c4a291a118ca3544618406782c6125c31b917111e61d943b3876904d22054033809d012a195c6d38eab1fde11b43618d54813b141cafa899d1b6502568b88767102a1d941348f011b6a45248bb406784d218dc24b88f300ce058c2ae84b1012a3ab46da837f03d63fbc8bb9047001e4d0a04ac269103a1abc31b953f2bea36dc04d845124a23662020c2110c6e157413a8e7d031a063c62e804101ea45c447987650002207432886571dea3bac8dd8507090254fc2a6899d088e3bb47788ee9013605045aa853d18b1013613a836d0dee0eac3888e7d18ba22548b28067008203d48b8880f0ed2105452b8a9b12ae07b4350934325c1011e00e86810cf618dc4618353097e12e40238ee91dd60baca838d06808f007434084bf001a15744ef401d801a230c005827506a63a2c779916507560db400e804d14ae018c6de809502ee011c6b7409584ea3bcc03182110aba061c03fc13f13d5018e1c1816d1899011e13282110aba4cfc0a28111112e061c3ca8077202e018c03f8047153501fe31b86f500fe1a84566407f8e623e8c43d87cf09fa03f48c082aa80c7070c099404d86a6230c7798e3f02d236f41d5800b001a09d47459165003a18dc1b6817d18d61074404888d0e221bd40ba8d6f0222053c3cd9015051a3ac41bf8eff03ee40f40348acd0ab6255c07c9342803b007420e8809111a1c443798b40803b0db400e8b411de631ac0bb8d6f02da36f444b8795202e044413a8e8b0de6011c8dc95071a25011e3508131038647da00ecef304ea3a2c02080f5003636f40f5801d06fe4a7c77f8ed301220c5c54d8b410d421bcc4cc86b30956046a00ec077189a3ac454484630de61d7200dc36d07060e0475893ff1dfd00364618353001a3bcc77785770d010036461800b0e262254407800d22ca10741a983ab06da006c3408f0f02f605c40c18d6f1b7a31ac44b80f5207a1edc563940d0386178c3eb401b892e1c4c44a880f083a1de40f688910ebe222c3ed8ac7281a1b242f184fd063e0074901895301fa006a00ec0fd1242248c00dc787223a20f47db8528801b230c13a83531d8a15dc743400b86a609d452282371d8a3d4456c933f0016291400d8a9f14b6175424b8b0d12be258c006401b948a0d4c73e83ab003616ac30c8b38803723e4500400d8e623e549d18f85101e1f3c3f1831709fa306c15682df01f207b41ef809f0235002e1a98275148a08dc73e8ec507563d44006800b1685003630c8bd88017291411b8ad9267e1cc47e18b0d101e1f3c3f18a5b153e2cfc60d82ad05be084c8bd400589b20a04a0d40018016000400283e11d6d00160058497001a358400d8c51007e00140788eba8017001475d800b1d6e006c628958f0eb21d943b385d51022027467a85b71d7d002e00d8c510002002c715844f091a4f9407384f50a223b0c75f801d1d7a12ac2ed80630d8a08b48418ea6803b0004227801d091a4f940058e2b01da05ac00085111d7e3b0c27a8da9009a011c617404d83f2006c62880f91d86019c0028ebb012600346b08ea5070a0c643b4877f215a20b42de852109a9011e00085111d7e36a40fc801b18a203e476180e501ce019c0058e2b000a3aec049800d1ac2011c3b2876904d21e7c9a18c1d1d6a0db42159065080a488c6fc40478002144475f8da903f2006c62880f9001a358401f8067001638ac85680471d6a0c7c29090d3002a0b2c6b18cf2808f039c8c2401d80023b0400d8c51200e2c443298649095609b475e401b80020b2400d800d0a91006e005817f1c5500060238001001638ac00681ff00364b0c2a1401b9d72011c75e8001001638ac00d816718a2128c0068d61007e03e403e87650ece1dcc408801d1d6e055c026800b1c5600040ff8eb9000a3aec0068d6122d213946fc954d1f65018e0058e2b000a3aec0068d61007e03e43ac807d1d6e1dbc41e852909ca01366718cf2808f002c715816b0001006e0058e2b000205ac00d8c51037201340238cf300b6007475b404d8036314475c8ebd094602f40008127001a358401f81b9001638ac0028ebb1d7211340368093008e33cc04a81d11bf2044c07c801d00fa3adc3b284530e9a08fc01c401b801638ac0b380019d72002c7158da9009a00042a8817f1d79000600d80051d763ae422684ff00c6001475d8eb91b52006c03f8997092e113427f804d001a3584088806d01260004acf8cb92b220db46fc8eb520ae39cc02584d3105e1d4c12190651d4901fe0028ebb089a13fc6ae40639a8e1e52026cc510036496c0068d61007e001475d8eb9089a13fc07c83b700f90076002810a803736a40068d610222001475d8eb9089a01b40058e2b0126000427284e119e63adc02d8ce3253222e40dc8df903e2007407c80ff18a23a9c0bf82e505e63af47528e730aa23f3c121801a803b07c40068d6102223ae40058e2b000a3aec00e8795207a1e848b981990616162c75f820312aa1454761831306323a9c1728ea4803b07c40068d610222001475d8eb909fe01b40058e2b012653441dc85511d7e) (q (ReplayFast.packedGroup 6 0x9e2098cb3f0c2a04c40998b3d0e122284063413396762cfcace939282632cfc093d40b23f1048e23e8b2a82431a745eb411f81ce137a08ec7310ff640e4a6f92050b7e092c45b411b80e21e0a08bcc5d0e4631aa08ac4b12435044e35893e8821711cc085410f8516486c7fe410d868a576a085c6751c6103f6339892481eb1cc4407841d0422394a079c1ad015903c6a6e90f281db2424914933a81d3155463440c5a9b218ba05ece1104463932058c3cd07b5029678c8f15094631ba04fd4e91d2902768d98c6e812b0a8c1a44077aad2291a03acb530aa501c6302815304de09c4ada84dd0071019e2de852d27d606542c64063850a000202fc0610aea11e2026c6f310b2190a025c8dd104901060558304803b31ec1528ef4803754bc63d401787ca4fb2006c4b1200d002e1a9827500360104005800d008e39f41d5836d1d8a125c7458f510d3a4e4c00b861f1d023e5c7118869096212fc37a84fd0f9e3a0c6228a51090603e41548825104e0c7480a876f141d005e023869d002e18047cc861b0dea21a43e787e314a20aa412287c2802f39f41d5836d1d161a7400e86d30dea186c43488630f9e21dcad480170095007673e83ab06da3a2c34e87111332224400e80170f9a012e1568a50808f0d0c1a08a4a8083006c006869d001609d41a98a33008e010473e8f511d160eac1b6804b11763a1c369860103063e5c4cc80171889012e21b8a98808f09d4005800d0d3a006c5199393008e0eac5478a9d068a3b1447c861913d22a5c2d589e0808f09d400d8a3306a639f4020c345151d006e8b2801b06860d14519401b8036010c006401b80be002c006869d22ca006c519804b144e473200dc05f00161bd41a9800d00c6006c34e89990d5e459413a8267009a39dc777867b075605dc0208c4b2b3a195c023404d801a099c00586f50e22225440791650ac2013483440638aee017e005800d0d3a1bd44cc86af06a61a0473085630a4a39dc2b9959c809b002c37a916514660d14006869d133213f4357890f04ea0d4c18f804d0d02398477985630a4e0eac73b836d00c605ec0c08dbd1ade09f471f404da2ca28cc1a2800d0d3a002c37a8999063e1c4444a880f09fa2234ace857d092e459499f83dd14660d14486890f04ea567434e841d042203f4ab985f3107a16cc294893f2a2a51fc5c78d2d2ad20f9c546404b84ea459424b869d04ce0d0c47288e100861bd438889992846225427e831f101e306c07e957303da20f4294893f03724472023c04711262a2ca4f88891f1242542d991f4808f28cc1a2869d0e1215f4023807720de4fa444886af0f9a182ca2d82aa808f28cc486890f098a11843848263068a18dc24b869d20de4fa44458891112a1abc27e86b910c61f34407860b2212422c33885ff04fe0aac07c95670eca1f4440e882b056e12041f48ed11dd601c477b404186da1a74513804700821312023c49708f601342b0804394a2099c54a404188c22af200dc00b0e222254407800d0d3a2664357888d092e4cfc13a8353008219ec7a88ef31ade006c1d540418d3a266427e86af267e09d431b801d00820eac4498ef3238a01d4a3a85612b3901063888895101e1a744cc86af111a125c0208ef31ade006e025801b02fa060c0b68e3f1e1e36f42f280fd0085006e6b78ef306da31ac07c956700361d946de804704d239dc44b81811c7d01061b691650c6e1c44445869d133222340208067012a027402f8f11030d017e34e805e813b13f424b809d02e2471204ec6af28ea319c1c180f914fa3aba04ac47b0e121c4444a880f1116218c34e89990d5e09d42ae8561008e1314ace8461221217ec3388383031e08bc1dd406786da18dc3888895101e125c033855d008e02542588548812b0db46318eeb01f20e0c4798eac80cf125c026805f8afa567471b91cc809b18dc6338f0501f2195c4798eae808f45942ae938f030d0106357869d097e130425c80411ad63bac8ae804b02fa05b42b08e3b23a236d4021c841038621fa020c0411dd23c0c0b685511b65010630b8667103e208c80b8fcb0082011c0b68eef00863592023cdb91a8a010e2a58881022a04d2020c5511ada51d444b817d1c790076388888b10c639f4745861f1f320eac300836d002e31140c184b902da3a1c00cce830aa2369200bc63709fa03e44ce958f1d061d9432b902f194239c2006c00b04ea0d4c461800d003a1a0400b801907560db40208e1f02ea05a40be8d5b1b4a311402186f50ac215443888e83112a12c4407841d23562ed2021c03f092e567c7e5876b01f201f2020c00b002e230c8b2904108390066461827506a639f48b2841d1012223438886f51659005e00e8681092e19ec31b800d1186002c13a8353008e013402083ab00be311402191710eca1d9c40e902f102a005c6d2838302c60e047388d5b1cfe0c6c148801923463a0425888831d05005e24b91710ece20543b2826922ee57d400b8e83096211ac7404043808600fc7408d5b0962058c741810d1b49017e02f826514ad017e24b8041042218dc2ae805f030e0e0c1c0809501ea45c4479876b1d521ee40f6827500cd025613a8c4f18be09040f6831b05221f1c3dc8067946206e44f5405f80be03ac07780f52566303202fc4970082058c31b805f00ce02546138c6d18c61944afa8551189e) (ReplayFast.packedGroup 6 0x426c407901d174d0666a0a87a9032b06640ca81970baa2ef20ccc1970b5e17545ee92890dda378c4f189d1168a2dc45ea86191779065e2d78fc0832b064c2d79525032a3b1c427888d0fce042c5a241959f822f520c9c5af286a378c45588ad109a223476387e703262f54a928bdc832716bc6f187a91645063e30280291f26591c485417b8e0a3fda0b8c607147105ae1f6942082cb16cc65940cf8b5214b42de930d1156218c42680cf214d057e399905129c9046ead9811a80830f6402041598dee4c020abd10b22a9052e2398f7682930f640da4131840e0efa093c6a123b504663088c9a8227182c34140fb8e8e3dba07ac3e30fd503ce378813480e30d1407a4057802e048c02b8b3d0eda01c202bc0170246015c59d876d002e2cfc02680ac80af18dc02b88af02461aac00b83d50c0a03cc59f80fb074a0564358928307ba10fa07dc0f3167e005c31b92e714aa2b9c14283a9000103ce02b88912719015e02b8b3f009a2b9c0388b3d01e62bdc3b08a5481e7015c59f8071167a005c02680ad16762b9c37b8867024642f401586af14aa0a149c6944911121b643f6837107ba1322038c017167e01340568b3b0c0a2b9c09186ab12a2527c44587f501e6154c3c1815300e244fc6758a1081e72bdc00b80ad167618d4573404d967e005c09180f3167a049c0268b3a81e7005c09186370de6044c0798b3a80af005c3b68122802f046457386fd00ae2bdc6619031160e052459e81230596252c07d8f7f055e5624357801728fe21cc2f6411980ae40c407d8af702964eb458381230d562c8434f8149167a04c4a4c86d106ba1b5408c8d77200504c602b903115ee052c9d68b0716421a7c0a48b3d02460abc52a9589068a043435786cb27d904662678149167a1c2402b8af702964eb44fd860b160e048c374852b02321abc01482af026214c459941318326164c902411980ae40c457b814b13f6052459e811901ce039426d86bd081606cc59981931c2904662988bea80af052c9d68149167a182c590869f02460f448ea8153058244ec3578131071a2cfc382805706c24e849c88bea80af052459e860b024647543578b0716421a7c0a593ad02620e3459f815307a21aac4a88ae7141204641b48f89150e2cec02b867308be4672098cb0707ca04c4573414b9642052c4ed414f880238ca0a6c6ab23e5052e0918951098d0466511936881f72c1c3fa880720d2295200bd36911561fd480f81f51efe22b43f783e5002e54aca34837301f644b408c83150faa170481e814c82932c1c09182cb12961be40a58b3f20de222c44488950fea3e243f6880f02922b9c9b491f50d5e1aec2d9814f15ee531c8458f7f2a5607bc07d8314829f048c35582c1217a2dfc8ea8b3b0d161b8c44991ef181d052e583814915ce26f4456886b02962c543d48b3b13de29520a5c8ad10d61ac4595870314a905265838a5525aa04c609183dd1c6640c2091c14f167a048c3028b3b153210e452a4123829e2cf40918b1502622cfc54c8a5508721ea459d412382462c1c0a78b3d02622cfc54c86f90d6225cc0a4900f07ba40c4573887906c20bec435827f051e2caa091ca55029e048c58a814b02ae4a7c0af911f195a4824418415f82ae09fc0a78b3d15320d040988b3f1eba2cecace8a4282af04c459f814b029e2cf40ab8ae70e4e3d747f88001098212d4ace827525fa2f0c1a441578296053c0318b3c824704c459f83a902be055cace90fd0d52053c091815924c9048e000815f02ae5674354814f092e15a488690fd167a048c85d415f892e053c59e8131167e09d480286a91eca3d5c0af8faf029600041428ae718821c9a0afc131167e0ea424b814f04ea40147b28a9906822cf40988b3f12a2057c4478ae682bf1c1c3938ff10c52377c91d4157892e053c54c834102622cfc0b28e8b02be19f40ab926482cb125c0a78131167e052c0b587270cfa1aa42b4910d2bbe05920b5c497029e2cf4573911f050a05ac73d95df0ad219f20b5c497029e57a433e86a90c6644340b2d23f188d057e54c8341029e2cf40988b3f1ce20a145738157874a39f20a7c131167e055c0af814f02d62c520a7c15f02ae2acc0988b3f06a6567413a8165197a12ac0a7416b8cee059655983532b3a09d4745415f82622cfc3398e3108e604c459f86730e0a25443548e590c16031487e8e311b06470ca2088e3050637545f541578262514c59f414f94aa2a6459d959d055a1f2c43194631641052e09883a9167d05261f28972826b1c4444588910fb61d7c099cf79059a403a098c131167a1bcc54c86b126022952098ca9902662cec0988ae7015a1bdc58383e5284504c6099870d15322cec3528131001504ce54c86a102661bc409a87090d5215a4675826114aa0d0484792e104fe24c209acae702661bc454c86a10ad2098452a949f06824b8444586af0fb60b6442e4133964211cc50341278b8e049c09989fa824f01ec138826f20de22247c48951024e32ac6ce85b317724cb435794c481e71c444448f89111a1bac59e930d0b66171c949826f04e204cc4fd8cab01e62c82099d0731641044e386804d967e2cac37a8711111a2c8435186eb02620134079d5151665013616580f315ee10444a5894f009a04cc59e404d8bfa4e4c1f781130d620a8402641338a6218546c480c72752))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec67e4075823a02fc6468003011a1a3403a87070e0a101c4ae93071efa048415981b7016d048608e8003011e023466c8cdb0e76334a03ac68d00e902de095812880eb047405f8c8d00063e9426f9115006a04840db94d5025201d405b89928257017c046873b1a6e15546644129811a34a46928cc10aaa26fc2db89ba8243047405f8003011e023466c8cdb0e76334c1bc8cd0823b32342e440bf817e024c046800301220b0468040bf858232340018ccd033e048405f81310d160472090c08d01220e9c67d411da22a4484383946e817f10d40158b7f0d120ae205bc3e315ed017e4c683e31305000e16580b7017e0304061808f0126024402f800300ea264c4d889c915ee1a7c2d49205023a1fe436791d280eb023c04980910241000e1ec8003015202ac03a8056822716f44df40758116023c04891fd0d560b04372836918aa0f24095894d1bd2177c701405f80be22fc499808f0122148c4c092050ff622cc3a189a880bf000c05588bf231a264c045808f01222bdc90283e30ff622cc4bf895d09ba182c02f8d931b3a16cc6bf883f12ed017e355808f01220afc1618dff29f64782001d20f0e66017c00181a1034a02a405581130d221a5c15f8db11955000e02f81d103aa0b2c0dc808f0126024403a81b7000604862918989130226ac7f29204800702dc00180bf0182030c0478093132626c44e48af70d3e16a408e8bf717ea21045f9407580be483c39980ab0346044c0a9405f80ea483c63b81d103aa02ac02f859d1956094c38387190e2e48f40c4405fa41e01d4174822503aa02ac11382e90e66022c02f895d0e0a182c670917f1b85017e31b89491f8a150c228805e80eb483c63b873303aa02ac045808f01220adc03a8129132626c409089cd15ee1bb490287fb0e6216a40a485431392151c2ba9125195501d605480ab117e067c0d182c1185201d411381131cf104a6045920f18ee1ccc0e881d50156087409487330232137422881b709861c7c0c2421d8116483c15b8c770e6607440ea80a901560f6465a821d006e00d430884dd08ae3ffc0db82c90d1a0b3c8cc84290cfa1f0415a42cfa68e1c74a7542c9a10a021210ec08b241e31dc39980ab025304a4042821d1956431c26f421d8152087489181a109b60f147d3412983a202ac1ec82bf05ca0aec347803926de3e4409486e90e2a1c1c38287190e2e3df4ab78a5f14150ade05582250ad243f415f84510e3a28e215ac42714990ace67c8d410c7a34ca155c08d0122049a152c9130dfa52b2150c97d12ce50a4478428f8fee1f7c093427b824e516460d40fb84f603ec4b1428d8aea018a13dc27b050715e4031427b93a6148c4db42658ca252ba12ac6150e1a02b4449826504f60a3c1ec88d902924f2ca9a912505060ecc146861504ca02b4147889307b223640a493cb224a54d4141827b0d4611843aa86ab27f22bdc388888b112a218c3fa880f0c3e098412a8bb723922dea12ac27b0c2a099438680ad051e224c1ec88d902924f2c892953505060ecc9fc87111116218c95b85fb04aa272a147c24304ca277413d82650c2a147c55f428d8b5a159213dc24304f609948748aba850709f465a8d85086909f616086ab120e2b145ef869482931b8c29a85310a66089c2108149007109ee44980ad04ef1c340a6426591260994056826d8c2a09a6386800a84cb0f6446c84c684c7448c12dc3d90606427c655424b8d56002a121c243018e0b2c30a82748487090c37886a521be47da121c6f10e22225440786a523ee517c02b41cd87a614c429b81a7039a0fc44ea42418132026c06c80db135908fead986ad233a4b6401c423b844e09e211bce51060108b68528308844f00dc10ec6ab0c260872111c099040d087615f8206842f00e44ea958084134e9c13c42078d26305434b4205812a006a030c06100a613120fcc5fd15a901562a48055177507ce12691348387070c8a041f18cf2482a0f2d3b5223e0c020e1c511229e19dc7de417387da01ba021c0431659051643890071791018e1d481f10e8e1cb47f880630d620514574867915be291c292805702e64c34457875f10b6520c54541739fe2079457141459fe2018c52380631fe207c457181e51815018e3a3872d03f219e40f887290dde1b743708d811fe21ac403181e5261a22ac45688af0fea1fbc435875f040a070c0b98a57040e0a14a2486450db207cc3558af907da0ec41bb82af028a154434b86932b4e179a0b9c1f103ca4c34457875f0d621d1c39486df0d3a19046f986c908f6118419a84c5088a05cc2a24205a61a22bc3af86b1079e0f541038c0b040a2922103ca5710b62a6a0f2c5b30b72079402b406394a2018c59641f983e21d1c39486e11b023fc40fc8525038b37bc02b40638872018c0e28a94840b17f4376835f246e22ac4318881214e14b4230921b14a507e6526806f00c60f741f68f7d21c22bc20f9d13b23aa446c8e741f19bde360459281e98a46015a0f2c23b0e8e17d20e2c3d5038732b488f843c814b02942ab41bb8dda295a0dac531240e32d42d241b3868a286a0cdca4d06822ab20ccca3b068629ba0caca751481064e2918199032a16bc2dc94150326066c0d9883f1156426c9fa8bda83674fd483b8b6e833750540c98195075a16e437d819b0e821d0c5a48c991751066e2d788ab1166) (ReplayFast.packedGroup 6 0x49b42188d78811f0cac04c89a12a850236383942e811756aca27400f8aaa2c42001c003001e222c049400f801e024c001400f811a023c4448f890582003c00189430dea022c1ee83e51c66249a047c7f5001e023c0489205125902363ed800f011a0244093890e816f046c3be400f8006003c049c7110de2000a045c73f25de1abcac4895c80bf0b040c7400f9266222c3ed808d0122239402f800f121d017ea4180570a4624f2007c6a106820b72001c05f001e243c001808b01260844109890117e2258a049c34300064f6c047808d01221eb43ed81c90e5e0b72045c003011e0234048833f0116024c16e872f03921ebc406908c8117000c109805712c61d14045826104ce15fc16d895703e20302049c7df10164232045c33f011a024416b87df1016022c14489268117000c0078963011a024409387e10f5e472c03acf870245000e00188c4801f01d402b80bf128e022c02f85ab12c603ec04780910126214c42887fb1162481406183d1016e16f49318f8723ea003a049c08f012616544a140c39caa258a05bc3d11305022e001807511b602fc00188d7016e214404540b7811e024c2ca88d48117258c35587450ff247640454075817e258c00180fb011e024c04885d5016e233c46b811d0b2216dc03a885311921fec045836105b60b048e788ef018502de05f808f012602dc8e587ab109616444a340b781f602da05fc12101f602dc05f4121811e024405f812123961eac3f992050f6216bc29181291302046c4da41298dda4b12090c0bf0006148c468411d80061cd41e8805f023a233404588d50ff643c208ec96301f6023c04891cb0f563e243f992051306419c9e68409001d02fe07d89330d56258c00180bf07a2046c9b689b1139a1a8c46d85b10dda023c049808d110a1cc441987b109e6271c0e540bf817e24b2089c5b1215502fe0478091240a1fec459897f12ba1fd440383e312c602fca3380c19276148449e40bfa0d22402045c00301f6023c04888cd240a233a02fc0fb126500162b78cd48007258c07d8c1f00ae001402f8003128e249c03ac3e5011e024c2c8906d2a21000e0018075058e0d84383808b017e308401a8c2a817f02fc02d93de817f000c05f805f0b9201d41e98093011a078c1e083a71a36347c68a868d0e76348a05fc00300ea0b1c1b08707011622640a1813a80eb000c02f83a706c20f4c1e58093011a024476c8cfb0b9e074476e809116a2044c4e4405f8006022c0e64005816e264a001c9330006001449683a7011e024c0488e0b1db24dc41f18f16800700140018093011a0244203805f00ea24544b383e51dc2349c1a18ef90642427203ac00300be023c04892050ff622cc03a89770e8625c203ac08f012248143fd88b30fee1f7c155891f279a246a02fc08f12fa264c4b590630ff622cc5bb898c800b023c00285b300be01d44be896b20c6422441f4075800600142d9805f017e01d415040bf811e0244152891480bf00142d98003126602fc047809100be2bdc90287f514da240202fc00300be3e6c002850d023a201c45580c129c61d0c47d40c191e20304a0e411d811a02443ed812681830f743e490b680bf24cc0028c77011e024402f80c1080e259c1f28dfe8183023c04883a71bf9017e2d9808f012252b41f186f90dfa1bec6ff8407041e102c1978dfd1bee0e048988d90800b0244002805f018225f4061840712ce0f9477140c3874e3b72060c05f0122023c06086fb295a24ca060c98d0006017c05f807587c601d205fc08f0122245c48a94ad0df6246a05bc523131101d60478091076a1fdc3ef808d024d003e4b583e312cd001600780030d1a3e6c347800500ea02dc05f801112ba4c1c7b640bfa76e257490b8f6c816f075c34387390e3a1c7c05f407580061a34002808d1a821b141a98d1080231c149894005800a01d43438003001e0d4c0018011011a02dc2ef86c519ba344c0e98c96816f02342ed86c51a1d0016347868700061a3400781d703a21ce400888f70bbe02dc05f871f000902fea8394ca816f1c747374075801e000c008868700ea1a3404685db0bbe34fc67381d30e721c746a140758006004434786870d1a075c0e8873911ee177c73785db0e3a39aa007c00f0d1a003c001808f011a1a1c347805f19b2386c47b86c51c09017e00180110bbe148c48c8989011a024413d400f8006023c04680911c0601d402f8e010bb6003a03ac0030022333404780910bbe37a416d81da80bf023c04887211bf90046047808d0122003e4c98af7123e0a3c9024003816e000c03a8cd7011a024c0488d01017e003c69382fd1905003e0498075011a000c0078d3b023a1cec69c400f800602340498075017e335c8008d27016e32340db8cc7023a34e402f85551a5e003c04680930122231c680400f811a024c008800f0182030c31b866319ee0dbc2198290816f323405f800300ea0474046809301ce335c0db8cc71a724dbc69380b70a2604c469740b78126023469c873b1a7501d608e80bf191a000c046807501ce0394287850b081602dc09081b7249e322c34786e90e0e1c14094895d1efa04ac1594075823a02fc646800300ea02dc666808d0122400467e8091011a33340db8cbb1a063e9467f81318aaa017a05bc003199a02fc1ec80b7212642c205bc08d00060244682811d1a06)) (q (ReplayFast.packedGroup 6 0x22443af8bad0d4203445f4806717cd056654b8243166904ee141813b1671050e350869f158504ee6f789f900ae065c594412b972220145e9412786da224c58483e506da224c37b86eb0e222254446880f082a049c0d989e6824f0f941ca906915010046305817b00221ccc9da958681db129400740a1857653748584051a75e4df40e3400f9622049c4978571149a018c57f8127001e2c644978571068a1d1407e8b1700a22bc40b28b8e80a3049c4978745025601448ec89f51522028458740cba35a426c403400f801e18dc0658a4d01da121202fc3d100bd032e007812702564892007c00f0c6e049c09d841102860d0c37c86b1149a0d4c7c1815910b62fec601927710ea1c8c5fe8f8917fe032c39e41599f0a0d4c6024143828604ec52681270d62104431b812b068a4b541a983dd07ca0f8c5528aab0e0e0e9c3ec8ef5253e0cc47c94143801e2c5c52681f915210346358942a801f049c14180d115be003c5488a4d01db2bfc96a83dd1c664692068ca4d02862c5c39786b100de27bc60580ed07e621ac43c86c9068e175c27d84e90a5220d449b80d082870564007812715222bc40a189691bb105660b98a4c828704ac09383d126da4f541438a1480eb050c321400f80ea1ac400786f9024e2b7c578815915fe2c440b594350e16015a0b5c8af0ebe216c52641598686542a03ac12b024e4f5457f800f0d620b2c0938adf149a216c43a855b1f124c342ec8074828709fc17d400f949a1be414286b110b621e443a87ef10d63e24a248645261a1b64007837482571aac587812b024e148c03a412b82562bfc0a1873315be1aac3548a9114ee2c3c1a1933d24ce4c2458985b10b6623a44fa41438d562a44354813b149a2c5c095819b04ce2bc4a71880709e22c3a09dcaff02572c3c09380630a4615c402b409f813e3a62054c0a9015638cc1b0840123fa44ec0d188de824f2c6c0938b1720de222c84d8dd91636049c5d18b1b024e41bc44a880f162e222c84d813b02562bfc8d28f8d26b64fec83a84150d5e16cc5488211066a448c12d8b1282572c6c837888d0dd604aa09dc12702762c6c55f83610ae6002c16091fd07a2579c6858ff32436396c9dc413b824e479c005413187a6123a093cb1b024e41bc448875f11161f6c03d8261149a04b642d82cd0f85049e58d81271522019c58d86eb20de2234096813115fe0f544448f890d522c6458894350b9a015a098c411163641bc44a880f234a41a45264127949a2c6c56f949f024e22247c4888b0fea223458d86eb152204b4578863102d504b6015812b93ea0e54587412782b2527c357888b10ba1f6c1578c530f8503ee35486050e1a4a4c33f80fa8247001c6214121872e2cbc5608f58822f045c525411da09e395a08dc3d31571045e8de8adc81f7031485140f38d4247e2033c10b00ce01ec13080fb01e62bfc2908b0081f703ec5498521152103eead984170c0601ec985826f1f41019e20b948300f61c2483788891f12222c426888d0dd6045c43f86a1152a019c07d411780f6045c20b82191425045e3848f8e81f73e3c54b40eb8dd6217a074d06f112a203c5298345211638cc57a40dd84e201ea001c00307bd02ee00180ba80f3000c03c40d1800604b2061c003206d03060019026817f000c82540bda216079205cd00920aa150a051c5b900ad02665108f0881231a7ca7b408b9a5a26ca041d43d28662ac2034c11718cd01461e9936c80931a84109808a8013038c0ae4007a332348400380d101aa03ac08481071de60144041809102f2058404c80031c9a37240f580691e7e17946908049037202f43a78fbf0b063ce427b84e500121ed43bf833d26a90026416877309a20024814404983d6467c02491271e4d0246003808300a2041c7268109233234849368d7901460b4c8da87750f1a024462d8dc8812334846bc91b50eee1ee40b78f3f0bca28c40f78f4322863efc79384a5070d0146798800709f2041c72681091de603ac8cc808300a23cfc2f2849f149a02440b08dc90aa2004c0f581e10435024672685e51de634846bc80a305a646d43bb87b9068a02e2028c003000e020c27c806d020e39340848ef301d64664690816f02f237246bc81eb00a23d0c0518091237246d4208841306da1dc478e882b23d60c4c7a340a39de6348404cc2cb05aa352c8518e9680a307ac2ef80e8800f000c8cc8d210112415caee80511d2e3c9c6bc80071e8602647988505017e1dd43db80a31e7e05bc0bf8dc91b42393416981110aaa03bc47f91b5042a40ec77982cb08220c2c1a840a38892126c14f87a71b92059c7264099800e3d0c0448051004257748cc809901823c9c6bc8f3f1a42028c0b38dc9134e1e544169017183238440fe81b11f7e160c79c84e70896140426840a39e4e35e479f8d211c9a07bc2ee80a31e72481c7d24099811201446bc95dd004a46640bf82d301321232060c089004a030424640078112009400391411e61001e8cc95dd011200840128051000e35e47938d2103720b4c0df817f02ce080c7088f3f1b9206c492685831e72139c8a08f310936154486140c1837257748cc8099000e3cc205fc821207a269479f816f01ba3722003d5dd1e4e02240288d792332348424c8006813313d47938d210a163ce4930844b132244f2049c22d22a502468cc81791a42) (q (ReplayFast.packedGroup 6 0x5e07880df0022241400b813582960122078ca4b01be04d451a86f101e104d637b8a3301e301ec130813481bf004452b407fa0de22247c488910ebe25fc358900f146d0046375816520de2234008853100fd02b629885330dc61aac11181488023050c30a8011022202b412a88931cca23b42b783d902b2118466a86f1057e184c65280ab8d560c04078830680ff037c001401182da27ac0a183d920de222c43181650c2a1aac919807f0a8e150c2309383135e17ec0bc80111bb6060c0c08dad224a54d465a83d700721a5c348844f05ca0dec62694f914b100460b689eb00fe05e483781650a8e11840a1920f2706150c0b9888d0d461c3437580112a2a000c1ec86ab06da0b2c0af87f10156000408e8edf057e32ac2f4874a802327ac0bc906f1116218c0b2854708c226bc2fd854302860f643559233241e05cc3848d891cb21ba40af91c106ca02ac01c846f002105e630a870d21221a0203fc16d00fd05ce063816d82ca1a8c837888b10c6098430f846108ca003c4768e8f00ad05960b2814302da02b434e86ab048205240b98d89018e09849c98b2482e705b40a181650d5609040a4861502df0824063416d82ca41bc445814329064eb484d41658d3a05944f5826113c205b42988a1282db1a740b289eb04c241bc44588630c3e11844f085410ae64eb20b2c165028605ae3558241029229a20b2c277028505666a69304829f1b1477841438c2a2e4c136413b8b3e000a099d1e10005043e2b7853106b6043a091c1a7058222fcadd82310b460fea087c1b503b902de00787450afe32cc45e91470c1e043a044c28b098a003a041c6c5269101363558d4f1c660b040a7894d24e5012609980b700a6012413981112b66250482f80531282001c31480b902f2151a024c133049e044430480370d52217410380b70266014c088808901aa46640078251006e1c34298848d0276020c02681230822060c024413b8c8e19fa095cb8d006300dc0188fa0816f003c05b81110266056431484710c4618ac09d870d0ae637bc0a1834b075612340958f3e82b304ec0998111001e105c2b9854124361b8c2998bc90c4e050ead98207049e3e8209dc1330222003c23b93a900ba2f942e4845d1c62321c9749268826701ec088412b8222003c2ae808318f104460748255112604fc2b98a691e0e08bc6dd91e9254e43243718cb500b6077c34b92e30be60b1c6d540e981d22c24074826901d2003c088812716ea049c50686eb0ac619bc446839516d9044657486f10e22222444a8f89101e0f941198211082a0cd45968feb1f1a16cc2de86af04c6000a074d4170389020e2ae807b20ae035406486050d5238c400381771fe64a44644404d8756001a024c16d02ee05f46c78e691bca34f402281c101de07ac08890d48023048c007400381060044007804d0006012460f85251759020e14180028023000c3d480030092307c001828d01d2020c0268bab175a16e42e480030b0201344c7804914e6302c5d8867700223dc435e86bf1a560a02074c083009a000c14683a717562eb44758a730b72302c5d84083809a000c1468bae809b03a40958b29009a003c0018083166a1c143398fe100ae172422e855f1ee103a659b80e915ca0f9496a8a52825715e400140e9800601340078f87016d0136041804d1669022e33c86a90c59020e529869d0106514443a8f890116015c7f68b288117000c0248b1f226e1a74529808328a221dc1a28a971a5a13c2041c08315ca000c7c380030d622cdc0458677082d02de29280568117000c3588b370d5e294c1a284110092022c89b855300ae2bd48c88b28811718540454083816e000c60f8048809b1ea4001ca530256000c572834512ea2ce2001c0030256294c1a28b3920de2254407841507ba03a2001c04d0106002c0998a3f167241bc44a880f009a2ac420a91ad03da2474448875f0f9a01240dc807b1586050c13085230d920ab428c831f000504ce026800b167241bc448875f11161f6c095807b04c204ca095c04d160900167328004809b013459c813b0c2a2e4a026cb39027602b4a41812b009904ee09d8b34823f1814354820724e2047c353413b8092086402b812b8a462c7a094c521001d03f62d985f0809304ec094804916721d147c3857f15ca294c1a2812b166a03f43808b36825704ec5298345009204a459c8f8715ca04ac3768a13274904ee09d8b04825704ac0ac869d0d422b420acc049025605642bf8f870e8a04ec07e80830d422a9c558870115a505660948508825704a4024812b0e8a0562095c12b0d364762095c129009204ec0958bb3170a3e1c2bf8b590d3a2ebc07e8a7302e62ec2095c12b0252056634f8bd4825704ac34e8b3482571a7c52980490afe03f47c3834502562da2094c6f10e2222344fc86eb072a2c7a079c5730171012602b804913f22bd40c98b288093012409d8b05016f294c22e947e80932b940248a2b0a462892024c0f3009204ec1b08057152e2c149e180b705821aac59a84190251012609d8b3900ae2c1402486ed166a1ea4a0b40f381e60564837888b01e627e444a8361278647e434d813b21362ebc5028be681e704ec386874b01e60f4490940f381e62b3c4f68197159503ce8378895101e04ec0b28a191456517c079416582ca41bc44586eb0d4256aa0b2c61520de) (ReplayFast.packedGroup 6 0x5c41c741838aee14cc4a08d99125105fe07d8629011105e66f7813482e714cc2a0417181c63fa2033c7bf00cd05be2c58e0882db30f40868c3e82cb3bec126808482bf32f47388b5f13c9054e0868151811631ca0a6cd31018e304a0a5c10d011630420a4c10d011630ca09ac13500ad026e04d806681c3143c07041458dc61b944818066828714345ad413181ca035406d8cf0815b04a4056412d8056150a095c02b027501f624b807c8103125c04040c5892e0312093c4970901048e24b847e801f1264007410d893e003a06fc49d001d031e250800e8183128c00740a9894e003a050c4a9001d024e24d800e811712ac00740838abe003a03dc5831ffd000e2d0800280cf1694001404189b6000a018c6ab01410096302808a8023009401840058022024c03d86ab02964cfc0a28005018201040548067021a02ac1ea85cd028500460a2814b267e001442f88ab10ee21b40418010812702b404980c0800b030406e8127000a1abc09180a9015a16b402b8a1f015602f41f186fb01be4fb2002c1270182037489180ad0b5a015c29880050251030600180c70256000c0a5933f028a226c42586ab01821ac407881492361030635580c100ae04b47e980aa825b05140a5933f10be21dc096412b8d5e000c0a5933f028a02f437d85bd284e031e2d480ac8183000c0a5933f028a169c2db885f113622ac425930d01e204ac35591b1099e3dec05e40938a4230ec00740838596031c07886f90bfa1ac4889864325de4c343648083063607ec04980c0808302b40a5933f028a03745118521001e14c405e86fb0ec6015c2b788ed1dca11bc40089d507ba400c0938a1f008204c20a5c0ad03d202b406e814b0251052626793770179050e0a18056828b1a7c056412b8d5e04aa0a1c193017904d629180ac825b5144033412b9fda02f2049c3dd07c64da40548e330125049e03d85b10159047e58183e514c504560a88ddd0a9e3da2088c6e305d9043e72287231cbd03ee0a2800e80831c245018040802300445a140f180222d12075c011177903a60088ac881bf00449e240dd80222592063c01112bd0316008856c817b004459840ad80222c9a055c011161902a60088afc81270044576407f80222a7a03dc0111401019e0088a5a80bf212c7c4858f1fd501261e09370808314c47aa89a3195e3d4c0d2810e805714c400140118022017c80c84170082004403d826f01ba04aa00bc52317b50046015801720de2254407813500be287c0f4801116450106386806700be01ec802802b023e406495784168057017c02090190055010605682c10d56017c0dc8049002e1c3433d8241024641bc44887cd00fe0e2404980410475024e13082c105960cd41a682f305520ab422084251bce3b7a03fc70d0092004433d86ab00fe017c1e980bd002e0eac5a08dfb0d622d747a3926b114901fe02f83d3009206b4ae48093015201fa049c70d035a092a015c05f07a601240158111035a572404986ab015322fc16080a9224249ac8638c0e812700ac088807f835a09a2015c05f07a6012438686a90c0a00ac03f80fb0cfe3e4c42e80c50666359a048d1991f5e024a02fc01100be27f4837888d0dd60e54591405f80be024435583d50b9a4eb402b8049215241bc4448f8901563dd458e40aba86a148c592405fa0de22247c4888b01221aac024805f01561a7c07589ff0b6227cc4bf89f081572c94579897f160102464f58261015a005c83788910ebe222c3ed85d3025a24aa02ec341068a2ada02cc3451545012606f80e90aa61afc02e860b07a20b0405587dd0022012487f95cf002e2f04210812300b2049c5b691071ee90166ae7860b1782108409182c10aa644ec1e886ab018e448477d8d9700b209446b38091083e1934a5340c787a20d3c6a983fb03560f22055c0c7015503a602480e907aa1aac2e680f10d560f542e680a300222cb2078c01100920174078935b022a0fb42918b6c822b00442918b9481e30174024801116f24d6a074c049002201743758b4f01e2000c0748a29024e2db45ba869f26e903a60788049002201741138143169e045413b8011044e573c35580e90c161a447d286710dbe00120a1c60b276a0a5c35f802881e3012402e8011169e03c408ac6af1f1903c600b804901e21bbc3888895101e04d2078c60b00ba00a49da8049002203a433486711952045202ec049015a0124078805d06c21aac8378895101e005c7e9813580222c248e38af881e30124837888b170601741b186e7009200443868a2f02de053406fc04901590176024805d015b1c34033cb930015017603395cf0c161c2437485351eaa14cc0568227007227ac6c5805d17c9019e024806681230f440a982c12721019e305870920de222c0088f55225e2e0a024c067009101fe802807a8093042c02440659792003a00bca4f002e02445284017802e41bc44686eb072a293a00bc9d90022295c02b8a1f20de223437580170006329c527401780fe0f6402b86ad1c1a005c033814b00f609bc13880650d5a1c3433f8cab0bd205c203fc01700ce4b7c03d80df14b201fc52540dfa0de22443af888d0dd603c40d380de81e30f4c3c08fdc81bf000ca8a8a3b14de03445414017802e037c02b4017802e4b7c527907313b1005e00b80570022086411a80e881bf004452b88e70269)))) (q (q (ReplayFast.packedGroup 6 0x4547b6408d811a01fc20b40698182024c04c8068814300cc017802311be0b1c349409981be0262049c0930142318a060cc611e020304781400582da022c06380048207040c0a681bd1c2e031c61a4103829606f40a4408d806e03542468295020e040c06a80d3006600bc011808d03fa1b040df81df1922238c0ba80d683fb00cc017802301f634d40fe4295852a041c04482970c4a08e4011802f006635cc083808901aa034c7ce82a1025a04cc8ca82c721b90a866a488ca853f0a7c647810d19250a7e04580c71ecd0a5e33e8295820e022401b8023034e11e2037c1b3143a0e5c03742098c5236520edc20903b6327c9b141738a2203c624a911702e503ae07880ea852703c48b5410f81e22aca002c10f0009047e078811e852303c46e9416d82da001202cc0f100b10a3e0788a4a82b303c40ac405d81e20172012c02500090a3660f800485171b5c002406980d20012046c08d00090a260788294850f03c451e404981e20122141c0f11bd9026604c80048387070c002427d81e209f20cac0f103290666078819885032fc4002404781e2011a13fc0f128dd09ee078915a81af001407880d684ef03c4461427387ea0012138c0f1136509be07882f484db03c4863426981e2297a131c0f121090986432800484b730940024255a1da0012129c357000909360789304849703c4706424781e21a2a121c0f10a3508fe0788b48847b03c47da423b81e23902013c0f1004d08d61fb8004846732f4002423181e21fa2117cca30009089e5b58004844b03c45a7422381e22aa210fc0f1154108760788e2c843703c43cb421981e2459210ac0f12681084e078926a841f03c4a394209a8ce0012103d44d0009080e0788a7483fb4d1c00241f981e247b20f8d36d000907b6078908283d7489c00241e981e2438a0f2c0f11fa1078e7fc800483c33f6400241df9f7200120edc57b0009075e396800483a71c9400241cd8e3e00120e5c7450009072638d8004838f1c6400241c58e2a00120e0c707000906fe3828004836f15d400241b581e22e920d9c0f1080d06c6078823c835b03c41ac41ab81e210320d4c0f11615069e3398004834b19dc00241a381e20d4a0d0c6790009066e3918004832f1cac00241938e5200120c1c721000905ee078824682f30e9c002416ba18a02020afcfad01aa449a09ac7a9000904be0788b02823b03c456d916c822f29945318a670a9e15443204091800a03c41b280330e0e0a641ce94ab25f1019e0488274808300ac02080668227275415e91b682230014015854108de05ec0e193070255002e8a1800a81b315e400240b7816e0012065c571000902de015944c81634f7c0024065a00e06a2028c183138900460088051082d004600280f1019601443a285710216044c008806524d648641998515118e036472980b70156338c453867d0c524db4469847705fe40b40584011800a014406581130ae2004433e80fa80cb00140898571022219f41fb93b900c9044600280f12b661aa442e936d022240d489182c707b5044e002860f17e1042e659800481eb399c00240cb80a2017c20b4075800a15e45f2807182ea01fa02fc0f1000a1c1473385791ca602dc671817501ae41c2028c0050aea014402f8005021603cc2ba80f50a8211bc77287a900a2285c0388b4114ae4eac4ac86b1068a4b5450186c907ba21dc43c885f10d61b3403a4071800a042c2ba80f50a8211843d48a170dda044c52c89ff019601c41098056822700146868df3275a16cc658410b81e200142ba80f50a8211843d48b0116122c2c2d88d0c81eb001407880510f5215d429586e30dce00ac07a810b1606292c5848b0b0b7a302a085c0f30b56285c08585bd02261bb40dd8b41068a402a089c5bd0b5627449ba94371f3e509c1ee8191099e1abc35886910e6e2bea085cb2d14a22cbc1a2909b245d03d6002805f8cee0232028c00501e21ea40288b03126a2c045848add0b6203d45858ff928ce1cd402b85b903262bbc085852b0dce00ac02f8a868217001438285750a861504772846f0272270a07ac00501e22c042d887a916122c0c2ba80cf005615042308d0c80a3014407a410596fa299435891ad068a0e4207acae10b6207a400287a915d21bb457086a310be22ac3a2946715d61ffc8724051800a15d43d4805100ae1d1407e91f51f1251fc52781bb022501460028575187216cc2db8133025a0644097805081e71be437d8b2e81e30a0c00240eba5aa42fc5da40e991561fcc07a40dd8002087c988854f233501be5978b7300de2a12068d2391dba4c4408e40a78aa22cba031c1192be1010e002827500c60d4c1498c4b074628f40218e8519d2029c62240bd84ea037405e80d081bb2b5c04440bd800a018c05e827500ae00140318213022e2c046768e74817b001413a8353017903467108c37020a389205ec15f13ae27ca056c17701f502ae00287250e0a03ea03fce53000b04d403f816b000a01fc302930b026a037435680110ae603cc019826f22460afc11f86970e6a0384020812d0be232fc17f94dd12de22f203fc07f02f202aa03fc005017a01fc01591d7015902f603f802b000a110c075409b812e026a03fc0e900fe042c07880bd0b7a4c347ef80d08217001408580ac80173efc0954005800a002a0c7c22d00a9002e0bc800a8313) (q (ReplayFast.packedGroup 6 0x381c78a8f1b061e03dc0ce4053805a031c04286ab00b2084c01480150002072c0f0819303421b848e7818b031a4654108805304d231bc6e08ee71c0e3c5478c8117061e03dc0ce8551256204ba029c1cb03261b848e78029002a0004022c11d013900b60428045005a03c2027d4a725fa06845e0402d808a00a406380db01aa03941368487009e00b47c5818b039e04dc09e821704b6031c042930709621974083404f8a22042a022c0c7002a02145bf8044805b06c47c54029818e021400a805304c609b4109810904fe25e4014802d009e01148db86e106ce064c0cb827b0342454a027c053018e09b4042911709720322022c001008a090c11182691d9603740d085b318160892022cdc126a23c540538f18805b00a4029810904da098c4bc827f002a00041658161247a059c0ae81dd122200b41188ed51c8635c468a80ef008a41fa014c0530212031c136826312f209fc10e808504260a0c00a804f05ee0be4080802902c24b0c91e815d079200cc01a8495000612fc87b40039d962cbc1119335000500a606380530052065c25c8109009e098c136821d05ee0be4080813304fe021410994c312f2005400082cb2b5a021c1e4806f0bb60342014c053010a084c131826d021225e436e8028826707ac057410183e205c2043d23d117207540c24053818e021c25f8053049a00542a085490dbe1b8c373853304be4362043c05303ae1ccc39a83090202013c12d80ae80a7014c0eb873511fa031c0438133049e0142099c1d70e6a1ccc12d8ff4819351dc0cb405380a6031c0d084bf04f203243998735045a040405880ae820f345c0d9823f2035032606384bf28ee064a063c085018e032400381e10cfa1ab408382808193047c7d795df0326075c36e82570cf9031e08a8085837e077c0d28193026601b6136811f018e05348938152802b032400a93b500da05440df8261032607cc0424151802a0a6c9049122802b032400a806d84c609b47674015819200540e081930e6a1ccc0cb825500da059200ac1c1032e095494f8015034a001a064c151038209540c98197004a1ccc39a80c9253e069432b8007042a054a064c307060a0324191929b25ba06940a94151a76a055c0df826103261ccc39a82b102c904ee100820b0319047e136811e826706fc0ef81a5032604860e5800681db05842a4406d8342001a00ec001003a006c31e92f2807717840124013804a001c045807901da048407f84f902760544000830f00da00ec64e816d1e76062428681330ba2004c1068dca80773d1479b86850d121a3401d406d804a001c045812102a20004187806d01c605c47a28f370d121a34ad38edd1e3609143e98e0f02be48f46e3923903ee15445318341116d057e0e08e270fb22e2c6ed81ae82a305440b883311e890546045929f05320a7401180330382064c0cb873304b2315209dc025000e022c03c80ed0d8a0482099c0251c96391c0b8850d18ee056c2e88deb1c8608341298d9b053a1544451800082433bb4778850d193a06240b6815b0ba238d477a8ee7041a0c7c0098dae81db0094060c5db00ad022e0d281de80f33bac003802501fe1b147988f33034a0964b23816d00023cbc035830f09f6176c090820301823cac27284e1011634647908e45237e3eb40f78079037231cc3d9929481831a34ad38ed71e2a07ec840408b899e13942708d191e4246fc0e8816f1e56139468c865d0259001e012808b021a001c07691a902be030477585e50252048653f8345036903b60458025000e04340768f211dd20b8436281e48117022c08ac15101f5022e0ef80250242193c08a808b1bc104860a9802480cf1534143402580ce51d401281df034a06fc0c9826d018e047e0848faf233209ea063c0c721d60532033c02503be06943278f2d00ce086c08480c680cf00940ef864f1e5a194400081bf03261cd439981a504c218dc77780c72332019c68e826b1d2500960128f3d193a05c40b681ad28e9018e34a86990e661b740c94025804a028c5974025847a084c7778265004a3cb402cc06324ed009679f823d04b200041098eef2c8e1414099813b023e533c83e828506823eb482b805300b2009413c80ff057e094476d81212952420208fc13b047a084c77781f901460a5408f827d2b4e3c6209dcf3f047a084c77782590002099409981c50c7618fc120813b03f30a1c2dc810e82770db400082131dde16cc60382cb20263b6c463868d0582039479a81f917160e64363813b06ba1612120c24104b2591c10994cf20fa3eb482b8053004a397413c913304ea237c15f927b171504ce0c981c1047a084c777826502660a1c8ec82958366090c78c4133838216cc2aa85bd1b8a48f409942658b661ccc355868503260a1c36f85bd0275096694f87c504ca0cc40e0825900761ccc0c9423d8d623d020fec29b053a00dc83d41e59e8203b479441bda3e221820b6c171243105460a680c7001a0544796414d829a03b40458c70829b3c940548c74818f04340638c74829704fc11e414981be0a7c2de8242812706cc0494107820e072c0f081932352415c8ef41218e6a06cc94e81e4822b022c62e40df81be022c0868c7c81bf31fc0638f4c818339240868e44805f00dc01780230235003e0608f4d001e3d2a060c0ed021a3d2204cc2692035024e09082230486) (ReplayFast.packedGroup 6 0x8d40bb81da802b001c09a800d021e567413840138002036425989de800f0364003812d0056150404d800b000203642a08141027205dc0bc80ab015a071c64889a2800f000406c800700e208d2003c00d0346043c1628f130b7a001a006c00d0a4600444fb400d816204fc00a800d07a63f9a006c0010baa004c06c91dd00560b140bc821f0366282c00b822b027e02c406c91dd25322d2c06b8735001a0a2a00bc00101b2477401585d5058a05e4009821f0366282c0b483971529005600085d5002603648ee802b058a05e400a821f036653d41108a0a802b000404b85d501b2477401582c50a661b8c09f80b102f20f4c0cf8015005e046c02a805100b60f5c06b85b700ca0a7a00ac2470356419419990488027000435080d923ba00ac2d386e70a5617540bc81a3058a004c1a18015002e16dc6009437274606441ee92cf0485005e2d385b51e1a300444340158686175416286a10b4e16dc9848c01286e298c7d8926703220b8c52e40138baa03648ee802b058a068c09785b5008e04bc7868083026a09d410c8e88801f3a24119953b03860062000c0d90001001e0948bcc80071cd439993b502ca0c8c80682908003000400181bf03be06940c981a30241000e0018001001e068c003400f8396064c36f854103c2072c0018115235222f2001c003001e07840d08013002e0052009c003001e004c1474017839603f2009c1cb0be201fc2d982112562291a007c003026a004c00081a304ea003c00a828f03764bb400b8e7d261201da00bc287032a06643628762802b000413a81a3002a09dc73e807728fe086200ac0010346302c02e8e7d04ce2a72009c0f10a26144412393070002004c0d08d82802700940008275013e01dc10c959d07ca176c78d40038382064c0cb8733000612c407885410dc604c2001c0010382065c0d0827504aa068c001800f00263bc474a810f0432148c5e5401384aa05c42e8815b041a094a007c00104ea00940d185db2b3a3a440338e7c8007036c00081c1032e068413a81a30006003c0098259116a0142009c36101ce07040c987350e66095405082990732145c3488063058a01240a2400f84aa006a001c0e70382064c39982550002068c001801b04b9000e14481c103261ccc0cb800104b2143c5c581470659000600a800306da070412a8001032e0094007808b034203cc00b80e509ea09b400e86af0a2614540098079089a030439e8c091de222ac456830f10c6009c2a5802103d20e641ae886f0c7609240258126804344ec61486130041009e07f830f089a03cc035812f165e048c31d881f104a20844169015017e3eac26984d71aea0fa430e84e30b0e2f8a00ec01d0b66000c00b826d04aa009c00984cf0a2d009e00b8003001e121c04581c103261ccc00a92f702620b041448146803b005c136801d0a22053c7a2401d8006070400781930e661cd41258255003a3d141628051016e00ac0118dd0803b007400b82890006005c13680d5009a053a00ec0030382064c00b826d0e66095400a81470d22006e2678012802f005c001800f0382065c00a801b170e1e6200dc003001e07040cb84bf01d9005e00b801b000607040cb800f0342022c0c987350e66005488d88c7171608da00dc0170036022400181c1032e003c0d0808b03261ccc39a824b22463bec16082bb01220072010c06104f100760e0847508de280c615401b8006003c04580f0802f000c0e0800f0116064c39980170232125200bc00304aa07040c982630ba2003c0458213032e068439987350496009400a80010112118400e80172622006c2ed809505462f040308a0307320f740754017800607040cb800f0342022c12a8021002e2fb2010c003001e022c59782550382064c0798733002a008401d80568043070401087d907ba1a7437680a320a5008634e909b150e393c0d480e915f5007600181c1032e003c0d081930e661cd41258255002a0fe400e83dd07320d8c028401d801e022c4308a58801f07040c9825500da001a004c0df2bba003a001c0150002031c014802d247a00c400180e509ea09b48ac815d024a4bac004826918de381c7738d71061e03dc01f80c303ea3c6c28a809880134bf4a5381a12231000e018802d00520054000808505960114013800904c6084c0ae8035092a000c00e82691daa4d44439401d80024c3c10282228007021401680c70012098c0ae8035092a008401980291f1607b49618213008a00c491e801504de0bc413c81010342000a004c027008a00c40168029018e005400080850596014c97e804f294e12540d0801d22320024360405384d231bc7738ed5061e03dc122816a804f0114018802d0052031c0428015118e014c01a8f8102aa1254013801d04d20aec4aa80a4803b000404e801d0445014e956800100d6057497281e704c607fc02992fd009e262a029c26918de3c7c7738e430d6e02ec07b876901010116018802d247a031c1e89407078e0d9c0284031805a48f40148247041e2f140d9808f1fad00b6014802d048e083c0d983d102f6571c09d818d035625840c580310526073c0ec8137027a0c1417f82170d5a2f02018c3d101ea197436e8030805b0214016805302da1aac02c821300520054000818b031a021c022806e810f110489081d9047501be0c6818b232a09a46378dc11dce))) (q (ReplayFast.packedGroup 5 0x1ccc39a824b00a200dc0118135002a000c00980210396006c00e803102f6098c0898b570ba2132c10e83270cd6024a018c02f0e661cd412580510046004c010801b045a563426380ae803b00bc39987350496014401b8023002a006c06a80e5048e09b4089822d171241e40574013805e005439a80210e66006c00e8173260e03c409580db01aa0394123826d090e100c0038051002600cc1168113006246fc03d802d20f1007639a8733003a092c003401d800e00bc2458489001e04d400a8021003a006c02880130c1a000c0118669006a00e406980e3015e2d5c6ab4039805e01440118735003a1ccc26382bf1ba2458c070802a806b00c4011802f002a1cd400e8733003608b41318b57081e061c29e8dd0806300bc010801b099900be00a873500420074399801b000e092c01a802f0c1a00c40018f2327cd00d63998735000e092c010801b01f6000408f9199031d00c63998735002a001c1258021003a006c017860d000619b2017c0210e6604d4981860704e500b6239846f08ea005c2a18535000e056401c912308ea005c2a1853508de11cc003815900721b8c09680e10d56375a000c0ad000100a60b18000804f05dc000402582fa0002010c1cd0001007e0e48000803b071c000401b8306000200bc1750001003e00081750002005c0d281a70036449400f819b0a86003c5dd401b8002005c0cd81750a9100668c48a710a3a23d200bc0010302000400b81750a92150c67180d6802f06fc0e98735000e1ccc1258015002e000c3bd80b8802f00040ba8007037e074c39a8733049605a41109403037e182c6e6401582f20002008c36b0291003e02d80d6800f00040d180d9001a003c00a80070a9205dc0348075021d001e0008015000e03640bc80110c4a18841178017050208a40ba812d0216050c8c74017801a015a008c00d002e567414680111859005e00780070cfa42e40068017021e0a3402f4017802a003c06c81a31d0e043474140158002003c003800d01b205e40d180650c9e069c13a80152286449c085810f2b3a091c7448e8d0e7639fa00ac001000e003c06c81cd039200342a085490dce05d42fb8056801f000400381cd001a03640bc8135034a005400784b1022207f40b980b10a92042c0ba95132b3a02f200ac00101b212fc4ef400f8002003400a810f0346036409a82752b3a3a1c06288470ed63a0c6228007039a05e404480f908de436c03e854d007a003c6748ddb016900560008135158e001c0d281cd01b205e414680b3228e01fc2f88227042205d42d9812d20e2463c2cb80e7053a010c14792b1020a298c53080cf14cd001e0008007002a) (q (ReplayFast.packedGroup 4 0xc0f18173193a56fc1038051004e04e402086550996174400f8209252e098c17f800c800b000400481b3023a06dc505400181b2000c00281d30dbe06fc0008542800b00242ea81b30026001400582c51415002e0d9812d0016009c06f40058026007c004824301060044015809b025a002ca4a8027041209a409f8d99046202347fd8655003235ec0818004803300242dc80728023002412180130baa0b142da801900225774066808d00a9004600482430b6a175416280130032007c0d9818716ae039400840198012090c041801f0052009c29e8c93041209a40398ea11b1a45f415386570031004e00485d5036615042a4802b004e0b145058243010616d464980a91ec500260048a1d0502002450e80cb0026003c0048a1d019601945c08243000617c48a3801b002e04b48c780e703da0094134867d053a05fc1d1401b801e032c07d8027046900260d980090036015c00780cb004100260048003026a078c0db8b2f003a0a045f18b73179a1bb435186fd0d62400c2d4802b037900760db8012801306cc001801b001e007406585f102e608e40128009005a022200ec01b036603640078b81003a00b4010c065004a037a00ec00f0a821524015814b058a03c41cb401b8502015a001c007005e006c0018013805a005c2a44003805e) (ReplayFast.packedGroup 1 0x70002000c4604001802a000400780090baa06cc06c8025002e04b42a482c5005a01940a440018012000400281b70baa0b140158541025a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37091 : (runProg 6 (evenMask 217) (s37091,get4 s37091 0) p37091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h110 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z739 71),(R (R Z4950 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,Z6521,Z1590,Z1590⟩,⟨(R u57 Z2516 57),Z7339,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R Z166 u12 12),Z3835,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z919,(R (R Z5142 u84 84) u102 102),Z919,Z919⟩,⟨Z1788,Z6853,Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z7514,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4163 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1124,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7705,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4379 u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1373,(R Z5510 u102 102),Z1373,Z1373⟩,⟨(R u76 Z2288 76),Z7148,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),Z4995,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1634,Z6745,Z1634,Z1634⟩,⟨Z2589,Z7403,Z2589,Z2589⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z971,Z5208,Z971,Z971⟩,⟨(R u40 Z1825 40),Z6887,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7561,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4229,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z6999 u28 28) u52 52),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3116,(R Z7741 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z629,Z4490,Z629,Z629⟩,⟨Z1393,Z5592,Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7200 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z5066 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1656,Z6789,Z1656,Z1656⟩,⟨(R Z2634 u52 52),Z7443,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4050 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1058 117),(R (R Z5259 u102 102) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1864,Z6908,Z1864,Z1864⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7595 u28 28) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u56 Z1195 56),(R (R Z5403 u26 26) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7035,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7765 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4598 u107 107),Z663,Z663⟩,⟨Z1487,(R Z5673 u107 107),Z1487,Z1487⟩,⟨(R u63 Z2418 63),(R Z7248 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R (R Z5091 u84 84) u102 102),Z864,Z864⟩,⟨Z1712,Z6831,Z1712,Z1712⟩,⟨Z2657,Z7471,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1103,Z1103⟩,⟨(R u40 Z1925 40),Z6937,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2957 121),Z7654,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4306 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1274 121),(R Z5443 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R Z7097 u28 28),Z2248,Z2248⟩,⟨Z3339,Z7802,Z3339,Z3339⟩⟩,⟨⟨(R Z702 u110 110),(R Z4909 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1555,(R Z5794 u107 107),Z1555,Z1555⟩,⟨(R u40 Z2465 40),Z7282,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4958,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u127 127),(R Z6557 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7355 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3858,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z938,(R Z5178 u84 84),Z938,Z938⟩,⟨Z1794,(R Z6861 u52 52),Z1794,Z1794⟩,⟨(R u117 Z2757 117),Z7519,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4172 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,(R (R Z5346 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6983,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7716 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4427 u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1378,Z5515,Z1378,Z1378⟩,⟨Z2306,(R Z7156 u52 52),Z2306,Z2306⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z791 76),(R Z5006 u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1639,(R Z6754 u28 28),Z1639,Z1639⟩,⟨Z2602,Z7412,Z2602,Z2602⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R (R Z992 u28 28) u52 52),Z5222,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1833,(R Z6891 u28 28),Z1833,Z1833⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7579,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4256 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2052 40),Z7006,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z3120 u122 122),(R Z7747 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z637,(R (R Z4519 u102 102) u107 107),Z637,Z637⟩,⟨(R u76 Z1439 76),(R Z5603 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2356 62),(R Z7217 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),Z6799,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z7449 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z316 7),Z4063,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1070,(R Z5266 u102 102),Z1070,Z1070⟩,⟨Z1868,Z6916,Z1868,Z1868⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7614,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4284 u26 26) u90 90),Z512,Z512⟩,⟨(R u56 Z1202 56),(R Z5420 u102 102),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7050,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z7769,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z676 u30 30),Z4623,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1497 u125 125),Z5691,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7255 u28 28) u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,(R Z5102 u84 84),Z880,Z880⟩,⟨Z1735,Z6836,Z1735,Z1735⟩,⟨Z2661,(R Z7484 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),(R Z4130 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R (R Z5321 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u40 Z1935 40),Z6948,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7689 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z578 76),Z4318,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1280 121),(R Z5456 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2266 u12 12) u42 42),Z7120,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3353,(R Z7828 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4921 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1563 63),Z5818,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2486,Z7295,Z2486,Z2486⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R Z4968 u102 102),Z758,Z758⟩,⟨Z1606,Z6724,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7360 u28 28) u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R Z5196 u26 26) u90 90),Z943,Z943⟩,⟨(R Z1815 u107 107),(R Z6867 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7524 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4192 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6989,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7729,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4442,Z599,Z599⟩,⟨Z1385,(R Z5534 u102 102),Z1385,Z1385⟩,⟨(R Z2319 u61 61),Z7176,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,Z5037,Z798,Z798⟩,⟨Z1643,Z6768,Z1643,Z1643⟩,⟨(R Z2610 u122 122),(R Z7424 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1044,Z5239,Z1044,Z1044⟩,⟨Z1847,Z6895,Z1847,Z1847⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7586 u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4262 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u71 Z1174 71),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7018,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7752 u28 28) u52 52),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z647,(R Z4527 u102 102),Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),Z5627,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 Z2368 62),Z7239,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z6808 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z7454,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z320 71),(R Z4079 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z5286,Z1082,Z1082⟩,⟨Z1893,(R Z6922 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2937 57),Z7636,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4288 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1229 u84 84),Z5426,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R Z7072 u28 28),Z2198,Z2198⟩,⟨Z3319,(R Z7780 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z680,Z4666,Z680,Z680⟩,⟨(R u126 Z1535 126),(R Z5726 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7262,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R (R Z5118 u84 84) u107 107),Z909,Z909⟩,⟨(R u106 Z1746 106),(R Z6840 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,Z7490,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4135 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1113,(R (R Z5328 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1942,Z6959,Z1942,Z1942⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7694 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4335 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1363 u28 28),(R Z5462 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2280 106),(R Z7128 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3372,(R Z7849 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4938 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1569 63),Z6029,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7308,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z781 u12 12),Z4983,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6738 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2581 u52 52),Z7392,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5201 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1819 40),(R Z6881 u52 52),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7530 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4211 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R (R Z5358 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z6994 u28 28),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3104,(R Z7737 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z621,(R Z4469 u102 102),Z621,Z621⟩,⟨Z1389,(R Z5587 u102 102),Z1389,Z1389⟩,⟨Z2334,Z7191,Z2334,Z2334⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z802 76),(R Z5061 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1652,Z6780,Z1652,Z1652⟩,⟨Z2625,Z7436,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),Z3923,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z5245,Z1051,Z1051⟩,⟨Z1854,Z6900,Z1854,Z1854⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7590 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4266 u26 26) u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1187,(R (R Z5395 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z7024,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7757 u28 28) u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z652,(R Z4590 u107 107),Z652,Z652⟩,⟨Z1476,(R Z5655 u102 102),Z1476,Z1476⟩,⟨(R u63 Z2407 63),Z7244,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R Z6816 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z7464,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z4092,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1098 u30 30),Z5301,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1909 117),Z6929,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2946 57),(R Z7646 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4292 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5435,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2210,Z7081,Z2210,Z2210⟩,⟨Z3326,(R Z7796 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z689,(R (R (R Z4905 u26 26) u84 84) u90 90),Z689,Z689⟩,⟨(R u126 Z1546 126),(R Z5736 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2458,Z7274,Z2458,Z2458⟩,Z3527⟩⟩,⟨⟨⟨Z160,Z3828,Z160,Z160⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5125 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1761 u102 102),(R (R Z6846 u28 28) u52 52),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2706,Z7497,Z2706,Z2706⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4154 u84 84) u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1118,(R (R Z5334 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6968,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7699,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),Z4350,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1368,Z5488,Z1368,Z1368⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z7135 u28 28) u52 52),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3378⟩,⟨⟨(R u7 Z723 7),(R (R Z4944 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1580,(R Z6409 u28 28),Z1580,Z1580⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z7322 u28 28),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z4952,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R Z6525 u52 52),Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z7340,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u76 Z178 76),Z3837,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z924,(R (R Z5143 u84 84) u102 102),Z924,Z924⟩,⟨Z1790,Z6856,Z1790,Z1790⟩,⟨(R u117 Z2746 117),Z7515,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4166 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1125,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6979,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7708,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4387 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1375,(R Z5512 u107 107),Z1375,Z1375⟩,⟨Z2295,Z7151,Z2295,Z2295⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R (R Z5003 u102 102) u107 107),Z787,Z787⟩,⟨Z1635,Z6750,Z1635,Z1635⟩,⟨Z2596,Z7404,Z2596,Z2596⟩⟩,⟨⟨Z268,Z3877,Z268,Z268⟩,⟨Z973,Z5209,Z973,Z973⟩,⟨Z1827,Z6888,Z1827,Z1827⟩,⟨(R u62 Z2789 62),(R Z7564 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4231,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5367 u26 26) u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z7000 u28 28),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3117,(R Z7742 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z631,Z4494,Z631,Z631⟩,⟨(R u76 Z1426 76),(R Z5600 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7202,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z5067 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1657,(R Z6791 u52 52),Z1657,Z1657⟩,⟨(R Z2635 u52 52),(R Z7444 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4058 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1062 117),(R Z5260 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1865 u104 104),Z6909,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z7596 u28 28),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u56 Z1197 56),(R (R Z5406 u26 26) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7036 u52 52),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7766 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z665,(R Z4602 u107 107),Z665,Z665⟩,⟨Z1490,(R Z5678 u107 107),Z1490,Z1490⟩,⟨Z2423,(R Z7250 u28 28),Z2423,Z2423⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,⟨Z868,(R (R Z5093 u84 84) u107 107),Z868,Z868⟩,⟨Z1713,Z6832,Z1713,Z1713⟩,⟨Z2658,(R Z7472 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1104,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1104,Z1104⟩,⟨(R u40 Z1927 40),Z6939,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u121 Z2961 121),Z7657,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4307 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1276 121),(R Z5445 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z7100,Z2250,Z2250⟩,⟨Z3341,Z7812,Z3341,Z3341⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4910 u84 84) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1557 63),(R Z5796 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u40 Z2469 40),Z7287,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z748 71),Z4959,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),Z6713,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7356 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z940,(R (R Z5193 u26 26) u90 90),Z940,Z940⟩,⟨Z1797,Z6863,Z1797,Z1797⟩,⟨(R u117 Z2758 117),(R Z7520 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4182 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R (R Z5347 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6984,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7717,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4434 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1379,Z5516,Z1379,Z1379⟩,⟨Z2310,Z7157,Z2310,Z2310⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z5029,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1640,Z6757,Z1640,Z1640⟩,⟨Z2605,(R Z7413 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,⟨(R (R Z995 u28 28) u52 52),Z5223,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u40 Z1836 40),Z6892,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7580,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4258 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z7012,Z2083,Z2083⟩,⟨(R Z3121 u122 122),(R Z7748 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z641,(R Z4523 u102 102),Z641,Z641⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5617 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z7220,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1666 1),Z6802,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,(R Z7450 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5277 u107 107),Z1076,Z1076⟩,⟨(R Z1869 u104 104),Z6918,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2933 57),Z7615,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4285 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1203,(R Z5422 u107 107),Z1203,Z1203⟩,⟨Z2191,(R Z7058 u28 28),Z2191,Z2191⟩,⟨(R (R Z3315 u120 120) u127 127),Z7772,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z677 u30 30),Z4628,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1498 u125 125),(R (R Z5717 u102 102) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2449 u107 107),(R Z7256 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u26 26),(R (R Z5106 u84 84) u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1736 u42 42),(R Z6837 u52 52),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,Z7485,Z2662,Z2662⟩⟩,⟨⟨Z334,(R Z4131 u84 84),Z334,Z334⟩,⟨Z1109,(R (R Z5322 u26 26) u90 90),Z1109,Z1109⟩,⟨(R u40 Z1937 40),Z6950,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4319,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1282 u90 90),(R Z5457 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2267 u12 12),Z7121,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,Z7829,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R Z4926 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1564,Z5821,Z1564,Z1564⟩,⟨Z2487,(R Z7297 u28 28),Z2487,Z2487⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,Z4971,Z774,Z774⟩,⟨Z1614,Z6727,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7367,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z954,(R (R (R Z5197 u26 26) u90 90) u102 102),Z954,Z954⟩,⟨(R Z1816 u107 107),Z6878,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7527 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4195,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R (R Z5355 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z6990 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7730 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z609,Z4443,Z609,Z609⟩,⟨Z1386,(R Z5535 u102 102),Z1386,Z1386⟩,⟨(R Z2320 u61 61),Z7179,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,(R (R (R Z5057 u26 26) u84 84) u90 90),Z799,Z799⟩,⟨Z1646,Z6772,Z1646,Z1646⟩,⟨(R Z2611 u122 122),Z7427,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z297 u102 102),Z3886,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1046 u53 53),Z5240,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1848,Z6897,Z1848,Z1848⟩,⟨(R u56 Z2831 56),Z7587,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4263 u26 26) u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1175 71),(R (R Z5390 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7019,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3201 126),(R Z7753 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z649,(R Z4530 u102 102),Z649,Z649⟩,⟨(R (R Z1470 u30 30) u61 61),Z5630,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z7240,Z2401,Z2401⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z6811,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z7457,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z321 71),(R Z4080 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1083,Z5287,Z1083,Z1083⟩,⟨(R Z1894 u53 53),Z6923,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2939 57),(R Z7641 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z519,(R (R Z4289 u26 26) u90 90),Z519,Z519⟩,⟨(R (R Z1230 u84 84) u120 120),Z5431,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2204,Z7073,Z2204,Z2204⟩,⟨Z3321,Z7791,Z3321,Z3321⟩⟩,⟨⟨Z681,Z4667,Z681,Z681⟩,⟨(R u126 Z1536 126),(R Z5727 u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7264,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5119 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1752 106),(R Z6841 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2694,(R Z7491 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4136 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1114,(R (R (R Z5329 u26 26) u90 90) u102 102),Z1114,Z1114⟩,⟨Z1949,(R Z6961 u28 28),Z1949,Z1949⟩,⟨(R u57 Z3020 57),(R (R Z7695 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4340,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1364 u28 28),(R Z5474 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z7129 u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3373,(R Z7851 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4939 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1571 63),Z6145,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2502 u104 104) u110 110),Z7309,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z782,Z4985,Z782,Z782⟩,⟨(R (R Z1631 u28 28) u64 64),Z6740,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2582 u52 52),Z7396,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5202 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,Z6884,Z1820,Z1820⟩,⟨Z2772,Z7536,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z415 65),(R Z4219 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R (R Z5361 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2035 40),(R Z6995 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3106,(R Z7738 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z623,(R Z4478 u107 107),Z623,Z623⟩,⟨Z1390,(R Z5589 u107 107),Z1390,Z1390⟩,⟨Z2336,(R Z7192 u28 28),Z2336,Z2336⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3692,Z35,Z35⟩,⟨(R u76 Z803 76),(R (R Z5062 u84 84) u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1653,Z6782,Z1653,Z1653⟩,⟨Z2629,Z7437,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),(R Z3939 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1053 117),(R Z5247 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1858,Z6905,Z1858,Z1858⟩,⟨(R u63 Z2842 63),(R Z7591 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4267 u26 26) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u56 Z1189 56),(R (R Z5397 u26 26) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u106 Z2164 106),Z7026,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3231 63),(R Z7758 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z653,(R Z4591 u107 107),Z653,Z653⟩,⟨Z1481,(R Z5656 u102 102),Z1481,Z1481⟩,⟨Z2408,Z7245,Z2408,Z2408⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z6822,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7465,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z4095,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1099,(R (R Z5313 u26 26) u90 90),Z1099,Z1099⟩,⟨(R u117 Z1911 117),Z6931,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7648 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z531,(R (R Z4294 u26 26) u90 90),Z531,Z531⟩,⟨(R (R Z1234 u84 84) u120 120),Z5436,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2212,Z7084,Z2212,Z2212⟩,⟨Z3328,Z7799,Z3328,Z3328⟩⟩,⟨⟨Z692,(R Z4906 u84 84),Z692,Z692⟩,⟨(R Z1547 u90 90),(R Z5738 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u40 Z2459 40),Z7275,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3528⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3829,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z915 u90 90),(R (R Z5127 u84 84) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,(R Z6847 u28 28),Z1765,Z1765⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7499 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4155 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,(R (R Z5335 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6972 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7701,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z588 76),Z4362,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1369,Z5489,Z1369,Z1369⟩,⟨Z2285,Z7138,Z2285,Z2285⟩,Z3380⟩,⟨⟨(R u7 Z725 7),(R (R Z4945 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,(R Z6493 u28 28),Z1581,Z1581⟩,⟨Z2507,Z7332,Z2507,Z2507⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4953,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,Z6529,Z1600,Z1600⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7350,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u76 Z182 76),Z3840,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z926,(R (R Z5158 u84 84) u107 107),Z926,Z926⟩,⟨Z1791,Z6859,Z1791,Z1791⟩,⟨(R u117 Z2748 117),Z7516,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4168 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1126,(R (R Z5344 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z6981,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4423,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1376,Z5513,Z1376,Z1376⟩,⟨Z2297,Z7154,Z2297,Z2297⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,(R Z5004 u102 102),Z788,Z788⟩,⟨Z1637,Z6751,Z1637,Z1637⟩,⟨Z2598,Z7405,Z2598,Z2598⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z976,Z5210,Z976,Z976⟩,⟨(R u40 Z1829 40),Z6889,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 Z2790 62),(R Z7568 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4254 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7002,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3118 u122 122),(R Z7744 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z632,Z4506,Z632,Z632⟩,⟨Z1427,(R Z5601 u102 102),Z1427,Z1427⟩,⟨(R (R Z2346 u110 110) u125 125),Z7204,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3727,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5071 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1658,Z6795,Z1658,Z1658⟩,⟨(R Z2638 u52 52),(R Z7446 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4059 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1064 117),(R Z5261 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1866 u104 104),Z6910,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7603 u52 52),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z493,(R (R Z4282 u26 26) u90 90),Z493,Z493⟩,⟨(R u56 Z1200 56),(R (R Z5410 u26 26) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7042,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3302 126),(R Z7767 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z670,(R Z4614 u107 107),Z670,Z670⟩,⟨(R Z1495 u125 125),Z5680,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2429,(R Z7253 u28 28),Z2429,Z2429⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨Z876,(R Z5096 u84 84),Z876,Z876⟩,⟨Z1724,Z6833,Z1724,Z1724⟩,⟨Z2659,Z7473,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R (R Z5319 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u40 Z1928 40),Z6943,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2962 121),Z7672,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4308 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1277 121),Z5447,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R Z7118 u28 28),Z2259,Z2259⟩,⟨Z3351,(R Z7813 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z704 u110 110),(R Z4914 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1560 63),(R Z5800 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u40 Z2472 40),(R Z7288 u52 52),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z749 71),Z4960,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),Z6720,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z7358 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,(R (R Z5194 u26 26) u90 90),Z941,Z941⟩,⟨(R Z1813 u107 107),Z6865,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2761 117),Z7521,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4189 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1132 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6985,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7727,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z597 76),(R Z4435 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1381,(R Z5521 u102 102),Z1381,Z1381⟩,⟨(R Z2316 u61 61),Z7167,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z5030,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1641,Z6760,Z1641,Z1641⟩,⟨(R Z2607 u122 122),Z7416,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z294,Z3883,Z294,Z294⟩,⟨(R (R Z996 u28 28) u52 52),Z5235,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1842 u52 52),Z6893,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2816 126),Z7581,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,(R (R Z4259 u26 26) u90 90),Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z7015,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u122 122),(R Z7750 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z644,(R Z4524 u102 102),Z644,Z644⟩,⟨Z1447,Z5625,Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z7224,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z6804 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,(R (R Z7451 u28 28) u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z318 71),Z4067,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R Z5279 u107 107),Z1077,Z1077⟩,⟨(R Z1870 u104 104),Z6920,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2935 57),Z7627,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4286 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1210,Z5424,Z1210,Z1210⟩,⟨Z2194,Z7059,Z2194,Z2194⟩,⟨Z3317,Z7778,Z3317,Z3317⟩⟩,⟨⟨(R Z678 u30 30),Z4651,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1499 u125 125),(R (R Z5718 u102 102) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7258,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,(R Z5108 u84 84),Z887,Z887⟩,⟨(R Z1738 u42 42),Z6838,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,(R Z7486 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),(R Z4132 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1110,(R (R Z5325 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u40 Z1939 40),Z6953,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7691 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4322,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1341,(R Z5458 u102 102),Z1341,Z1341⟩,⟨(R (R Z2268 u12 12) u42 42),Z7124,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3357,(R Z7830 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4929,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1566 63),Z5838,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2490,Z7298,Z2490,Z2490⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),Z4979,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6731,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7369,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R (R (R Z5199 u26 26) u90 90) u107 107),Z958,Z958⟩,⟨(R Z1817 u107 107),(R Z6879 u52 52),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7528 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4199,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1141 7),(R (R Z5356 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z6992 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3102,(R Z7734 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z615,Z4450,Z615,Z615⟩,⟨Z1387,(R Z5536 u102 102),Z1387,Z1387⟩,⟨(R Z2321 u61 61),Z7185,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z800,(R Z5058 u84 84),Z800,Z800⟩,⟨Z1649,Z6775,Z1649,Z1649⟩,⟨(R Z2612 u122 122),(R Z7434 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3903 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1047 u53 53),Z5241,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1852,Z6898,Z1852,Z1852⟩,⟨(R u56 Z2832 56),(R Z7588 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R (R Z4264 u26 26) u90 90),(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨Z1182,(R (R Z5391 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7020 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3203 126),(R Z7755 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z650,(R Z4531 u102 102),Z650,Z650⟩,⟨(R (R Z1471 u30 30) u61 61),Z5632,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,Z7241,Z2402,Z2402⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z6814,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,Z7458,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z322 71),(R Z4087 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨(R Z1895 u53 53),Z6925,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2941 57),(R Z7643 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4290 u26 26) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5432 u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2207,Z7074,Z2207,Z2207⟩,⟨Z3323,(R Z7792 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z683,Z4702,Z683,Z683⟩,⟨(R u126 Z1541 126),(R Z5730 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z7266,Z2454,Z2454⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5120 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1753 106),(R Z6844 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2695,Z7493,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z339 7),(R Z4142 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1115,(R (R Z5332 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1977,Z6964,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7696 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4342,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),(R Z5475 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2282 106),(R Z7130 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3375,(R Z7852 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4940 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1572 63),Z6209,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2503 u110 110),Z7317,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),(R Z4991 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6741,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u52 52),Z7398,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R Z968 u84 84),(R (R Z5203 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1822,Z6885,Z1822,Z1822⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7548,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4221,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6997 u28 28),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3114,(R (R Z7739 u28 28) u52 52),Z3114,Z3114⟩⟩,⟨⟨Z625,Z4486,Z625,Z625⟩,⟨Z1391,Z5590,Z1391,Z1391⟩,⟨Z2339,Z7195,Z2339,Z2339⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,(R (R Z5064 u84 84) u107 107),Z808,Z808⟩,⟨Z1654,(R Z6783 u28 28),Z1654,Z1654⟩,⟨Z2632,Z7440,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3947,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,Z5251,Z1054,Z1054⟩,⟨Z1859,Z6906,Z1859,Z1859⟩,⟨(R u117 Z2863 117),(R Z7593 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u56 Z1191 56),(R (R Z5398 u26 26) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u106 Z2171 106),(R Z7032 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7763 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R Z4594 u107 107),Z654,Z654⟩,⟨Z1484,(R Z5661 u102 102),Z1484,Z1484⟩,⟨(R u63 Z2413 63),(R Z7246 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z5088 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R Z6829 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7467,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u30 30),(R (R Z5314 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1914 117),Z6935,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2955 121),(R Z7649 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4295 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨Z2242,Z7088,Z2242,Z2242⟩,⟨Z3333,Z7800,Z3333,Z3333⟩⟩,⟨⟨(R Z700 u110 110),(R Z4907 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,(R Z5741 u102 102),Z1553,Z1553⟩,⟨Z2461,(R Z7276 u52 52),Z2461,Z2461⟩,Z3530⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5136 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,Z6849,Z1773,Z1773⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4160 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1121,(R (R Z5338 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6973,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7702,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z589 76),Z4371,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨(R u76 Z2286 76),Z7142,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3382⟩,⟨⟨(R u71 Z733 71),(R (R Z4946 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,Z6505,Z1582,Z1582⟩,⟨(R u57 Z2509 57),(R Z7333 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z4955 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u127 127),(R Z6553 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2541 121),(R Z7353 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u76 Z185 76),Z3854,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z935,(R Z5172 u84 84),Z935,Z935⟩,⟨Z1792,Z6860,Z1792,Z1792⟩,⟨(R u117 Z2755 117),Z7518,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4170 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,(R (R Z5345 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z6982 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z7715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4425 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1377,Z5514,Z1377,Z1377⟩,⟨Z2299,Z7155,Z2299,Z2299⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z790 76),(R Z5005 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1638,Z6753,Z1638,Z1638⟩,⟨Z2599,(R Z7409 u52 52),Z2599,Z2599⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨Z982,Z5214,Z982,Z982⟩,⟨(R u40 Z1831 40),Z6890,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 Z2792 62),(R Z7578 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4255 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z7003,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R Z3119 u122 122),(R (R Z7746 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z635,(R (R Z4518 u102 102) u107 107),Z635,Z635⟩,⟨(R u76 Z1430 76),(R Z5602 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2351 62),Z7216,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,(R Z6796 u28 28),Z1659,Z1659⟩,⟨Z2640,(R Z7447 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4060 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1067 117),(R Z5262 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1867 u104 104),Z6911,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7609,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨Z506,(R (R Z4283 u26 26) u90 90),Z506,Z506⟩,⟨(R u56 Z1201 56),Z5419,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7046,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z675 u30 30),Z4622,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1496 u125 125),Z5688,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2431,(R Z7254 u28 28),Z2431,Z2431⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,(R Z5097 u84 84),Z877,Z877⟩,⟨(R Z1734 u42 42),Z6835,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z7483,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1106,(R (R Z5320 u26 26) u90 90),Z1106,Z1106⟩,⟨Z1931,Z6945,Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z7688 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4315,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1279 121),Z5448,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u12 12) u42 42),Z7119,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3352,Z7827,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4915 u84 84),Z705,Z705⟩,⟨(R u63 Z1562 63),Z5817,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2477 u64 64),Z7289,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z4966,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),(R Z6721 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),(R Z7359 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R (R Z5195 u26 26) u90 90),Z942,Z942⟩,⟨Z1814,Z6866,Z1814,Z1814⟩,⟨(R u117 Z2764 117),(R Z7522 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z387,(R (R Z4191 u26 26) u90 90),Z387,Z387⟩,⟨(R u7 Z1135 7),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7728 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),Z4440,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1384,Z5525,Z1384,Z1384⟩,⟨(R Z2318 u61 61),(R Z7168 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z5036,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1642,Z6767,Z1642,Z1642⟩,⟨(R Z2608 u122 122),(R Z7421 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z3884,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1023,(R Z5238 u107 107),Z1023,Z1023⟩,⟨Z1846,Z6894,Z1846,Z1846⟩,⟨Z2825,Z7584,Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R Z4260 u26 26) u90 90),Z440,Z440⟩,⟨(R u71 Z1172 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z7016,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3191 62),(R Z7751 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z646,(R Z4526 u102 102),Z646,Z646⟩,⟨Z1461,Z5626,Z1461,Z1461⟩,⟨(R u62 Z2364 62),(R Z7238 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z6807,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z7453,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z5285,Z1079,Z1079⟩,⟨Z1871,Z6921,Z1871,Z1871⟩,⟨(R u57 Z2936 57),(R Z7630 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4287 u26 26) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1222,Z5425,Z1222,Z1222⟩,⟨Z2196,Z7061,Z2196,Z2196⟩,⟨Z3318,Z7779,Z3318,Z3318⟩⟩,⟨⟨Z679,Z4654,Z679,Z679⟩,⟨(R u126 Z1530 126),(R Z5725 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2451 u127 127),Z7261,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R (R Z5116 u84 84) u102 102),Z897,Z897⟩,⟨(R u106 Z1740 106),(R Z6839 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2664,(R Z7488 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),(R Z4134 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R (R Z5327 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u40 Z1940 40),Z6956,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z3018,(R Z7693 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z581 76),(R Z4334 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1358,(R Z5459 u102 102),Z1358,Z1358⟩,⟨(R u106 Z2279 106),(R Z7126 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3359,Z7831,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4937 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1568 63),Z6001,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2499,Z7300,Z2499,Z2499⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u12 12),(R Z4980 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6733,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z7379,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5200 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,Z6880,Z1818,Z1818⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7529 u28 28) u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z4203,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),(R (R Z5357 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2024 u104 104),(R Z6993 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3103,(R Z7735 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z620,Z4462,Z620,Z620⟩,⟨Z1388,Z5566,Z1388,Z1388⟩,⟨Z2332,Z7189,Z2332,Z2332⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z801 76),(R Z5059 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1650,Z6779,Z1650,Z1650⟩,⟨Z2613,Z7435,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z3915,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1049 u53 53),Z5242,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1853,(R Z6899 u52 52),Z1853,Z1853⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7589 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4265 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1183,(R (R Z5392 u26 26) u90 90),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z7021,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R Z7756 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z651,(R Z4547 u102 102),Z651,Z651⟩,⟨Z1475,Z5633,Z1475,Z1475⟩,⟨(R u63 Z2404 63),Z7242,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z6815,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7461,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z324 71),Z4091,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1097 u30 30),Z5292,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1897 u53 53),Z6926,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2945 57),(R Z7645 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4291 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1232 u120 120),(R Z5434 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2208,Z7075,Z2208,Z2208⟩,⟨Z3324,Z7793,Z3324,Z3324⟩⟩,⟨⟨Z686,(R Z4904 u84 84),Z686,Z686⟩,⟨(R u126 Z1542 126),(R Z5732 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u40 Z2456 40),Z7271,(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R Z913 u84 84),(R Z5121 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1758 106),(R Z6845 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2700,Z7494,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4146 u84 84) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1116,(R (R Z5333 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6965,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3022 57),Z7698,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4343,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1367,(R Z5479 u107 107),Z1367,Z1367⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z7133 u28 28),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3376⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,Z6325,Z1574,Z1574⟩,⟨(R (R Z2504 u104 104) u110 110),Z7320,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z784 u12 12),Z4994,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1633,Z6744,Z1633,Z1633⟩,⟨(R Z2586 u52 52),Z7400,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨Z969,(R (R Z5206 u26 26) u90 90),Z969,Z969⟩,⟨(R u40 Z1823 40),Z6886,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7549,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4227,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2041 40),(R Z6998 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3115,(R Z7740 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z628,Z4488,Z628,Z628⟩,⟨Z1392,Z5591,Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),Z7199,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R Z5065 u84 84),Z811,Z811⟩,⟨Z1655,Z6786,Z1655,Z1655⟩,⟨Z2633,(R Z7442 u52 52),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z307 7),Z3967,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u117 Z1056 117),Z5252,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1860,(R Z6907 u28 28),Z1860,Z1860⟩,⟨(R u117 Z2864 117),(R Z7594 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R (R Z4272 u26 26) u90 90) u102 102),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1193,(R (R Z5401 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u106 Z2177 106),Z7033,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7764 u28 28) u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R Z4595 u107 107),Z657,Z657⟩,⟨Z1485,(R Z5672 u107 107),Z1485,Z1485⟩,⟨(R u63 Z2415 63),Z7247,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R Z5089 u84 84),Z859,Z859⟩,⟨(R u65 Z1704 65),Z6830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z7470,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),(R Z4122 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1102 u30 30),(R (R Z5315 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1919 u102 102),(R Z6936 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2956 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4305 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),Z5438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z7092,Z2247,Z2247⟩,⟨Z3335,(R Z7801 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z701 u110 110),(R Z4908 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1554,(R Z5790 u107 107),Z1554,Z1554⟩,⟨(R u40 Z2463 40),Z7277,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3531⟩⟩,⟨⟨⟨Z164,Z3833,Z164,Z164⟩,⟨Z917,(R (R Z5141 u84 84) u102 102),Z917,Z917⟩,⟨Z1787,Z6852,Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u120 120),Z7513,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4162 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1123,(R (R Z5340 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6975,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7703 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4374,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1372,Z5509,Z1372,Z1372⟩,⟨(R u76 Z2287 76),Z7145,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3384⟩,⟨⟨(R u71 Z736 71),(R (R Z4947 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,Z6517,Z1585,Z1585⟩,⟨(R u57 Z2515 57),Z7334,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37091 ok37091)
