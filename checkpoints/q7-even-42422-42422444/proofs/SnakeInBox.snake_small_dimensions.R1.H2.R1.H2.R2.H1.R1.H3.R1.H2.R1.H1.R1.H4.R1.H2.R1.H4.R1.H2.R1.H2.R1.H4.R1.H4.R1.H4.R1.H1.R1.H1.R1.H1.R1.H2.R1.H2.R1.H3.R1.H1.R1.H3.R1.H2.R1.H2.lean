import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28207 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900803493190074392) (lf 57349) (lf 57349)) (node (lf 1351106279510458404) (lf 8265123239698251857992) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 7674638256163890004000) (lf 114912724033677) (lf 114912724033677)) (lf 206716307161176)) (node (node (lf 112711552868493) (lf 126456320278586) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 134706147213400) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1044931881982099498) (lf 117112149942421) (lf 117112149942421)) (lf 3178785)) (node (node (lf 10256632912558071889926) (lf 819749698637578284) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691405471) (lf 738671705165316116) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 1044943977952362558) (lf 53332287299617) (lf 53332287299617)) (lf 3391829)) (node (node (lf 11208532131) (lf 1026943867054456884) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 127554354970646) (lf 117111747289221) (lf 117111747289221)) (lf 136355080093896) (lf 15301640203))) (node (node (node (lf 1597579) (lf 954846692342661144) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 1103475376589717516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 1044957170078826528) (lf 7449731143) (lf 7449731143)) (lf 1941693)) (node (node (lf 1433739) (lf 125357748158536) (lf 1433739) (lf 1433739)) (node (lf 135802102669479) (lf 666609716570521612) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 882806693846089776) (lf 66526426865737) (lf 66526426865737)) (lf 3326251)) (node (node (lf 10404369013426501148682) (lf 8043681230626878980140) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691421857) (lf 7231862348601457147924) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007363) (lf 1071984267951456326) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 3557072901) (lf 8412580088802280210486) (lf 3557072901) (lf 3557072901)) (node (lf 13490512067) (lf 909831583300042774) (lf 13490512067) (lf 13490512067)) (lf 15906480301) (lf 112155286732811))) (node (node (node (lf 10000375941) (lf 136350985551916) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1103472079396962336) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1044931881579446308) (lf 6510223437) (lf 6510223437)) (lf 3318163)) (node (node (lf 14026940557) (lf 14228111444) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261784) (lf 720652912099065868) (lf 136352328261784) (lf 136352328261784)) (node (lf 122060489244826) (lf 7674755358550294872112) (lf 122060489244826) (lf 122060489244826)) (lf 3391803)) (node (node (lf 6375596059) (lf 1008906378532012084) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 7231916391796985692180) (lf 6644342851) (lf 6644342851)) (lf 9003074083391570215076) (lf 3539321)) (node (node (lf 100617059360931) (lf 8412580091001303466042) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490512069) (lf 738675007189975066) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 1026922976333217803))) (node (node (node (lf 13423018128) (lf 109963377180726) (lf 13423018128) (lf 13423018128)) (node (lf 4362477585) (lf 134701583630378) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 909828290939273254) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 945853788618653843) (lf 819749693805723692) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 846779546229620890) (lf 909828289194442764) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 909835988728627270) (lf 123710025195727) (lf 123710025195727)) (lf 3162439)) (node (node (lf 87046201075363972919787536) (lf 1035933474257109044) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 8781559987581718446100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 127008828350631) (lf 1138740)) (node (node (lf 10994520702001000833034) (lf 8486529196882861523002) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698537163) (lf 7674755346455666966554) (lf 14698537163) (lf 14698537163)) (lf 2007269) (lf 102264782405656)))) (node (node (node (node (lf 155659) (lf 7822239225953552613400) (lf 155659) (lf 155659)) (node (lf 1351106279510409228) (lf 1008918475173527628) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062963875027697804) (lf 101165807894560) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136905775456441)) (node (node (lf 7527046280383705464964) (lf 112163071557696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 5682263784414951669772) (lf 29140480991253) (lf 29140480991253)) (node (lf 134154714382484) (lf 7453367404769078444074) (lf 134154714382484) (lf 134154714382484)) (lf 3227943)) (node (node (lf 18143619768341) (lf 8264979109117012951084) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299327662) (lf 127553281114132) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140752589668560) (lf 936853182003937342) (lf 140752589668560) (lf 140752589668560)) (lf 3342681)) (node (node (lf 11476983971) (lf 1035953265466703924) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 909820588183601174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040681643) (lf 1032203))) (node (node (node (lf 873787397950750852) (lf 1116976278928293912) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8707709974640019669132) (lf 1103478675661520916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966989007) (lf 7453232293481722200100) (lf 14966989007) (lf 14966989007)) (lf 1720444884563640382)) (node (node (lf 1695919) (lf 116561923440716) (lf 1695919) (lf 1695919)) (node (lf 1107986675685277862) (lf 738667307118805004) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287234073) (lf 101166881636400) (lf 53332287234073) (lf 53332287234073)) (lf 3457325)) (node (node (lf 837756402512576650) (lf 8265096202707324796972) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691323553) (lf 738671708655091732) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 127556905533514) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 125905692565667) (lf 8265096208204882935862) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 127556502716438) (lf 15503777987) (lf 15503777987)) (lf 8523735119) (lf 125351036878855))) (node (node (node (lf 13221666949) (lf 12885426228) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 1103475378200330276) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 127555698196516) (lf 114912858317001) (lf 114912858317001)) (lf 3383707)) (node (node (lf 11879587985) (lf 136354072559706) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629418) (lf 7453223273088327909388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794715) (lf 1044949474571059248) (lf 794715) (lf 794715)) (lf 3277119)) (node (node (lf 10805829787) (lf 918836583665713204) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 792714904183635988) (lf 14161584323) (lf 14161584323)) (lf 13208400242012121219142) (lf 3359103)) (node (node (lf 126455515504802) (lf 8265042167208377647162) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399365) (lf 7453250302382673575962) (lf 14027399365) (lf 14027399365)) (lf 2023669) (lf 900825483422728199))) (node (node (node (lf 352267) (lf 123157516910646) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 16443179096) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 127555698212902) (lf 14295916691) (lf 14295916691)) (lf 3277077)) (node (node (lf 10182836929063844724740) (lf 954857684640104492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953559213) (lf 7453340366678639755276) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 111063023157322) (lf 14967070879) (lf 14967070879)) (lf 3293511)) (node (node (lf 123705863905425) (lf 1008916274136809524) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853827) (lf 1044957169273520148) (lf 117111478853827) (lf 117111478853827)) (lf 9076870068535266394310) (lf 12482723851)) (node (node (lf 11611234467) (lf 8265042170506912530496) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 127553684307994) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495) (lf 116558433779736)))) (node (node (node (node (lf 548883) (lf 8264979098121896673304) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 8486529211176512684116) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 7453367399271520305184) (lf 5436465227) (lf 5436465227)) (lf 1153058410315284664)) (node (node (lf 647199) (lf 125357211287616) (lf 647199) (lf 647199)) (node (lf 169328347742228) (lf 6272559594774731063308) (lf 169328347742228) (lf 169328347742228)) (node (lf 14899888326) (lf 909820589123387434) (lf 14899888326) (lf 14899888326)) (lf 3424553)) (node (node (lf 10805780629) (lf 7379562415175108132908) (lf 10805780629) (lf 10805780629)) (node (lf 860289795624386718) (lf 1044919785877618708) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140752589553824) (lf 909834882774548548) (lf 140752589553824) (lf 140752589553824)) (lf 3342687)) (node (node (lf 15235113123) (lf 7379535399074901999670) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 891809487940616214) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 130857723052202) (lf 918828887084204043))) (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 134700107235348) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1044928583044513828) (lf 16040714443) (lf 16040714443)) (lf 17249018049)) (node (node (lf 3288473613) (lf 126457528238156) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 76971719704588) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987383320) (lf 7453340386469849055280) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3424565)) (node (node (lf 8043618172539877081226) (lf 954857687458938924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557171361) (lf 7231871355800711905300) (lf 106115557171361) (lf 106115557171361)) (node (lf 195719848296484) (lf 130857453863000) (lf 195719848296484) (lf 195719848296484)) (lf 3539313)) (node (node (lf 1026915284114751620) (lf 1008906380545622070) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 127556905418774) (lf 44535120453701) (lf 44535120453701)) (lf 16040911055) (lf 837769590141796363))) (node (node (node (lf 581639) (lf 14630469684) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 1103490771363348516) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 828755801064947750) (lf 114912724066449) (lf 114912724066449)) (lf 3260685)) (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 7453232280287582666764) (lf 105016045559979) (lf 105016045559979)) (node (lf 794701) (lf 891817192172601406) (lf 794701) (lf 794701)) (lf 3440961)) (node (node (lf 14966579355) (lf 1116994970222805044) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 7453340371076686266388) (lf 15235342531) (lf 15235342531)) (lf 128108608643271) (lf 3473791)) (node (node (lf 3288653861) (lf 8265096210403906191418) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 792718202718519322) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 1026937269984591883))) (node (node (node (lf 1400971) (lf 12214845494) (lf 1400971) (lf 1400971)) (node (lf 105564995960976) (lf 134703328460868) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 7453376409769309945894) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 117108257235077) (lf 1035922479140732972) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 7453376395475658784780) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 127557308973136) (lf 6510338129) (lf 6510338129)) (lf 3162443)) (node (node (lf 1008894837821472912) (lf 1035940071326974004) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182403) (lf 909815090625380374) (lf 125908377182403) (lf 125908377182403)) (lf 136904835916005) (lf 13690830859)) (node (node (lf 12550758563) (lf 9150593972437638709312) (lf 12550758563) (lf 12550758563)) (node (lf 5167996941) (lf 738678305724858400) (lf 5167996941) (lf 5167996941)) (lf 7986798647) (lf 126454038577176)))) (node (node (node (node (lf 1335429) (lf 8265096191712208519192) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 1117015861346893920) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 7674755349754201849888) (lf 5302214727) (lf 5302214727)) (lf 2105581)) (node (node (lf 1302673) (lf 112163608428616) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 7231790286609372577804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104774) (lf 1044949474168406058) (lf 135254830104774) (lf 135254830104774)) (lf 3195179)) (node (node (lf 101165808427156) (lf 9150449846254446313516) (lf 101165808427156) (lf 101165808427156)) (node (lf 175926223028256) (lf 1044923084412551188) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876195) (lf 1044946177512521798) (lf 1876195) (lf 1876195)) (lf 3457381)) (node (node (lf 55528894275619) (lf 9150422830154240180278) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 127555160375318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941709) (lf 94566456066059))) (node (node (node (lf 1155205) (lf 119858310889516) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 134700912082966) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 7305703376888051138596) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 5436219409) (lf 123159530176596) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 7453178237092054122508) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 1044942877501194288) (lf 122610245066907) (lf 122610245066907)) (lf 3408183)) (node (node (lf 4228128799) (lf 1026915281496997932) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 747678907909849108) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 130307497435301) (lf 3408249)) (node (node (lf 1368103) (lf 1116992771602710582) (lf 1368103) (lf 1368103)) (node (lf 1477229061658452038) (lf 7453205266386399789082) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 24696963152) (lf 918836583665713163))) (node (node (node (lf 10201727108) (lf 16643981364) (lf 10201727108) (lf 10201727108)) (node (lf 4362477615) (lf 134702523793446) (lf 4362477615) (lf 4362477615)) (node (lf 8265082710607389065360) (lf 792724799788285990) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3211535)) (node (node (lf 12013707411) (lf 15301853284) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 828759097855049740) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 127556101013566) (lf 69825364451407) (lf 69825364451407)) (lf 3178821)) (node (node (lf 53330676293657) (lf 954868679756480564) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530236715075) (lf 1044943975133790228) (lf 55530236715075) (lf 55530236715075)) (lf 135805324288199) (lf 10201686040)) (node (node (lf 19864616996) (lf 8412724206189379584058) (lf 19864616996) (lf 19864616996)) (node (lf 13893214411) (lf 7453340374375221149722) (lf 13893214411) (lf 13893214411)) (lf 1859763) (lf 125352782102539))) (node (node (node (lf 9887797105876965343236) (lf 116560715481146) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 134704133767248) (lf 3959857203) (lf 3959857203)) (node (lf 5973385237) (lf 8781559997477323096102) (lf 5973385237) (lf 5973385237)) (lf 3195163)) (node (node (lf 116558232961156) (lf 7084369473998944649260) (lf 116558232961156) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 8191264172823892541452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 127558248497246) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 1335331) (lf 1035944469373550644) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 792723697592205334) (lf 125908377215173) (lf 125908377215173)) (lf 1117020816129425608) (lf 14630469643)) (node (node (lf 26941055131661) (lf 7822338331533634011208) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 7453250305681208459296) (lf 114912724082885) (lf 114912724082885)) (lf 2023655) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 155653) (lf 954846689523826712) (lf 155653) (lf 155653)) (node (lf 11068262641749675245580) (lf 8486511190180933402696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 792721501253402656) (lf 130306155323533) (lf 130306155323533)) (lf 25233924214)) (node (node (lf 112711552835717) (lf 136351925076026) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 134705745477726) (lf 12550824099) (lf 12550824099)) (node (lf 134154714497220) (lf 909828291207708714) (lf 134154714497220) (lf 134154714497220)) (lf 3211553)) (node (node (lf 10256632915856673923078) (lf 7084387488397454164012) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911309487) (lf 792714901499068436) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490641) (lf 7674755366246876266558) (lf 141302345490641) (lf 141302345490641)) (lf 3178841)) (node (node (lf 11476967587) (lf 1035951066443415604) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 101166210138134) (lf 125907840311429) (lf 125907840311429)) (lf 136355080077512) (lf 15435874315))) (node (node (node (lf 1335443) (lf 8412724187497681911832) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 1103478675124649996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1071984265401319456) (lf 7449862223) (lf 7449862223)) (lf 140753864851644)) (node (node (lf 1695883) (lf 126457259802696) (lf 1695883) (lf 1695883)) (node (lf 855785096552530086) (lf 8191020978444014092300) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972287513) (lf 891813893100847152) (lf 48933972287513) (lf 48933972287513)) (lf 3375405)) (node (node (lf 120407194820755) (lf 8412616112101741101100) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389105) (lf 7305649324896429572116) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 8191291228506517274698) (lf 15504007331) (lf 15504007331)) (lf 3162479)) (node (node (lf 6778429477) (lf 9150449851752004452406) (lf 6778429477) (lf 6778429477)) (node (lf 127007083520195) (lf 104459510726678) (lf 127007083520195) (lf 127007083520195)) (lf 1957999) (lf 116553870114827))) (node (node (node (lf 11074117765) (lf 11543756844) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1103492970118201376) (lf 11879702699) (lf 11879702699)) (node (lf 6510223433) (lf 855785095276511268) (lf 6510223433) (lf 6510223433)) (lf 3449251)) (node (node (lf 1319057) (lf 123159932829786) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 1044923083875680268) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 909823887658270768) (lf 122060489179290) (lf 122060489179290)) (lf 3440955)) (node (node (lf 4228112407) (lf 1026920777309929524) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7305703368091958116372) (lf 5033746499) (lf 5033746499)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 127005875298467) (lf 8486367067296275890234) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035271) (lf 828753601236353050) (lf 128107132035271) (lf 128107132035271)) (lf 811059) (lf 1116994971498381370))) (node (node (node (lf 1138699) (lf 112162400469046) (lf 1138699) (lf 1138699)) (node (lf 532529) (lf 134701986283568) (lf 532529) (lf 532529)) (node (lf 1745107) (lf 936849888703545382) (lf 1745107) (lf 1745107)) (lf 3178773)) (node (node (lf 1220629) (lf 864785690750517292) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 936849886958714892) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321423) (lf 108863999901766) (lf 15101321423) (lf 15101321423)) (lf 3211591)) (node (node (lf 106113677910169) (lf 918844280247222324) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 1044949472692011028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805726941351) (lf 12214255623)) (node (node (lf 10994520702000933650442) (lf 1026922978078392378) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 909811793030365210) (lf 14698504387) (lf 14698504387)) (lf 2007253) (lf 105563317338136)))) (node (node (node (node (lf 286731) (lf 8264961083723387158552) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 8412724220483030745172) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 127555698163744) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303956185273)) (node (node (lf 139275) (lf 116561118134336) (lf 139275) (lf 139275)) (node (lf 169328347856932) (lf 5903624713299868942348) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967005383) (lf 7453376411968333201450) (lf 14967005383) (lf 14967005383)) (lf 3260711)) (node (node (lf 48929945346069) (lf 8412553061706957799468) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299327646) (lf 6051225691885624573972) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709957996704) (lf 1044949475510583358) (lf 123709957996704) (lf 123709957996704)) (lf 3244383)) (node (node (lf 12013854883) (lf 1117018059967332404) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 93464394285078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15235375275) (lf 94561490010123))) (node (node (node (lf 1089541) (lf 11543150636) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1103486372243030036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 1044926384021225508) (lf 16040730831) (lf 16040730831)) (lf 1720444884563509310)) (node (node (lf 927837191354318986) (lf 119860458373196) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1107989974287311014) (lf 765688905285681164) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526963769369) (lf 127555698294832) (lf 66526963769369) (lf 66526963769369)) (lf 3522861)) (node (node (lf 981871590588432522) (lf 8412670155297269645356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744817) (lf 1044925283435839508) (lf 141300197744817) (lf 141300197744817)) (node (lf 195719848542276) (lf 1071967769371279434) (lf 195719848542276) (lf 195719848542276)) (lf 3441009)) (node (node (lf 125905692565637) (lf 954863185017077814) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 127556636950550) (lf 15503843527) (lf 15503843527)) (lf 69826438291535) (lf 125351036878859))) (node (node (node (lf 13221798021) (lf 13422362676) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1103478676735262756) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 7453340379872779288612) (lf 123709085573325) (lf 123709085573325)) (lf 3178765)) (node (node (lf 14027071633) (lf 14630764634) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629402) (lf 738667310608580620) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 745557) (lf 999895880608448560) (lf 745557) (lf 745557)) (lf 3350935)) (node (node (lf 12819112095) (lf 1008908577555300404) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1044931880505704468) (lf 15235326147) (lf 15235326147)) (lf 13208400242012121219110) (lf 3383707)) (node (node (lf 126456052375714) (lf 900822188511789114) (lf 126456052375714) (lf 126456052375714)) (node (lf 15638012101) (lf 765696604954247194) (lf 15638012101) (lf 15638012101)) (lf 2007267) (lf 918844280247222279))) (node (node (node (lf 614411) (lf 125356540198966) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 16443572408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794259) (lf 1071957877524906022) (lf 1794259) (lf 1794259)) (lf 3326229)) (node (node (lf 10182981044251920580612) (lf 981879282806980652) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105565801365676) (lf 855760900920426508) (lf 105565801365676) (lf 105565801365676)) (node (lf 1008928926708908190) (lf 999910180299456586) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342663)) (node (node (lf 123708011454617) (lf 1035937872303685684) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571876035) (lf 1071984264596013076) (lf 125907571876035) (lf 125907571876035)) (lf 9076870068535266394278) (lf 12483387450)) (node (node (lf 12550774955) (lf 900825487046672448) (lf 12550774955) (lf 12550774955)) (node (lf 5436448843) (lf 1071941381092212762) (lf 5436448843) (lf 5436448843)) (lf 8121147447) (lf 119856968712216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822284261949826400280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 1026937271729553492) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 1044942876427452448) (lf 5436465223) (lf 5436465223)) (lf 1121531563521933496)) (node (node (lf 647215) (lf 126456722931776) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 6493920523659648335884) (lf 1499191) (lf 1499191)) (node (lf 16510599378) (lf 8191264189316566958122) (lf 16510599378) (lf 16510599378)) (lf 3457321)) (node (node (lf 101715631349909) (lf 7822284272944942678060) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 6051252713483388846100) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1044946177378304068) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 7822257256844736544822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 909823886718533654) (lf 1630279) (lf 1630279)) (lf 129757540335786) (lf 981879282806915083))) (node (node (node (lf 2483200005) (lf 109962706092076) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 1103503964429336596) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 828759099465662500) (lf 14966972615) (lf 14966972615)) (lf 17248821441)) (node (node (lf 5435957261) (lf 136353133035596) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297241) (lf 127552744243212) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 855780692129726512) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 1302559) (lf 8412697176895033917484) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 7305658332095684329492) (lf 106115288670369) (lf 106115288670369)) (lf 128108474425509) (lf 3359091)) (node (node (lf 125355399856260) (lf 8486529194683838267446) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 127557308121110) (lf 48933166964805) (lf 48933166964805)) (lf 16040911023) (lf 1026920777309929483))) (node (node (node (lf 10268844165) (lf 15033172020) (lf 10268844165) (lf 10268844165)) (node (lf 16040452263) (lf 1103496268921569316) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 7453250308979743342630) (lf 123709085556881) (lf 123709085556881)) (lf 3293453)) (node (node (lf 1812111379) (lf 15033417824) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 7453250294686092181516) (lf 103916399583387) (lf 103916399583387)) (node (lf 696397) (lf 909831590682116158) (lf 696397) (lf 696397)) (lf 3473729)) (node (node (lf 14966841503) (lf 102263037575220) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 855765298966937620) (lf 14161633475) (lf 14161633475)) (lf 135805726957799) (lf 3539327)) (node (node (lf 162730942447652) (lf 954865384040333370) (lf 162730942447652) (lf 162730942447652)) (node (lf 99739700883462732043010058) (lf 909828290133966874) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635) (lf 116556688949259))) (node (node (node (lf 1663115) (lf 105565599039546) (lf 1663115) (lf 1663115)) (node (lf 105564995944592) (lf 134705745264708) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 7674755353052736733222) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 83572884127876) (lf 1116987273641361452) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956087) (lf 1044943974596919308) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338081) (lf 122058139484248) (lf 6510338081) (lf 6510338081)) (lf 3195211)) (node (node (lf 1008911880453079192) (lf 112158642372660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747322053) (lf 87966836064278) (lf 117111747322053) (lf 117111747322053)) (lf 128108608659657) (lf 13691347020)) (node (node (lf 6862972516324592599178) (lf 1008911878103760960) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448837) (lf 1044925284241145888) (lf 5436448837) (lf 5436448837)) (lf 16712130791) (lf 136349643374616)))) (node (node (node (node (lf 1597573) (lf 8412670144302153367576) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1035953267077333092) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 1044946174962384928) (lf 6375989323) (lf 6375989323)) (lf 2105533)) (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 7305577262904345001996) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 999892582073565226) (lf 53332287332425) (lf 53332287332425)) (lf 3244331)) (node (node (lf 1269787) (lf 864785694911365164) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 6125057704176870785044) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 1044949476047454278) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 3557138469) (lf 7379562420672666271798) (lf 3557138469) (lf 3557138469)) (node (lf 12027736546106405347334) (lf 111063023042582) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1941677) (lf 102258474123275))) (node (node (node (lf 1220741) (lf 123156845821996) (lf 1220741) (lf 1220741)) (node (lf 7449468971) (lf 134701180551190) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 7453277329477995986980) (lf 53331750412365) (lf 53331750412365)) (lf 3227907)) (node (node (lf 1187981) (lf 125358553464916) (lf 1187981) (lf 1187981)) (node (lf 1116998273120780440) (lf 693631314334793740) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 7453376415266868084784) (lf 122610245001371) (lf 122610245001371)) (lf 3424567)) (node (node (lf 6375612447) (lf 1035922480751755308) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 6494019607249497178132) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9003074085041039229124) (lf 3424633)) (node (node (lf 6912598055) (lf 7379562422871689527354) (lf 6912598055) (lf 6912598055)) (node (lf 1477229061658452036) (lf 720660608680460314) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 24696963120) (lf 954865381221548043))) (node (node (node (lf 109961364504708) (lf 1032244) (lf 109961364504708) (lf 109961364504708)) (node (lf 4362477613) (lf 134701315194918) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 855785095410728998) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244303)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221098) (lf 7453277316283856453644) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393756454942) (lf 909834889216999492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195205)) (node (node (lf 10625612834976808763408) (lf 981890277923356724) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55530505183301) (lf 7674755343157132083220) (lf 55530505183301) (lf 55530505183301)) (lf 128108608413863) (lf 864774695634010119)) (node (node (lf 1400875) (lf 8486511182484352008250) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 855768597501820954) (lf 120410282221763) (lf 120410282221763)) (lf 1728691) (lf 94568200896536))) (node (node (node (lf 81000834017446539126980612) (lf 119859250413626) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 134705745363024) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 936839987864404006) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 116558434312324) (lf 7527091331768779194412) (lf 116558434312324) (lf 116558434312324)) (node (lf 96114251527134608588390430) (lf 1044946173620207628) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510288977) (lf 130857454469230) (lf 6510288977) (lf 6510288977)) (lf 3211601)) (node (node (lf 2617548835) (lf 116556688949300) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 101166075904022) (lf 117111478853765) (lf 117111478853765)) (lf 136355080093924) (lf 14630871130)) (node (node (lf 24741897609229) (lf 8043699260418551283784) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7231916398394055458848) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 286725) (lf 1008889885857579032) (lf 286725) (lf 286725)) (node (lf 1351106279510458380) (lf 1008916276150272072) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062963875027697860) (lf 1044931881311010848) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 206716307161176)) (node (node (lf 774698310208405636) (lf 12483280954) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 134706148212846) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497172) (lf 127555698245674) (lf 134154714497172) (lf 134154714497172)) (lf 3244321)) (node (node (lf 10256632915856606773254) (lf 7379535393577343860780) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911309471) (lf 909808493555531796) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025113761) (lf 909831584239665214) (lf 123710025113761) (lf 123710025113761)) (lf 3227993)) (node (node (lf 12013838499) (lf 1117015860944044084) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 909818389160312854) (lf 125908377182341) (lf 125908377182341)) (lf 15906660555) (lf 16643981323))) (node (node (node (lf 1597587) (lf 8486511163792654336024) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 134705744805900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 6494001601647080685604) (lf 14027448523) (lf 14027448523)) (lf 69826438225983)) (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 1044916486805815308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 909828291610361904) (lf 66526426865689) (lf 66526426865689)) (lf 3391789)) (node (node (lf 120409073901723) (lf 900814491930394668) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 7453223277486374420500) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859779) (lf 1044949476315889738) (lf 1859779) (lf 1859779)) (lf 3285391)) (node (node (lf 6778298373) (lf 8265042165009354391606) (lf 6778298373) (lf 6778298373)) (node (lf 15503794375) (lf 127556100014102) (lf 15503794375) (lf 15503794375)) (lf 8523735143) (lf 119852807651339))) (node (node (node (lf 13221601413) (lf 12214255668) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 134700912541728) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 909828290805055524) (lf 5436416017) (lf 5436416017)) (lf 3482023)) (node (node (lf 1450129) (lf 125358956118106) (lf 1450129) (lf 1450129)) (node (lf 34638576050203) (lf 6272631652368769122316) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 8191264192615101841456) (lf 120410617757850) (lf 120410617757850)) (lf 3522875)) (node (node (lf 6375596055) (lf 1035927976698888244) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 7453277320681902964756) (lf 13356277955) (lf 13356277955)) (lf 1892455) (lf 3219847)) (node (node (lf 127005875364007) (lf 9150449853951027707962) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 7453232287984164061210) (lf 14027399367) (lf 14027399367)) (lf 679987) (lf 102263037575179))) (node (node (node (lf 106507) (lf 116560447045686) (lf 106507) (lf 106507)) (node (lf 401425) (lf 134702926594110) (lf 401425) (lf 401425)) (node (lf 14698586323) (lf 101166210547750) (lf 14698586323) (lf 14698586323)) (lf 3195157)) (node (node (lf 46732801155093) (lf 900814488306352172) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559227) (lf 101164465717260) (lf 12953559227) (lf 12953559227)) (node (lf 15101321375) (lf 127556637884486) (lf 15101321375) (lf 15101321375)) (lf 3227975)) (node (node (lf 123705863954585) (lf 954873077803057204) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115943859833552900) (lf 127553281654804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407143297191) (lf 12214255627)) (node (node (lf 11745468587) (lf 1116994970625966138) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 1044946174559731738) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543) (lf 109961363914776)))) (node (node (node (node (lf 548875) (lf 8412535036313332006936) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 8486511196778003169364) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027648652) (lf 7453340377673756033056) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153058410315284712)) (node (node (lf 253969) (lf 119859653066816) (lf 253969) (lf 253969)) (node (lf 169328347856916) (lf 6051198665889813790732) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716423) (lf 1044943976610185258) (lf 16577716423) (lf 16577716423)) (lf 3309863)) (node (node (lf 48930482233367) (lf 8486340038001930223660) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144299262110) (lf 7453178241490100633620) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668512) (lf 999903577189843006) (lf 140752589668512) (lf 140752589668512)) (lf 3277151)) (node (node (lf 15235080355) (lf 125352782102580) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 127554757672982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857723248842) (lf 819749693805658123))) (node (node (node (lf 1409392645) (lf 100067101294636) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1103492969312894996) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7453250307880231714852) (lf 13893198023) (lf 13893198023)) (lf 1720444884026638398)) (node (node (lf 1187857) (lf 123158993305676) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 792710503452557324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426767385) (lf 7231979457584931782704) (lf 66526426767385) (lf 66526426767385)) (lf 3375413)) (node (node (lf 981886983952621706) (lf 8486457131592242069548) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 141300197744801) (lf 6494001592850987663380) (lf 141300197744801) (lf 141300197744801)) (node (lf 195719848542244) (lf 127557308186704) (lf 195719848542244) (lf 195719848542244)) (lf 3457393)) (node (node (lf 94569074278532) (lf 8412724203990356328502) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177416278210) (lf 936859778536783894) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 69826438291503) (lf 126453166161972))) (node (node (node (lf 188423) (lf 13690830900) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 134702523777060) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 909817290588504100) (lf 123709085573321) (lf 123709085573321)) (lf 3195149)) (node (node (lf 14027202705) (lf 125359358771296) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814563866) (lf 1044925282898968588) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 745549) (lf 127555160703024) (lf 745549) (lf 745549)) (lf 3375425)) (node (node (lf 14966595743) (lf 1026922976333217844) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 909828289731313684) (lf 13624729795) (lf 13624729795)) (lf 13208400242012120989734) (lf 3408255)) (node (node (lf 126456052433063) (lf 8043699252721969889338) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638077641) (lf 1044928582373425178) (lf 15638077641) (lf 15638077641)) (lf 2007251) (lf 109959619084299))) (node (node (node (lf 1155211) (lf 126456051843126) (lf 1155211) (lf 1155211)) (node (lf 105564995961004) (lf 134702925807678) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728707) (lf 7453340380972290916390) (lf 1728707) (lf 1728707)) (lf 3162391)) (node (node (lf 83418980840614172431630340) (lf 1008900880973856812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 7453367388276404027404) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 127556906319946) (lf 1843297) (lf 1843297)) (lf 3424585)) (node (node (lf 123708011454609) (lf 109959619084340) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 909811792090447894) (lf 117111747289283) (lf 117111747289283)) (lf 9076843046387410583718) (lf 12885426187)) (node (node (lf 11745452195) (lf 954868682575216704) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 6493992592248802672672) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679) (lf 123155503644696)))) (node (node (node (node (lf 1138821) (lf 7822320290746845429784) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 1035944470984310868) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 7453376406470775062560) (lf 6376005711) (lf 6376005711)) (lf 1153058410180968632)) (node (node (lf 81605370723245044590002182) (lf 136352327729216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 828743704692031500) (lf 34638307581975) (lf 34638307581975)) (node (lf 16510501062) (lf 1044946175633473578) (lf 16510501062) (lf 16510501062)) (lf 3522857)) (node (node (lf 12416393365) (lf 8412580083304722071596) (lf 12416393365) (lf 12416393365)) (node (lf 35738356162593) (lf 7453205263087864905748) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 936856480538820676) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 1351717) (lf 8264979114614571089974) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 936845484885409814) (lf 56630151028807) (lf 56630151028807)) (lf 130857051963562) (lf 1026915279751708679))) (node (node (node (lf 4630683653) (lf 112161729380396) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 134705744871444) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 7010555471708161441828) (lf 16040714439) (lf 16040714439)) (lf 141303889002688)) (node (node (lf 3288604689) (lf 13691240524) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184537) (lf 6272586616372495335436) (lf 136902151184537) (lf 136902151184537)) (node (lf 6376087579) (lf 7453367408067613327408) (lf 6376087579) (lf 6376087579)) (lf 3522869)) (node (node (lf 2214846491) (lf 8412724198492798189612) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 7453232284685629177876) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 125909316706469) (lf 3252619)) (node (node (lf 1026915284114751620) (lf 1026920779055136822) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 15569977366) (lf 48933703852103) (lf 48933703852103)) (lf 131407076245678) (lf 1026920779927552054))) (node (node (node (lf 13490135173) (lf 15301640244) (lf 13490135173) (lf 13490135173)) (node (lf 16040583343) (lf 134701180977188) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 828759099599880230) (lf 123709085524113) (lf 123709085524113)) (lf 3326221)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 765688908372852748) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 936853188446388286) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 999903581619609754) (lf 900825483422728244) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8338874188302428700867) (lf 1044939577087213588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407277777095) (lf 1138695)) (node (node (lf 19864535076) (lf 8265123232001670463546) (lf 19864535076) (lf 19864535076)) (node (lf 12175202411205714526218) (lf 101165405241370) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2023603) (lf 1117012563684425818))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 134703462678598) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 909818390100131878) (lf 1744981) (lf 1744981)) (lf 3326231)) (node (node (lf 116558434312338) (lf 94566456131628) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956063) (lf 7674755338759085572108) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 15570763864) (lf 53332690018385) (lf 53332690018385)) (lf 3244363)) (node (node (lf 1008911880453079184) (lf 1008922871206674484) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840344261) (lf 127554086502422) (lf 125907840344261) (lf 125907840344261)) (lf 136904835915977) (lf 14227767307)) (node (node (lf 1417261) (lf 1026926276613275712) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 828753601639006240) (lf 44535388872717) (lf 44535388872717)) (lf 2040055) (lf 10201579544)))) (node (node (node (node (lf 1204363) (lf 8486457120597125791768) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 1103463281961631756) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 1044949473497317408) (lf 7449731147) (lf 7449731147)) (lf 2007277)) (node (node (lf 1695889) (lf 119860189937736) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 7453151215494289850380) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 127554758049834) (lf 66526963769429) (lf 66526963769429)) (lf 3260715)) (node (node (lf 10404224882845061103626) (lf 7527172396562072010796) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691421881) (lf 6272631656766815633428) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 127556637098054) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 3020201989) (lf 7822284278442500816950) (lf 3020201989) (lf 3020201989)) (node (lf 12027736546106338197510) (lf 12348751894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906676941) (lf 102263909990452))) (node (node (node (lf 1351813) (lf 125355869110316) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 16442392598) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 7674638258362913259556) (lf 6510223439) (lf 6510223439)) (lf 3252619)) (node (node (lf 10805715085) (lf 126458065109076) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475160) (lf 6493974566855176880140) (lf 136351858475160) (lf 136351858475160)) (node (lf 120410684874907) (lf 891809489148756016) (lf 120410684874907) (lf 120410684874907)) (lf 3522871)) (node (node (lf 2080595991) (lf 837769590141796404) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7453250299084138692628) (lf 4765294659) (lf 4765294659)) (lf 9003074085041039229092) (lf 3449251)) (node (node (lf 6912663591) (lf 7822284280641524072506) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614661) (lf 1044923084815204378) (lf 114912455614661) (lf 114912455614661)) (lf 24696717360) (lf 981886979388424203))) (node (node (node (lf 13422952580) (lf 102266795671606) (lf 13422952580) (lf 13422952580)) (node (lf 401453) (lf 134705745018918) (lf 401453) (lf 401453)) (node (lf 1008921229322158224) (lf 882806693175001126) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260687)) (node (node (lf 12013756563) (lf 15436071014) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221082) (lf 792710506137124876) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357382577569822) (lf 107764488273988) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227973)) (node (node (lf 10625756950164884619280) (lf 1008911876090232884) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042054213) (lf 8191264177221939052564) (lf 55531042054213) (lf 55531042054213)) (lf 131407143526599) (lf 11543085067)) (node (node (lf 90067113590792198824411146) (lf 9150593969139103825978) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 7453376403172240179226) (lf 13758980291) (lf 13758980291)) (lf 1108019663920054450) (lf 10200973336))) (node (node (node (lf 9887797121270329483274) (lf 123157785346106) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550856883) (lf 134705073340504) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 7453277332776530870314) (lf 5704818709) (lf 5704818709)) (lf 3277083)) (node (node (lf 84022336846697872777953286) (lf 8412535047308448284716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405495) (lf 127552744783884) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510288929) (lf 7453367415764194721854) (lf 6510288929) (lf 6510288929)) (lf 3244369)) (node (node (lf 2885984291) (lf 1008926169741606964) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 909817289648668694) (lf 125907571875973) (lf 125907571875973)) (lf 128108541542600) (lf 15033171979)) (node (node (lf 26941055082509) (lf 8265060189303468556360) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 7305703374689027883040) (lf 130305886871749) (lf 130305886871749)) (lf 2023607) (lf 8412490000317058220056))))) (node (node (node (node (node (lf 548869) (lf 1026904284635496472) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 8265123241897275113548) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936861435992506508) (lf 909828290536620064) (lf 936861435992506508) (lf 936861435992506508)) (lf 25233924184)) (node (node (lf 918813498284261508) (lf 109964048269376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837769598262853778) (lf 666609712141336588) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098995421161226388) (lf 7453340383171314171946) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277089)) (node (node (lf 1253401) (lf 7527109346167288709164) (lf 1253401) (lf 1253401)) (node (lf 7084410014100092207262) (lf 81369766215700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141302345490593) (lf 1044946176975650878) (lf 141302345490593) (lf 141302345490593)) (lf 3277145)) (node (node (lf 15235063971) (lf 123153758814260) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 792726996127137814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906463915) (lf 16644137080))) (node (node (node (lf 1597603) (lf 1008889887871205400) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 1103472078591655956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 828753601907441700) (lf 14027448519) (lf 14027448519)) (lf 1720444884563640414)) (node (node (lf 1695903) (lf 13422805064) (lf 1695903) (lf 1695903)) (node (lf 1107989974287311026) (lf 8781316788803793485836) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526963769417) (lf 936849889374634032) (lf 66526963769417) (lf 66526963769417)) (lf 3440941)) (node (node (lf 120409073868947) (lf 9150503889449974857772) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744825) (lf 7674584206371291693076) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859747) (lf 999910174259609674) (lf 1859747) (lf 1859747)) (lf 3375473)) (node (node (lf 55528894341157) (lf 900819989488533558) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 909834881834975254) (lf 13893165251) (lf 13893165251)) (lf 7449927759) (lf 123154631229492))) (node (node (node (lf 11074183301) (lf 12482723892) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 134705744969760) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 101166076330020) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3547567)) (node (node (lf 1712273) (lf 126458467762266) (lf 1712273) (lf 1712273)) (node (lf 32439015923739) (lf 6493992581253686394892) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 8781560002974881234992) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211583)) (node (node (lf 6375858207) (lf 100064014286900) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 7674638249566820237332) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 3416479)) (node (node (lf 100067236438178) (lf 864793391492759610) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638012103) (lf 747682206444732442) (lf 15638012103) (lf 15638012103)) (lf 1666396739890462770) (lf 102263910547514))) (node (node (node (lf 221195) (lf 119858981978166) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 134703731900490) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 999900283486847014) (lf 14295916739) (lf 14295916739)) (lf 3227925)) (node (node (lf 46732801122309) (lf 918828887084269612) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107373) (lf 127555697999884) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 936859785516154954) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 106113677861009) (lf 981894675969933364) (lf 106113677861009) (lf 106113677861009)) (node (lf 112713432342723) (lf 1071938082557329428) (lf 112713432342723) (lf 112713432342723)) (lf 135805189808295) (lf 12214951990)) (node (node (lf 102815948431523) (lf 7527172407557188288576) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 8781559990880253329434) (lf 1679437) (lf 1679437)) (lf 8523817079) (lf 112160387203096)))) (node (node (node (node (lf 286739) (lf 7822257240352062128152) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1008922873220038740) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1044939577892519968) (lf 1695823) (lf 1695823)) (lf 9445854497302812360888)) (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 6124985642184786214924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135254830104774) (lf 7674755355251759988778) (lf 135254830104774) (lf 135254830104774)) (lf 3408169)) (node (node (lf 48930482233365) (lf 837764097147093036) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144030826654) (lf 693635712381304852) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564843680) (lf 127556100227134) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3318163)) (node (node (lf 12013887651) (lf 126452293746740) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 882802288551657494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857723248810) (lf 837764092583575563))) (node (node (node (lf 2483134469) (lf 102266124582956) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1103496267847827476) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 765702102512386084) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 2214731789) (lf 125358016593996) (lf 2214731789) (lf 2214731789)) (node (lf 106115288719513) (lf 909804095509020684) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 7305766433879904206896) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391797)) (node (node (lf 981886983751221386) (lf 9150539918246993887276) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557171377) (lf 828753600833699860) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 1071984268622544976) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 125355869642914) (lf 9150593966940080570422) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 111056580591638) (lf 1646665) (lf 1646665)) (lf 13503584176538181550126) (lf 8456142859))) (node (node (node (lf 319495) (lf 14227767348) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 1103489671851704356) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 999889283538681892) (lf 123709085556937) (lf 123709085556937)) (lf 3244301)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 828753600296828940) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794709) (lf 1071953475720118320) (lf 794709) (lf 794709)) (lf 3408193)) (node (node (lf 12819095707) (lf 1035930175722176564) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 127555698065428) (lf 14161600707) (lf 14161600707)) (lf 131407277777123) (lf 3441023)) (node (node (lf 1035927981531652258) (lf 8265060181606887161914) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476249747652) (lf 7453277323980437848090) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2007219) (lf 954875276826345483))) (node (node (node (lf 1269899) (lf 136351656640566) (lf 1269899) (lf 1269899)) (node (lf 97318457409680) (lf 134705745215550) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 7453367402570055188518) (lf 1728659) (lf 1728659)) (lf 3211543)) (node (node (lf 117108257235091) (lf 1026915279751774252) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 1044942875085275148) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338137) (lf 114361558040656) (lf 6510338137) (lf 6510338137)) (lf 3457353)) (node (node (lf 864779649745617040) (lf 1008918473160097844) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840311491) (lf 84668301131798) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694) (lf 13422362635)) (node (node (lf 12550791339) (lf 981890280339488832) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 7453223284083444187168) (lf 42336231399437) (lf 42336231399437)) (lf 8523800631) (lf 125354526933016)))) (node (node (node (node (lf 1204357) (lf 8265042148516679974936) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1117009264277127252) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1044943975939096608) (lf 7449747535) (lf 7449747535)) (lf 2105589)) (node (node (lf 1187979) (lf 12885934144) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 7010429357724455305228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510599366) (lf 8781559999676346351658) (lf 16510599366) (lf 16510599366)) (lf 3162411)) (node (node (lf 12416458905) (lf 8486367059599694495788) (lf 12416458905) (lf 12416458905)) (node (lf 175926223028272) (lf 720657310145576980) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 127556502880324) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 3557072931) (lf 8412553067204515938358) (lf 3557072931) (lf 3557072931)) (node (lf 12027628456416746422278) (lf 96762929217558) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1941733) (lf 1026915279751708683))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1103512760522489876) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 7231916400593078714404) (lf 16040845519) (lf 16040845519)) (lf 3162371)) (node (node (lf 5436088337) (lf 119860995244116) (lf 5436088337) (lf 5436088337)) (node (lf 105565532897432) (lf 828747003226963980) (lf 105565532897432) (lf 105565532897432)) (node (lf 52232909840411) (lf 882802289893998640) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 2214846487) (lf 9150611975841031946284) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 7674593213570546450452) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 128108474179749) (lf 3375481)) (node (node (lf 125355869642884) (lf 1035927978309894198) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852101) (lf 127558247759894) (lf 48933703852101) (lf 48933703852101)) (lf 7449747505) (lf 100064014286859))) (node (node (node (lf 13490135185) (lf 15435874356) (lf 13490135185) (lf 13490135185)) (node (lf 1450033) (lf 134705745002532) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 7453277330577507614758) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162383)) (node (node (lf 10403094675) (lf 136354743648356) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 1044928581433901068) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 104465953390654) (lf 53332690034767) (lf 53332690034767)) (lf 3547567)) (node (node (lf 1318945) (lf 918839882200645684) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 7453367392674450538516) (lf 1613893) (lf 1613893)) (lf 131407277777063) (lf 10200743947)) (node (node (lf 19864616998) (lf 8412697184591615311930) (lf 19864616998) (lf 19864616998)) (node (lf 120410416455883) (lf 127555698114586) (lf 120410416455883) (lf 120410416455883)) (lf 1859795) (lf 119855223881739))) (node (node (node (lf 9887652990688889487364) (lf 112162668904506) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 134705745281094) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 8191264187117543702566) (lf 46734814781461) (lf 46734814781461)) (lf 3162395)) (node (node (lf 954846693886673028) (lf 6863008545114027376684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 909804096448970764) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 130854232637528) (lf 53332690018337) (lf 53332690018337)) (lf 3342667)) (node (node (lf 1008911880453030032) (lf 1026937269984591924) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713432342661) (lf 765702099425329174) (lf 112713432342661) (lf 112713432342661)) (lf 136904835899593) (lf 14228217940)) (node (node (lf 26941055131685) (lf 1116998269160849472) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448781) (lf 7453232291282698944544) (lf 5436448781) (lf 5436448781)) (lf 16712130743) (lf 774702702281457688)))) (node (node (node (node (lf 1335435) (lf 9150539907251877609496) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1103472078054785036) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 127554086961184) (lf 6375989319) (lf 6375989319)) (lf 2007229)) (node (node (lf 1302667) (lf 123158724870216) (lf 1302667) (lf 1302667)) (node (lf 135802505339063) (lf 7674512144379207122956) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 855785096081817648) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 10404368998033136959498) (lf 7822320301741961707564) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421873) (lf 6493992585651732906004) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892579) (lf 1044957172628963398) (lf 1892579) (lf 1892579)) (lf 3424615)) (node (node (lf 6778363941) (lf 8265006136212335362102) (lf 6778363941) (lf 6778363941)) (node (lf 113812943986883) (lf 15570763798) (lf 113812943986883) (lf 113812943986883)) (lf 15906676909) (lf 109960491499572))) (node (node (node (lf 1613957) (lf 126455380754476) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 16443572246) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 792723700276658212) (lf 5436448841) (lf 5436448841)) (lf 3260675)) (node (node (lf 11879456909) (lf 136353669906516) (lf 11879456909) (lf 11879456909)) (node (lf 1116998273120780440) (lf 7453205258689818394636) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122060489244874) (lf 1044943977012838448) (lf 122060489244874) (lf 122060489244874)) (lf 3359035)) (node (node (lf 4228112411) (lf 864791188308672564) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1044928581970771988) (lf 5033730115) (lf 5033730115)) (lf 9003056068993060733092) (lf 3473785)) (node (node (lf 88859811120685952352403462) (lf 8265006138411358617658) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 7453223280784909303834) (lf 128106595147973) (lf 128106595147973)) (lf 974947) (lf 1008908580441292858))) (node (node (node (lf 13423018116) (lf 105565330604086) (lf 13423018116) (lf 13423018116)) (node (lf 4362477613) (lf 1103478677137915946) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229187940496) (lf 891813892429758502) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293455)) (node (node (lf 14161240211) (lf 16644030584) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844155546) (lf 1044931879968833548) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321435) (lf 127556503666756) (lf 15101321435) (lf 15101321435)) (lf 3342661)) (node (node (lf 10625756967207516225552) (lf 1026926274868150324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 1044946174157078548) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526567) (lf 425995)) (node (node (lf 10994466657705893576714) (lf 1008908579568877626) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698520779) (lf 1044943975536443418) (lf 14698520779) (lf 14698520779)) (lf 2040053) (lf 100065759117336))) (node (node (node (lf 112709673787525) (lf 125356808634426) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388643) (lf 16443572312) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 792726998811541546) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3293467)) (node (node (lf 10256524826167014998022) (lf 8486322023603420708908) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405487) (lf 1044957168736649228) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510223393) (lf 7453376422963449479230) (lf 6510223393) (lf 6510223393)) (lf 3342673)) (node (node (lf 2886000675) (lf 1026940568519524404) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 90165859352598) (lf 125908377247941) (lf 125908377247941)) (lf 1117020816129425608) (lf 15301640199)) (node (node (lf 11068262641749675245580) (lf 8265096218100487585864) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 7453277327278972731424) (lf 112713566560397) (lf 112713566560397)) (lf 2039929) (lf 774702707247513624))))))
set_option maxRecDepth 524288 in
private def p28207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37445864eb580723ace0bb8bd284c305fc0348233027e0b140f1869b0d321cd43a286710d061b1c75980b51d6a0a541308e729d6b00e45cd817716e13ace01c80bb1be604fc72d8b9b1d323a2c5b84e5b827e013c14a8e5a9ba7374c5e24eb181aa3abe0268dd49ba700e405d8df3170a0354026813f18a60b1405d82331baa01a403681e303c205f40fa8dd318513ab606a863d83c618f434d4eab8676078a724c4eb0cfb11ac262433b9c9219f219ac33b0c360cd237bc6cb0ded363601e8d8c8cef1d0c33b4ea981a2042407e4ea7817e09c2752c2af04e13a8e1e284949d4306040d941b1830206c274fc3a509291c3604a865d0e4a1c3426d4e9d807e355a74dc03d00b93a6601c81769d2f197404a4e95807a05da749c1f5034139ae0278e6a9d230f1c02e4e8f819a10a40554e079c0e01ea746c85d05e621ca334c7250cd13a2e18a815a9d131cc4743c6d70daa0c6a742c3e708b53a0e72581609d031b8c379c7450de539fe0388243015539f612280aa9cf702741384e79886a1262330c6610129137631284dc9cef07d41374e758132029413746578cae0252739c2c505f139c618982708d931c943644dcb812a372c0b04e6f813239b605282709cd7035409e8069058a0a5408e8e5b1cd337f433d4de3867a104c00980951bc618e2733c70f0d3d1b7639a86dc9ccb060c11346eb8d961baa703ce070129398e02182111cc3060c0d64e5f8cb202526b2c095088e359432b4e5d830237c272dc0d501f9077616281dc9cb3091c1864e579c5a39560e986930e7d1abe3a386ae9ca7096c18d4e5185e20c5a727c74d0d831d1c3604e4d899603aa725cdfd0d093926392869c9c8f03241384e458d3e1c3c3294e43815a09c2720c0bf042e09aa71fc24504e138f60b585109c771cec3684e3989d610cc24a4e37848a071a71ac6b30d271cbc3494e3184f238c41464db99b720a32719c0991c0538c635a86d70e8238b2717c2450e5938b62f386029c57077c6eacdd50d3538a62f586029c4f098c18b473b8e7a1cea32fc65f01291c063a387009c4b09e41464dab84f20b2a35fc3171b561afa711c279051538860a783109c3f09ec17b82ca8e931d2c3a48dba9c3b10ac0554e1b8176068270cc1810359372604c809f1b91384e08b8e129c2f077c04a8de30d311a5e3a186969c2b1cd43444e13864a030c0b740ff809a03fa6fbc04d1bed38463a586be9c1f0a2c6dccdb90c0535fe01d8d7e8d5f1abc145464d8e8a1932706cd470e25382e3a286989c1304d404a80791c0f195c3a1864a834301b40d0465b8cb60252372c7350dc9381601e8d6e9c0700ec02c4e0180e637fe21280aa9bf737ec04a4df99bf202526fec7350ce137ee33887350cb537e632e8d7b01f937de04a865b0c7b18f433881049beb01b46e441a58e8619b20d0c039010906760ce81a5034223ba6ecc04d1bb137ce08380589be3094414e81c69bdf1c9433e4ded8626056a6f5c3c7092937a609e80fc9bcf09441544de58ae606ca33cc7450cf11b863a186e09bc71d1432c4de186520c326efc68102b93776189840f02b6376e04a8dcb9b961a026ecc0d51baf025432d8dd58c7a19c407f4dd3808602126e8c11500b1373e33987250d15373634186658e8a1992346c3c5091d1906320868c836f00e402c41af835e00640db412d80de04b26e5c7430cad372602080849b8f02646e2c09b0621370e128872d8302071a322c6450e59356e00d80270359352601f8d5a826301bc098430b8bce3522184c30b014a0c2235ec5e306e6120a323c6470d79367e6cf86be9b83062c0c685dc9b7f177c2ba860c9b7b36a4324c6490e9136ee2f3862a9b33366435f4db98e7236de3a386ae8c871cec32186d1062d192632487370c0936d612b83169b67038c1464db18bee177c31882b10c2136be2f386049b5b35dc0144dab8c921b326d4c5ef0c55369e0ac83189b4b0c6414c8da38d9a1ade3a586b68d631ac418c86430da136863a48d9f8e961ab26cec2770519366e13b81bd052d36663a587369b2f190c35d82989b2b1cf4358445f8b320f7c202445788ae027422f4d938bc2120a6c8c5ef05e60a5a6c7c017004a0e226c6c0c500b1362e06c80f29ac30d346b046158c5e18526c4c0f3004606ca6c3c2e705c136162fa86129b070ba43114d818bf20eb26bfc0c30222016a000c0070006000420983b5072e03fc6bec6e71af71c943394559875a15442ac85dc9af3028c0144d77830a061c2ee44918bf2124421683ac9aeb17d43064d73886e02aa6b8c5d10bae124a0bbc0c3022e01620b9c177013205ca6b7c3cd00b935b6282842908b935ae062805c9ad30f2c02e4d6781920ccc1384d658e861be26b1c2490b693586039842d07c9125e24b85d30921140e28186229abf18cc31143bd892612442fc83bc9aab01cc1a38d54877b109c1de8d5d868a0eb26a9c4271aa5356e06383c900b9356621383c50759355e06383c900b535561fc842507c9354e1e2845c9aa306240f94d4f8c0614b46a6c7390e2b1d1c38a4d4b8b9a11562d08622889b113422a80aa9a93180c31487371a8f1d2c3a44d4581be04aa6a1c5d70ba615b42b48d4184a6071a69fc5eb0c0911a62338469005134f62e0828a9a77097c2de4d3984f60bbc1644d378312092c0e74d3584be0802699c1bd03a5) (ReplayFast.packedGroup 6 0x34c01680770c9e192c33386770e9510f603680bb087a3af26c4c537035d36161a2838c9aeb043463a4d578b36089a683c02f02fa32c603b8e4503bd10f608380b5026a08bc0348b85009a03546588c291d3610f46eb4cb1845e07dc0be865d9d5e077a21ec43d02a631dc20a865c8d2f08bc0908ad103f202c434b4be780ee193c6fe80fe8d2f0bec59a802d00ee192c34b81df02fa30a474a8c608e871b5418c46c786960d242ee468b84aa0c3a344c325017a19c60a5816e8cb3069407f42618d6e1ab2090ce9918c102563a18261012a32c45e78c7d15b608e4162813f02fe078c34e8e671bde194c32c8bff015e048431e80030d151966658817f0e8e2d1417dc0c30222380a04ac2610e8619c404a8c8715a62fe45e48b8901621b1a04ac6710e8608c4130804f012a0a4c034817f0d121a6c34e8e671c2a1b240df81d10a8a19645ec8bb915722efc5f28315015e04e470282fb0cbe2f842d4840f08262f9c2da8bdd01360f1c74d46598e860254149817f04620984344869b0d3a1b246fe86711a0e19646068ba11bd204346824659816207e432c4d07957e2ba418a8ebe8d13077c68381f9157119c63a1867103a21a24616468b899a01e2339c68b1af60412338c743012a0a8c3388bd91d662db2338c67103a23a543398b7c9a0f078c0ef82c503f22ba23a5ce4d023d0aae2fe82ac84c31d0c155826119622ffc5e78c7d04720b140bf81e30d3a37bc6ab8b451d7a0454652474781a618f2130c74304620aac01c80bb009e025414982611742321c5ec8c0d027a035403480b503a23af402e8c4b1a0e041c70283c701fa340c67f8d7b08263a5a155c039012a05dc151c2a30baa0aaa3a1c09505262f146368c5318ae0b1411c813f0e862b440fc81e10d3637f45c2874581aa04123a1cc6d1ba6315a39ec1451ba9196611c86588e6b01947034733815e3822248c491092518f611c863c83bb01a40ee44dd88461372397c5df1b091c960238d888e4704dc75441b7818a06da390c04703590476033811c80f7019403d41df80d2077a08fc067023d0e66028839880ef019403b43d580d60f521cbc051072d0e76028839c873701441cd412180ce04820dfc04f037d04160268104820301340804103809a040a07ec04d01f90f4e03583d280f3019403c407d80ca01f20f1c06903c5078603481e08e3f177c6ba471d8e7a1c7a376c73d0dd91aee39e86ba8d231cf434847178e7a1c5a352c7470d4918ee39a863a8e0b1cd438246678e6a199a32bc7430cad18de3a186368de31d0c39146d78e861bc236ac6d70da91b1636b86c48d6b1b5c35a46ab8dae1aaa34ac6d70d291c6639787208ddf1cbc37747118e5e1c622e3c74b0b8d1c263a5871c8d971b2c38847078d961c2237fc6cb0dfd1b7e36586de8db71c9438346878e4a1a1a31cc7450c7118fe3a286da8b8f1ccc2e340138c7e004a31dc63b002518e631c80128c6f18dc0094ebf858a04fc11c82f89bd303540268de89aaf04d46ab4ebd817606da709c14b1c253ae62f98dbe8c2b177c30a4d8b808e362a75bc04b1ad1354e0638d529adb032c6b643e580e60f92044c06d011114f62f0853c83e701c40f94d5180e23542306c5df0c1912162f18484810f01b4043408580da021229dc5e10a75150e2f085428a7f178429f45418bc21502244c5e30911120e2f18482890f178c243460f8bbe183a309c5df0c2518462ef86109a8b01bc6a2412b80de04aa094c06f025104be037812e9ad700f46b54e05818e381221ec40f0156095463c8417084210f2755c59d0c4538ae0fa81ac9aaf019c069811c9917149401446a98d661cbc354470f882a107c64783c519151a7e2d082228d33031c1e38be108262f7232cc069058a078c34f870f0ca618f400180768c7b01a409f82c51d56047222ac63305d2115204ac63d18da32c45ec8c871742013c1188067027a05fc3388c0d016a38ac57481f903be1a6434f87450e1e1964329809500ee00ac018802d19fa2d44669811500be355c1e08d03082633fa715cbd901aa04f40338e93007202ec6f98e2a9d2702ec7494e2b82fe08c40278e2a8ce30744336cc4b007a05dc669463d8cda2f3c62b8c7d1726019c09f82c501aa013c11e817f052a18f2336c2610cda19c45e48b8915a602c40e88c2d0d122fe4363c3150d8e39ce0868c908d8f04fc72d8e4b02b51a2601e8eb88ce308cc034817f0ce22db4557813f058a02c40fc81e30d3e1c3c329867f00ee000c08e467182fe01a4027823302860a547598e7315722ee405881f9062a077c34d86990e6a1d1433886890cb21b1c75481bf012a0bec5868545081e16ac01d8bd317ce3adc04d85b49ce70a540a1817f00d208cc16281e30d361a6439a87450ce21b1c72d8e73020e0c4c18a82b7180d3ace33981d11d5b3acc01e8bbe8ce70a540a1817f00d2013c11982c51d5919b61198c53178a2e145688069027e0b1406a81f903c21a7c387867f0239197620f843d98e60f146384261817600e46e9826117922e246f9813f00ce013c01c80bb0466396c33686730e861c94340865d1d722fe405a8315012a058421e805d192a0f346474eb982ee320a130c2611d722db275dc039017637ca75cc295028605fc01c80bb04663ad45dc8eb90e6a3adc5e94eb980d202ec34d8e9303bd3ade02786711d52)) (q (ReplayFast.packedGroup 6 0x45402e8c29166a2e140be803301a6013410b808f016e077c639869b078a0f2431d8c71067a31ba10bcb85009a2cd40698c75048e04d40628067198a31dc0a98e8f01ee31e411d84d703bd00161628239026a06dc01c8115166a034c19d817902fa30a410b81ac800300040028ca48cbf057403c865d8c9a1a0a002c001000a320a14fc43716c103de12a8d72812b14642c940138cce193a002c00117a60254083800502fe08c400981f903be399c0588069009e000414f81351ba6197c015803119b63a74673841319c20f0402f409580022f4c002817f0462004c0fc81df1cce194c34e8687016201a40278001053e04d46e9815d0cbe01f401884ed081e0f9c21d8cdb19ce031c1e48458802700045e9800115c23aec0008b9b000a0a7c7498135046205fc75881de80030254009865d18fa384c56d8c57046e2f3c5ff80af0d3230ec57d8115172600040868cc2800300f402c80c71982026c02f8e33015e04d46ea80f7006232d41e08cc3000232ea07bc07700f207d41fa81ad035e32d4011837901ed2bee56d8c57046e2f3c5ff80af0d322d140168afb021e330a57dcc57046e04d40bf80d306760b1c1768d23034a03fc5c9469983f6341a32ec013012a001402782311a5602d432e8bc9157201a40bf81f903be382c5b681371cbe08c45e48ab902fe2bec586803b022a016402f869917c92bee05a802d19612bd613c82c88cbb197457a8e7317112bde59e810f19212bd632e8b890cba2b4c57a802b005a00c459e8c89022a017c1e58c9495eb035432e8ad3026a02d402782ed03a230b464a803d1c0a323c57a8115167a3244280815d0d0a1a0c3338dfd0cf203a4391811d04ee388c6cf82c895eb016402f809b01320f2c6ea8c8915e30fd403c4aed81aa04d403380571486323c2808bef1821197632e810715da00ac5788aaf0062017c5d883cb174d2bc6576810d0056041c57b803100be34a41e58d1095db05fc1188dd3155e08c40bf8dd3021a2bda32ec17f026a019c05a8231009e074460d802b0cba2abc0fc802d0062077c34e8e0b1cce1a1c72f865302ba01f421d8aed022a2e9c74e8bac95db2d6c5af8ac9818e35ba32ec23102fe074460d8003026a02d456481f90cb92b26015813515f62b247028af515da045402f83c715ee00045784aed9c0a2bd4001802b026a2a7401a8aed0a6e2bdc0008cc515e22be46ba848b0909306e05a8dd315f62b245578e0515ea04d406a8af70a02306a6e9c0b5196307e46584d2b812a34ac7098bb89a57025414f8e1317f1349e0d28e06800b2f140028c528cb31964691c6630d0203a40ad8d13851636dc367831697bb14040ae466983ea1972193c3270c45001e0038396802702ec01c8bdd0cd2315c5e78c7d009e05fc0338ebd020e04545a28cc301a6352402e8cb5078a00d423d80131975331e31f83e706c519a65ee8039017602543348bc91c262fe409a8059020e045459e8c911712034c521805c998b13dc60dc15d182b392c07f4a438792290c6444669807202ec1178c1502fe19a474c8bb900b2041c08a8b0d1d262db406881df026e3aba334cc1502fe013c0348bdd007202ec75e8d4900ba041c08a83cd078a2d7c6948d130cd2346260cc47b006a004a60ac00517892f7605d806d012a2f7462b8bcf18fa3304027823700ce306475e8107022e2ffc6618135016e305260cc4151832054c6624c19881e105c0558255198d2f7605d806d012a2f746298bc9191e013c118806701722fbc75e8107022e2fe46488135182b1404608c6571bbd2fbe20a8bef02a6324a5f7c40f082e02ac12a8c9697bb00e405d8bef178a2f84027817f00ba05dc5dc8b6d026e3a4c05c822f00d2077c7058e5f17ca104c1e38bdc97df08bc0348039017601b404a8005053e013c0bf80b51d7a041c08a8ea909af04d434d869d1c1637f46f7868709ae397a5b0c2550b692d7623d80ea957f03fc734811e948700d423d80eb0cb2198a26bc1350d2e034c0ae811f09ae290c0a98d230a02349a521c40f0156095452184170a0234aa521c0ff17591a5e2078b5b082a105c5ae8b6102a61a5a344c2931ba519a601a847b01a6004e19e80eb0cd2004a14fc00502fe08bc04a81d10d1230445218abf17de301c60d81f9016200f40ef8e670ca6382408a829e982305fc17d822f1c262b845a681f9016200b4658468983a205fc027822f00d21a245f78c07183602ec01c8ebd00ba04547028eb7078e2c545b88c1918223054069813d1bc51a2634480bd03a205fc027822f00d23114676803905f601747028eb7169a2e6c1e38ce719b6034c09e8ce11bc702e401a8de28d13045c344433b823a0cec0f14eb39aee06d26aec4351ab93aa60ef81f50109393601e80589c8b0cf41cc440388060222704cabf044a2c52703c13d01aa03fa112c02d00ed088611286210441362e0d681870b2535d61a283bf07191d2e2cc86228d2f09540554005812a1a5c0028bf6853f1c946c580f30a66036c2ee829f0c120af2002cc61000a35d45c2443d821e31d2002c22f016a10f456881f91a0e30a401e813500d21d2c08a805f1c6601645c2809b018e01346398dd500ee001401881df18de382c1e08e5f082631c26eac0d5026a193c32586511bfa19dc34380fd023a056c14982c31ba70c4c183474b816a2b440fc8135166a) (ReplayFast.packedGroup 6 0x33a221dc1071b1a03140db805900c200541e2843b087a2e1424b40e980020014074808c8c7b041c70140e98c7a041c074463d8c7a194e5dc8b0d02122db231ec1071b1a08dc0bf804f0c7a3aec334463d820e36340628069036e016400a802b087610f4123832304d62e840fa81df1c16399c72f86530d2e382403b8109155d05e6046800500020bec31e810702f22f4a334cae10d32311231ec63d020e032462b83290ce118f60838178887b2ba434c8c4a887718f439e80d30d322a720bcc0c902f10cae1a8834f0bb90236000808d060e3182074c0c51c0502360028b35011a10f45fb408d800200140838d8d18522cd45e2817d018a1d1c33f4005800a03a404680ad00020cac5fc80af016e2b4c647843b060e320a21dcbc9167a034c01c805d1712290c648432b800a03a4056832b15a602cc64784039906045c03083cd19290cae0028e991905087612383231649022e21383ac800b03a405680050002022c10e8bd906562ae4057843a865700e40568eb5177202dc5f08d6f17c90876056821d157202cc0578be117722f4c08b8061079a2f9210eceb50cd9022e07480050002022c344821d060e0bec5a8431f88c6120a10ec689015a023c0f08c1b011a301c05b8ce71836010410e831f048e05fc5cd80d50cd10c7e18f832b14ce188a10ec21d08051a265768689162a2d4657080af180d2c5634480ad16fa2e6a334c66904d52bb605681e10d12046475e46898646091c721408b81d20014000808b0d122d44576830716292d4604580050002306c6698b159cd62e6a344c2fb011700140bf80e90d12022c163c2c701a618f4576cae9015e3032163cb15015e2a72045c17f011602b4027803900ba0b1c5a88c0d1a0a034c05b8d031a920f1467e8c1919fd0b1e0bf8e6b058d1a260028c57000203a4056811702f30ccc736816e81d305e45e48005000203a46418247018a0c8c183868904d62e2459e8ad303ea04f406a802d17cd1a261838b3d018a1a245fc8b8901aa04f4027806d007206dc02e8c9115da331411f8c9316be325a074c00102f200146438c83179204fc12b830716ae2cf456980d3005a2f3c32686650cf22dc403b80e9023a388c3548200979f19bc72d8b8896e300b4326866500ee066c0744b57860e2cf4069813f018a00e40bb805d17122fe472d8c91034a290c3408bdd191d2c960668270960b0efc1d64af9882a195a39ec74716490b1e3a38b0483c716642c94179800a0004163817903c51a2606281e083c7031412381e304e110ee0f08bb886772f4c183c0c517dd078e1918bd282f303140bc81e1046e05fc0278ba10876078c0a98b9b01aa301c6748cc519d50b0e0d28dde83c70784027817f046e2e8421d869903c62e6c00a801f048e08dc0bf80d506760b0c6228c07035a07d40ef869b0d3a37f4343868883c72e84123823702fe01a402780ab081e195c72f86811c16078c0ef82c303ea0c1c1358ded16e1196628c853a887701d4123806906462fbc13581f503be1a747058e670d0e397c3298e0900ee01f40ae802d006210ec5ab8d4916b505e632c823702fe013c5d08bcf155e2b8406a8247064609ac0fa81df0d3637f46f4829306761cf4161817915f12fbe01d8dd0979f2e840908b9b00da091c11b817f009e035419d82c3060e054c675873d1cee077a183c23700d2013c055840f0cb637f46f48293180e02ac6ee83068e7b035439e4ba1826a04f45b84b7d82960ca4123823702fe04f406a833b05860c1c1498b7d1bd119660a582471c262e6c11b817f009e04f432c8ae096fb19bc1358e0b03ea077a32cc06900da386c05581f5081e385a163c00500020b1c5ec8b6d16fa2ae432c8bb9009e0a545d08b0d005a1c8c068866f0c9a199403c84d301d52e8614a8b7d157219645dc813917422efc6c6811517a52e8611b817f03f6077c34d8dfd02052df632c866d977208dc0bf8e1b03ea077c34d8dfd16da013c14a8723161a306c5e946599d6a2ae45b682950286196417d8b0c8cb308dc0bf80d101fa19bc70581df03f63ab2163c00500022f3c33682370d32095c5be8c4b1b1a08dc34c8bef02fe2e8406a833b058e2ffc5d080d5181a2fbc5a8802d0cb12df611b869902fe1d1c7358b0516fa363408a8b9a98db0924135466d846e1a64336817f0e8e39ac17d8b04979f2f3c0028c6d000a00046378ba1046e05fc5f78eb11d26077a637c17f0c7a39ac0698b0518362e6a636cae91cd62aba62bccd302fe18f40698b4c983704540db4bff822a334a5e7c005046e05fc5e7823702fe386c01c81f503be1a6c6fe817719a6396c5cd4bef827e04d46064bcf95d20b140f18aaf0d3637f472d4bad848e391a5d3c50502e919fe63681e1848e0ca4138417982a60c1a002cbc5000200140f08bf702f2318210bc30f04fa0b820bccad1015e0314629817918da0486191812082f308e40bc8699166a30a408a8d8c83c3085c630417981a608e4162813f0e8e04740bc817d0cfe30a4733803d1c56078210bc2fb166a031462983331d2a30a40be874718da04861238270800b00045e28c5302422fdc6308005042e31b25c9c30101552e1612381531d1d2d7e0a980f6968b16d457dc51f0b252b6e23186bc8d13056c3448de88d07140422344d7867a0e5a10bc323018a091c13581f500ce01b40db80391c82))) (q (q (ReplayFast.packedGroup 6 0x189a7b6c02d0cbd3dae0718be49ed3190c3034f67897604aa24cc5cd0b9212627b1c1371ec53d966be839c95a301940358ad09ec702d46734f618ba6176c1564f5f826e3d7606880fe9eb7051407f4f5987f2355460c838880ef07f403b4f578c9a01da7aac0af00f13d4e01680ea8cf7199c33d4f51805a02bc0094f4f8bae121a7a6cd230b7101ee0fe807a9e97145c29d4f4989b61b2c33a45498b4a15227a3c5a505e63772198c6330c460cc42864f459cee14c27a1c7491c593d061978b249e7f0c7c07c4f3d821a04dc0b04eab9d56389279dc7391b6e367279cc6e70dca35ec32d800901fd3cde359869303a93cd628b853c9e67175c2e884949e63160c2c085170a811cce03387329e5f14542954f2d9b6e0a42795c5e70c4d3ca61ef858c9e4f0a5411e82729e4b0bc46dd4f2386860f4a6ecc13d1bb1004e03c801301d519c633880789d9317dc1588ec89a2709dc6894f2184c60c6a78fce7705153c7623184948ce719cc0df4f1b8b4a189a78cc2f31b523c5e18b8f158daa1d4a789c0d119cd3c4617283389e1f00640e34f0d8b12162c2b44f0b9ab217f41954da5827a04fc6d24f0984fa3c1e17382dc9e0b0cf41d983969e0700e405d805a9e0310d41d64eff8a3e165277ec5b10a3e15a277dc3ff1df30d1c1f24ef781a6047a3a2c13d0e890c96192833105b53bd605e8084897312ec6b043d787ae12e255fc13d01aa042455f4ef381760172778c385008e1502777c44d0a113bb60b684530a1d325e1728c969dd721543f780e511753ba60e4801f01553b9e39c87150a553b9617286229dc7118c770c5fd0bb9360e3198d829dbf00ec02f4edd8bee15f43064edb8b82180a76cc14b1a0d3b5e1ef840a9d8b145c7624ed58bfa123a769c36b06fa00a2768c2f306312bee039807115f53b3e38b872a9d9b145c1d2856c9d9717cc764c6310c1d3b1e6428ae703f232aa762c5730a753b0e0cf85309d8301cc03784c29d7f0a1c2ee4ebb889e144275acd470c513ac62da85949d5f168c3144ead851a3aae35a87410c093aa62f08c569d3f01b403882270442167c7194e938a5a39de38886b29ce717e474f4e6d84ee383a3bbc2f706151dce704807300e2028c05087770ee616645a2cb450b2139ae39c8db71c451dde266877a8ec301cc0378e6a8eb31d643b080e50eed39ae23284c49ccf005400f81ac9c9709c4110454f8a9e1772721c2270142025c1384e418a2e1772719c015003e06ca715c5eb1c55365e6cb874e9c570a6430286470e81388622e84089c1301cc037867c9bf717d43084ded8bea18c43084de3849606240e44191848a0e3a0c7c18f032217721c7c18103910d261a48463071e15cc1c44b05868a2c126efc14f05b204a26eec5ed0c51375e0a580aa9ba703246e8c14d015536f6121826e9aeb060c0f94d73818639323a4c7490e6d35362988d4d0c0535be68380ab00de0b826b4c3ed07d22a62695c5bb1a47191439f4d118b2a16641f2411d827a035408e4b5d806a2d72683c071049a02aa681c5990b1d33fe06880d5151133f6123830e99d71b3c18c4ce7809a375a670c04b0051336e13482e90b4202041134cc1845e05f40fb81de997702a404e81c9196b006402e4c6f885a31ba139c1371bf6040a136c273013609b2658cd950da1325e17e827d05b5325617b8dbc992716942dd4c8f8a2a14b2645c54b19131c243894c878c62188a07dc0d7025103d607d801701e9320e1b9848898fb18bc38f4c798aee1c7a63bc4830bae14ea63ac4650d7931ce126830e98e30ad43084c6f869a0eb262bc59f0c45314e2cd86228723165c3114387870e006c1c84c4b8c8a16f2622c04507fe0d1c1c44c2988ca121a166c2f10599306e032806915c13066232848497f3179c28c83df097e2fe42c64c0d86f212225ffc6330a112fe62d18bf789aa189a5f3c27705e60a625f2c46309092f861ef84c497b30dfc2a04bcf87be05e25e2c6c31b2a38925dcc5fd054d2e9e0f58d86974314642c64b9b87be12fa5c4c35709052df62fe849296e314740144b6d849a0c325abc5e11d552d462328482969b0d5c2954b358a3a146c0144b1588ca12fa57bc46b09812bb6173862295d338ec18c4ae184be0812569c37909052abe2e5858e94cf07ac2c74a4383d60b6a167c279059d1d1e39d86048e7b093416c8e208e1f01b405e80aa8d33005c0d64697808a021a344c047036519fe0658ba68ce31934371466d805a013405780770e4619a60d2864a8cbb17840d946538a3e163231ec039010d12e6273846b097d10f62d0840a880712e46a2433b80ee19740ae42c7818a078601f8d68836f12141c7417988d6137c25f412181ae03a60a48128812b02cc01883f500f502362cb8094800b04a409680df097d00060008005011a314c0748bf919060c1c57b40e9820e048464780e9016606dc5694121818a100a074c1071792323c64180c500ce013c74c817715a6078400a802b007e01846438c89047a04fc1fa80790c96195c207870f082e324c64b814d067502360748005020e00040bc808d177202bc0db8ab8811b05e4074808d000a000409080e9015a18f4002412182fe10f408380ad036e0484163443b8a4e322a19dc249015503a60bc808d000a0004074843b0676194a21dc107018a380c11b817f087510f65a68c07021e) (ReplayFast.packedGroup 6 0xbcc18b50e3833e34d2870cf150c5136fe2f9862f1b7d437e1ad8ec288a7114c22580aaa1bb0db42414f1f9e3e14b286dc5f90bba3e1e2908f86a1b30db424347498bce1d2286bc25f1a7613fc18d50d584ba076236bc6d70c9534ce38d86951a653ad675a8726a1a7068c47a50d184c616ea867cfc1219b36848104feb834e3fac10350cb85661842864d0bd0b793a2674485bca18f42f418b50c59d9e16f26d3cda7218732c41464451837a152a224c44908a1430606180609c7338e424950bf8a76012c0d650bd8c8a1b4a85dc4a312d142e61318910a143169485050b788da0e841aa50b584ba16ea859c46d0bb942c6769853aa15f0a7416d4c7385c231cc16e50ad84be16ea855c46b0bb9429e28b90a68a7f145c29f50a9855e2ee2853c3a51ef525f64be8974a14b006401383889c831784720464384be190a851c49d0942129440b4a0f8bde18a2410ca0f09562082850c25d2105410612e9040840309741004f778bde3dda4bec4cb12f938860368073012e028c710509fa12e0b6a4dbc5e70bd617a44db509d8992259a220c4410b71426e16e82df00e2425a84cc06f00e20b7a84bc283050a00a284ac4431a75424e12f8316a12303ac6e6815ca11f09d4846c5e71d59422e56d845c9b6715c4309446188c217146d9508984ea0a2a843cf170c5142160cd828aa10734ac71650818b4a16e27fac59d1fe941fe7fe82f31e2d36ce6d984869c1f06547074feb9fd61a9a83ec19b20413e2601482831f1141de0d385e720ed41ee1bf8482a0f30dfc18f50779c5a1abe6a787390b861aba78fc5c11e3d41d67da8c18a0e717ec29185dca0e3234426488c8a0d3175c2e99068a0df214c836c4c910a141ae44684c9111d41a60e1856ea0cf176416d506584fa3b8a831c46509063064830c34720bf01241c5505d81c6367282dc27d06060b6a82cc8b309a2234282bd04f1b394156179905309fa13bc18c8f151b51414e1798d3f200a1cdc2798d471b51414646684d1115d413e0718c18a09b1344444504b91a6134445a504990a61344426504788ca41160258047090d410e2ef827d0bee1772820c19b040140fe45b84c91171190e3218602a07b09f4171503b85e6344a81cc1a31a2540de26584cf118540d6025838c842f04ac10b82de9c6f006471b42a58bee0ac41525033899e21a2384c7090e6d40c628a85e91a9d40be13b85f10b8d2dc62a1853d07062dc26dac2ed1b6940b673b82909dab11ac76a4e418bfa3902815c0e50fc940a60688f62a04f17e41d2848ea04b17a4301502382d61432810c2770515407e1728c86a03b0b9413e82fd05b9406e80d88a909a222e280dc4d3099e22b280cc043010d405e12b82229fe70bcc7f9501588e6049c26050138346323a1afc35f0c911d0e3a18752842f04ac10b50119b0e0b6c0a7812aa01f145c806c5f90bb93cb67968604a017029c18747478d86179c3a3500985d2321a803c0d701e50486090850ca00b0bcc7ea50039e62150a800c4430b71114622880aa9fff177c31786229ffb17bc17986289ff717e42b74d9985e238b46cc8af49ff33c6c519ca330e9d3fde6d086289feb0dd47624ff38d6236727a5c5711e953fc601e822a9e3717b478d4fef991e16ec7f6c1d10a953fae6ca82909fd31ab41454fe782c60ad419b4fe581ca1fd2796cf2d0e713f8e01482851fc311bc2ee4fdf81ca1f8a7eec01b0365367e0a48338990f177c64342cf859e367c71147498e9218127edc44f0a113f666a38fd29faf0dd42a04f3b9e7634fa7eacae91a7d3f261c18a3783561502519c73b1c5928ae2f782f31f9118965198a2b0c4a28da7e9c5a51bb909ce02682728fdb03943f64fd1893612744524d4d86ba35327e7c24304e13f362fc85809f97035c07c4fc9837a3dda7e3c5a50eed3f162f385eb128d32562f78c94867702bc19d4bf98b322fe2662c13b198901de05a80769edb02bc7b645498bda152207bc06d01ed3de62cd8f789f87034c7a9407b805e01ea771c5e31dc52bc60598af083bb08e40ee44dd828e13727c2c4111f093e060a88f809ecf05447b34f75817e3dd27aac02d1ea9359e1248d669f830bcc6d4467f829a19fa391c04d0e453a460628e909743165c5d04fbf8c5e37ea779c0391de53ef615a8dec880705442014d51849635427ddc06700d20b3a7dcc437049e02aa7dbc1a7040d3ed607182909f671cec3014fb18ae218327d7c27d05493eb60d1852c9f57067c6474fa9848a07327d3c7150d1d3e96011801703653e8e0c081ca9f4314642cb853c9a2334442c74f9f8b7a348c3034f9d8bb60aa270cc03d1c313e6e21b815309d53e6602380f89f2f132c26988aa9f2b17ec28b85689f2703141384f919d9e16ea07bc0bb01ed3e3e6e781029f1b00e41e68ef28c7b02ec31e4f8b88ca130207dc15101f53e262ee86c71f0f148c01446278bce189a7c2c33f07d20f4a7c1c5551e013e0621784bb09d53dfe2cc852507ba16327becf7d1056068c41e4f7d8336067c42a4f7b8bf215a27bcc1eb04453dde2d286290e9e1aec38e82970b86152a645c515191e16946454f75841e3dce02280849ee30edc1fa80310166104c19e8f050dc61b9431f86fd06c2127c2234095867a104c04a864f0dca0e5a7b7c03f0796016a773c1711b0605ba324c5e90a2a3b9c30146278c92)) (q (ReplayFast.packedGroup 6 0x293a528cebd1ae6287c52b83cd078e294c7b88a50a3e347c48fa481fa416177c2f18479103d482e2f1920b08f2200a905d1db0bc2178c23c881aa41307ac64b52078a923c6c1c984d5091d48162e485cd09d2124a506c617141a02aa8f8c5df094a47c2901c64d1ea9480637086d8a3ff100434b4671816645f41f68670a3fb050c7ae51fb8c2e47e60b284e50a192ba62f58ae89b0b00fc6c251f78bc2178c6c24eef8b9217340a68492941b138c777481d941a12ac40e51f58bbe178c45f4825893a129441251f3917e47c607288588eb3178c3ac51ef8bbe1e1a8bac03522e947b62fd82aca1df43bc7fd83a50b0547ae2cd91e98a3e163a8f3c1a31cd511462f88450a3cb38d40e951e381ae3d9a80bc2ef1a720c5c0ed9016a3c343fc01451df898a03ec25f51dd834e1aba8edc1a30d5d476621f85bca227444c01450c5a18a14c289ac1512269475e2358352a3ab04f40a08bb6922f246c7e98916a3a7118c8a051d18bc6188a848c0d1026e4242044c0390111473e2318b7ca39b2f948e5c0490905472617b827b0591150e2ce8542979b01a40338bcca38f04e405b8660a38b17c40de91608d7f34e417786be9e2b312465581d118d13b4678a8ed0a3871424065850ca3830ecc23d889aa37f066c0cf898a8b8f171c2de51bda37a250c0cd88fca37b068c0cf88e0a37707340e482a11b8146e601180f2a36f133441c51b5a1fe03ca8d9cd770d1146c60c781f2a35f053c16c8004a35b10bc77c51ab8312155c0e451a9896604aa0dac5370369469e14a8102a34b0264053845a859709ec16551a382a204a255ac06900ce2ad28d0c535036926f6013802513793a0e09b8e8301f9467e6a485108dbf1b7c32a519d807a06cc0d6859f0a75466e317851097bb02dc5ee51998a2e15c429e51978312092c0e351958e5a00f404d80589c7f031471f519388c6124a78bcfd304c63c5a8c8c2491cf6358a341c3b50d0545c62cb91709e3f094c0e646af8d5e16fc78f46af8d5e180a0dac04b036924a621783e48ff7176c2ea84928ff324a43fd849d0ff124a625584a512513b3e2dc8ecf0a55463e1f184bea31b11bc24a518b8096449a8c4c62f0c1909862f782609b2f17bc6cb8da89bff052403780cb1bfd37860a58de08c2b185422e5187828a3d728c2c41f1e09460e2098f04a303030c288517f80e2092c055517d88320d0c1cb517b81a604d408f5179865a0c843115177828a04128bac33d076611ec1b046699eaa19a43915173818210941fd808700360f928b8c5190b1d45968b286cea2df147c533516d978a0b2a8b5c279211945a61798fc10ea61b5427e83189b43368471251679f823c5488d4dab85de36aa8b2c6c11b55458e82e84869a47046c70f45c79a46180a230cdb704f211842e3516184f60bbc14b4a4385ce290a7f7c5150e9a1d3c3a887150e3a19147f7515f94ce07ac8334a678b36299a8aec2ad0bb6125281fc51f1ff53f9e3188fe6991717b46454077805a01da7afc1091ebd40de81b903e9f9316847e44bd98b3a2f6207bc15301ed3de61738f7880f702c403d4ed78b323b5a112c0af044927de2cf89f6a19717dc31790ca9e4f013c7934df9809a37e26d2c1351b493ce60268f38802700b4009515b8be63ec26ecc0671bb1456601e8dac84d309a413380aaa2af00ec02d4ae995d2180a861d0c32235455601f805ea2a7163c6a8856ea2a30bc4843514f80da01cc205514d80de01cc262514b892a4474249511393fe444a8a4cb7d228f176c5dc4089817602228a2c51b06e214ea8a1c5430a7a146c1c451418bfa125289fc5d90ba20a9a2b1c5630bb944f626a850ca277054c186456d8bf615b24fbc51d035214f2098c149026126e64dc89f6a16717f48594ff785e23fdc711513989be2bda4eac279226527364e689d5099a273a4e6c4c909a227327f0c5f91fc144de037807105c1449e0399126a26b054c16e4c2f985e31fc56e81fb187d30be61781f703fa2b52617cacb03f230ba47bc2f305e223da899c2f1059544c61778946a25f27fc770c46b1dc144b672484c28487090c124858ea223146429e91112257012c29d512984b60762578c03115e142fe2ec8185217d1a660118698a24f0d1c014512581fe002432b480f893a203a1a9c35307c91ac6358828aa24744245dc912184a2072288fcbd1062a2eea88ec43307592f9e2f78be69373279417789b8a2370bc418c4f6381aa3d8a130d02104c22f9a814c06b083a40a288cc5fb13fe17724d1d10313452646178899083a7066c0e951178336388a88ac09b01320c32889c5fd1fc1444628c85931cc214f24ffc27f050200a222cc42908b1205e12981c8902b205c40a84ab13fd205e252849d102d271664e8d0f058a2fa24d1c9c505ee268a887ced3221b17f423782810bb9442e26a90f49f373e6c15551098bfa0aa2883c9d31c4625ea4cccffd133218a2882c2f1059126f614386c6933b26f417b899ca2070bcc4ccc2f11331440635d874ea1ff036406d85dca1fb052c18650fb84f209dc4ca4e6b9cd638b2866d0cd1ff943e61318f18a1ef0bc47e9493d837a24f27a6cf4d0c05345624d8d14a1eb28cc7954b9385fe2e4a879c59b1b0543c621c81570a2143be2fc856aa1db3d1414550eb813602641874927833e249a874c4d51f81439e2fd856aa1cb) (ReplayFast.packedGroup 6 0x2a2c0f0926f079a2a8454c8a9b153e49646be9182a24b19d4375839a9ecb04cc12084211e0b3ce41398069001a2a441ce85451bc53a960a18ce09c2b03147524d67867e0f52374c4130dfa1b94782467384a2031c0078a8b026e352402e8a9900320cf40e485451eca040a320c3430731003e552800f1536190455386e90ce5003e1e3800e8ce72a546b38a92801f030c938400b8286013414a800b0cb637dc70a800f037d002e004800b0ce53e3e2ab8aa49acb2a1c09b821d079a2a9210ecd491532031c02e8e9b09722a3454d81d11cd22a5454986e7043a35ec8d38a96897300f454681d115262a1c54a80c500c2045c5458137020e2a940bd804f007e2a6400d8f83154e08fc25c8a9f043a022c54b8545052a3e3c0df44b9950e04dc0308107154202dc6b283b70a02105c54e842d18de17e46ec8a89224a111c1f384b923ae124a892c6fd0df237f48924d65882201ac05b83c703c2017454c8d6900363e0c553926f151e013c11f8aa1150e14041db81371ac949be1e3855b19760eb2936c01500e6025c54e8aa500ba0f3454f83c723562a6a935c0c5015548ae09c82330cad338603482390cb51b1e3638ce0a35749ac05b8051082201ac8d58a93175a48ac933865a9ce339c40b051ab858e35a405b841115421a0c91586fc975b08b41178231046a2a4454791ab154d1ba63748a8f152a3a540e88a8c8dd3190455382530aae072400c926c8c832a1c3208a9324de49e2320d26f058e2a642108aa11e0a1ba43208d8d151a2eb41229272975b2a3c11f854702f606fc54a829506662eb454b5279818601841e692778b6e2a7a93ac3cd00c149ce7238333152949c6030926f822e2a52936c177152949ae1da8aa09e1f3c3c02e4e379c6e0172934c3c12475499e09b8a86a1471b941cd4e698a8e0cf4210839c823b1d14734811c8a9f154c2a74819877e3e0a40ac815214612b42538818941712942558a0a932f26d44fa82ef13c5243e48789a105ee2702487c2f305e2265a47bc8f711f2240c17b891a91ef23dc48082ef121d26e64d189b89a7f34fc4da499f933e0bdc4df4d8785ce361a554caa903f607dc5564aa9955207e45bc526593fe2ee2931c7db106e03944154b5ba4c62d6c1f78a9ea4c70fd41f48a9ca4c31784750525f80360eb292ec0d11bf148ce0349232a4b719bc70581dca4b304dc0815257808203e292ac6f307a9494e0098a7ea4a30b045dc524f8bbe0ae4535524d99ce3ce400883969b0f361c0a782daa4970594285524982ca1432923c7f1117a039442b52459fca216a85fd0bf035d490e17882f31329490689680aaa47f03740945157818e455a4c8c2f31321274e4d589d305de27b291ec0c5247700fc02e5239818a0182806c463201948de039807100de0b8c2ed84c4a29f16741bf914e82e344e40b84ed19da23f0291ac379063d44b6051809f00e601bc8965233847237e2918c1fb03f22c7a89bc2e5226d2bee2cd8afa9dff01cc0388efea18709e4861522f8bc248b62cf8d82a4571b948be4e218b3a38841ba914ea45309f489b522780e201bc13e8d869d63028c050807300e23ac2912c6e507313cde038806f05ce0b7a5b8c59d16e10a3e79b828ea447167429d4f4f86fe3d3c5ec522190fa133c43c521f804a11c48d1c4c5234612fa90ec8971fa6224a90dc2e7041e091c170814f0155486645f84cf11a1485e26788baa42b21ec2658878a42721ec264887ca4230b9c84d81e7213d426e01481272135483e268887c850b146401281eb050a299c0468d870862049c1f2520d80e201cc0464a378b3e0e1451b520b83d60b9c7bc91f5845202fc04351f18a3a06a45ec50e185e2438488d516585e2459488d4fd188622d82009c5c90b9a3f440098deb14d51d662f085c90bbe17348fa84948027004c08b87589fa3004c3ac81171d453d4e06881009d4717842ef858314d539b6209839a94a7068c46c4a518bd639b24c5c98b033e23ca527c981033e23b251dc263218924d60d1819b126928e62e1828a8e070ce415c40138b92185c2e6801308f6207c5398d490a221c0c1e08494903f17242e68deb14191c0e2ef8fd111a2128444f40138bc217242ef85cd0026291c24a83c70b05004e381881f14a214043ac81070b92173424a849314723bcc5068a2514f628fc05780c708b203441f3801294730f1c1e28a7a941b17842ef8582903f1d640838a0d103e295c51d80d11ebe19bc33a86650e0e28e47798f53143d28e61d783cd095e1404529481f8eb2041c2e485cd14820ebc40f8a3f1ebe19d438384af0a023a8c53d481f8bc200f40d98183035e207c51c4a418bc200f40d98183035e187c30e8ef31ad6089a51cc5c90b9a1252506c5e10b9217345238a41035e00f40d98183092a207e30f861d078e3a4477982268e07185c2768511103e1c0c5238e0514811c0e0638759020e1c0c74d8ef300ba287c01580af212228ea40fc6170a2213b43ac85e10bbe00cc40f87031de6160c0838a25015e424451f47038eb2041c1d783cd095e1c0c0d28f5f147d207e2f085df148e0f342c14759903e042c0878a39103e47c425284ab0eb2187c30e8ebd1ae6030c0308a4f14a23bbc506816f0152482c134822aa41717847be4a518bc2178c50581a312e9293e061806114a2293a8fac3a50af5293e02c8d73007e)))) (q (q (q (ReplayFast.packedGroup 6 0x5240954ee98082021a767c593045210c477d4e7d8b323ca273bc527151939a601e805e9cb716947c88faa9c8b166c0f582e7045138766f182ac9baf180c1318e549b9f17dc3094dc58702121a6dece770a5d338623683a90929321630d91f8858b336464282c517ad32ee12e81d29903179c4654c31a18e16ea5d6c3a5092d2be6012801b01e5209645b80e510a12076412881c95af01cc2178dd08d8f1b1c56f8acd03ee2b5a553c44f08190cde1728336954b205c2c74aa38a2a3b3a550c1ff0d531aa41454a9f8b3e150254ec5d315a52a6e2d1917095330bcc8494a938b3607ac2c94a919dae0db4547c0290a4e07c4546c3df03c52a2e04280c108bd2a260608084950f09546eb4a1d81ae04aa363c6c7190207ec62046c783fa07e461844b9816e2be222ac5b50862164a107c0bf041e36f21cec3d9069f166432942d78136071a138c1810d8d0876705834e83c337040e4400f807e0162004c0091549002e02e8cbb24bd002600581e1154e002454d83c705ae3e0a004c00915262eb40058a9f08aa003c5458a87154204ce2098137021a0ed4099800d249907860048a93001649da099c10d076a3712004c00f151649b40048133154d00260058a9f001e2a2c0048a89151a2a6c8d58a9c82670b1c54c80c5001e2a2c936821d00ba04cc00d81e109722a6a0f0c00b153e2a841db841708aa003c5458a87026e0e4c8d5833d0732078424b421d858e002c54f800f15160f1c54d8a9523562a8c5488a9c83c32a7421782708017002c10e8a928017002c50e8aa7079a031c099805d003649bc0f0400b975a3e3c50e8aa7079a2a1c0078a8b018e04cc0058aa3084604dc54d8ac9003200fc79c8a991cd20cf4547839d0a8a338478244b9a4de12e45474a8d88622a326e2c137073135a620983b11c8907860f08a8e9acb14642a043518aaa2c147c1857906a2165c2a04a1d818e2a946b28a93085600246b48a1d151d35a612985571dd120661a288189acb08745524cff8b3608aa670c293039533162b085670bb904160828d7d22f9158e2af856296b709fc8349072952f105c120865a952b135424b4a9195322a6c19e841300a201cc1d78455001210bc54a8aa7001e2a2c062926b1cfa39fc1238a8f15222a5c2a38139244a338254ac42f00122a36124926a951310d4004824924d600547488aa4843b003c54583cd019a0184004926d15122a9c5468a8f001e2a2c083800b154604ec10e4a8d819a0f340308e3f1c6e0abc54a4a898492387250ec1d1151a381455247cb8a8a0e6a1a7c23b03bd002e5508aa5018e10a40078a8b0012002c549926d015639f45c28249151e2a5c5538139043b0874543400b9a923814063842900162a6c0048a99067a0ecc1a78a9d00e602ac5d6800f151602d45468a87026e0e642108aa704a6074454743999e720e5a1a7c00b15362a641d98bad001e2a2c05a806b08322a1c09b924c8017002c00d8aa515920b5e00d8e9115262eb40078a8b016a0d3454e806b068a2a6454f840716b610445508501076e111c3e586f924ce195a005d11d00162a3c2ad8aa484e3002411682350731002e2198a87091644742a28009143a0d3c54f827108aa2a942a885550ab22a9c11f8dd900162a2454b84b900de0b5c02e91191b890e669358a9284e30d3c54f841704e10d3e0f08271954e3e0c55241e1801e3594545400983c20ebc0048a9f01322a8491d83b71531078655081e1151e002454f834f082a2a8c0a98a97150e0a540a68a8b02a233fc22a8501021a09c4741434f80122a7c22a800f15160d3c54b814f02a62a1c67f8aa307323314550434f80122a7c22a834f1ad22a1a138c099014a0c4c18a8271152535a60f08a8f00122a7c22a823d0015115605b8f64869f151422a8a9b069e0f1c552434f801e2a2c22a8a9b00122a7c0f08a8f014e02641d68c6f00360d141a78a9d080e016c0358d69020e2a1c7938a97029e054c54484c7154612dc4fd46738762135a22aca8715423d940048a9f076a104c05b8501021a115433a86ff0e0e111c26984ae801300245524455821a078454792590ce645da004c00f151607845478a1d037e2a4c11880b5001106fe1e680a7013202941378b2508ba11548d24009879a02640048133820e0182004c3cd03c22a3c6e78aa31e8204cc03380091512053c5438a97234e0a540df4dcf950e05445448153152e078454782951cb606fe6e781be9e83107c8c18a9a837f07845478e05151a05ec1e68099014a06fc0e88545152a01845498f41164a3f9c2c0413383c22a3c02781331d2e35ec543800f1516078454791a719fe053c7938a96a34f04cc07f51838846106c5538a9d069a3e0a8bbc295152d3e3e05a8f65801e2a2a339c133029e19cc5434df38ab60722339ccff01fd078654381e1013202940e380191be602940e380270ce649bc5524673814a07347c78a9b014a071c00c809900ba465c5488069031a07340998aa7084208ec7bd83af001e2a2c1e68a9f016e49320f0d1830a8a003c5458aa50aae156c5538a9b03c20e660868aa083c3108404c81e115320a4c0078a8b014a0e6454f83cd00c219cc54b8f65016a2a5454982af16490e66210833d016e0ec47b28399152e1b9c0a781531af633fc8bb8aa2a307026405281c9039a0064013829300b201740838aa5001e) (ReplayFast.packedGroup 6 0x21cc42f8e4f1a4513f64cb82e905ce0f5c07d85fd0cfa223c2fc84fd10f9265e46982e9112e0ba417384b307ae03ec2f285fd0cfa223c4cb92d11109254e8988952932f216c44b888510e209e48258adb114e129c7558dab1faa2afc715488f91be12cc4d1888f130a27744f889af21f644cc26a8af717ca046c071916c911f216444a84b3209a45dc441467d87ae0ba4173867d259a223c90c84cf10f2469c445488f90b24af424e884e8cfb0b9c43e80fb0bfa0f5c2fc92cd11a213f64678fc710d103ee44792cd111e0f5c17482e711be03ec2358c1901c64a8c06c8495112e234c42d88850fea09e42558da71d5a0bb496885e92586237207dc2e907ae03ec33e888f11be2f940718a33112e0b9c469885b110a21c471292d104f217ac6db8ead09fa33aa447c0fb07ae0ba44478997112941364418859226621ba519cc1908d6120c0248347229a187c89785272569265e33e846b132e187c17383d7098213544418483068e306407182f10966416456d88d110b209e48998da710de4aec3f9499787ae4862447c2e9132e4b244cb82e905ce21cc827888f132e0ba45198e4f894e413456d88869467265c174916b1091223e174888f132f11ac07d84c109aa0ba41738e4f25b628cc4cb52db9c9e0b9c42392cb2092213c56d884b094e13ca727c0fb0cfa0b9c72784d1234e0f7c43b4e4f88d603ec26084d51c9e3c9413c92ab0e9a36dc14680e308f2306445c4e4f85ce03ec33e920f07be273a07dc2e702364b6426a80fb25b64b7417482e725be214c43e888f1e4a393c4ea52dfa5be306496452df899e4b7c60c884ea5bf469c60c9220a5bb0b9c96c80fb11a6133c60c88c0a5b70b9c96c80fb07ae306490c52d988d6124a96bcb6d04414af642c92d310b5414e30f92bc9b574b5c2f586050e721b0482988851b56225a829ce1f20a621ca96bc85d10e21d1c42f52d585de0b2a969c84709e62122968c2f105de21c21ebc3d7259f17d4956c46b09be124a1ebc2e707ae4ab2220c5a508814ab630d901b0bea11ac18f8be50e3e4ab495c91df24da10b41d28b04a38b471446e43d78bea186c1eb860ca597133c42952c5a5964b221ebc2e707ad4aa62ec81e087af4b141eb83db0bea11ac30f92b109d22f8491f92a8a56311ac95852cd9182133c46952c587ae17d430d8eb9258a1c7a965c2f124414b2644584cf111d42c62ec828121614b1623583df258a1252963c2f11e2d4b163108b05078610123a3c74713a94b0e30f8cc505594a069408dae9a4717bc17b87490c0a135439c8af70d82348a960c87901ca1f82958d2b1097d44ce177827b22663f0295fc3db02f2137c284844f25614af666282a8a57711ac5f292b523a6477c8398c6ea57317d424a52b7847a08e462852b588d64534959d25917c94ac62358490a55f175424a52ada46a11ac2fa831f17ca1c7c1b891df0ae2124488e84949b43368479252ab85e21d224cbc94b12ba3c944c3450fa34a04a2074d13909be03a4287490f921e265a954c5590929048689c84df02414a9607d80e90a151af644f86bd1159496607780f10051487e09a92a4826702dc09951a1821a4962806c5e320190f6e1ed921e9e47106479150238c66408a638c63118e1373e1598dce8ce7104c3394e37818a38da636c0cd18d9061e0c391a09bc3091c6f051878216461a953c62f1fb519662cb8658956b019455a51ff88c64732060c0c123fd02561d88094a0e709fc8394eed8c663bb27aecf491eb902f605e86968cf73bdc33d8fc29b5b011c6d652a5815e05726e9c2451ba54a8e07980f500922d42950c1cb03920a4c1168df8a2af04548ab529f808a0d1c1ff838a9f3b174c7ce529d8c5e142294dc6bb052d4a662d28aaa9d9715d4765529781e20dec24352959bc60b6a949c40309294a460e1819298973f041318c4b0ea14a3e21c919a9fdf17b42d28fef1e354a361b484829a5734ac301528b8a2e2f62944c5a506154a1e1318e8898e317cc63852858b422bb2228c51508a14a0e231927109054a0671d911aa08f411c759527f8ae23b2293ed1c308b6142293dc5f9092949e608b80609cb7097472d4e178b26163412785b495573ad42dc4aa38b4a2a8a554c0691c2d01d603a8aa9155549de23284df02f20d1c24852738d323e62938c3bd0a1140b60f881929fb3068c8168fac83c30a9c154825103c13a1e1318e868e273f64389526d88c62f94241804907160d1424a52679b460a5a470c8f114562382912c1bd18a935962cb8d64925f24ac49791db11d13d362f48f4c8dbf00c41b086df00f147e60d38a398e2a36dc51c852c9d5f144c2df8eaf0b1d460e54685d717c113ce1788daf0e921d042799182a357121407184fd2185469e17885e722ee18ac3a4875309fa460e36a911aa267365c3a687531b6e1b0436a91331c4945de26a84f315ee046c8b25133a2362afc89950ed856637ea863c71f05712dee6138c43052a2dea834c13702b940460878bdc9fcf03944454f8f84f243b27b2c46507be477c2434d678a322a342ce8d6515173b5c021821115152e1e2ab8f1e96ef0dd42a1441d883a359a03ac07515522ddc0fe8b869e8318cc7724f3981863b624f5c2ef05ee27aa212c42507c937360878bdd1b9a2d72794c4e30a16109c24b4f2785ce07ac14290109e0b166c8044efb81ae)) (q (ReplayFast.packedGroup 6 0x50408b8fbe8283186c184851102ae142426a814110e6217476888848283055c0a081dd05de3f548b388de83bb050443892ab10dd050642f814102262f940ee8c95112907764f784cb13d9050634e8cd682071a74746400185ce03ec08e8c85025a00045ea8141041a0b9c07d811d190a04b40008bcb042a0ba40fa8213052607745b78bc102fa041c5dd8e59026e2f6c08182390cde382c0ef421385ce03ec08e8c85025a00040a0821b157608545e0802f020e13b417481f506122f6c0ee8bbb02720cea0eec1170239050617380fb023a3214096800102822dbc1498bd109da2f5410981dd020e045c08a8bbb161e02d40688e82842708cc1188bdb053a2f1a0eec2e701f60474642812d000205045b782930c3607d408b81150a1a2eec88f8b0f0cda2f6c55d917301ee0f5a0a0c11d05ce03ec642812d000213b4174830917b62f5408382e90c3607d4863811715922dbc5dd802b0072050c19d8aba8003000408e861b0cf249248e1810709da03ec24b8d71084e265c0a0821b078a352421e927c8283332c6618141172d000608e861b0cf2492428691c3023603ec17382e903ba125c6b88213084e265c76c830d04a20002109c497084e3b643108d7107a2164a0a0c1410d35077608e861b0cf2143408384ed01f607d43a391730426087c26d813f0e1627c40ee8c9b0d362e2a4f8cc4f16fe1a6e25b841b1e92381a0eec10702fa077434d8dfd1c0e045c5ce470b992231345d7817d24b6381a26dcd0d1a0a050425b841b09b61c2c6fe8e0717451d1e08e861b0cf249248e1810709da03ec3a38d0d02822e8c24b8d711c0e265c33a8d050d9612dc20d84da8e8f047430d86790a1a041c3a380b113e228cc5ce82331bb2106c6794a3393e2186c08e86792492470c07d84971ae233a44cbc61b0c42265a4f8c11d0c3619e408b850c932f38041a68d611fb607942c785b301151d1e08b8ae48e4b37f4703469da5a21c9444b46798cf2141408e810709da1d1c34e8d7b1c0e265a3a3c11d0a0a19e408386851bfa381c30d874715611a76276811d0a0a19e4083869d132f2dcc09a815d016a2ac410d8b968d3b1a7433c850509ca047408384ed0c3604f44cb874705ce0ba40fa8ac102ba02d456e820d15aa077472c8aea932f04f408384ed132e2b040ae80b515ba083410a8ad502fa2b2a4cbc61b0e8f18f475d8ef28cf3141408e810709da07d43a38679026a487c19d8685005a37f47038115160d19e6282810716e6381c33786790cca04545b9813d01aa041c58b811f09963f0a3a3c1070e8d1d262fe8de724c91d1e5ce8e071bfa1a1490f8c088e4b0bdc42f467d88c640342a8927a8bcb147c80643d797762dbc5f18bd117d60424814411d81f60b9c174811d10b6211c424861f07ae21642fa8c7d0bca03d42318abf090517964288be50cf90f5e30d89f08577470c0b7850c823b03ec17382e90c3e186c2f2811d09aa139415d82ed222a05bc28883d70e921d1c44143d78c36047427282e905ce187c07d85e5057644540b7851109aa0f5c955872517ca20943a3d27518f91c9630d811d09ca0ba4173861f057644540b78511061a091c05083090bfa2db407a8af908c6120c8ff89ff0182177411085350e490f5e30d811d09ca0ba417380fb057644540b78511061a09545b6862109fa118c2418d550b210aee17380fb0c36187c17485e5132e0aec28883d708c63a74241448d8bfa091415643d789fa1d1c4128c7d0773031c93a42bb85ce03ec08e84e509aa186c30f82e90bca18840ab85051dce032415d921509fa446c17886cd1a1232cc6a385b70c590aee0ab84e308c6120c8ff8be501c603cc06c83d725723c742fe83b90576217443982f319ad0f5e231815709aa187c30d848d0bba2bdc38f83b910e6220c80286270b4a21749618880877309e4861908d1129047630d861f05d20b9c07d85e5132e18841eb8509238614340ab8ee70296125c1de80f5023a13f41c984392502446c86188250da2039463e86ed07860ee444d411d90e64b045838b53161e0bcc08e45e59196221413c8a3309c6132c4608463090647fc5f280e301e60a3406c86b50e8217942ee8f1d15ee1c7c30388de95ef154458245e58bca17d430288de9467142426588c1077b118c1de8482932f1fac3f087f5146617d463e899708c60c7c5f28abfa57247fc2498af9077e03cc21980d90ab128ce3f187f313e34a0495589af82ae44f24d1c7eb132f132c3f448259192132c45f4747a42a179c30287391b6e38943a392ab096a2092447c8510cfb132c42744fd911a0486265888a81f703ec89c84df02420f5e30f861b0c42470c28681491dcd048617482e707ae03ec090861b2272137c0bc846b0c42492495f84930a12470c2868d71092e04a42fc83bd1bfe005c63781e50486021c1e182210a76065444a8893206222421afd1f30fe5048630d82e701f6048489c84df02f20f5c2358621257e124c5be85090a1a35c424b85e50bf210e41de8dff02ae31bc0f283c30b1e14ec2d1835f11be440c555435f89fa230445a88d906be237227ed0e11e9a2202090c12117c903ee17482e707ae11ac07d85f90bfa19f4447899709fa268c4d789f120aa21724f8d1ab09e526be96984a709060d5c42b884b0c9248d442a49a389fa265c17482e707ae03ec2fe867d111e) (ReplayFast.packedGroup 6 0x133445641df81f60b9c000921283bb0dd46b2411d9aaa1632087c0e3000203ec5f2903680430ae408c400181f600040ef820d023a077401080e317ca0a641e8867d021e11e445b410f85de0f0c36082cb01a636dc810803304f611e408784b51da1043e30d8157021e143407584d50cc6365c0d28f5e8227142428884d5022519f60718be508f223021e8c479109d0b0e21883e48533038c5f2861b10b2237c1af81070532459476884b511910a66177827b09da055c28684d51e32365c05a8137043b0b0c7af4021823a077c0ee82ef04f60b9c0008021041a087442c828d0d5a36dc6a386b71c221b3c69c82cb1f76237c2f790c313323f045f38e51084608ec0868f62843b04740ef81dd0c36087414c43c38c361b3c3a68319135e3c9214cc5eb05de2ba430181570e6e14346a384d51e4a216a10ec27b04270a3435a87411c51077608e82e70c3608340ef81dd043a084c4428463063e49c426a82f31e8508764f289511fe636740ab86ad0a1a351c87441dd85ce03ec07181dc823b077c01082e70002083442e8871043a1354422811d1b4221ba10ec61b0a1a055c10e811d81c62f9408e421da1862112106c021041a21c410681df043a216c1778c7d04c6344c18b8a530da215c435d91c4843b08341738884841b31f42fa802103be03ec17382e90c3e186c0fa83d109aa14242869283041a125c0ab81070786124c236808b0ae219f417983190d9e1b4436686c10d76351c7fe92150bde0bcc13d91611a72387c14c817f1c0e0874337467da42a446c3678db7108a388c0d1886a87a30b9c0108c7d0bea187c30d83d108c62f9418f9283092a0efc4de84e3160a20642ac80d9050e063c8f543d183be43e4173802103be000407d811d242a21147128db7058b1b3c316411d88f22192089c1571da1008630d83d1063e4a0c8e9834509c600841e083ac804304741e891d3063e0d145f280ef23fe118c17380fb190a04b401082e90c3e41cc014807101420c346a4861b0a22044c1518df305890f4608e861b21da00840ef80fb07a219f426a862d0d9a351c79288248cfb00840ef83d1023a03ec33e467f861a452233ec61b21da209430d850d02ae0bc418c8e3b1c590f4607d829c8577230425088a6823b00840ef800101f604741e882bb0fea230425288de87af491446042bb81f600040ef8021023a0f441eb835f057613541788dbb0ea61b5488d810f13450aee174861b05750f5e01081df05d203ec000811d07a2186c1eb84d50577143415d814b0ff649421ebc3d710b21f74252884e87af368441243d18bfa186c2318be5063e038c24984d507a20f5c86181571d3a14421ebc2f11e8621621e8c7f51196237c25688a715b608c626688b4823b187c30d811d23fe2f9411882c9803a03ca08ec0fb023a0a7646084cb1195047607d82e9000231f401081df05e20a744d182c907a204741eb43d187a2128c78b896a8593077c30d861f05d2083426a802105e20b24316c2631ca10b2636786cd0d82351c316862b0b46170416484db83b647aa14ec61b1d720a741788f170fe10a7630d8eb918f2187c1068c7d053a0f5e1788f1711790f4678b8978853b135408e88571fde215208ec61b01ca430c0ab83b90a21008607d82e70c3e186c010811d04624852106c509041a1432118d0ed18fa17f423191ff17ca0c7c24992b915f20efc27189ff0ab1083633f87fb092e0aec0a58230823b0b9c3b5402185ce1dac10683d10c36047428884e3018e02ac30d8511018e17f407d862103ca0a74121859322e600841108ebb1d350a7630f85d91e66147c78541e1966a0a7208ec2e903c204740b482c0823b0ba41e882e701f6138c106816f0156047490a43d185ce03ec30d8509077a4852106c1e105d2186c27292490581078610685fd0c3e0f4423191ff17ca0c7c57c829d13fe3ccc82981e087a3083400082e70fc221e42528882841b17f417382e90c3e321426d83d107ae176c14087fb092a19e4271820d015519e608c803b01f1136e30d8169018e14421ebcbb92212094418643d18bfa118c8ff8be5063e03bc14e8f8725510a7677183d113fd077e1eb861b0c3e0ba417380fb03be0a745f280e310e622547188896887b447479943d785d221221e8c34523a50e8687f8dac853b0c7c5f291ff08c617d463e8fbf25720efc1a28493223a15c42a8867d24da43fc07990ed02260a1c288818f1aaa078a118c5f518fa3efc19583c30116156c8f682b6843f132c446421b8b66194a109c2e701f648520efc0fb05d213f20a0c7250d09047605091ff17ca0c7c8e98113068a084a010cd6106a61252000c11d03be008430d8001022e1442010c11d190a186c00085090a22138c0b4814105d20b9c07d812d0bfa00841068495042b451c1288f9c841b083400d83a100b9083617382e9042a00f402a8039223a07141518de125ad00862fe8169061a02ac8a382a300e2008424a926f1389077e08e81410c3643b42fe80010a2205a428484e3190a0b9c17481df01c6044c10691ff063e474c1a28215061a02ac153879d0f86423c3e342158142084e4ff8748841b0ba41738113041a37841868b6d04a2442414092571f320882106c1130c3e44fc151910d22fe03e492b8f99002a374c11041df81f60b9c0eecbe52429050608e861b0002144417380fb05d2))) (q (q (ReplayFast.packedGroup 6 0x2d640618e9503660dac29c837501fa164c039843107ca42c427040df86d601bc76980df223103f61b5810b0bf601c42c490b11da6446468c82a701be10445af8bdf23aa347c25b84f51eb9033e04783c11a920ebc09b80fd04960a4c0678de30a8a08e439186751bfa1bac342827120223472138c5451cd908e65b28b59082644948d040cf875e35241e080fd0496055c0478239019e36340dbce150231033e70c83af1a920f0407e824b04720e3c2fd8545052602dc09b8157011e00f44de8539036e016408381191cba271406887230cea1bac0678e6d191a340468c8411246506de0fa80bb00ae089c30d82e90c1a0b04573866d169d06c62fd808f078200f47ca89af0ad206c42d085d70a4206da11cc3af1a920f0407e824b052602dc09b808f007a026c116825304a2091402c89ef138a041c067823901a234a468e8c9d1a1e1064919424b816e04dc0268181232e38bc0e38dc31f4608b4129854513de08e468e8c9d1a1e34c4209806921462a5a11cc0b7026e01342808133191a34046908069062a105c6ed8f3c81fb04dc04783c11a9206045b18d1b0212034407e91971c5e071c64c8cc9045a094c03480b519ce108469740fd9a920ebc1e08d1b011e2d8c7af86750dd645f4692803d019f0604893828124c206cc1ba809388ba131c8b8408f9a92158c4f8824b011e007401280db019e024c07e811519e103f606d8281030200f402c809b04e20e3a067c03d24c20604083810d00b233d404d86890e420e3c150859f0741024e04780d7019e158c125813713e20a4c1e083af030200f407e8dfd0d0a024c68e8bdf0a02487c57980bb1dd20dd40d94093819e04dc14980fd0cea1bac05b80d70302104c3e58de3179a4a82047c1812316092c4f882930ac60f046a483af007a0c4402c810713da01bc050838f0a8a023c68d8d25083208e2047c08f00c601bc01e8059020e2fbc12589f10526158c1e080b7142e3392047c0a1071e151404f806d00e201bc01e8059020e092c4f882930ac60f046a483af012608e468d808f03ea386211cc39b0dce35ec8d08de917d1023e0478c8d15e634645ef823907da34046ea807c942f04dc20981331bf203545f449ef93de32fa188c03d0302285a125c24b0621285e04b89ec86232e641838b9e84e339040d9424b84962e9472e8b9e8497158c18a8233027202d44f883c11a9200f4930818117662eac2098051173e092c3448bef071e0a8414d8517012e43fc138424b807a026c1258059171a041c18880691b9527c61e081811f46350c73949ef999204cc666456385f6158c08a8c0a8ac70f0417d8c171a923074209803d24c206046c6919500b23af46028293012e026c0568ac3071e01944f680cf0502035c06d8b75177a158c09e8c23046a37da4f6ced3036526be4d789bc93cb00f40d949c596aa2d945b18b59169608cc09949bd807a3a824d7cf9507823b121d0cf350a2e0e823a3c5770e8d268e288814d0a11266628c89978436385a468ca930862299a34ec043036516162cd852703d2163a273c2e703d6355a270c0290392071c2398e40898f10c440b8ef908e6158a22ed1971bc617ec78640e188e60382005c3c724de156c013800b0136072221ec0711f710cb604c80a708b9040e081869d11090c86292852724b10c465da850117650bfe21e8d7085af0b5c02e425580764782126c19f21a505c608d913902e105d645f84d3116505c608d817105fe030c0a58175065a093412a917104a2091c70989970b3616146fd90ef0af606bc78a42ff9c26030c0a584e102ea0ca419082ff24820f8418884c508e611c47ce88d1031235446bc859b00723fc217fc2ff08d60f8427384c689c3030c0a5816b09c23ce40558073229a175c2ed830d0b2618846b742ff85fe02ac6b785db229913861f084e082e3046c061814b02e116162eb85850989265e12a824d155e45e24b5d2310011254650b849f1431234e184909718e5234605183e1098613145af85d70b29138627084c290fb35f470348019e463a048be47f59c6a07623a1c7431fa51e762048f7308091af62188ef8821f0f7c1a740fba0f6175c5ec400181f6000408790710d7a000407d82e70c3e186c3ce90368f8f499c18c47c38a2a3f623cec71f0f3a1f1a3b5c7c30ed642ec4ba47c39002201424d88028f3b43b42fa8463063e4ae43ce89bd0f851f1e2318be5063e4ae43ce8af90f870efc88e479d8bea464a3b5c4a9093e259235ec2e901f61af44468851021e2324173887b0c361dac3f590ed0e3e219c2b882ef053223123b5c0fb0d7a043c46482e9111a0004461885105ce21ec13c81590ed623140d186b105e2232a3b5c61b22b51af6087800101f60b9c174861b20d6132443e885311a21af48ad88cc8d7b068c71186b30d261a6e13181d88533098c81c41df88c6120c8e98725239d043e34d810f03be000414c8e3111a50a6634d810f03be389435a87410532129c303429981f61af414c874915b6132426888aa8e93132444e4679823219e4011846f01b239cc89146bd8d36077c13c810f000203ec81b84631b72320426686bc8e8f0dd432c4725868a4472385c46317ca474c92c834509051ab64c889ca8d3703ec000906e8cfb27fc01485271dc512d62b98f3487a3311c65481d118c90f0e2c08fa0853303ec0009036841b) (ReplayFast.packedGroup 6 0x68c28a8277205e3fa2336c51f22a519062d090088b8f132c44e45958002188a0e2c2e7038915a61b68567870212422b2c1eb20ce2a4a2b1c37f1acd15861c28ef1090d157e54883811dad0a7e14f82d917c10a7e2cc83df151a164428f829e89c32e6c2eb84e08a431ca485644e187be2a348d784c2898f03f48c7802889230e2c5f08127151d11ce21d85dc88e3098c618445d9ca642f4856442183b62a6a096c2d9025903260648fce8807070c87343ab867a0d821cdc0e51d550e660de8f76865b166c2c742df85d2314a16bc5eb0b8d0a6e17682aa842709dc10942738e52098c2de42558b4208aa128c5db255d073e73e85d7173507160f58ba705be176413e81530d16299a0c5c58d0b26093c8d841898aee0de4306861918ed058e2f190ff090236b20a5c51d030214f207cc03b00b902e649a8a4e816303e40e280b1018a38fc137805d002a00ec0c483ab04d2058c08c40b181f207141498ef303121594005818b0172030c17d814b00ba0054055840f084e10cc05841b78c2e1422058ccfb19562b9c5a78b9f016233e411a806501a205146fb40b981f2070c0c485610ace002c05c8a6b036d02e60c48118816302c457180b915b102c605880b3194d062e0c585670ac2062407c81c31772173c08c81b78076095404b805c831703e40e281890186017400a83ab1ba2452207cc1890aca002c71b81b701f20cd40b58d5304e503e60c4856104a2071c00c80230316017480680c301f204620dbce371de6002c0479197039e06243638221036e0b5c01d8cab169e337c2448cf508f6098c489427399e233ec2db8caa836f002c0db924f0aca465c2b08567073237020dbc0a9013a3c3a0c4c5610aca062400c829b036e465c0e380a9073109ae319850c836f0a6c0c480191be2045c08a810705260abc15981b71de6159404781cf001614fc71f82210d8e0e6c244848b04d611cc23d892e836f0a6c0c480531de615940e781b70c42194c216842122fe1034642832c836f0a6c0c4801900a606da135c00900ca11745aa8b6b16122c642118241015e09ca0dbc2af038a0a4c6f88ef3022e04542b2808f039e002c29f848908061864238826b0ca610841f3840d0872124426381b70336067c4af41b7836e097c7448adf0cd22d2a263cbf316562e043348acc89230acc1498ef3022e0454497839b1082128447291db124511c630c8ef308e111ce5778c130cda2ea222ecbb718422bfc3368b68884310b48eb44038b9a188c201859b1aa1100e2e686230bb60b74201850d0912166480d429b8312005c00c800b084211cc22e919705363312239c5670c42186c3068cc505360a1c77282b888bb10840c480191be2045c2b3800b08ba1864662860d053638dc38144219de6045404781cf001614fc30e861f08e608a421044739de6187c2e7861d031200646f880170aca465c15784731aa20b743298f67092111ce30f861d08e3023c71f822a88bb15842b2858e83130454005805d012e0624011846f05ae27fc66283a1a4a628d20c4c1cf022a017404e800b018a025c779808f0052062c0c483a1044214fc6628421946a004c7be8a54874306242b08565073311ac68841cf87820d141cc83a11a6e0eb46378d5d0152073c0c68594874311741e0803f0016023c1a283a10ace15948fb8463084203bc6e08eff005111761e0915488432f941d0c38d0712167479a4399807e0f0402e8345078200fc8fb8097013a27fc1d681c30ac2092a047c03d03024984047805d05ae025c04d838f0732002c2b080cf068a444a1cdcbb5183e2bf43368b648733060401e808f05ae017404b926105410ca61fa803107620cf46b4920106c50036926800d07310c46032806b15710a9e6be91a084730b9c16d408f8302023c40b8de3007a08e2150c5fd092a3ccc138c5db0495094e2348486849742cc889408f830200f46f2808e836f2dd45d28315173106c692c84868323186428841018bba03f623984710051037e67b85b71951023e0478181019f00f40d985172339024e2d08aa6811f0f2c6a48093176600f40c081b301fa094c3968181102e157c01e9261011e01c4887408f830203f440b8545019e037c1d783c1011e024c5d58413020201b45848bb117322e345598641017200b40fc8f570dc5040607e82530e5a060401e92611da6205c2af910c81fb00f4930818101fa06c40e480a1036614d488740fd83023e8c1e0803d036614d47bd40df830200f406f80fd232e08e207ec181007a06c46f1823881bf0d1c01e8181224e01cc93082530e5a27fc26383751379033e717808f032209141e08f93019e0ccc194914724f5033e7178d8d048a06da049c08f078235241d78181019e024c8cb8e2f038e46546e18fa304a6041c06f8c171d2a339206fc545009a037c209810107361b941258b3f169603f45aa424ba3fa303c74a8cd881bf2d8c6858d2f23fa10848924093811e0f046a483af007a49840c0829301be2d8c6968d1b02163d4c0d986750a720dd4375917d1a4a01cc89390b10125037e0c0803d01be378c40b8239a2e206ca07ec0b91d49037e1d7854501fa037c080c6750dd639b206fc1b10abe0a4c067808f007a49840c08745020235cc08381b31ea6037c58841019632307c068810b020103f60d8855f038a033c04783c1007a49840c08c171a3a)) (q (ReplayFast.packedGroup 6 0x48341b89155183249646d082eb23a2274c31a43499b723e841368c8d0bfe0ae42b98d650a3248342f0834925160dbc1c1923b21d60f446218dc10d59327e2fc8fe29887310c62d81d1193d0f467d08c8d0bfe0ae413683d09b8317e46d08fe286933e846dc8d650ae6267491d809d1df22e842a9803f069212526d0c2831b4136ee427883720fa21926dccd79078536ae5de8d9d151d369e1ef8e7d1c2e33ec215879c878717fc1e14827893a209a4cec5551ac22e82356c99d0d5936867d08c8d2059365e6f190ae9af33e841e58d649adf483c43b4d5da2e22e840f980a91df1354e0f48bb29aa315447994d4380e201b404b80a11c95089e75e8d8d044d05de01f8177233d34ce6a284929233098c48c420384ba080a698cd87025534be1b78542901f12ac4074d2d894a204248cc25d1231349646484cd1165113622685109a47165c0e58c8d0295348626888349a3f09746954d1b88a6102268cc3830a81344e0f48cf29a1f2e940208e44963b25ac58e4d0d8a262d32685c4371c2d26c641b84cb1071267e4d89243133d33360ed811b23052ae68318ab898e714640c98c7296b3138c64d41cf8b46073a187c2db061e053e16d814f05c122d645a8ccd16b134266378d5d0b1934161e6840c874f0e9c70b4d0189be131a4f9c0a9201526c64ef89f305de26c267dc09b013a16d267bc5ef0c524a6c3a7439f869a0e7c70b4cf3a3ea088a4e9c4df256126764dc84a11327274c4ce82f105e6264a675c59903c6313c2c64ce9889e16642064ce7899e1fa2666c2f316551c5e38b85c30a59332e2f6929899933ac41254cc58a4a31346bc85b492a30f740f14591885e1642413c4a5104d0f3e2128d61079d20a64a88828936f26dc301432b86561252661c3dd011932fe27492b09963147c4b247f1837a1fc24b2cfe112ca00a264ecc6f1e022e8264dcef91c2d3266012838c992b04647814c918b32102a646d197170e45c263bccf119be0fd45734c739aca449c046445588aa163a627c24f03e531362c7859100e610ea623c0490719308e0578dca9843031c0304c1d8d1e076260bc5fd25591c2638486029827134426688c2981f46dc41a4a17942e22ea604c27d07b627fa5f9d14f1e9e2f6407780f116692fbe17b8fd297d701c40368e4297d33bcc1154be79e9e0dfc8f881ab04a52f8e038806d04512f7e56d9277063d2dd62b98b7497b73bcc163822a951f21342668850900b453c8f88a8f20f5150e2ce8f310a85200e401849d10092f562f589eb0c052f460d190208e4310fc39049eb93d61ce25e6c4ff1e41204e7ef8fe710252f2e0de8960978f068c0cf88e295bb2b744c34bc1a056212a5dec863099a219a5b1cb6311551a0e05b868296e32bdc5b84b198ae62c6250cc7611431100e2918402825b053c096456585ce15925ddc4e524952bde28d8af68623019c1884bb788ce43625d9cecf0b1d2ec62fa926c86a310d41a84baf80da486a5d5c0b5245512e609d84b88abf1d842af4ba9a46e426a5d2c59b24151a0e20986829747165c8884b9d9e6e48425c6d099213d2e2e44887ef02b223325c0c8650996219a5bfc25f1ca12dd658c8d41214d2dce30c861b04452dbe26987e696db18cc71e4b6b88d6137c813480b8c6605ac75d480990161274255880896d348d456d9050919f22f426788ce96c713244564abf957e22f2505c84f09a62132262c485251a4962261c125098a130c2ed9134898b049426249a996a622ea405c80b094a26a2411ca0b104522d646084d311692d6644584d311112d56819886496a7134c4574b3f90c613444344b2b90ca134c4314b198bf23b32588d21711992c3e26f928295972b2c1114ab995723062584c5a123a12c1e7b58f3a960b145c5754aff918a1334457412381fa048c26244ef89de45a240dc4ad0942206a2b5cf870ad52bde1b7922295cb378c5724af381021022577d2cb109d2b8e1b88ae295d70dfc9114a5388d2294a574c53504952b960e4824504450c9e18e832695c7145c1c28aa695bf178428c910c95bb252c178895c954b378c5524ad58c364a52151c30505452b362fe914a959740641134ac9870a2b0e4ff8ee2958309148dd4abf89a622c250ccc1914322d42411c823093a206a1c7cde3071e088a55dd1cd01e52ae623291de9567026404e84ea9563178c23285dc955f47340144aa78bc611a488c4a9b86060c140554a97800208a2548ca8f090a120c1b69258951f119c234925907021222529d259090901fe20484bf00fe03f24fdc46513f51b1e22686c70155293e0b48a869467137c76a433785fa0cda50cc36924b1285e26588c49403388c6588e508adb070c2b649fb8bc6411a4f8c3a523a5259e173915e92cb11b486d492192ca132c4b3489d89962482345c68b1135226644c889c93df09dc70749ed821242424f5cdb720ba2f921cdc4a507350b2e17b8d471c2236a426a82cb02363e2a4e2c26321c926f60ed8eae8b8f171c44d49a78b6216cc05546ad8d5a266c35689eb137526462d88efd085a194a356c6ad05de26444d3469d844e35dc34e49af9a663eaa49ac59923a124be12b8f789133133444c4923913e134444c416f813a029c0b747cb899227ea3a2c4cd14011cb68318b148e4325a426889628e07160c53f46c782da1442345c4cf113d001600284c28d13) (ReplayFast.packedGroup 6 0x10e403f89a6890f19241ef89a90b3238b439b8d470e721c542f38da70bae144c29285271736135431582ed137a14ac1ab8f651922121c1728041175126f671687371a8e3c6c46749a98c9216644d48d830b9618cc1748d4b167e2a7c71687391b6e2e045e8888e935319244d4851f13de26f2571c465167d26f632489bd15922b8a4f7c6330b320b947a091d10b9a27bc59fce7d1736168c8854ae3905e41dc4234ac99c5a1ce436087772392168c0ed8d02935319244d486330b320b947a091d10b96369c4f7cb3f111d26a64de852913de47744d449ef90ae3f1c42349bd905a41dc42249a9905a20ac7be8a50861f07ac8b785b3061d22262f589ef02351926324884d823620fe0ca86ae8c93216c08d81951c5a1ce438a853106ae36dc3578b6f14150a0e1418ae28237046c10690511592083408d8649107e305c57f483f97ca038c08d820d106b084c4354649841a046c42a44db84fa0b2a230c213135906c60ed90e28237046c0d891db12e506c6503811b1c5a1cdc6a387390e2a179c4ce8889109a136c4d4859b10ee06c4230852a89b720d442642cb948636d47bc411b8596046c13e84cd140e136c8ee89bd0c9209f44d48839107e17ec28f8ab0937b4774266835713522d4441c44db90b62a3c71684650e721c545c486490a56215c28985fb1561046e8ed811a8983147c88c41b19b320bc44de411b9a1e2f6c4238a0b151e216c2328e2d05e21ce439f87411e860c2c36086450daa13542d18e51098216dc08d90810362136c1664d0f97b6476c423885b0bce0bc4321c6431055315e2d2845085972f6c8ed8a07151e211442d8e2d05e61cdc3a082cb0daa211c84989a910552f6e4ce91db10912ece8cb91ea975f294413b90e5174b07446c84b6f89122d440718daa906b477441a47e996de1fa2519c17918de28ca5acc83709a620d259fd1dd13612b8e293902c8247005c09149998b2e2662287c5230a1d2546292895088cf119c86e4a9d953a062203fc09700fd13862cd8bb28247027c09144c79d82131a14fc29f09c126660548998959b035c9524ac3817e2eba560cac1055911861ab846093ab038c24449a983d62e941e88d0f002e006c61489a90bb234c45d3499d933a27524d4ca9311a20f924cec99d153e2b0c8ed89a8935717ac4d54337855e0cda561c99d2092282c54fc5e321e5267657191db10b62b8c59f8ae3153e267471687390e2a3b0c1ab8acc953f2b8c54f907715852a7e54f8e2d033e1cfc34990d4967f41dc4ce4b2b8b822cac3944ae3841a2b8c46c4b2b9b6e4212587cf6b05212b8e106883d135238b439c8db710aa2bfc0cd9074935308344d44acd96a22a3a564c20d14112b0e8ed8a9f91d2134c4734a099352281e8ed8a0a93ab27548ed904893ab0834828499da3b620aa4b1c9a923b62a3a456c5e10ec211945a8907315c510de3b084652231083621b8d650786165c25a90a51f42083480d920d0bf61784956899d007e0a82440d20d1aca2b7c0f043c3878648d41e181df041906c642b89d5110105be23181b0823b05bc271850b08560472434cd9705590f0e80d920d1aca0f0c1be820d06d627fc7d083bf0a32165c2f08ee116b2125a390c1c305591bbe2318371159907861c281e08a1f09fc94844fb97ca118c57c8acc85af08349068d650a320b5c1b88ac88903070422a42d785ae406a21bc4371ac90b5e6b282d7086f083428c8385241a0dc456142d78b2e17846c18d651f420f2c21b82e505ae35943198d8f2272143c07442d78b2e17fc7d08d65090212d416b44818a32165c2c090a51aba16c42d98ef903e6164a21bc5970bc2357a1a4c42123910b5e1e58580841b0834595820d05ae0d2421b86330bd6180c39c8db70bc236ec1748c5685af10dc2f586030e7236dc16b8277069217842699085245a20d221bc20d20350b5e505820d89022cfc2f5820d06f22d4424086030e7236dc82482d70bd6180c39c8db720fa303a16bca9f0bae458a106c481167e083424082d709f622b216bc5eb0c061ce46db8b0f0902415c609420d89022cfc303873f0dde08342cf85ff20060d5c24082d71246110c1dd42d785ae181c39c86c1041a167c1a482e90bfe400c1c28cf30902076c0f589cf2392282216bc481124617fc106859f2006181c39f86ef06ae10fc1dd420d8902258c27d848112c6083412b82d710d217ac30187391b6e41f450342d7886e250439082d692c712044b18b0f89024122106c4812092258c1068a07907613ee2538922841b120422b85ff04ba066c6198c3d057a13ec491843f041a045460c49638c0e1ce46db89631a4220ea4b1d07d167d120691a8480916b167c115448186922f9431985ff1aca3e842408581161e267493d420d841a281a21bc96f094e258a1a4c349116a35947d0859706ea00045ed400587be39f45498e17086e029c0024c4385ce07ac5d948b586923e846b2920d0bc217fc45a83cb07a242946c782870b0200fc65848b5869200042ff8d791aca165c7d08519241a178451b837119e607a40148be51f9a43fa1e8cba5008a39121a4cd650b2e3e8428c85e11b720d241e8836f07060f7c73e8553116a11ac0c548b58a3248342f090971b4204021e8cd651f4236e42b983d1191a09b42ff82b9247643ac45a8c4287a336e47d083490bfe15cc2cb8d650a32))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9431185cd0bc617840958337004a13ac1f28e7302da114c5f98339041e103219bc5e3013a0264095802507ca3bb481b41678bc206bc2f1835f097d049628f85fb192e07bc13e91372412407417e8db11562049c092833707be16247b383e1097a02ac72085dd035e185c08d816706be03d425fca270c4a093449b433788d6407409285fb04fa147c5588c9703de44dc90482fd05ca36c425f8e410bba187430b81af0ca6269c0b380f501860ce41078e8f0812046c1af8a27145a28bc004893707da249a0b3c167066d310e73a8d9e926f46fc49b498b8346262a600c5ff1a5e08325c6c5f31b652b5628c824a898714647e485e105ce0a7c0f58a671526330c5c690971fa22e9c2618d87061e351426046118c2236cc56a460f8be6183a1e8c59f0a3207ac6b28c43151a0f4214bc5ef052e44046d44bfd88c617d418f837122952fee0de907d04b647925e3c25d037a479483e4521a3f21482595c1a31011272e68f8b2b21692456131903a8e43098c48a45d38bb6174c390491584ba24524b6c96d1c46272a10bc2e703d6085a5cac1ab035200a2560c2b70bee0b02414c5d10bb22b0489f4405880a20a2171d09705c52e462fe915c957b2f1c4af819b12292ace24a849708d62aca500c3cb22a924ae495819b12ed246e2458558903b246c78d48158b3200146d3421183521674108925917cd20261318a0087470dd428c8ff50b3a385c1d18ba08c5716747eb42d78c662d5a135c26b0c5609ac40a8809080a2af44118e2d0e6e351c235881d092239ac0ca8bf905ad20762f0826b102a20242028e2d0e6e351c39f87190bfa11ac13e8ee11c82144c903881c957b479c83b849124121fe240ac26b0c5620540ca8a50902b0a4c03f8823102a07744ce426b89be09aa552c20b035d12066f184811549244e131825d12252ab655e8b91172a2ab47b88b8e957b04346008abd17f63dc45fe4c9984c620c2064c0c90a1532460548e7a8fe31fc43ef4c1380c20ee4061919a8443465c7d4822097e7005c64c4bdb80c2031c8c0442b885616d21e1cf4f0785107e62f841f18cd2dc61eb85a5248d05fe027817e8c1f15c43074a199432245c24142378b6245c20bfc17f046e2aa251bcde322420b6a4fbc9f7005206ac5b84a198b3e14740d48540922f175c51b8468880f3bcc203480398ea286423280191aee245a10ac21510052ebe1ef8ba29727167428c8da696df42042788f1a96c7146422a4b4d87be468a59dcb51115a1bba58acbf304192bd64de81de95e70dfc2a14ac98b462b0e28c8e7c951306045524a4386de0e0c4ff49ef8af6310233fc26d0b06310204fd0cb0146028404f807300de43b430d8e49245219fa4e8c1a3033e2392480c901107526f623190730e1526a60d1819f11d525ae004896b03fa2cea3fbc19f03461fda3cecaf9176d112e2cc809d07b2112c3ce43558a3e0ea41ee836d06a91c4e3898f2e88870d7422149759d6a42b24b3c27d1485246e7068f2e8887110c68a4917831e33ca481cc1316c5117e1ef845f1dae33ac00c8a889203133c41b48f7934e340a1d5d201075508662d08219023521ce7798e9b104f031c206482195b6077a1bbc08306ee024a407cf7f005108464a8836d07ba08442054803861a451a262c46909891dde057865e8ecf269c1ce47639a1616321b3c3dd06ce149485b4405904e20821d1c59907b210ac202439f87460e7a35bc55f1b5919267bf8d0303e200a2315c803094a12ac4ba455f804e3f72248c80f1a5a2742224c1af13390bbe09380f11512157a13dcbb708ca30a46e2849080ff01fc13d82ef089201fc3248a51032a18ac321c2e703d63de4722895100da020c84b8b8d13e62b0a315d1dd0bd6180c3a086d50e6e1adc4808830889317ac30187410daa1cdc6a3884910b643947fe8f4704be168c42b916f10550bbe13d82ef10890b2e13a819505950bbe03f91dd0c92217c41688710ece07ac71686af12a21d040ca86d50ad109ee224827b05de01fc2f586030e821b5439b86b70e721b0452881950c921664081862b0c86000480b4643975e2212315c5eb0c061cdc6a3889710e6190c90e42ef84f611240fa82ef0e7218aa177c2ef0c5738b443842ef8e821b5417745a99eca343459f42ef8d8236dc177807f02062174438876306320c5c7a1830b15ea388c05a8259027616a40cc8aa885df01fc42f427b889207d403f8fc50c061ce439b87410d82351c35b86d5108a21244238d3925aa0bbc8b0827b1b4a0c6418b804f02fe08dc05a8aa910b616a47fe444980fe192422486030e6e1d046a386b70daa18ac8ee88f7105a1ddc480cbaf10851dde48d8903122e190e28f8ac88c5701fc224884900fe040c32145699c8a0b2c04190968893179c2f5862b1f890d3e232856908bd048e28f8599053e15941ef83db04360d3c54681e90052048c4d3844915e501fe8ed807f10b518ae8ee89008acb020c1bb8ed6853f0f7c54985650bae0a7a261c1eb1486234466d8b92890f20e4264883a80ff01fc4d491db20dd01fe3248e2d0e6e351c39c87150bce0f7c03f848708ca2c5459f84d50a2618ac87a82ed0b46259c5a68f64890f26a471687391b6e2d545e88aee80ff26a4324912d07be1664716873f0c8a121c28f834f151a2cfc2d1846521ea2d5426a8777244216e417284c303e2) (ReplayFast.packedGroup 6 0x2ec5678937018e318c28080bf00ca308c3e480570eb503562088c608123031c5788c62800f02ec56780c718c6001c62e83f518ca030c5fa8501126e02b457886510caa1a1c37f844701222f7405fc10d1705001e0038c5f017e027452c83450782246c634400781762b3c03280c317ea031462a8c65017e031c63180ad0716317400383e707da31841a391ad090e12cc5e1813502be047c06a8b8282bf104c02885011bde19dc74b868104b2057a003c0c718c6104c0618bf518ca24dc34186fd0df61b94326800701762b3c05680788717030c5fa80bb159e031c63183f50dd21a0a096c6e10ce502fe0638c6318ce02fc27a8c64817f319c05f8c5f01762b3c096814581862fd2096c12d00ca01440638c63082a24dc056813b028a12e472f86f91c16111c1f383ed07ea03146308c5d18aa00fc63483cb0715051609680c718c6105449b80c518aa08bc62881450dfa1b942c4917d18c1051649b80c718c602b422383ed0b123182096cc6b120212da05fcc67028a02fc63080c518aa08d4117862918d502fe0638c63082a02fc37d86f30c9a04b425bc0c518a904b60638c6314b208cc11a822f18b631ac62880bb159e0fb403d8c27030604b462e804b018615743118bf4825b3e1425984b7025a2f0a2aec09d012e0d141e08029075a36042ae90fe817f24dc0638c63015a111c1f683e9159e317405f8c55046a20620a2c145159e02fc62a80c718c616dc6358c690aaa33ea0a2c0c718c6319c20a8937015a01945c1804d028a1c3240ccc6b103231a2386c6570e1a1be4259844707ce0fb44934937818e318c63283b7076a317462f8c69018a2064494cc550b6e31aa493cd6118c1240606385b718c5233e2db8c5487170d1c2c4838b18a214dc6608c269173377c5e1468b98d2206462f46298b123142311cf55165d052e0a58d408c2328d431141b18d4a06c42c744a98be20bcc2d2908688bf09740cf89ae839f0bc45554127824e168c966901b206e169408788ce824f049c0e78b1100fe4864966903716aa406c2cc845f24420a7c480901f25923ff43a986d5259a049c54c8b5488bf17bc17b8610839f049c5aa92cd0bde40dc80d85e10b3a117c0e792190c623b9491082f709521846314874d0d8247246668e1e8953406c5649036839f406c81b8ac920364b340938b55039e0bdc91084a9206e3cac26a90151ace146454681f10706131a0e7c12716aa4b342f7901b206e12a46d4862909aa073a254c12716aa1d3c39d8e2888bf4b340938b55203640dc96482f308be486456185a30615117e964812716aa2bbc96682f32036167448a8f17032a466446741599ace146454681e917f20e0c07e4127824e117c3088b10824f049c90c84a902b22c42254c1272432406c81b85e10b3a388428b92cd095209744808fc918123b82308d01b206e146440a44a9a03640dc84185a307be194a22fc127243205668ed8aee824f05647648127259a40dc96482631622406c57781a31012488414f82dd835e09b462041598bbe056480d82dd0c161d2a16ec2dd1b62240412e81271622067c13681af18650b7681b901b053e406c96686412592049c588922116562bba093d03702b2406c2ce92cd190e4b24710845f15ee12a44678f1705da4b14577827d05ba1a2c09389f7120112a62ce85f70bbe3d2c28b8a432155117e2ef81592036167431192cd190e4b242fb85710c16233c78b82ed258a09f43088fae82b32bbc2548159119e1a2c22f47ed8336096c45c468b8336096c3f68b110d1622e6395869103b11fb672d92cc8d17406c81b8ac92159117e0ac92c905d20b94577922104f22404467901b206e421435987111f562e4c588415982b24b2417482e515de4b34910890108be2c4493f9219033639aa22fd2211202406c81b81a71c461acc3888ec30a5a0d5c289845e82b30564254c001120105660fa831305d612a458881af02b2133c57791db2432066c12d81f5062617ec8fc868f0d9e074c18b81b905da3ebc15980f50fda09b458f415983ea0c4c0ac82ea895307d418982eb04fa187c81b85171dc10566577819b04fa07d445c8aef0626187c30d90371dc2145c58881af23b622fc8768eb902e6339c34584a902b22fc23b3cbc111351b5e1218aca8c4b33ec6b18aca8b0f26e403f890e897f33ec03044bd818649e2243c4bb1251101636b807884df257412f88ec82db25ac58e4167803246e2092c1af066e295a066c2e5192e07c413e80cd146e0bf415540cd84fa0bf48548c9704fa44dc904901d05fa0b940b3816d024a187430b85e10ca6310c0d789a7133a03340618338819b083c0668408824b482428f816d02ce049413781af133a16647a0827d201a40da137d20904fa0bf45d08ba30aae47b20b6c16d0c6636c4092907082db0b9417e901d2412310c0b381250a3e17ec64b81f104fa44dc6d8812b143a35141568017004a1774553861d06be194c2ab8a3482cf049464b81ef04fa44dc904901d05fa0b946d885870b1205b413784050c46310c19c85e101563bec56b81af0ece26740b34405824a147c2fd827d24120bf46d886170c6617747b081b920e2101439f869320de32ec24344059c5a181c8068404866f262c49b416d992e161c092851f0bf607bc13e901d013205b430b8d450bb905b604e8099192e09f489b901d05fa)) (q (ReplayFast.packedGroup 6 0x31ac01f8c5b18ca04e40168c6100d6397c32686570d0201ec56780bf17ba03fc631407b827200c459780bf001a089403d815b03ea31541898c6c818303dc62e80c1159e352400640c182ae036c07b8c5d007e316c1208c6502ae00c40ae8c5f00a203540608c6281ab00b4630806b000e02dc28091c70dfe035434b415d8782325207bc0f7028701345c1413d87de3d4207bc02d18c201ac01f8c5b027209040188b2f01ee04c456780af07de480c72f4131875e3bca07bcc65007e316c07b811f816e02bc6318acf01ff3e3463440f7805a3184035813904820cfc0188b2f08f600d432d86dd06c20f9c037c3ef0c7a2b3a01fc031165e319407f8c5d08f6319c0168c61017e001c01f8c6b01ee2d7c567806f07de3d440698bc2807f00c459780ff18ba00d46338153000e00fc2148d0718a200b4630823b023e2e14037806d17862b3c3aa83ef0e65047e0168c6118a231740038c5518d20f347028c2719821a8437b8e85083903fe6a4803f801a2b3c6328c6318ce00b46308031165e03fc62f811f18ba0fa401f8130823f31a41e5811e82630fa48ba411f801a01e207fc00700da2d7c6358153086602ac12388ce81b700c41d78c9480f33bcc567405b8762104c01ccf5b0cea1bac26b402d807200b456783ff18ba0fec63183e718ca00c4597807900b6317a03cc039005a2b3c03c808307f60d3406d40f9878e31a206dcc6318d20f1c7488f83125101e60168acf000e068201cc02d159e00e40168acf000e021a02dc11f22e900fe36e86fd0d0500b66328031165e00b401f8bf5015e01e40068c6700b62f0c25d8d5518ba11ec5c189ed09da3e0202dc03f17ea003407c8c64807f31940188b2f017e001c52c80ff069a08bc62e847b001a0f146ac803f00b62e0c0988bc301b63f0a098c51f00e605246ff813d11ee07bc0984141869a10b46c0813d1ece4b64095413d98de01cc011801701ba32c207fc031027a317407f800c827b317c632813d170600c45978091001a04fe6b68c66827b00341e68c688123461c6be918480f300c4597802d18ca02fc00380af027613dc32f800d02ba0f9c07f868518ba1b948c28c5f078a00fa02dc031165e3194003803f07f2317423d834d085a360496c84b300622cbc05f84bb17062f0c09e867a807f10b422d400d80622cbc00680d11705003602d800724d2318c02d8c65012205040188b2f005a02fc00683e7007e03ac331866b0cee1c1c03c8c6709ea12ba03cc34700622cbc24391ad178612cc8bd8ef717ea04fc0b88c5a807f024402d8347001a0f9c01f847502860e22006cc6300b602440598031165e00b405f80790c9e199c0758475001a050e1e58c688123016c0038091075e48ea048c05b00622cbc0168c6318c2001c338926918bd016e6318c5d00b60edc632405b98c6317405f8031165e3194008caf10c9e199c059847b16ba0044048400d988a2b3c059815f068e317c2098007007e016c62f8073006202fc0038b83092e3ccc08c842f15ae08b40068dd902862f0c62d84bb1db22a1c688415f98be0ed46324141875e001c91d4133970604460188b2f1ebe19bc32683f11ea903fe1a3803f07923d6207cc157006204645c18b2f01a602fc74e8c5d16ba036e693866280f702d47454031970601ec01880071c0604445fa8c6301ae2f0c09e8c65017e381c6fe868517b900c603d80db01b200940188c5f14b2109c1e2855918d101ee07f803b1e7d00c601880ff063d00c65c18031000e03e45678df50b420e4c07f8c5d00f602fc52c849709be13940008a1d0a062f0c09a8c6281f30e4c03d84ed017e03e46318b83092e137c2728505143a2fd40a08bc280632e0c0998c610832001c7748acf01fe31741f78031067a31941d9807b09da02fc26b88010dc61b9c259863f1af61b6c1b18e0709622f0c03f80d7143a0a8c0974133800e3ba456780f918c60e4c03d84ed017e2e0c099841f0a0a2fd40a091e3178505060a0921e8267319407f8c5d076601ec27680bf09ae1b9c6bd86db1c0e12c45e1811b01ae3e6207ccc6501fe31741d9807b09da104c07c80b30dd2111a07fc0ff1a92318a07fc22f18be31941da8413087201ec27680bf000e380c0888b8316da2fd40998137016e08b407f86811e7a09640af422f800e48ec1df8c6881ab0f9c1ff80d5088d087609b906901fe1a020afcf9318a903fe37081a5072e004407f413590fa19ca07cc00707ce0fd47748ace80f7049c03d800701f101ee03d8c69026a317c56d83af18c611d40038ee9159e057c1e58c5c82bf19cc01883f5075504d61df831e80f70c7c1e48457000e01ec62f8427211501ee18f83f918c210642008ad1159e04d402883e7000e31a47b78bf5170604dc05780bf000e03bc75b82c7184e3154017807b03fa193c32587351bfa2eac1178e0718b622e46284135863e0dcc6bf40bf817e2fd409a82fb165d051607a80f301b6120a09acc6502162e0a096ce330d6d047e09686d881230fd436f4007823e001c62e8937018e318c05680bb01862b3c5fa8c651706140409b821d165e00ec048864f1bfa1c1470384af178611d47e5411f81862fd405fc0bf18c9001e0638c63000e105c209868b18d5001e08f80070baa176c04b803f092a0d1484b89ff1b8d047e0a28c5b02ae031419a8c65018a315418a82330272) (ReplayFast.packedGroup 6 0x27320dfc26323b105860df89dd033a089405fc5f508c620443df8161017e276a112c94b037e27740ce822513b626545e38909100a35ba112cc71034106fe4e484ad102206fc0eec995033a41e4106819514a2252a0dfc19d20f208343df8b3b239e17f4231870b239a120c0ef802304fe060429b8f9b0ad506760df819d13b906fe0df894b13b207741128909034e47e434790d4844b0ba4318821d926a049a0eec94b13b226fc03cc1a304c601e201cc1a304b600e20dfc19d13ba27244ec894b139e0d6c0d185310e2a1ca48ec826304ba26fc7828908834b068c7a28bd0833b252c8ed89d8817f26540de8545020e067415e8d23017d0676093800d020e06748aa8488834326544df857104c6277c7d081952076252a0ceca9d020e3b7a0ccc5a521050626409884882fb2f64106417187ce046a0aec37902b905862f18571171a145c3068d930c620e141b89119056d00362bb800c82bf245c83d415d8ae61962020ced708ca30a40208be082b7065408d4145819a01fa0a1c2431d4d04fe2288c891e5d011e1bc8c0d008e051209ec1571e4104ce895853c826309f4156411f8a36150208cc3011e2104462f0900e81ff2a6c81e40f9849a24e40cd898c81131fdc04440f788ce2aba076c01314a903ae0ee820c81c3146454981a903560a141f1802881b7178c18f91ff08c62b6c1b684c103bd0106020900681ab17a4384854a817b096c01bc2f3210d00ce13681af1efa00dc12e8c33058209b40d78f7d006e01bc019825d0cfe27bc12e80bd0b7e14b4060c71b0d2a076205ecc33057231045258d2b0b463bfc1e3805516b60a8201bc06f00663df435781af00de00cc7be903111c623c4131867f11ea395c84183a50372168c79990ee806701bc0d7826d0e4203042bd85830a8a00cc01b80d5017a045c5f640bd80de00cc39080bc81ab1c840d7826d186602f655e831b0da21cec71688d8806f06bc16083af07960ee41e38036806703042c180bd0e4201bc0d7826d00660b046198089094a24ac1e5831e81131ff40cd8806806703042c183af0af6151439081af04da0f2c1e683c7006e0ae41498032806f30cc6508ca7194600dc1948d69067a2b643718cc7011100ce0608583079602f439081af04da04540198b7916062e3c23d8489125500ce13680c10b060f1c3908115079a0f2c2bd8545017a06bc06d87230cea1bac0198c37187a35a461c40338e4619bc33280d1020e02f401980d481b72d045a18b47054e35a2060c0bd0e4206bc1368c4119560b0415c829301822e6408a8b4b033a041c06887230cde199406ac47901d50306136872119560b0408b8c04817b1c8413680bd058232a205ec72100de02f455e81070c0e1d0436a831b1ed204e439f86450d261ce43528f9f0b7613fc20b82410182306c06a804f03a61ea206ac0b71821030605b87950f2e304205ec721035e09b461f406f866e235c48c806f11e601e651c8c1c80df246442c8039a3f23072016c02d16ee0834006923502e900c600088b4805b1dcc32c85390a6a00c4769802d0306163a016c02d0cb20de401c83c916da049a016c08f0cb20dd41b58031172a3b4c0c1853506f20f0458c803d001a17845d186bd086244bc5b082b9092e121c26f82e3005a26e466c4039806200f402c8097166a00e429d92350c32031c6b98511024d00e6018803d00b2025c04d808f16323b4c29c818316c500c62f0800d011e2c6432c837506f214d429c80310782009424b918d0ec6121c2ea842f1df244e407086350b2a49ca018c5e10cb214e41bc86991b06049a016c30919b2267c4c9849d19e900362fa818918fa049a003c039045e00e407c8031165e31740168c61000e318c1f48c6508f60edc006840713f100360188488800f35245c18c6518ba00e41e280071d36309c03c8031165e0344026802d18c20cfc01a800d17ea01ac05e86390cde01ba05ec02d18c20cfc1f78031165e11ec01a80c106ca03440068bf5017e066407680bd0cc503060188b2f001a2fd436c80bd834a01be8c3813e8073317c0168c610686106401c806f24aa19ba037c02d18c2317c5c1803900de45f41d78343083200c459780d100a201ac05f80071ea6381c8fe82931786316c74d8c2700660f5437a863b02fa1cf4628406f805a31841a1841924aa1b8a01cc02d18c20f9c01c806f18b900e601c8c6307ce00345fa80070792125c03dc50508b100e61f3802d18c200345fa83ed07d22b3c05e8c5c801b01ec01c8c63016e00b4630800d083604ec0358031165e02fc7898b8280f72e0c1168039001a318c27c80b7027602fc003807b18aa03046fe86851ce103060188f5f165d01ee0188b2f01a2003401c8c6309f202dc09d80bf04b205843428dfd1eb500fe1f78f6c80732e0c0168c611a9231740068111159e3bcc0188b2f01a200b4630841b017e0ebc1e2803918bd00360ab802d18c2003420c8c5f0822318c01883c5007e31740188b2f18ca11ec0ab802d18c202fc5c1811901a23c0c09e8ace807f046474e400d801a00b4630813102662b3a006c0c118d600fc62d8c67000e296408f814300f608cc95b8c55087a00340df8c68801b00c45978c67018231ac003803f18b6047c0a1807b256e10f40a88bc301a62e0c09c8c6502ae02fc631800d0a023734567821d18ba057462f407b8182))) (q (q (ReplayFast.packedGroup 6 0x2c4c08687e4826b118c5f281351e3904fe87f9097050d04d62a88087a1fe2aea018c0310c6217d438f83f1010d042e49e894e812b23540de886a810f37b415a80f5010e18c4018871f18f217d46d88ebd14020f341e38009021602540d78f7d16422ca45918b2716162c047b88134812b07d41108095027e06f442287c310d504fe45e84d30c8222c2085d293092d021e31880310e3e31e42fa8ded056a36c407180870216122492380751dd6075422f9263027e0f5c5b88c570e3a1cac49785ba827f37b415a8db100ea211c1eb811985ee0e62085c631006231e46f682b51b620d5c7b5924700ea3bac5b8813e810f038c0ca808708c60fd42444087a48e01d477581bd19160f5a018cded056a021c734803080eb1f7c43280e5108900c66f682b51d7a37b415a92390c6217d43068075006215f203acded056a01d4030805f2182026c00c81f31bda0ad42fa80750c6218342ef8f1105aa0b1c030809d075a304c559407581c617d46f682b502ce498c617807502161f740b687e10232176c3fd8495223a006c02f41198bea37b431885df05ca0c9408c82e1058e0bfc2ee846b1a8905b613c816082cf118c24484950e4a124a043c5f51bda0ad46d882591a6e072c7d181cd1f5200640138167013602a41d6849517ca11ac043822102da26c2043c085010e000434f42598bea37b415a8db104b2104420e923922aa3c0c0308e691842030c3f883c303a22c4c594810d821a2c02208cded056a104220acaf901ea44748c94259882a09646f644159bda0ad42088414883b3c7407a4415a4723c0c76f8e6918422cb4004809503fa2c6a208c06100be027492f4407966e2ce41db8b308803147c2aa8d610b19025659b80091666025459841d5837a14540d18fad0e361a540ea43fb9d7a393411543f5877e12521f8c31f077e3c721f6cb2116520edc593433996be0ce21f4c26311210f5612e90b887872ab46018b9702122d2214bc277219e0bcc78c81d1052d0ee65008edf09110eae71180be873f14641968b6319f61b5a1cec2631f210e5e17180288723365439d8edb05150e2e17b8a0e86e713b4093435b9dd60d6c1ae88a886db2a745fe4365832a038c7a7820c86c303ec10643558a322baa112d20d044902f62f780bc86a717ac68f414b970e052a110cfa304410d1e1bc8a188197118c1aa409f8566027a03dc0cb00f50d0e291856c866b453c5f3432f8b620e72195c51f19890ca61bc86ee800b166c00243018c661b1a171c59b1aa50b1e236832a8563382468042a78bc610da151c525073d0a1613e80e11e4d09be7d2812a849b371411742339536259a10ecadb024d06d628a85a50e9a1d3c3a887150e3a19147978549076216e20d8c1b1130606d428c898111da396c4c341b5836a25740d8898304de23b44c385ed0b4a25d42548add128209f47718126836b08744b481b5130a18c46fd81b1130606d44c2863111da0ac44a0845f18f2260210ec1b5130a0ebc119821d017235941268259856a4552126c233043a02e47d08597036209342408c8c849b001c119821d017206c44c181bd128222040934233875e06c40d78597151235ac1d781b5130a08cc15a8e68846706c4476825d130606d44c28db1244a250210ec3af036223b412e81b5130a093462082330afa0874646424d875e06c40da898504b209347644259875e06c44c189411f5206f4615824da47a35942be423391da09740d88983036a261461281bd128208761588c32836306d44c2824d046606c4142896883630a8c119824d0a3e2604137895d036a2614476826d017206bc12c8c330c16076410e868f0c4206c2151c24d12ba261c28f88ed0b4609bc85681270e4e1cc46a386d51ffa25047289065017d0a162ba825984de09b405c81af188108ce0da89850ae217cc2ef87a70b2e264428f81331f4219645d18699217e11cc235823306a509364c381b5130a17cc4768631049a02fc12c82b112823ae417b896904ba3ec40da89850c6202e40d7821d063a0cbc61a4259836a261431888ed0c1e3b2c05c81af04ba3ef491c8c32849b23b40da898504ba0b9431885df1d7225a41c8821d91da260405c81d90d1e1c5486f821d12dd08ee30187390e7e1a94322822d9a6a108485641b5836a260c2f488ed130e169468f41b5836a260403f81b50bfe26041168032836b23b44c3823b0bce180c39f86450b2e3594762896904ba47644b781b5063e25f211dd04904670dfc093422f8bc6118c1aa84c0845b2614294906f045a260c2fd851f130e049c4fd8ae3133908b64c08985017240c2112c0e107a106d628c8a8d03062ebc0da8a8a83bb07c428741a195ee27da0cecf0300c24554413416184ba066c3fa9084817f02fc0938adb1add02fe093819d017e27740b0819515e608320b0c94b017e27740b081dd13b617a430087391b6e06740d08fb507850686112894b017e27740b081dd13b617a430087391b6e0a2c13a819d035206ac0d085e10f7e2b52112c0bf13ba05840ee89db121209742f486010e7e1a4c0ec41dd817e27740b086070e7236dc4a580bf13ba067428b817d032a06842fd828b04ea2ac490941a1817e07744ee40bf833a06844df8fbd1b6202fa0d0c225033a41e44ca8313033a06844ed81bd139205844e78457087e348c63d416182c208960ce90791676) (ReplayFast.packedGroup 6 0x1b04031822103fe0bdc3e782c50f760a7c0e284c30fa1071617b81ff0e821b543d1813f107e071217bc22103fe132c3b882b50ef1071609f80e1038a136c03f42b5853e07ce15a86c101c2019c03481f30f3507fe0ff875c85cb2b843cb422189a61dd20a2c13f1fea41e43e684a10fa5038609f80e10c0604fc2f387af027e179c2f587b7028a08843b642e3838e049a110c13f0bce08820a2c145027e038430380e30bce11e45f287d2859f0b3c3e242c59f761e8a161c7ab1f761f020e2c6c1058a0b0c7dd81c485871b043dd8fbb0589071626587bc81c3071409f807f0f021d7c1618739056a36dc03184c307a203840ca90891e4d0b860f584c3073d0b563dc83350f750b0e161875c859b046c09f42c58f46132c3d241c58eda07143af91db027d081607a85e32369071639c82050d4a019403482c5059a07143c542cd8f5e1cdc6a3813f00c648bc42984d109921e840ac87a4858b1ce406682b485871ce40ffc6a503fd0ad63608fbb0ed1088606687c4840b1b043d58fbb019a1f02101c06500d2080a0ffc06500d2071612e8204836306c486587dc827f08843c2806500d21d7409f87750ebe0ad43b281c5033607fc3538d95052203943ab90cb024d07160e2876d0442096c3ae42b58ebe07143b682210eba09dc032806904b6066c550413f8ebe1e1409f82b50ef213343b8846700ca07143b682210eba01a457086a31c223eec3b485df00c6112c2fa8c7d23fe118c56d90970ab23c7215ac065038a1db4110875d00d22b843518e111f761da43538d950f0a119460c80e31b3a1d948218feb0a321e0209fc2b50ef207143b6877d04421d740328069027e31d43b78ae10d561cc484a42b589921df2110c2c30efa1e1431782b50ef2132c110877485870ad42648778856b1e240e2876d05860ad414f813e856b0b0c3b482b50d8a1d4c23587850bea177c03190f709a21e0c3b8851f02460f6c5f085dd197e48fa161c1c50eda166c3c282c305ce3ffc3be42c38f0a0b0c96780be8587019c03482cd0d820b1215ac1c500ce01a43b482cd0ed909e66698c07062a329210dc063015602ec55a41f3859a1eba0e2c0310f0905165e28fba827f13443b8411d8bfe07ca06cc1d5024d028605091dd10b5028605080d9133a07d429481ae81b3028471687390e2a049c06c8465028a16a206cd07720dd028e1ab8f64814341dc716873f0e82191436a884921ae214a040c5ff006501b603880730142028c5a2405f8bc600040ea831f17ca47fc02f859f20f20dc428c806d01b203bc7f089d3023a326a036d20d0b3e2e54689802880bf01b403981f308ce2f7c8ff8be5063e071c00084630bc6017c2fc851f0bca09e409f405f863e07cc03681d5253e01cc2338bdf0b4247fc5f281c7000231bc2bc849709ca287446981c500be020454882551ad60b8a040c2bf0b0e3362036c1f30b422f940ea82b500da020416184e309ca02ac4cb821b00bf1744190805e858707cc18f85a103aa118c24b84931ae217e468442b583e6168400085e30812140c1de41f397ca07546bf81c705722f940ea81c7063e417c1619061069607cc15a81791a490ad603f8a9311420c244878cd119ae0ed415a8cd4858f06940d942c3868a417a15ac0c71e52116a13ccd770a4e0b8a12cc69d044508860008b0903aa3aa45d841d595b6071c0ea822104b201fc54f905884b3088454f8b6884ab3994115422184aa08840ea8be5039a0c7c1bd80f301ae44e40e3807f15b6349212ac22117ca073418f837b01e6035c89c837915b62bfa110c1d503e700042f1863518a5075618f81cd038e118c01885f5092a0efc15b8612839b073418f41a5804e166c29381a4839b2f94077836908c64a5c56d81d50642073495941d58b36007c03880a10ec20cac0b641cd8b360da456d80010bc607a42c2859302da0f8440185f90c4906960f4816c8093012400e4111863e069423181110651072e5f28463239a0c7c00ec01d01e5071e09681a584fe0a048ff81a500e600a41a691d2834b04b42ec827f050247fc2cd84630b2601c4014831f068a45020b6c58f0586164a096cbe502da17f477185190b36000423185e3025a2f8c8e5847282db0c7c00ec5fd034a05b42378025002e007456f8c470bc6130427d416d804a0074011925902da17f40d2c3c1231905b656f8bf282cf17845218ae882c30df41b589ff0bc20e942b985170686259209aceeb033e498a043c5f919c101d6319844c80bf105420e40319bda0ad43188db10bbe00c42f9860d0aea01d4043923922aa3c0c02f8e69077230848608019002e354409a88530ed605840b6831d19fe059a0b6cf111d7d059e2ee828705aa30bc415416188d64274221884e826b37b415a863118261832086c55b24f5021e6d88ded056a18c42f9860d0aea15c445087dd247245540308edf00be39a41dc8c2101360064775897707da071c251840703a22d2203ac03100ea18c42f9860d1bda0ad42ef8d51021a118c0438be4821b18c42f9860d0ae2049c9568a1680eb36c46f682b5006217cc318860d0ae215d42ef8135021a1d9c03a827702c2498c0b38031021a18c42f9860d1b6237b415a85df026a069403a4045870e0e34022825482cf19041ad410d9bda0ad42ef80310be618c43068575026a03d40d191551cd230848608b2907da)) (q (ReplayFast.packedGroup 6 0x29440ca899d200620cc45285190e6e351c39c86c1241a0ba41e888a702b213840ed91c910e908861a4838a843f14641a98e290b461ce48b88ba10d4a36dc0ed907d040225540ca899d02fa0f7c49042098be2389c6d18d9a82df17fc15c8007041205ba0f1c07100e6078a10dc28b04ea092a10cc9b1111e477450b420994a2217a103c5810341053e0a78738840739840b641ff93460c0205cc0b90756214a0fdce9f1c6608645f14045a06a01120fccbe5103507ce00d8d5b228a2bdc8a141ef827e26da0e2ce23110906ae17982770daa1ad43238317174a40820ccc5772311061e2fb918882f717b42d285150e221c647f68c8e82e3169428a80d503320744818416f979624fa0b0d14524b2147429d81630a79054668c820c829f36dc90a89b1222e223a0a4c62d043d051673491550a8104fe30185e91c5a04fc0e3831f028a24ec4c791dd0652286a0a2c13f063e0d5c5f280e3038e180c2e085bf1c5a05140a489390a561c6c35a81c7051a23d20a4c1451c5a216c8ee88d8828b04fc7169079115a232c7168230828306ac7e4820c827f38b40938c17053904b60b08ec4823b18cc75e811d089204ae0bb8ce8823b15cc01640fb835e046a070c31b062e082409c877680a7272c1c885a30d4e014a011c02324b9035e0118c1081a7008c33040b180463a5a056c0231cbd014e0299170812323944b68e6b1209021626f902280f70f741d14077834e3a4c810406b8b3e178457640618d5234d2029c1db208100fe0ab928e80774624093402b8a3231bc1d38c9c803300041704011802207ec0fe8a5e802329240fc8a4a80073bcc5738011015a031c06280c319e232ac015810700a600646058b9f19ea14045738137067641a40018c14805700440618c0b018a32ac7798ae71cd23b7c6248b4f00ee193c6fe8f5f173d00660fa81fd1d8e3984624401180ba48ec01d8cdf169e004467c801919ca33d40488b9e8033004467c805d0076005c91d8e9b00c23bcc66f8b4f19ea11ec0838ae714d600645cf91870cde1bcc3328fc317ae05240958141096633b41f7833f08360f4a00cccdf169e33d423d8ae7181604ec27b8f6d007e0f9c63b817119da35842138615185222fa008c02300ba00ec5a7923b19be3a6c624802b0036005400c8061020e0044672911d02de2e7c67a853f01620134068847b16ba22ec003889b0cc605ec1ac86368023017401d8b4f2476337c0158017002a00640308ef315ce0cf40088cf100f6302c057806b17ae05440958f67096633b420c83ef080a0f4a035cef315ce018402e8019002a48ec66f803b169e0044678807b181601ac74d810701a633d423d83b30c2a3d440b888a480f701ec67a8a91238101ae219842919ca33c4008d23b19be017401d8b4f00c2041c7798ae70762004467a406984aa2792033c36917390196315820c80c7147c546402380ca018c09f80230e72180c2f487830b82181c7168145041a065410186a90f5d018e0318065827e008c39c8e2d0fb2476c3d74063827e008c39c80650c0617a43c186071c5a018c033806900d61ebc0a2820d032a0a14167406b827e008c39c8e2d0f31019609f80230e7238a471687b6804707fc011813f00d6065403281f3010a38b413e812d0fa50216035819503fe07cc09f811b01c20c4c321406b804636dc09f8e2d0c0634f43d74065899607fc011813f059a0ad471687d680471d7c36086a501c201940348fbb004601ac570878e80d701ac01181c50d8202140ca80d701f60b0a06bc1c5004601ac0d1808587ce1b047dd813f08ea36dc148828b01c6170c2e082d51a9e0b0a035c0230d823eec0e28db700d61e3c0429021038e1ec2042c6c1004604fc0ca820d03460b0a035c6c10d4a04fc03280691f6e080c161819506c1008e0e28db70d4a0194034811d004601ac06b81950522038c61482070109035e01182cc810b1e44266879280d7008c08e813f038a046c6db86a5032a061c810906504061e32011c11d038a008c035837f035d01ae0e28db7004606544ea82908047071408e802307023594352806500d21e047db875c8047071423380631b6e0714070814f023a1a9438a806500d208842e1802303e202147a7825306ae01ac00482890a5e0b92035c063004607c4129846900ce01ac0f783ff161a0a245df40858046386c03181f10052035c92c80e1062604fc2ff806700ca0c4455b858b20ca0afa011c2770b8604fc031826f0436021455a80d7087600a40be802304f1086e031806700d601a45e481e301ae10ea042c06307b20ffc6b28279004600a406b80851b92026c10d4279850604fa137c2770b8604fc0318f4f04de09e41ff825300460a0e03f87b284f301ac0348c2d05122cf2137c06500d22b141448008804704fc03180230506149c287864903721e0c2d180d484430474070813f038a36dc18985ff051a038c7a7803283df018c0f883ff04de07bc2cc85e305a60b647b98221098209e42e8886884f302742da858c84df0384033806b17a63bd416c8f7504f108860708313027e17fc0318a53057d053e2ed8275051a038c5db8dc5212d047607081c50e821b546db806303d604744a8856905ce0a7c11081eb032a0a2c13a8ba7029e09ba08ecdb7038a038409f822106260472110c3d1032a0a4414580e304ea0cd41128f26838b) (ReplayFast.packedGroup 6 0x45c02781b700fa3082027c01100e2014c74a8117005e172430f861d0b9a013c777848f0456088c21a824f0e1d01f62e485cd0d1a06da008c5a309aa43d4017861f0c3a01c40298e950186053421e8223022e178c03e80a11d320042050c7ff094a24c203ec07d00a60bec518407d80e2014c74a80c3029a10f426a811700fa168c009862680fb00bc30f861d0446178c0098a6314aa29840fb87ff1262039447a40538bc6168c03e84d5014243d41eb85cb0c3a014c03e80a101c6029c0108071055e015c2d184d521ea2d7c44b8013005e29b453183151489008602b802f0c3e185c2ef80210ee60ce2053c0a1002600bc2f085df14c629fc2bf8a410aae29540e88a5a814301c42f0861f0c2e177c30e80a1014e04542c18610814f1874734819d0235028603880890b92187c30b861d0b9a37ac30840898bc6045407a407d84a6185c28640738bc2178c6c240719d461d645354011805e00445118a1f03ee2882037c0130c21008e51e8a4514f2296c5368a7514620a5405b823d0826008a017c07300e201bc01785c90b9e0aa419191ec80e700bc2e6810d00e206e403782570bbe29ac19982af148e28fc03987f3027e1cfc34981d680e7187c30b861d02120c1c308407180fa178403981af00de00bc2ef85e300e20cdc224807f125602244058126811317842ef80390b06046203ec5e100e606bc2ef85e3057a293419b808900fe24ac2528a6880e701bc3b9802f0bc217242ef861d00e6160c53582bd00fa2644134407d8bc647ec0934073805e173473940718bc2177c2e68a571ce6160a037c06f00e2324430e861f17d639bc2e5824324d501c673785df057217840d78a4d157a46f467e80f905e62992037c5cf1f26091c246402f8bc2177c2bd802e809f17842f1882301421fe2017c06f14d60ccc523832314de04e42ef807311b6172c30e807d03ea099c03880a71ac6115470b8a851bc6083c0988a5d144a295c0278547005e02bc53b834d0b4e0904053873501a60f9c36583e5096613a426e8a8280e301bc039807d04ce07d45358333148e0c8c537813900e2172c30e8269081e11546f1820f026229745128a57009e08f401780af1eae02b203ec5e10bbe0492037c5df0bc2493c737807300de172c2e7861d232212045338e59055501ce03981ef0e821b5439f86450e72172c30e824308aa057c1078a2504a613b46f18a5d04ae16ec2de827900fa02cc478819f03a502ce039898f02be094c53585cb0c3a090c22a82570c2e082c0f5894f1ca2258403f8333055e267475d819c80fb02cc20b823f23f2134c03e864b0caa1bc437f85af088e179c0d18d4c84f3178c50a897920ee24b410581a314ad094e2f1812682bf01cc2f088d48233128453f40738b961874121845500e201cc2c48a850232378c52e854714ee31bc1a68d590b122a142a3815f14ed074e0988a5682bf0d3430e820f24d60f04902840d079d04c62f08aa4823310b4217849880e7172c30e85c90b9a1d8c70b8e790b1901c62e5861d00a701c4039859280970cdc513403980a600c4443815f1096014c01c862f22b604c413188a114721b3c3948f2121e216f201cc1d300721e7c09380530bbe2bd40e981cb024d00e6129888702be046409381d30072014c13c91990ae2145c7a5804b160a451415384d10f9509e60988119114208c61318a390d9e1ca45e685bc826300e40298195233208c208cc05303a604645018127007204c44508f4b0a2e0dfc1c2837113fa0a9c3a2413183a6214c09889e9140a04645018127165602fc13e85e48263074c149813083a7094c44381d3114d08c60d188a083a7218417981d310a6049c142892308ca41ec14c88a083a7218417990f904c6389c369864509e216f20afc119114504c60298db11349006603680188233229c0988119026221d401c8053203e28ac443413183a6014c0af813100622442098c1d30262057c963890482bf09e411888610a8a057c967805282bf014c44c85c71dba47c48a7815e850b1d2444f427980a618bc118c231024d04c60e9803900a6177c80f81311222266c576862f05c505ee2d28ddd186205ec3a841318b4a3c5c13185bb05da1cac348886103ae014c2fb81b90261074e2d2884b050a00e402981d3203e221a0e9c84b04f20a242d28053216a09740cd88610e521cac3938db70d22351c88b828b03a63f4c4dd827503720bb4152428990961694142c7ed21690a0e12f915084f317b40de85a5216a1cac393871d1a8e153478d8393152900e642580390b2e2282137ce53007e34ea01cc25304de00e42cc89e68073166c01c826f0b322472137c59b13a214a40d7825304da0f5451c87290b7a0fdc1f583f3158e30ec94f8c3684a700c40294231838e218210fca5106ca084a029c8a500a622848ed884a812307c416d4053914a0244029884a843742d4210820080a7066c0294091914a087c2cb8519241a178410d8091032a05f40a88c01123e44bc44e4091914a086c10f884b124a179c09f87410daa1ce46db828b012209d406689111bae389c0dc829a8437229c10f884b114a056628c8141027e1cdc6a387391b6e48342f0800115be05640ca81a90435056628c8141241a35941068c0102b20e5a10fc861043e098c4528e290e821b5487288a6843f22944308e29043e221c45285971096)))) (q (q (q (ReplayFast.packedGroup 6 0x181c6b2820d241a3e842ce815106de02dc00b84cb01771d040938b81111e0a7491781ab111502de004881500c639f40f48553005203f408080dd17c102ce03f808f811e004443540af8846035a056c4cb12ed023e01c808f015a02cc03f881b015e1ce46db8eeb1b3a21aa059c0ad011e01fc01c80b3095a07e440680e3042502ce0478b0700fe21aa057cdaf1a7d02b603f80ad0166023c5f280e31e7621aa056c0af016601fc056808f0072129c60c80e317be1182059c0af010a049a057c07f142e01fc0478be501c620d2056c44900fe01f40478127015a2f544da40ad815a023c03e812700fe21ac01c84a713d636ba056c08f00fa049c03f8bd51359029e26480168123132c00b408f80fe2152037c06f024e0d847348003022a2f92037c06f0bfe020615c800280df19646a485190b2e2db40a2406b8a32165c0998fa1241a0f7c5618a8d030603f46858b9a80b70a7c112400f8b2e052c007405381222ea2027c1b51e35012e0398272807f09dc17986b080434034093401d887e00e200bc0211192007400b90cb10ce00fc46582f3002e18bc02583171e321b4c26a86450a1210e42de404b84c600fa00ec01d0fd500de1ae8038804300dc0108a1723b6013a010c05300b620e401b88b70ef604fc3a086d51196012c01084c30292485202dc03f009e32040cd823a80a7012c446803700b62e02027c88f006f00dc00b85ff0096017c02580478a52020201bcc810096007401b895b12fe1f7458a81950c061ce439f86a50c8a011c402822d11d5011e5478037990200743f588c5162a065430187391b6e2c3a00ec107003a00e401b804f00a62b6c08d80471189014e4288053009e007401b8c810072231445b84a51e5a0654075404f803a00e4027806b15b6223a035ca8f009f00dc00e8039009e2b6c426404f806e01fc4659077107204fc3a086d50e7236dc01f8c81116e014c1cd8291051a0b2c90a403f8096223201bc03f119220e400e88cb0072005c6df88c70bda012c44688510b4a097c2908037118a219c2bb8186807f007401c8017119236fc465804b111a231c2f685a5009e21ec17890e1007e332a027c0091192005c31782e718a5007602783af10a2232464084ad0c0a1ce4380801d00a622dc7968ead032a00842e2847f06ae0d742a188c4803b013c4648c81095a181439c8db710a2041c5f2831f23fe038c00e8d9d10cd013e00b8fbf009e231c025888d10a20ebc08382b703be098c07a8053116e232c25185a5169246445b3404f8096223442880170c5e456c03c88c4802f012c835906f002e21ec46582f1009e23244048b2b1e2e065446288c70ae23e82027c017118621ec46582f12512231c27984a7093a00e445b89f100fe05744624017802e012c4468867009e232402dc5eb1f661b4413190e51195013e025888d002e219c42888c311960bcc48a805b0532065441c83d11189005e02788c91186005c4b3883900b72144025888d033608c446284d111561d1c01c87ed2129005e17688c300962234465827d002e20e412f8317024e1b346a38fd30bca231a00bc009060a0c0c176804b111a1dec465827d174e085c6a28017004a130446385ed0b4a1d0c27f8aaa809f012c2ff8635009e002442888c523ba21349428838809f17fc027804b0c6a01aa027c839027e1d0436a873f0c8a012c44690d71185012e03788c310a2016c02788cb0096023c08d81951cd6033443d408f8012012c053859d241a3d0406d808f00b6013c025814f027d029e02580cd10a2023c025805b009e04fc39c8db7014e24cc88b89d6814f2144047805b009e26a435740a180124a12047c04b0113071c093807d801243ca039c1a3147101c69068adf0a32118c2b0867c80df012c066804b00b6013c46584ed20da04fc39b8d470e7e1914093921312062dbc3bd84631c62231c071824c80b736c4025405381ca22da027c8251a4a1f5406d804b80622324004804b1196179c0278127170200842ce8fb31e821b0c3a782212429013e025804f20f22ef2027c04b043e41e4547404b80fe2312017c63303fd008e0cf912880433e5c45b4013981e2b6c4d84011852601fc448829300fe23642f586030e821b544e2400fa32e47a2004c0090c3e185c2f1861d001e03d440f806e801f003c2e485cd1bd601c408a83a0801f2834751800f22ae0e82007c0390012003c0398a0d14e60edc53d400f807200245068a77076a29ea004c5e10bbe1c0c0048a81005e298c53f83cd0b6e29e2004c5cd0b92124c038861d0c3e003c2f081af007a19740c18227022a00bc12a80bb1c663a5404780090b92173c5af82ad0041003e0088013001e00448f780e3001201c401785e10c3e177c30e8a5514fe0f341e383cb14f229d453883370456088c05d8e991d7a093c5228107147a04dc068805b14fa2d7c0118557071d004600485c90b9a37ac2f1801101ea1874017861f009e08ac00785e10bbe012a027cebd002301c430f86170c3a04543084009805e187c30e8a4117d23bcc0388011022a003c027800901da003c2f085df066d00260178a27145207f4004404f8bbe2102008c00f00e200bc2f0861f0bbe178c30e8e691e0608ac1af80890095003e0388053022e030c01785e10c3e177c30e8011014e0fec75e800f0582112420683cd14fd0046008807100a6) (ReplayFast.packedGroup 6 0x5ac31980030b2e1964099807d03e62e8c1c483f90a2102de03280030072165c06984a1016e1d0436a873f0d26018c0ca851f0246076477981431225053601e8e608287000c01c84a1111617fc27386ad1c4d048e2cb812281a717fc15c806501a5048e1218f9280c712d403140658a2e01945ba8181163104460888126813314cc7338d5b013104360238a1680ff14649068db901d630040a881dd021901b62cd8223028608a2023c07f008e01b2087c059024d01b60368a06808f071c02340fd8aca0a7c1ef810f01fa477a07fcb6b002d01b68ed80470bfe01b409180010c6a03fa095ce331a85048e03f8047179e04aa087c1e91ced01b603f804702fa214c2d0806d027e1cfc322885b02e2215c0538123021e00e42d190008257071c44740db81b62f3c10c40478256011c357882a825714a47be40478256168c023807f027e1ce435287150a5211240cf852d0a26340c0ed8200825701fc09f873f0c8a42d2090c8e712ae25245bf897280831e7456d84650ace0102059c5ff025605ac05980330a0e045e000811c816702cc095816516fa05ac090811704290486059812b182e05942fe8d330ff6473c0b5813f0e821b540ab85ff0066005c78382ed06320482095c127016617f40e391cf08c6053471c8761025627ec410811a8167055c0c3816502d205ac03f80110f6a268405985ff031626cc1d2851f134e00cc5d98ffa831740947438740830f049c05981cd15b603ea0c2cbb5183e2bf43348b6482733e4c71f81e5048e09241218f6123d604e20bec5a100b1057e967801682bb098c8648e26829f114c2884009801209620a5c00915e9052600482de8273002441441318012246a095c0091379049600484c0823b002462941198012357a086c009193d04260048cc88203002419340ff80121d2a07cc009031503b6004824a81c700246d640df80123d0206ec0092365035e0049158817f002488640ab801242ca04ec0091dc10266004912e812f002487f409380123e22048c00915d901d6004833080b300246c140578012063a016c0090bb9007e43c80e5108d005609f87391b6e016400f8057002a00b40488195007a3a547268e230136026403a80930fc212ac05f4093992e07547304091805a015c56d899c805b015c00f8097005a02444ce402d8126007c02b8015007a3a546c68e4d0132027405582fd192e3c440c18633005a2df413584ea81571f842528878812f024c00f8057002a025c01e81b31c9a060c04d809d018e00bc64b8490812f007c02b8ebd133a049c319812a8127007c02b8ebd00b204fc39c8db71c4638940ca899d0122049c3198177012604d2048cebd16ee16741ba8d0480af17fc00f82c0805b00242eb8270803f01642ff82af00aa045c08a8057012e007c24b802d006603ac90685971cc21a646c5842f1ece03fa016c59b244e259c0f5823316be164200fc4970122049c26a91db01ae015c02a813f0e821b5439b8d470e7e1a4c00f802d079a064405589c1138e3b1478d89c2803f002426a813f0e7236dc2ff8e23032a03ac019859b1a8600048a082a10a06007a06bc3c9032201b4004805700aa450400f82a0805b04fc3a086d50e7e1a4c01680ab84c6389c0eb82ed03722e42016c02d1381025e02c82af022e0454048805700aa17fc1e383c1078a1964093850b032210cc019806d0466476c00482a300da27fc2ff86590066135409f87410daa1ce46db80971426278c4fa85fd074a122c71285dd08f600241318e2719720bb44144097a1ea3d0c2d182ed0b0a06cc1d2800115ca0aaa00fc01f04a23ccc09f87391b6e3ca45dd80ab03823d841768d0715363d0c0c981950389024624483c123a5016602c80dd007a037c1578115012e024460680d7035d025e9068e32812304fc39f8693032a025c60b809081bf037474a80590bfe393400a82c10136026403a40dd81ba072c00480dd0fba129402c80eb0bfe25ec4bb817112f20b0431982df023903760758059055e015408b80570236113c75d850b09ca186c2ff80331a8603740f2905b12a22dcc4ff8e591c7e0aaa06ec5ff0066350c79480aa81af13146418c190349016642984ab0fba0abc02a811500b2049c641811a80b3214c24e813f0e7e1a4c0ca85fd00b2025e34d895880b3303400481d508c63aca00ac015012e0162069c0631ad602cc2ff803919ea14dc7028cdd0b0233bc1d88ce30aaa037a037ce6900c5000e0318e6900c600f403781ad0166483423480d30bfe000c2c085370422165c5a8840124f5034e08a848480df018c0c180b30a3a009c2cb917100de05b41bf887280df018c05981850bfe119403780090a9e160205dca9f00bd02de71689ab0c05018e0048039016614640be820d1aca0dbc2ce81511f42483405b909700c602ec14e84a1024e38b47a0874111162e040d5888e8177083490685191f4216740a8817d1aca0dbc84b80630986181c05d89b080c7002440a80631cfa07c407e854e8177002428c817d041a16740a8920d024e3d0405d84fd112e20540318b3f03e203f205dc7410daa1cfc322851902fa083485690930b462b0c5c082f3053902de059851902fa08340938bcf016614640be80b7053a053c71640b7807202cc28c817d041a35941b7859d02a23e8490680b701a6128415d80bb1c59034e059851902fa)) (q (ReplayFast.packedGroup 6 0x36dc71184cd10ed005606c80128023003c00880eb0026483403d8b9509860654002800903de1ce46db8adf0041004600485ff0b02003c28c80050026166c0048fa106aa065400c881503de005c39c84cb1b6e441c0ac8020801f011c009800f10d60044002801502fa222200ac047002600f4007c013000207ec0028047027e071c2fe87391b6e003c00a811b032a3e942af82911dd6015406b846b058d005600981c70b36002402385ff002a03d4775857b169e043c1604015801e04fc39f87190026071c1498001001217fc0598679005a00542bd83e7075e011c5b28185176a307c46c872301a204dc337802f1a2e0f041ff8d1d020a34a2017c63f0012011c01a836306820cf42a488d4805b004c0fd804701fa285a007c013038e00b409380010b3605f4779800f027233fa016c013038e2822007cef31ad601a2002c04710aa004c00780890009003e01680130b36002400c8db9035217fc28c8141241a001409f87390d822b7c0008109172a0ac413a800f002e0e7c26681db12e625248828956805b004c1718004801f48341b38206800b001442d40078b360062002c005151e002400388571f8e2112003c013001e016c004800502363e8c2cd85ff021625244a78007204a0ae439f82e90c8a04642208852801f001408d81950026166c00480471312250c7d2800f1f8e095c4a684e703d640640218cfb189900160098009008e00b400289891286263414f8fc71299001600980090a320012016c013001217fc00b802d241a348c837922f1b72130c15c81ef032a001c3a0816f02161b5471382f112a500b6023808f15b602b2010d0211c462172009c009008e00b4009802111de42844c44021802600bc00485ff0a322054010888e802700b400980331efa00240238e6b14a2011485088fd019a242a022c9b3019a2782019c02f005a004c189800903de1cfc32287190d261ce46db86a50a3236e440a8195002e39ac10d8a510516170c01988ff019a2432019d2891ff216942a4814709b2035402881bb05f21b24058826503b100be08d819501f600240f7873f0c8a1ce4352802f043620aa017c11b032a00b473580fb0b2e004c00481ef0e7e191439c86a50436294401784d11076037c417402f920e033447d402d801207bc39f86450e721a940168db9032a086c421402d808e2362010cadb0059004e00481ef0e721a942ff80330e7e19146dc8195043614640108b931362004c016c58115d500865ac8c0f08ca411473091710b4632642dd401b84c623e2007c1bd1caa4092004c00f0012006a007c045001e011c010808f065e166428f81e3001217fc2fc83a50cda16cc016844f005e00ca022c009001e17fc019859901be00b60078047004208740474009805a45bc2d181eb0a3e2a4c46882e70b36003c02385f9008a475c004825721062362022c51f005a2a4c1738afb001e011c010808f07ba01141bb817d212e0c3a016c59b005a0ba408c8045801e011c010803d81b2023a016c00f0042011c487802d0b460c2c023847113e900b62fc851f00420cb48cb800f008e023c1d2856e8043003c01e80fb001e00b4010827d0b3600f413a813f0e821b5439c8db700b201140ad828a808b011c4c6895f0c5a253201ec021050209f42ed8b4d001e043428f81e300420a0413f85db01ed00b6010827f04fa04fc39c8db7001e147c01682e3017233ac1ef80a6805b003c0239050804300f40318045005a147c01040458a3e078c04d80a503ca23da016c03d00c6000428f85fb02fa16640f1900d013a02ac05f800f0bfe0194097806f0556070c07683770106160c03884531a3610348c5804500da147c0168f0d09160322038c5ff09ca2ee40aa80b3058101be28f809d017e05f403280010b32078c055900d061a43f489d8e6f00de07a407683770106160c02280cf19fd01be000851f013a164c6ab91730a1501960f58d87042d018e01e851f201a049c28f81e3001e036a01ec51f013a40340078962803703ec007c51f241a165c0078adf007a083400d80ab013a2e540a6816c803700f400780630b2e483409685fb0a3e176c00d89ff0752450200dc27d04ea176c1068195007204fc3a086d50e7e191439c8db70d4a2b7c2cb801b23fe050407c806500de18cc074828b111d01be10681950516086c09081bf11c5019613e8425234a04a489c403d8b2e147c032803d02a101962ff800f00c601941978597241a04b456f806f00e201fc6b28c01148604940148c7303da02141a8813117423e742e983f900ea43f4285408583da165c7ce85d3092e054c080830c80e3165c906812d00ca14dc4394065865e2b7c2cb920d0a3e3e8432c813315ee06840b381251746070c20183431ec20fe42458f9d17fe142c52782c080c748340078adf00c619640f0812680c7018c106803d00c608342cb920d001e04b428f811100ca0264101406f8aae070c4074063801e018c09340659ab63002031c597019601c2007c0650006049c05b86330292165c031851f001e019405b807d0a6e01bc34c8d5b010a060c731808d065e102c06f8589050e40fc0989022811b165c031818300de05ac319808d1742037c6ba80a90a1a137c1f2408d81be313a042c59700c6356c03280b700de45c404682370b66034c04283e481a705ac319920d05ae32140a7407d80de) (ReplayFast.packedGroup 6 0x21ac3bf85ef04ee0bcc14b8009012a23543e38cf71b2216ac2d6813b0d721aec36086d1062e095c05a8f791552441443f4009807a00c404281a310d63df400588bb001222bc2d080ad20fe168c8f4916f03b61afc43f400987ce068c5a94005807e433c13090cd207604ec0268008800700f407a80ab03ea001403c812700be097c00181af1efa2c7a054c021169101e6093806f0083132c0204005816e001401e924700f202ac093800380fe000c5ed407984b607d4775813501823eaa002c03d03ea02ac03c80c90fba033477580050b321fa203cc25d03ea017c06580cd1dd604d40548c3f00c2008403c884e819b018c7d040cb807a07d405580c9835e018c01d40c7801601ba061c853093e25da05fc157011d013e78f804f102d02ee03f850c817332d406180c7011e00ba01ac00b00690206040803c811701fc045911d0a1100d603f8126806300c401a40b780620622023c031008d00460188010816700c464c40038332000a058c1b1000502be75c8002815b00c41f440ab80622b02054c03105b9029e0188c90814b00c472340a3806239ba04fcc130005027601889f2813700c44094099a53a000a04bc0310205024e0189190811f466c001408d80622c92044cfff0005021e9538002810b0acc001408380620baa040c60b000501fe317800280fb1824001407b8be6000a03bc03110bd01d6018889280e300c444b406f8062222a036c031112101ae018883080d300c43f1406780622582032c03112bd018e2b8800280c315d4001405f806209b202ec577000500ee01d800280ab002c02a8126801b0034001404b8062012c445405b80620adc01e405986e6015c429402d84c616f439586ed109e008401b802c80af000c029919b02ae4a1a02acc7d0005014e018884880a3000c3178112809f0634240404983ce08e2022c0030a32165c317915b174226643b1842b2539010e779840c803b00744b84015802a194a020c15f000500f60018fbf005d00c601880028073000c7d587150e521c6c36a826e806b068c448403380160dca017c00b024d006e00d80011e1217f41568a37074a03fc8c691a8803717f400091351b0e0c145d68e1c8017000c0058be4802323644358f191121002e00885f500163c74019802f0062118c8e682b70e5e15f42a882048017118c00d927b08c617d4018802f0016006c09583a924b203bc0788f870002037402b806c8037118c01985f50036119c8a5401b806600bc5d8400b805e006c7be800b022a00bc0d7825d1865006e018826c801700bc0d780f1006617d4018801108c6045402e84950e5e30cc875800b16f6006a019c31f00660f2c3974033822a17d401880111e3a0c7c1df82b70e5d00be1b6802f0bea456c2b88517010e18645f28ef10a7614f41648162805f17d4018836d22b615c428b86190c362f940b0853d17d6399a008cbe500060c7c024801123a6373c1df814a801f356c007401f803e1f82016c3bb0071009e1ca8038804b111401c4021894600e200cc3b30071005e24d8038802b0f7c00b401389be005a008cfbd013d00160d385210b4647a40ed8d3500c21c5c3534003800600d48ff800508ce00b400890970bc9004601a802f000a000c00c80110bf2118c2cc851f017603e2008c035005e00145ef8015005a119c00185f9063e118c8ff8be51aaa0ff41ff822f0a3e025c071801101ee17bc079805716da313454b80210b460a0c0124005800a000c2fc8035005e0c7c23191ff17ca010c3b08b6b02f20f8c28f809701262ae2002c035005e0c7c231837f15a60dc44e98042800700d40178013008611948ff84df000a000c56992b0800701140018013002a010c01a802f004e013c232803305da1d8424191cd06ae0da484b881d1546135421c85090c36014a013c013000600d40218465002a0114017848509060d5c40e8aa309aa10e45668f8a802700d483c803515b6009c02280030a2a00940ef801300ee0042013c035005e009c0be805e804f00bc01380350086119400a804500820bb401e804f09064734033404f8006011401c804f09aa1cb201ec02f007a00d2020c4650066000c01ed22f00bd00ce5c48712804f011401a802f0066010c3b08019002a009c1a38003153e0084178817a804f00e40198019005e00f491780450bda009c01085a5087e073a01ec043157200d2019c019006a005456d8039008a00cc00181b517de071c0084035806a00bc5e7803c806700cc83c803d06ea359a019d079007a1604035402f808200cc0178563024d010601781270066014456d84650ec20a7c5f0827b069e0bbc0204051800600bc09380330032004c0d180a31f1d011e07a817317163bac58b40038006235a022c00311b5010e0018d24807b000c4124035800605d2019c00320e100be0019058805b000c3c34027800622ca012c0031081008600188948033000c44140158006237a009c00310b10046001886e801f16741b7811e801302d411a80ae800b009c01284c680070024009800f000e00540028003038e004a002c005002a003c28c80090bfe1604093807d0101001600a8011023606540028009027e1ce46db8e23024e28cc90a4015802a004c007859b00120064008811b032a001401681ef002e1ce460b8db7004100b6009859b0012003c00c80110236065400281ef0e72))) (q (q (ReplayFast.packedGroup 5 0x4c00e8015009a3f9400585a50bda00540268013003a03940d18069010a3fdc269801f0fce0b9c2d08089024d0056009801d01ca039c0d1801510e201dc2f685a51fee134c42e800b10c601dc0d190130e36049c26786d50d5601fc050882d04b6038200ec7c3002500560098515034601e434481bd034609dc23b828e8027004c00a801d001a02fc4c4401d8016005402a803f0046018c3d68025017200bc04c8059003a1674021838306de00a488e918c804b015403e80238026215200ac5450046014c131805500a2005402e8025004e333c2cb804e804f015402e82450172072200ac0530066214c2a28013131a019400a82f1007223ba012c05500a6098c2a280230afa019c62c81bd0b2e14640128947009a0512012c0550046014c1318051199e15142be803310a6165c0158cbd004e01147e88cb30b1231fc00a82f502fe009402b807d9c0a35246b240678a8a024c8b880a3014e031473f405180aa014c131803310a601fc2a280230026168c2d2898d00ba165c28c804522e231bc6f1805104860234052851080a331642a38cbc805b15f402a402390b602d402a802d00c6014c028804d11c2002c028804d00aa00b4031805d00ce25e4011801710a5019e0298015005d014600580b5005a014c02a806300ba1f743b5802111d200544bc402d801602d402a801300a626344778977005a01343ee80210186018400a8988805b02d400988ef131a01540298943017a16944c484ef005900e603e894c805b002c040805304b6004c0188063015e26344bb80210162250c0558f188047014c033894502ba10e4028401584b617b42d28c9308ba1c9c0ab80bb1a8e2fda009c05300aa004c016801500c223d44c78039005d005600a803700a600b4009802311e900b600a802d005e134c0438e5b10ad021e29480550afa004c47888e71fde1354043402d8016049c005801500aa020405780370062014c00982630a5213b404780bb08721354625802d218a02c48de40158016213a009c00b109e002c029801521a21cc409384cb0daa3c840ab8012802b00540058a0a802b216c2cd85a50b46215c265801480473b0c7d38022817f018402a40b580aa020408b4013802602ea055c4d5015502b6056829108f211f461f8d89196d02b600581270d6636dc32286cf0b7a0c6c21c80be8157002c05d812680cf25141798066812b002c46040858016000c931406593123c5c032407d85ce01fc08e407b8016000c41b40799b7a408201ec17700790136042803c807f01f401e403b909e012c45d4031807a00c403084bc8063002c03d803a801300f40188f7d03ea065404281a3032e) (ReplayFast.packedGroup 4 0x140008008803700bc04f80548017002c0254017806a2d5a00ac035007900460058abe801300d4754400780162842002c00b00aa001c0168011000a013404f8046800b002c00282630062049c01a80088023002c01a8005000e00b413180311176008400b87ef119a0134004c50d09aa0042003c02d006a002c0178005002600c428884390076068c01b8a3a800b002c02a806d00de001401b8061000601d2002c01300da068c298871b0d6a002c0d18bd10522026c0268076800700d40028003000e0a4c004859f00e2024404b8398801300540044007802a001c004c00500d9001e005800d000a01bc2a28077009a01a405b80f500e200842d284bf16cd0016001801b009a001400488710026000c00d804d000a15141048007012d002601a859f1e2e024404b4005803601340838015002600bc276801d10d60024002401d802a236200dc00b024e007402d8003002a23642a2802d1e2e0bb4178887f04fa012400d401d80aa003404f802e8007002c009801f0006013400e8bc700ed007600f801317f6007c12d80130336017c02a80ad0039007e035801f001a02cc011804d105a12a44214023801620dc02f80f5010a02a43ed401f802a20f200ec00b003d0056005801500de00742d28013073a404a00fc07b009a219200ec095002b)) (q (ReplayFast.packedGroup 2 0x10e4367813d011d0026020802e800b0034000c00500aa018c001807500060004002805500c60042000c01b009a001402a80630006000446e800305e621b2000c02f000a167400d804d04c60004004808900aa018c007808b00be005404e82d116c245c200ac02f196632bc00c80151959002604180168003) (ReplayFast.packedGroup 0 0x80bf000600bc0048005018e001c009800b00e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28207 : (runProg 6 (evenMask 217) (s28207,get4 s28207 0) p28207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28207 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4787 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5680,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,Z7439,Z1963,Z1963⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z289,(R (R Z4974 u14 14) u78 78),Z289,Z289⟩,⟨(R u121 Z1277 121),(R Z6698 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z7641 u52 52),Z2171,Z2171⟩,Z3469⟩,⟨⟨(R Z517 u43 43),(R Z5221 u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1582,(R Z7039 u75 75),Z1582,Z1582⟩,⟨Z2472,(R Z7780 u52 52),Z2472,Z2472⟩,Z3708⟩,⟨⟨(R u65 Z840 65),(R Z5397 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R (R Z7213 u52 52) u75 75),Z1756,Z1756⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4867 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,Z6054,Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R Z7486 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4996 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1376,(R Z6897 u108 108),Z1376,Z1376⟩,⟨Z2256,(R Z7689 u28 28),Z2256,Z2256⟩,Z3525⟩,⟨⟨(R Z623 u14 14),Z5250,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1635,Z7087,Z1635,Z1635⟩,⟨(R u121 Z2547 121),(R Z7832 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R u20 Z878 20),Z5437,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u107 Z1793 107),(R Z7259 u75 75),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u126 Z2818 126),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4935 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z6294,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2044 56),(R Z7520 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3326⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5020 u14 14) u78 78) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6942 u108 108),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7718,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5320 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),Z7120,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2611,Z3864⟩,⟨⟨Z954,Z5515,Z954,Z954⟩,⟨(R u68 Z1848 68),(R Z7316 u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2941 57),Z4399⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R Z4954 u14 14) u78 78),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R u20 Z1199 20),(R Z6478 u108 108),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2083,(R Z7591 u28 28),Z2083,Z2083⟩,Z3390⟩,⟨⟨(R Z436 u75 75),(R Z5193 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1498 u125 125),(R Z6995 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,(R Z7748 u28 28),Z2429,Z2429⟩,Z3642⟩,⟨⟨Z783,(R Z5347 u90 90),Z783,Z783⟩,⟨Z1734,Z7162,Z1734,Z1734⟩,Z2655,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1047 u53 53),Z5572,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1911 117),Z7383,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4737 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5737 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),(R (R Z7449 u28 28) u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3106⟩,⟨⟨Z296,(R (R Z4980 u14 14) u78 78),Z296,Z296⟩,⟨Z1296,Z6885,Z1296,Z1296⟩,⟨(R (R Z2188 u108 108) u110 110),Z7661,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3501⟩,⟨⟨Z547,Z5228,Z547,Z547⟩,⟨(R Z1601 u127 127),(R (R Z7051 u52 52) u75 75),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7787 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3732⟩,⟨⟨(R u65 Z849 65),(R Z5403 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z7232 u75 75),Z1760,Z1760⟩,(R u117 Z2761 117),(R (R (R Z4119 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4903 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1127,Z6126,Z1127,Z1127⟩,⟨(R u71 Z2012 71),Z7495,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R (R Z5002 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1391 u75 75),(R Z6903 u75 75),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2260,(R (R Z7693 u28 28) u108 108),Z2260,Z2260⟩,Z3531⟩,⟨⟨(R Z646 u78 78),Z5270,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1640,(R Z7091 u108 108),Z1640,Z1640⟩,⟨Z2560,(R (R Z7838 u52 52) u108 108),Z2560,Z2560⟩,Z3827⟩,⟨⟨Z897,Z5466,Z897,Z897⟩,⟨(R u107 Z1805 107),(R (R Z7270 u52 52) u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 Z2833 56),(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),Z6354,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,(R (R Z7529 u28 28) u52 52),Z2057,Z2057⟩,Z3341⟩,⟨⟨(R u71 Z368 71),(R (R Z5034 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6953,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7725 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3610⟩,⟨⟨(R u71 Z733 71),(R Z5329 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z7124 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2634 u52 52),Z3880⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5525,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1857 68),Z7337,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2949 121),Z4421⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4959 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z6554 u28 28) u108 108),Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3417⟩,⟨⟨(R Z461 u14 14),(R Z5198 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u126 Z1541 126),Z7003,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),(R (R Z7755 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3649⟩,⟨⟨Z802,(R Z5356 u90 90),Z802,Z802⟩,⟨Z1740,(R Z7170 u52 52),Z1740,Z1740⟩,Z2660,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R u117 Z1056 117),Z5591,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,(R (R Z7393 u52 52) u108 108),Z1925,Z1925⟩,(R u57 Z3020 57),(R (R Z4741 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5774,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z7462,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u7 Z315 7),(R (R Z4985 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6889,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z7674 u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3510⟩,⟨⟨(R u68 Z583 68),Z5235,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1605 u127 127),(R Z7066 u52 52),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7804 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3757⟩,⟨⟨(R u65 Z856 65),Z5419,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z7241 u75 75),Z1764,Z1764⟩,(R (R u117 Z2769 117) u125 125),Z4211⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4924 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z6154 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z7510 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5007 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R (R Z6913 u75 75) u108 108),Z1427,Z1427⟩,⟨(R Z2267 u43 43),Z7699,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3566⟩,⟨⟨Z651,(R Z5276 u127 127),Z651,Z651⟩,⟨Z1644,Z7099,Z1644,Z1644⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7851 u52 52) u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3832⟩,⟨⟨(R Z913 u84 84),(R Z5493 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,(R (R Z7281 u52 52) u75 75),Z1819,Z1819⟩,(R u117 Z2863 117),Z4315⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z6374,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,(R Z7568 u28 28),Z2069,Z2069⟩,Z3376⟩,⟨⟨(R u1 Z389 1),(R (R Z5040 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1475,Z6965,Z1475,Z1475⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7734 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R Z5338 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z7139,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2642,Z3884⟩,⟨⟨(R u20 Z971 20),Z5544,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,(R Z7349 u108 108),Z1871,Z1871⟩,(R u121 Z2955 121),Z4567⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6614 u108 108),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z7612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨Z481,(R Z5203 u90 90),Z481,Z481⟩,⟨Z1557,Z7016,Z1557,Z1557⟩,⟨(R u46 Z2456 46),(R (R Z7761 u28 28) u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3661⟩,⟨⟨(R Z806 u78 78),(R Z5368 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1746,(R Z7196 u75 75),Z1746,Z1746⟩,Z2694,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z5636,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u46 Z1933 46),(R Z7407 u108 108),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u57 Z3033 57),(R (R Z4746 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R Z5852 u127 127),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z7474,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4991 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z6893,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z7680 u52 52),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3519⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z5245,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7080 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7821 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3780⟩,⟨⟨Z873,Z5429,Z873,Z873⟩,⟨Z1788,(R (R Z7246 u52 52) u75 75),Z1788,Z1788⟩,(R u126 (R u117 Z2806 117) 126),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4929 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1143 7),(R Z6174 u75 75),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z7515,Z2030,Z2030⟩,Z3319⟩,⟨⟨(R u7 Z344 7),(R (R Z5014 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6926,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2334,(R Z7710 u52 52),Z2334,Z2334⟩,Z3574⟩,⟨⟨(R u7 Z713 7),(R Z5302 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R Z7103 u108 108),Z1656,Z1656⟩,Z2605,Z3859⟩,⟨⟨Z917,(R Z5508 u127 127),Z917,Z917⟩,⟨(R (R Z1843 u4 4) u52 52),Z7301,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z4379⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R u56 Z1191 56),(R Z6410 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2078,(R Z7584 u108 108),Z2078,Z2078⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5046 u14 14) u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z6982 u28 28),Z1487,Z1487⟩,⟨Z2415,(R (R Z7739 u28 28) u52 52),Z2415,Z2415⟩,Z3632⟩,⟨⟨Z777,(R Z5342 u90 90),Z777,Z777⟩,⟨Z1715,(R Z7156 u52 52),Z1715,Z1715⟩,Z2647,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z5566,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R u117 Z1900 117),Z7364,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2962 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4969 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1242 57),(R Z6674 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2149 46),Z7622,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3443⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5209,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1574,Z7024,Z1574,Z1574⟩,⟨Z2463,(R (R Z7766 u28 28) u52 52),Z2463,Z2463⟩,Z3689⟩,⟨⟨Z811,(R Z5377 u90 90),Z811,Z811⟩,⟨Z1752,(R Z7204 u75 75),Z1752,Z1752⟩,(R Z2713 u120 120),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨Z1079,Z5653,Z1079,Z1079⟩,⟨Z1951,Z7428,Z1951,Z1951⟩,(R u121 (R u107 Z3058 107) 121),Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4789 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1099 u54 54),Z5688,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1966,(R Z7440 u108 108),Z1966,Z1966⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z292,(R (R Z4977 u14 14) u78 78),Z292,Z292⟩,⟨(R u121 Z1279 121),(R Z6702 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7646 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3470⟩,⟨⟨(R Z518 u43 43),Z5222,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1590,(R Z7042 u75 75),Z1590,Z1590⟩,⟨Z2488,Z7782,Z2488,Z2488⟩,Z3725⟩,⟨⟨(R u65 Z843 65),(R Z5398 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R (R Z7217 u28 28) u75 75),Z1757,Z1757⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z6058,Z1124,Z1124⟩,⟨(R u7 Z1997 7),(R Z7488 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4997 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1388 u75 75),Z6898,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2257,(R Z7690 u28 28),Z2257,Z2257⟩,Z3527⟩,⟨⟨Z638,Z5252,Z638,Z638⟩,⟨Z1637,Z7088,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z7834,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩,⟨⟨(R u20 Z879 20),Z5441,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1794,(R (R Z7261 u75 75) u108 108),Z1794,Z1794⟩,Z2825,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),Z6326,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2047 56),(R Z7522 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3333⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5029 u14 14) u78 78),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1447,(R Z6944 u52 52),Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7719 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R Z5321 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z7121,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2612,Z3866⟩,⟨⟨Z958,Z5516,Z958,Z958⟩,⟨Z1850,(R Z7322 u28 28),Z1850,Z1850⟩,(R u57 Z2946 57),Z4416⟩⟩,⟨⟨⟨Z194,(R (R Z4955 u14 14) u78 78),Z194,Z194⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6518 u108 108),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7592 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3412⟩,⟨⟨Z440,(R Z5195 u90 90),Z440,Z440⟩,⟨(R Z1499 u125 125),(R Z6996 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2432 107),(R (R Z7750 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3644⟩,⟨⟨Z790,(R Z5352 u90 90),Z790,Z790⟩,⟨Z1735,(R Z7165 u52 52),Z1735,Z1735⟩,Z2657,(R (R Z4061 u14 14) u78 78)⟩,⟨⟨(R Z1049 u53 53),(R Z5576 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),(R Z7384 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4738 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z5768,Z1103,Z1103⟩,⟨(R Z1975 u110 110),(R (R Z7451 u28 28) u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3115⟩,⟨⟨(R u7 Z302 7),(R (R Z4981 u14 14) u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6886,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z7667,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3503⟩,⟨⟨Z550,Z5229,Z550,Z550⟩,⟨(R Z1602 u127 127),Z7054,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7789 u52 52),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3753⟩,⟨⟨(R u65 Z851 65),(R Z5406 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R (R Z7234 u75 75) u108 108),Z1761,Z1761⟩,(R u117 Z2764 117),(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4921 u14 14) u78 78) u90 90),Z35,Z35⟩,⟨Z1128,Z6134,Z1128,Z1128⟩,⟨(R u71 Z2013 71),(R Z7499 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5004 u14 14) u78 78),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1392 u75 75),(R Z6905 u75 75),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2261,(R (R Z7695 u28 28) u52 52),Z2261,Z2261⟩,Z3534⟩,⟨⟨(R Z647 u78 78),Z5271,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1641,(R Z7093 u52 52),Z1641,Z1641⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7839 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3828⟩,⟨⟨Z909,(R Z5472 u127 127),Z909,Z909⟩,⟨(R u107 Z1808 107),(R (R Z7276 u52 52) u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2842,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z6358,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z7533,Z2058,Z2058⟩,Z3372⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5035 u14 14) u78 78) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6955 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7727 u108 108),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3613⟩,⟨⟨(R u71 Z739 71),(R Z5333 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z7126 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2635 u52 52),Z3881⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5531 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u68 Z1860 68),(R Z7339 u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2951 121),Z4469⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4960 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z6562 u28 28) u52 52),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3420⟩,⟨⟨(R Z462 u14 14),(R Z5200 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z7005 u108 108),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2451 u127 127),(R Z7756 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3651⟩,⟨⟨Z803,(R Z5358 u90 90),Z803,Z803⟩,⟨Z1741,(R Z7172 u52 52),Z1741,Z1741⟩,Z2661,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z5597 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1926 46),(R Z7394 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z3022 57),(R (R Z4743 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R Z5778 u127 127),Z1110,Z1110⟩,⟨(R u7 Z1984 7),(R Z7466 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u7 Z316 7),(R (R Z4986 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,Z6890,Z1341,Z1341⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z7675,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3512⟩,⟨⟨Z584,Z5237,Z584,Z584⟩,⟨Z1606,Z7068,Z1606,Z1606⟩,⟨Z2507,(R Z7806 u52 52),Z2507,Z2507⟩,Z3775⟩,⟨⟨Z859,Z5421,Z859,Z859⟩,⟨Z1765,(R Z7242 u75 75),Z1765,Z1765⟩,(R (R u117 Z2770 117) u125 125),Z4223⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4925 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),Z6158,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z7512 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z5010 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1430,(R (R Z6915 u52 52) u75 75),Z1430,Z1430⟩,⟨Z2295,(R Z7701 u108 108),Z2295,Z2295⟩,Z3568⟩,⟨⟨Z705,Z5286,Z705,Z705⟩,⟨Z1649,Z7100,Z1649,Z1649⟩,Z2590,Z3833⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5494,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,(R (R Z7285 u52 52) u75 75),Z1820,Z1820⟩,(R u117 Z2864 117),Z4347⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u71 Z1174 71),Z6382,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z7572,Z2071,Z2071⟩,Z3378⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5041 u14 14) u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z6976,Z1481,Z1481⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7735 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3617⟩,⟨⟨(R u71 Z751 71),(R (R Z5339 u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z7141 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2644,Z3886⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5550 u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1893,(R Z7356 u28 28),Z1893,Z1893⟩,(R u121 Z2956 121),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4966 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6622 u52 52),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z7618,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5206 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1560,(R Z7020 u52 52),Z1560,Z1560⟩,⟨(R u46 Z2458 46),(R (R Z7763 u28 28) u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3663⟩,⟨⟨(R Z807 u78 78),(R (R Z5372 u90 90) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1749,(R (R Z7198 u75 75) u108 108),Z1749,Z1749⟩,Z2695,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z1070,(R Z5637 u127 127),Z1070,Z1070⟩,⟨(R u46 Z1935 46),(R Z7409 u52 52),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z3046 121),(R (R Z4749 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R Z5856 u127 127),Z1116,Z1116⟩,⟨(R u7 Z1992 7),(R Z7477 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4992 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z6894,Z1369,Z1369⟩,⟨Z2253,(R Z7682 u108 108),Z2253,Z2253⟩,Z3521⟩,⟨⟨Z599,(R Z5246 u127 127),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7082,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z7825 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u20 Z875 20),Z5431,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1790 u43 43),(R (R Z7251 u28 28) u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4930 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1145 7),(R Z6178 u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2032,Z7516,Z2032,Z2032⟩,Z3321⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5015 u14 14) u78 78),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1443 u90 90),(R Z6928 u108 108),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2336,Z7712,Z2336,Z2336⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R Z5306 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,Z7107,Z1657,Z1657⟩,Z2607,Z3860⟩,⟨⟨(R u20 Z924 20),Z5509,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z7303 u108 108),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z4383⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u20 Z1193 20),(R Z6434 u108 108),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2079 u120 120),(R Z7588 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3385⟩,⟨⟨(R u65 Z422 65),(R (R Z5049 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u125 125),Z6986,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2423 u43 43),(R Z7742 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3633⟩,⟨⟨(R Z779 u14 14),(R Z5344 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1724,Z7158,Z1724,Z1724⟩,Z2649,Z3997⟩,⟨⟨Z1023,Z5567,Z1023,Z1023⟩,⟨Z1902,(R Z7366 u108 108),Z1902,Z1902⟩,(R u121 Z2963 121),(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨Z270,(R (R Z4971 u14 14) u78 78),Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z6682 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z7623 u108 108),Z2151,Z2151⟩,Z3445⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5211,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1578,(R Z7025 u52 52),Z1578,Z1578⟩,⟨(R u46 Z2465 46),(R (R Z7768 u28 28) u52 52),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3690⟩,⟨⟨(R u1 Z814 1),(R (R Z5381 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R (R Z7205 u28 28) u75 75),Z1753,Z1753⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z1082,Z5655,Z1082,Z1082⟩,⟨Z1954,Z7436,Z1954,Z1954⟩,(R u121 Z3059 121),Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4792 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5692 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1971 u110 110),(R Z7442 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4978 u14 14) u78 78) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1280 121),(R Z6710 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z7650 u28 28) u52 52),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3471⟩,⟨⟨(R Z519 u43 43),Z5223,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1591,(R Z7047 u75 75),Z1591,Z1591⟩,⟨Z2489,(R Z7783 u108 108),Z2489,Z2489⟩,Z3727⟩,⟨⟨(R u65 Z845 65),(R Z5401 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z7221 u75 75),Z1758,Z1758⟩,(R u117 Z2751 117),(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z6094 u52 52),Z1125,Z1125⟩,⟨(R u71 Z2007 71),Z7490,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3231⟩,⟨⟨(R u71 Z330 71),(R (R Z5000 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,(R Z6899 u52 52),Z1389,Z1389⟩,⟨Z2258,(R Z7691 u28 28),Z2258,Z2258⟩,Z3528⟩,⟨⟨Z641,(R Z5257 u127 127),Z641,Z641⟩,⟨Z1638,Z7089,Z1638,Z1638⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7835 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3823⟩,⟨⟨(R u20 Z880 20),Z5447,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u107 Z1799 107),(R (R Z7263 u52 52) u75 75),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u56 Z2830 56),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z6334 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2049 56),(R Z7525 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3335⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5030 u14 14) u78 78),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1461,Z6947,Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z7720,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R u7 Z723 7),(R Z5322 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z7122,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2613,Z3868⟩,⟨⟨Z961,Z5519,Z961,Z961⟩,⟨(R u68 Z1851 68),Z7326,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2947 57),(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4956 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z6534 u28 28),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2115 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413⟩,⟨⟨Z456,(R Z5196 u90 90),Z456,Z456⟩,⟨(R u126 Z1530 126),(R (R Z6997 u28 28) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2434 107),(R (R Z7752 u28 28) u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3645⟩,⟨⟨Z791,(R Z5353 u90 90),Z791,Z791⟩,⟨Z1737,(R (R Z7168 u52 52) u108 108),Z1737,Z1737⟩,Z2658,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z5586 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,(R Z7386 u52 52),Z1919,Z1919⟩,Z3018,(R (R Z4739 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4807,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1104,Z5769,Z1104,Z1104⟩,⟨(R Z1976 u110 110),Z7455,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u7 Z304 7),(R (R Z4983 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6887,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),(R Z7671 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3505⟩,⟨⟨Z553,Z5230,Z553,Z553⟩,⟨(R Z1603 u127 127),Z7062,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7791 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3754⟩,⟨⟨(R u65 Z853 65),(R (R Z5407 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R (R Z7236 u52 52) u75 75),Z1762,Z1762⟩,(R (R u117 Z2766 117) u125 125),Z4195⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4922 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z6146,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z7506,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z334,(R (R Z5005 u14 14) u78 78),Z334,Z334⟩,⟨(R Z1393 u75 75),(R Z6906 u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2262,Z7697,Z2262,Z2262⟩,Z3563⟩,⟨⟨(R Z649 u78 78),Z5272,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1642,Z7096,Z1642,Z1642⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7844 u52 52) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5488,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1814 u67 67),(R Z7278 u75 75),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2843,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6362 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z7553 u108 108),Z2061,Z2061⟩,Z3373⟩,⟨⟨(R u71 Z370 71),(R (R Z5036 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6957 u52 52),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7728 u52 52) u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3614⟩,⟨⟨(R u71 Z740 71),(R Z5334 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z7131 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2638 u52 52),Z3882⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5534,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u68 Z1863 68),(R Z7341 u52 52),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2952 121),(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4961 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6586 u108 108),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7599,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3422⟩,⟨⟨Z464,(R Z5201 u90 90),Z464,Z464⟩,⟨Z1553,Z7010,Z1553,Z1553⟩,⟨Z2454,(R (R Z7757 u28 28) u52 52),Z2454,Z2454⟩,Z3654⟩,⟨⟨Z804,(R (R Z5362 u90 90) u127 127),Z804,Z804⟩,⟨Z1743,(R Z7182 u75 75),Z1743,Z1743⟩,Z2663,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z5616 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z7400,Z1928,Z1928⟩,(R u57 Z3029 57),(R (R Z4744 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1113,(R Z5782 u127 127),Z1113,Z1113⟩,⟨(R u7 Z1986 7),Z7468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u7 Z317 7),(R (R Z4989 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z6891 u28 28),Z1358,Z1358⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z7676 u52 52),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3515⟩,⟨⟨(R u68 Z586 68),Z5241,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1614,Z7076,Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R Z7808 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z864,Z5424,Z864,Z864⟩,⟨Z1771,(R Z7243 u75 75),Z1771,Z1771⟩,(R (R u117 Z2771 117) u125 125),Z4229⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4926 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z6162 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z7513,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5011 u14 14) u78 78) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1439,Z6920,Z1439,Z1439⟩,⟨(R u46 Z2299 46),Z7706,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3570⟩,⟨⟨(R u7 Z707 7),Z5292,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,Z7101,Z1653,Z1653⟩,Z2596,Z3854⟩,⟨⟨(R Z915 u90 90),(R Z5498 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,(R (R (R Z7288 u52 52) u75 75) u108 108),Z1823,Z1823⟩,(R (R Z2876 u120 120) u127 127),Z4348⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u71 Z1175 71),(R Z6386 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,(R Z7578 u28 28),Z2074,Z2074⟩,Z3380⟩,⟨⟨(R u1 Z398 1),(R (R Z5042 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,(R Z6978 u108 108),Z1484,Z1484⟩,⟨Z2401,(R Z7736 u28 28),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R Z754 u75 75),(R Z5340 u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1706,(R Z7143 u52 52),Z1706,Z1706⟩,Z2645,(R (R Z3898 u14 14) u78 78)⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),Z5559,(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1894 u53 53),(R (R Z7358 u28 28) u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2957 121),Z4644⟩⟩,⟨⟨⟨Z247,(R (R Z4967 u14 14) u78 78),Z247,Z247⟩,⟨Z1235,(R Z6638 u108 108),Z1235,Z1235⟩,⟨Z2136,(R Z7619 u108 108),Z2136,Z2136⟩,Z3430⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5207 u90 90) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1563,Z7022,Z1563,Z1563⟩,⟨Z2459,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2459,Z2459⟩,Z3665⟩,⟨⟨(R Z808 u78 78),(R Z5375 u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1750,(R (R Z7200 u52 52) u75 75),Z1750,Z1750⟩,Z2700,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z5642 u127 127),Z1076,Z1076⟩,⟨Z1937,(R Z7413 u28 28),Z1937,Z1937⟩,(R u121 (R u107 Z3047 107) 121),(R (R (R Z4750 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,Z6030,Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z7481 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4994 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,Z6895,Z1372,Z1372⟩,⟨Z2254,(R (R Z7683 u52 52) u108 108),Z2254,Z2254⟩,Z3522⟩,⟨⟨(R Z620 u14 14),Z5247,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1633,Z7083,Z1633,Z1633⟩,⟨(R u121 Z2542 121),(R (R Z7828 u52 52) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨(R u20 Z876 20),Z5433,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1791 u43 43),(R (R (R Z7253 u28 28) u75 75) u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z2815 126),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4931 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1146 7),(R (R Z6218 u75 75) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2038 56),Z7517,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3322⟩,⟨⟨(R u71 Z362 71),(R (R Z5016 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6935,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2339,(R Z7714 u108 108),Z2339,Z2339⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R Z5313 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z7112,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2608,Z3861⟩,⟨⟨(R u20 Z926 20),Z5511,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1845,(R Z7305 u52 52),Z1845,Z1845⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z4391⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4952 u14 14) u78 78),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6442 u52 52),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2081 u120 120),(R Z7589 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3386⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5050 u14 14) u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u125 125),(R Z6988 u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u43 43),(R (R Z7744 u28 28) u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3635⟩,⟨⟨(R Z780 u14 14),(R Z5345 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1726,Z7160,Z1726,Z1726⟩,Z2651,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z1044,Z5570,Z1044,Z1044⟩,⟨(R u117 Z1903 117),Z7377,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (R Z4972 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1274 121),(R Z6690 u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2154 46),Z7637,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3446⟩,⟨⟨Z514,Z5216,Z514,Z514⟩,⟨Z1580,(R (R Z7032 u52 52) u108 108),Z1580,Z1580⟩,⟨(R u46 Z2467 46),Z7770,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3691⟩,⟨⟨(R u1 Z817 1),(R Z5390 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,(R Z7209 u75 75),Z1754,Z1754⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4095 u14 14) u78 78)⟩,⟨⟨Z1088,Z5656,Z1088,Z1088⟩,⟨Z1956,Z7437,Z1956,Z1956⟩,(R u121 (R u107 Z3060 107) 121),Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4793 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5725,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),(R Z7447 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z4979 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1282 u90 90),(R Z6884 u75 75),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u110 110),Z7654,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3472⟩,⟨⟨Z546,Z5224,Z546,Z546⟩,⟨Z1600,(R (R Z7049 u75 75) u108 108),Z1600,Z1600⟩,⟨Z2490,(R Z7785 u52 52),Z2490,Z2490⟩,Z3729⟩,⟨⟨(R u65 Z847 65),(R (R Z5402 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,(R Z7227 u75 75),Z1759,Z1759⟩,(R u117 Z2755 117),(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4888 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,Z6114,Z1126,Z1126⟩,⟨(R u71 Z2010 71),(R Z7491 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5001 u14 14) u78 78) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1390 u75 75),Z6900,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2259,(R Z7692 u28 28),Z2259,Z2259⟩,Z3530⟩,⟨⟨Z644,Z5266,Z644,Z644⟩,⟨Z1639,Z7090,Z1639,Z1639⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7837 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3826⟩,⟨⟨Z882,(R Z5453 u127 127),Z882,Z882⟩,⟨(R u107 Z1802 107),(R Z7266 u75 75),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u56 Z2831 56),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z6342 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R (R Z7527 u28 28) u108 108),Z2052,Z2052⟩,Z3339⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5031 u14 14) u78 78),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1464,Z6948,Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z7722,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3608⟩,⟨⟨(R u7 Z725 7),(R (R Z5326 u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z7123,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z3875⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5520 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u68 Z1854 68),(R Z7328 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4958 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R Z6546 u28 28),Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z7594 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3415⟩,⟨⟨Z460,(R Z5197 u90 90),Z460,Z460⟩,⟨(R u126 Z1535 126),(R (R Z6999 u28 28) u52 52),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2438 107),(R Z7754 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3647⟩,⟨⟨Z801,(R Z5355 u90 90),Z801,Z801⟩,⟨Z1739,(R Z7169 u108 108),Z1739,Z1739⟩,Z2659,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨Z1054,Z5587,Z1054,Z1054⟩,⟨Z1924,Z7387,Z1924,Z1924⟩,(R u57 Z3019 57),(R (R Z4740 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z5773 u127 127),Z1105,Z1105⟩,⟨Z1977,(R Z7459 u52 52),Z1977,Z1977⟩,Z3119⟩,⟨⟨(R u7 Z305 7),(R (R Z4984 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6888,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7673,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3509⟩,⟨⟨Z559,(R Z5234 u127 127),Z559,Z559⟩,⟨(R Z1604 u127 127),(R Z7064 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2504 u110 110),(R (R Z7792 u52 52) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3756⟩,⟨⟨(R u65 Z854 65),(R (R Z5411 u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z7240 u75 75),Z1763,Z1763⟩,(R (R u117 Z2767 117) u125 125),Z4199⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4923 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z6150,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z7508 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5006 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1426,(R Z6911 u75 75),Z1426,Z1426⟩,⟨(R Z2264 u43 43),Z7698,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3564⟩,⟨⟨(R Z650 u78 78),Z5275,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1643,(R Z7097 u28 28),Z1643,Z1643⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7848 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3830⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5492,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,(R (R Z7279 u75 75) u108 108),Z1818,Z1818⟩,(R Z2851 u53 53),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z6370,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z7561 u108 108),Z2067,Z2067⟩,Z3375⟩,⟨⟨Z387,(R (R Z5037 u14 14) u78 78),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6961 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7729 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R Z5335 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R (R Z7135 u28 28) u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2640,Z3883⟩,⟨⟨(R Z969 u67 67),Z5535,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1865 u108 108),Z7347,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 Z2953 121),Z4515⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4964 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6594 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7606,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3424⟩,⟨⟨Z470,(R Z5202 u90 90),Z470,Z470⟩,⟨Z1554,(R Z7014 u52 52),Z1554,Z1554⟩,⟨(R u46 Z2455 46),(R (R Z7759 u28 28) u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3656⟩,⟨⟨(R Z805 u78 78),(R Z5366 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1744,(R (R Z7184 u75 75) u108 108),Z1744,Z1744⟩,Z2665,(R (R Z4075 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R Z5631 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z7405,Z1931,Z1931⟩,(R u57 Z3031 57),(R (R Z4745 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5788 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z7472 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4990 u14 14) u78 78) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z6892,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z7677,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3517⟩,⟨⟨(R u68 Z589 68),Z5242,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7078 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z7813 u52 52) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R u20 Z866 20),Z5425,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1787 u43 43),(R (R Z7244 u75 75) u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 (R u117 Z2803 117) 126),Z4231⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4927 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),Z6166,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z7514,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3317⟩,⟨⟨(R u7 Z343 7),(R (R Z5013 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6922 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2310,(R Z7708 u108 108),Z2310,Z2310⟩,Z3572⟩,⟨⟨(R u7 Z710 7),Z5301,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,Z7102,Z1655,Z1655⟩,Z2602,Z3858⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5502 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1829,(R (R Z7290 u52 52) u75 75),Z1829,Z1829⟩,(R u56 Z2888 56),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1182,(R Z6394 u52 52),Z1182,Z1182⟩,⟨(R Z2077 u120 120),Z7582,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3382⟩,⟨⟨(R u65 Z418 65),(R (R Z5045 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z6980 u52 52),Z1485,Z1485⟩,⟨Z2403,(R (R Z7737 u28 28) u108 108),Z2403,Z2403⟩,Z3620⟩,⟨⟨Z758,(R Z5341 u90 90),Z758,Z758⟩,⟨Z1712,Z7146,Z1712,Z1712⟩,Z2646,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),Z5560,(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z1899,(R (R Z7360 u28 28) u52 52),Z1899,Z1899⟩,(R u121 Z2961 121),(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4968 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1239 57),(R Z6646 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z7620,Z2145,Z2145⟩,Z3441⟩,⟨⟨(R Z490 u90 90),Z5208,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,(R Z7023 u108 108),Z1566,Z1566⟩,⟨Z2461,(R (R Z7765 u28 28) u108 108),Z2461,Z2461⟩,Z3670⟩,⟨⟨(R Z810 u78 78),(R Z5376 u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1751,(R Z7203 u75 75),Z1751,Z1751⟩,Z2706,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨Z1077,(R Z5652 u127 127),Z1077,Z1077⟩,⟨(R u46 Z1939 46),Z7417,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z3048 121),(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,Z6046,Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R (R Z7484 u52 52) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4995 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1374,Z6896,Z1374,Z1374⟩,⟨Z2255,(R Z7688 u28 28),Z2255,Z2255⟩,Z3524⟩,⟨⟨(R Z621 u14 14),Z5248,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1634,Z7084,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7830 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3787⟩,⟨⟨(R u20 Z877 20),Z5436,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1792,(R (R (R Z7255 u28 28) u52 52) u75 75),Z1792,Z1792⟩,(R u126 Z2816 126),(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4932 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1148 7),(R (R Z6226 u52 52) u75 75),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2042 56),(R Z7518 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3323⟩,⟨⟨(R u71 Z363 71),(R (R Z5019 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1445 u84 84),Z6940,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7716 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R Z5314 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z7116 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2610,Z3862⟩,⟨⟨Z943,Z5514,Z943,Z943⟩,⟨Z1847,Z7314,Z1847,Z1847⟩,(R u57 Z2939 57),Z4396⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z4953 u14 14) u78 78),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R u56 Z1197 56),Z6450,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2082 u120 120),(R Z7590 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5056 u14 14) u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u125 125),(R Z6990 u52 52),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2428 107),(R (R Z7746 u28 28) u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3641⟩,⟨⟨(R Z782 u14 14),(R Z5346 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1729,(R Z7161 u52 52),Z1729,Z1729⟩,Z2652,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1046 u53 53),(R Z5571 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1905 117),(R Z7381 u52 52),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨Z286,(R (R Z4973 u14 14) u78 78),Z286,Z286⟩,⟨(R u121 Z1276 121),(R (R Z6694 u52 52) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),(R Z7639 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3447⟩,⟨⟨(R Z515 u43 43),Z5217,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1581,(R Z7034 u52 52),Z1581,Z1581⟩,⟨(R u46 Z2469 46),Z7776,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3696⟩,⟨⟨(R u1 Z823 1),(R Z5391 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R (R Z7211 u75 75) u108 108),Z1755,Z1755⟩,(R Z2716 u84 84),(R (R Z4097 u14 14) u78 78)⟩,⟨⟨(R Z1097 u30 30),Z5665,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1957,Z7438,Z1957,Z1957⟩,Z3071,(R Z4783 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28207 ok28207)
