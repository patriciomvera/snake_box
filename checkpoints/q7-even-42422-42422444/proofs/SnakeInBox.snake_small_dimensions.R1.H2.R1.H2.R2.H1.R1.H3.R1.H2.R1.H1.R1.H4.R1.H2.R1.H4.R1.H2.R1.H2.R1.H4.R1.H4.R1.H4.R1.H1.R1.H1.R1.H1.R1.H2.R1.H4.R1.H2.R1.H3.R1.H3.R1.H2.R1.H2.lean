import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38014 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 972891881070067792) (lf 90117)) (node (lf 11476967587) (lf 9371981900930087698456) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 8634103170363527299168) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139978) (lf 7969786154746709934100) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1663115) (lf 3473791) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 1117021358502264872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 186922882973716) (lf 1103503965234642976) (lf 186922882973716) (lf 186922882973716)) (node (lf 1859795) (lf 8781442895090918227990) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 128651921014836) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1026926274868150324) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701915) (lf 1103500668712976446) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 7674593220167616217120) (lf 3162371) (lf 3162371))) (node (node (lf 10403094669) (lf 1117019160485757030) (lf 10403094669) (lf 10403094669)) (node (lf 106115288670369) (lf 1144042956669141046) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 8781415867995595816972) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 972878685722574886) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138823) (lf 3424613) (lf 7674755369545411149892) (lf 1138823)) (node (lf 55528894341157) (lf 105557411659816) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495254455284219972) (lf 9372063010803357253738) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 69826438291503) (lf 8191246162823429537812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647215) (lf 1008889885857349643) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 1053936877918666796) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577716423) (lf 1103503965503078436) (lf 16577716423) (lf 16577716423)) (node (lf 17114783975) (lf 8191291199919214952470) (lf 17114783975) (lf 17114783975))) (node (node (lf 1252017190694215698) (lf 1008911878707740736) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11437512784544503578646) (lf 1117012562409111604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321375) (lf 1103512764549021776) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 8191237162221244547104) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 774702702281457688) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 8486511185782886891584) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750594628) (lf 7674737324360576057356) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3391797) (lf 828759099868315690) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3260783) (lf 8781623070961850581072) (lf 1409392645)) (node (lf 56628003282983) (lf 139646432886824) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448523) (lf 675621316220600340) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 7969714098252183502870) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574581133446) (lf 123154362794024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 8265123224305089069100) (lf 7449600047) (lf 7449600047)) (node (lf 8120901657) (lf 855777395943653418) (lf 8120901657) (lf 8120901657)) (node (lf 25502367852) (lf 8191102050933888303130) (lf 25502367852) (lf 25502367852))) (node (node (lf 5972959257) (lf 126450682888203) (lf 5972959257) (lf 5972959257)) (node (lf 12752076954) (lf 1144050653250650164) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457315872) (lf 7453151215494289850380) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 1026904284635512856) (lf 14966841503) (lf 14966841503)) (node (lf 125357547602052) (lf 1117012562409111624) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911075) (lf 7453160227091591118868) (lf 16040911075) (lf 16040911075)) (node (lf 3440961) (lf 1071957878195994672) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4899151889) (lf 3473785) (lf 4899151889) (lf 4899151889)) (node (lf 2751782949) (lf 1035947767908483112) (lf 2751782949) (lf 2751782949)) (node (lf 15101206673) (lf 1071939182941552662) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1053936877918584843) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 9371981911925203976236) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610379350219) (lf 134702926594110) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 936849887898239002) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 972878685320454294) (lf 1026943869403299936) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 140200686117023) (lf 1026940568519524406) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 7453178237092054122508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326235) (lf 7969885242734605287460) (lf 3326235) (lf 3326235))) (node (node (lf 15100813465) (lf 1143997876692123672) (lf 15100813465) (lf 15100813465)) (node (lf 48933166964805) (lf 8412724223781565628506) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040037) (lf 7969714097152671875092) (lf 2040037) (lf 2040037)) (node (lf 3457357) (lf 999903583229689918) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 1071975470918910040) (lf 155659)) (node (lf 12013854883) (lf 94561490010152) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398212746) (lf 9150621011627589025888) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071985919098699946) (lf 891813891221798932) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11611021453) (lf 9060024331) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 864785690750517292) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967054547) (lf 134702523777060) (lf 14967054547) (lf 14967054547)) (node (lf 2040053) (lf 936849887629803542) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 139647305891892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 1144019866924613684) (lf 3691405331) (lf 3691405331)) (node (lf 69825364451407) (lf 1103496271069052996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3252619) (lf 7231916398394055458848) (lf 3252619) (lf 3252619))) (node (node (lf 14832378005) (lf 1117021358502264843) (lf 14832378005) (lf 14832378005)) (node (lf 1153027620231053472) (lf 1026926274868215872) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772459235) (lf 855785093665898508) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 7969849215037097885734) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3359079) (lf 8781587035567761784900) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 125351036878888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1495254455284170764) (lf 675616918174089228) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 13503584176538181550126) (lf 7969930269934786052116) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302673) (lf 1053925885017407512) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 8043645201829859950636) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108007568621060294) (lf 134702523793446) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 206716307161176) (lf 7453205266386399789082) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671562903) (lf 1053947875249963072) (lf 10671562903) (lf 10671562903)) (node (lf 12886417560) (lf 1053965465221333044) (lf 12886417560) (lf 12886417560)) (node (lf 17114587355) (lf 1103512765488545886) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 8191291205416773091360) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 8633850929201975492632) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8634103152771341254720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603340847750348836) (lf 8781559983183671934988) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3359031) (lf 936849888971980842) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 1026926274868150312) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 2105583) (lf 6272631657866327261206) (lf 2105583) (lf 2105583))) (node (node (lf 3288473613) (lf 128652189450280) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 15101272217) (lf 1071950178057830442) (lf 15101272217) (lf 15101272217)) (node (lf 17181868252) (lf 7674611231267590848538) (lf 17181868252) (lf 17181868252))) (node (node (lf 119307280507029) (lf 136347495497739) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356211759) (lf 1026926274868150326) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025212113) (lf 8781316788803793485836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162391) (lf 882806693040783396) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 864774696171208728) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 1053965465221333064) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 8781325800401094754324) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 8191237171017337569328) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989885655154692) (lf 3219847) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1400875) (lf 1026943867054456872) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 765696607303057434) (lf 680003) (lf 680003)) (node (lf 1007667) (lf 7231889371298733047830) (lf 1007667) (lf 1007667))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 105557411676212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245001371) (lf 111063023444042) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708313116862) (lf 7674755346455666966554) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1270064574753816586) (lf 1053965465221333003) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1581121) (lf 1026943867054456886) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 7231844329804901122060) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277089) (lf 8781623046772594769956) (lf 3277089) (lf 3277089))) (node (node (lf 106113677861009) (lf 8634058094784834912280) (lf 106113677861009) (lf 106113677861009)) (node (lf 5973286983) (lf 9371954915616207143002) (lf 5973286983) (lf 5973286983)) (node (lf 61030076801099) (lf 7969732111551181389844) (lf 61030076801099) (lf 61030076801099)) (node (lf 3260753) (lf 936856486981271620) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 7969930293024530235454) (lf 548883)) (node (lf 8338730055520019054755) (lf 981879282806915112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7315529803) (lf 9150621013826612281444) (lf 7315529803) (lf 7315529803)) (node (lf 893029) (lf 1071957876316946452) (lf 893029) (lf 893029))) (node (node (lf 253969) (lf 83572212170776) (lf 253969) (lf 253969)) (node (lf 11068262641749675245580) (lf 1035922479140732972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16577716441) (lf 1103489671851704356) (lf 16577716441) (lf 16577716441)) (node (lf 8121147495) (lf 7305793441184017317910) (lf 8121147495) (lf 8121147495))) (node (node (lf 3556941829) (lf 123154362794038) (lf 3556941829) (lf 3556941829)) (node (lf 169328347856932) (lf 126450682888244) (lf 169328347856932) (lf 169328347856932)) (node (lf 12913288357932668928030) (lf 1103496271203270726) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326211) (lf 972878685319921696) (lf 3326211) (lf 3326211))) (node (node (lf 120957017735316) (lf 83566373699608) (lf 120957017735316) (lf 120957017735316)) (node (lf 5033730115) (lf 1144019866924679232) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 936849886958714892) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 7969876236634862157862) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3539303) (lf 8191264204709729747014) (lf 1597587)) (node (lf 125355869642914) (lf 139646432870440) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1103473177566429196) (lf 6376005711) (lf 6376005711)) (node (lf 16040943823) (lf 6272586621870053474326) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433739) (lf 1143997877296545816) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568620961942) (lf 1103496269055787046) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17249018073) (lf 7231862351899992031258) (lf 17249018073) (lf 17249018073))) (node (node (lf 1677910037) (lf 119852807815179) (lf 1677910037) (lf 1677910037)) (node (lf 136352328261784) (lf 1053967664244621364) (lf 136352328261784) (lf 136352328261784)) (node (lf 17114587295) (lf 6051198665889813790732) (lf 17114587295) (lf 17114587295)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 1008889885857579032) (lf 10805829783) (lf 10805829783)) (node (lf 6778593349) (lf 9150620994035402981440) (lf 6778593349) (lf 6778593349)) (node (lf 1099004218327990436) (lf 5903633724897170210836) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522871) (lf 7674737340853250474026) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 123151745351720) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040714439) (lf 765694408279801878) (lf 16040714439) (lf 16040714439)) (node (lf 16040730801) (lf 8781388851895389683734) (lf 16040730801) (lf 16040730801))) (node (node (lf 663569) (lf 139646432772107) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 8634085127377715462188) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 7305703371390492999706) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715631349909) (lf 1008926169741606923) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216672815) (lf 119852807815222) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 6493929530858903093260) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 972878685588357156) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919787536) (lf 8633941001194523066392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1468229558448218178) (lf 1053967664244621384) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15503777959) (lf 6493947549655459119124) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 7969930285327948841008) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 1144037459110920232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728659) (lf 1103492969715548186) (lf 1728659) (lf 1728659)) (node (lf 13651140118577370775602) (lf 8781415873493153955862) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812127763) (lf 4832264203) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 125351036895284) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253801626) (lf 118759604838488) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249067233) (lf 8191291202118238208026) (lf 17249067233) (lf 17249067233))) (node (node (lf 14698143899) (lf 1117015862219309152) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047604256) (lf 1035953265466703926) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746396616225063072) (lf 7231862344203410636812) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309861) (lf 7305703377987562766374) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 8486511163792654336024) (lf 1335331) (lf 1335331)) (node (lf 12101460473106039095364) (lf 9371972930014716657754) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 109412288176133265261609002) (lf 7674593213570546450452) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391829) (lf 909835988728627270) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 7674737355146901635140) (lf 1138821)) (node (lf 55528357437477) (lf 1053936877918584872) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315480589) (lf 9372063007504822370404) (lf 7315480589) (lf 7315480589)) (node (lf 69826438324327) (lf 7969876226739257507860) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385035) (lf 83567715745803) (lf 385035) (lf 385035)) (node (lf 11068532859376786243596) (lf 94562832269356) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16577667223) (lf 1103496268921569316) (lf 16577667223) (lf 16577667223)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647))) (node (node (lf 83572884127876) (lf 136347495350283) (lf 83572884127876) (lf 83572884127876)) (node (lf 30239992635415) (lf 1008926169741606964) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862875) (lf 1103496271471706186) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 7969849211738563002400) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1035911484024356888) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8634058116775067467840) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7969849200743446724620) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211569) (lf 7969930279830390702118) (lf 3211569) (lf 3211569)))) (node (node (node (lf 106501) (lf 3457387) (lf 8191327255104513048646) (lf 106501)) (node (lf 125355869642884) (lf 125351036895272) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 1103492968776024076) (lf 7449731147) (lf 7449731147)) (node (lf 17114718415) (lf 8781343815899115896854) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695879) (lf 3624206347) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1035922479140896812) (lf 4228243499) (lf 4228243499)) (node (lf 8120967257) (lf 1071947979034574886) (lf 8120967257) (lf 8120967257)) (node (lf 1040507) (lf 7231871359099246788634) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 125353386082376) (lf 5972893719) (lf 5972893719)) (node (lf 12819194011) (lf 1117019159478976564) (lf 12819194011) (lf 12819194011)) (node (lf 53332690018337) (lf 828743704692031500) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 7969741127546529169444) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 1116976278525083672) (lf 12819095707) (lf 12819095707)) (node (lf 565253) (lf 1008926169741606984) (lf 565253) (lf 565253)) (node (lf 13208400242012121219110) (lf 6493929535256949604372) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326271) (lf 909828291610361904) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 126455045701766) (lf 136347495497768) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465225) (lf 1103490770423824406) (lf 5436465225) (lf 5436465225)) (node (lf 17248690353) (lf 7010510428015306260502) (lf 17248690353) (lf 17248690353))) (node (node (lf 10805715085) (lf 981879282806915083) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8634103141776224976940) (lf 1450033) (lf 1450033)) (node (lf 12765696389844703002650) (lf 1103500667773452336) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358953151) (lf 8191147086930162090010) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 828750302635278484) (lf 1053962166686400523) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953575599) (lf 128649974579254) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 8781325796003048243212) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195163) (lf 8191210142822503530532) (lf 3195163) (lf 3195163))) (node (node (lf 15100813471) (lf 1026904284635660312) (lf 15100813471) (lf 15100813471)) (node (lf 15503777987) (lf 1144040757645852744) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 8191048004439824875540) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490121) (lf 891817192172601406) (lf 3490121) (lf 3490121)))) (node (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 15772000427) (lf 1144039658134208552) (lf 15772000427) (lf 15772000427)) (node (lf 5973368853) (lf 1103472079396962336) (lf 5973368853) (lf 5973368853)) (node (lf 2007219) (lf 7453277321781414592534) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 123154362794036) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 139646432886836) (lf 11879686289) (lf 11879686289)) (node (lf 1810651) (lf 1103489673596534846) (lf 1810651) (lf 1810651)) (node (lf 17249018049) (lf 7969732118148251156512) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 1117018059967332363) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389089) (lf 1053968763756265526) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806339) (lf 7453250294686092181516) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 882806693175001126) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 9150611964845915668504) (lf 2886000675) (lf 2886000675)) (node (lf 7181393995) (lf 9150639022727563657306) (lf 7181393995) (lf 7181393995)) (node (lf 131407411962059) (lf 7674611227969055965204) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539285) (lf 1071965575314260038) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 999913478834339920) (lf 155653)) (node (lf 12013838499) (lf 9150638986443679940632) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 9150612004428334268512) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139946) (lf 8781442893991406600212) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1144042956669141032) (lf 1417261) (lf 1417261)) (node (lf 1531272257321074708) (lf 1103473179177041956) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1859763) (lf 882806692101259286) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 128652189450292) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 1035933474257109044) (lf 3557187619) (lf 3557187619)) (node (lf 53332690034719) (lf 1071961173174108222) (lf 53332690034719) (lf 53332690034719)) (node (lf 3187075) (lf 7969741125347505913888) (lf 3187075) (lf 3187075))) (node (node (lf 14832328853) (lf 1117019159478976523) (lf 14832328853) (lf 14832328853)) (node (lf 141300197630113) (lf 1144050653250650166) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459523) (lf 828759097855049740) (lf 7181459523) (lf 7181459523)) (node (lf 3195179) (lf 999900283486847014) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3457381) (lf 7969903274725300846660) (lf 1204359)) (node (lf 55528894275589) (lf 4832264232) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061718728716) (lf 134701181263908) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 13503584176538450182190) (lf 7674755343157132083220) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9961593105864873607178) (lf 1026904286984699928) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 96768634470564) (lf 1116987273641377836) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966907031) (lf 1103512761596231716) (lf 14966907031) (lf 14966907031)) (node (lf 2089207) (lf 8781587010278994346006) (lf 2089207) (lf 2089207))) (node (node (lf 1252030385236410391) (lf 1008911876090232843) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 11437512780695877238806) (lf 1144034160575987764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862863) (lf 1071971068778758224) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227913) (lf 7969885240535582031904) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 774702703623634968) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8634085138372831739968) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750594596) (lf 7674755338759085572108) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3424565) (lf 7969786166841337839658) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8781650092559614853200) (lf 2483134469)) (node (lf 56628540153895) (lf 105557948629032) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 1103472078591655956) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485263) (lf 8191075027137100775446) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 125353386082344) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8412697176895033917484) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769417) (lf 1103489672254357546) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105589) (lf 6494019610548032061466) (lf 2105589) (lf 2105589))) (node (node (lf 10330573015638421454868) (lf 128651921014856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11946770586) (lf 105557948629046) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457250336) (lf 7674512144379207122956) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178773) (lf 7674638258362913259556) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104918) (lf 1053925882802389016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125357547602052) (lf 1144034160575987784) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504007367) (lf 7674521155976508391444) (lf 15504007367) (lf 15504007367)) (node (lf 3506497) (lf 7305793455477668479024) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899282961) (lf 3506553) (lf 4899282961) (lf 4899282961)) (node (lf 3288670247) (lf 1053962166686400552) (lf 3288670247) (lf 3288670247)) (node (lf 123159329751184) (lf 1103472078994309146) (lf 123159329751184) (lf 123159329751184)) (node (lf 974899) (lf 8191102048734865047574) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1053936880133685292) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 9150638997438796218412) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610379350171) (lf 134703329247300) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708850118878) (lf 972878684917268506) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 972878685320454292) (lf 1026943867054456843) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325167) (lf 1053962166686400566) (lf 17114325167) (lf 17114325167)) (node (lf 141302345441441) (lf 7674539165976971395084) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178785) (lf 7969930278730879074340) (lf 3178785) (lf 3178785))) (node (node (lf 12953329809) (lf 8265123213309972791320) (lf 12953329809) (lf 12953329809)) (node (lf 4899528773) (lf 8486511200076538052698) (lf 4899528773) (lf 4899528773)) (node (lf 16644882660) (lf 7010501419716539875348) (lf 16644882660) (lf 16644882660)) (node (lf 3490125) (lf 1071961177267748926) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 1071978769453793374) (lf 286731)) (node (lf 15235080355) (lf 94561624227880) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173196812426) (lf 9150639026026098540640) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742821) (lf 936849887495585812) (lf 7315742821) (lf 7315742821))) (node (node (lf 11610988677) (lf 9060286475) (lf 11610988677) (lf 11610988677)) (node (lf 59926403964941) (lf 981879282806980652) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564352199) (lf 101166076616740) (lf 14564352199) (lf 14564352199)) (node (lf 2007269) (lf 972878684648833046) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 105557411676171) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 119852807815220) (lf 1466531) (lf 1466531)) (node (lf 69825364451359) (lf 1103500669115629636) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260675) (lf 882806692772347936) (lf 3260675) (lf 3260675))) (node (node (lf 14832377997) (lf 1144042956669141003) (lf 14832377997) (lf 14832377997)) (node (lf 1153027619828400288) (lf 1035933474257174592) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789635) (lf 882806691430170636) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 8191210143922015158310) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3408231) (lf 8191327254005001420868) (lf 1335435)) (node (lf 125905692565667) (lf 126450682724392) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 1103466580496564236) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 8781587009179482718228) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433745) (lf 1116976279532273688) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 8265006130714777223212) (lf 96768634421388) (lf 96768634421388)) (node (lf 999917878626533526) (lf 101166210834470) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 25233924214) (lf 7969714100451206758426) (lf 25233924214) (lf 25233924214))) (node (node (lf 711652314142883974) (lf 1116998268757737483) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16644571321) (lf 1117015860944044084) (lf 16644571321) (lf 16644571321)) (node (lf 14967070879) (lf 5534689831825006821388) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 8781587015776552484896) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 9150359763266782461976) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9150611986836148224064) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 8191327223218675843084) (lf 15369789637) (lf 15369789637)) (node (lf 3408183) (lf 972878685991010346) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012546469922) (lf 1035933474257109032) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14966972619) (lf 1103496267847827476) (lf 14966972619) (lf 14966972619)) (node (lf 1958097) (lf 6493992586751244533782) (lf 1958097) (lf 1958097))) (node (node (lf 5435957261) (lf 136348502523944) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 9371927868729675431980) (lf 11745452199) (lf 11745452199)) (node (lf 16711884953) (lf 134702523875376) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 7969759136447480545306) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349911) (lf 136348770959432) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956087) (lf 1035933474257109046) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212065) (lf 5682272791614206427148) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211543) (lf 891813892295540772) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293649) (lf 8043645190834743672856) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 1117015860944044104) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911015) (lf 6051225691885624573972) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 7674737344151785357360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989886728896516) (lf 3375485) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 10994466657705893576714) (lf 1035951066443415592) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 679955) (lf 792718205067329562) (lf 679955) (lf 679955)) (node (lf 811091) (lf 7453250300183650320406) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 105557411659787) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 4832280628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410684874907) (lf 134704134553680) (lf 120410684874907) (lf 120410684874907)) (node (lf 1148553160883421374) (lf 7969903251635556663322) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404368998033136959498) (lf 1053965467436007520) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356162593) (lf 1053965465221333046) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005191840) (lf 7453205258689818394636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326241) (lf 8781650068370359042084) (lf 3326241) (lf 3326241))) (node (node (lf 123705863905425) (lf 9150566928849641881624) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436416069) (lf 8486529214475047567450) (lf 5436416069) (lf 5436416069)) (node (lf 61030076604459) (lf 828753600833699860) (lf 61030076604459) (lf 61030076604459)) (node (lf 3293521) (lf 972885284000301124) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 8191291221909447508030) (lf 548899)) (node (lf 1351717) (lf 1008900880973791272) (lf 1351717) (lf 1351717)) (node (lf 5436432397) (lf 9371981942711529554020) (lf 5436432397) (lf 5436432397)) (node (lf 7315693613) (lf 7674701299961603538964) (lf 7315693613) (lf 7315693613))) (node (node (lf 385041) (lf 83571943833624) (lf 385041) (lf 385041)) (node (lf 11068532859376786292772) (lf 1053936877918650412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14967054487) (lf 882795695173042212) (lf 14967054487) (lf 14967054487)) (node (lf 8121147447) (lf 7674728322658879438870) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836929063844724740) (lf 125351036895243) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856916) (lf 128649974579252) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913288357382577569822) (lf 936857582399258694) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3350935) (lf 999900283084193824) (lf 3350935) (lf 3350935))) (node (node (lf 120957017735308) (lf 981868287690604568) (lf 120957017735308) (lf 120957017735308)) (node (lf 5033746499) (lf 8265123235300205346880) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 972878683977744396) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 8191237165519779430438) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3359083) (lf 7969930297422576746566) (lf 1597603)) (node (lf 1026915284114751620) (lf 4832280616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 134702523580428) (lf 7449747535) (lf 7449747535)) (node (lf 16040943791) (lf 6493947550754970746902) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695883) (lf 9060122664) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 981879282807144492) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568218308758) (lf 936839990213214246) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018041) (lf 7969732114849716273178) (lf 17249018041) (lf 17249018041))) (node (node (lf 48929945346069) (lf 119856096297032) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261784) (lf 1117018059967332404) (lf 136352328261784) (lf 136352328261784)) (node (lf 9371954918371161129118) (lf 6124985642184786214924) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293453) (lf 7231871364596804927524) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 1026904284635496472) (lf 12819112095) (lf 12819112095)) (node (lf 6778593349) (lf 9371981922920320254016) (lf 6778593349) (lf 6778593349)) (node (lf 1892455) (lf 6051207677487115059220) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 855785096081817648) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (node (lf 127005338427555) (lf 125351037042728) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040845519) (lf 792716006044074006) (lf 16040845519) (lf 16040845519)) (node (lf 2105553) (lf 6272640665065582018582) (lf 2105553) (lf 2105553))) (node (node (lf 3288604689) (lf 94561490010123) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 891809491497566256) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 7453277323980437848090) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119307817394325) (lf 1026940568519524363) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823216672799) (lf 123151745351734) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345490641) (lf 7010438364923710062604) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326231) (lf 999900283352629284) (lf 3326231) (lf 3326231))) (node (node (lf 10625756967207516176400) (lf 9150449835259330035736) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1468229558850879559) (lf 1117018059967332424) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 127008828350631) (lf 7453178241490100633620) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 8191327243009885143088) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 1035953265466703912) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 909811795379175450) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 828759098526138390) (lf 2023669) (lf 2023669))) (node (node (lf 3422740499) (lf 119855827861556) (lf 3422740499) (lf 3422740499)) (node (lf 12953460911) (lf 126450682740788) (lf 12953460911) (lf 12953460911)) (node (lf 990912328639266970) (lf 134705074077790) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249067201) (lf 8781587012478017601562) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269907) (lf 1035953265466703883) (lf 1269907) (lf 1269907)) (node (lf 1441187619047604256) (lf 1053967664244621366) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 7969732107153134878732) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 7674638259462424887334) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 8634085116382599184408) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8634112174264247173210) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 7969741118750436147220) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424597) (lf 936857586492899398) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 7969885260326791331908) (lf 1204357)) (node (lf 55528894308389) (lf 1116987273641295912) (lf 55528894308389) (lf 55528894308389)) (node (lf 7315529797) (lf 9150639029324633423974) (lf 7315529797) (lf 7315529797)) (node (lf 69826438324303) (lf 8191237155624174780436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647179) (lf 981868290710913048) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 981879282806997036) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967005383) (lf 936838890701586468) (lf 14967005383) (lf 14967005383)) (node (lf 13798732086666477748278) (lf 7674755344256643710998) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 1237015) (lf 136348770959414) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1026940568519524404) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 1103500669920936016) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 8191210140623480274976) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 1053925882802274328) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150566950839874437184) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7453367388276404027404) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 8191291208715307974694) (lf 3244337) (lf 3244337)))) (node (node (node (lf 172037) (lf 3162479) (lf 8781623065464292442182) (lf 172037)) (node (lf 1368103) (lf 126450682740776) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1103496267310956556) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 6051252714582900473878) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433759) (lf 105557411561483) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1053936877918814252) (lf 7449468971) (lf 7449468971)) (node (lf 6510288921) (lf 792727001160351786) (lf 6510288921) (lf 6510288921)) (node (lf 1007723) (lf 7453232287984164061210) (lf 1007723) (lf 1007723))) (node (node (lf 2214797333) (lf 125351037042699) (lf 2214797333) (lf 2214797333)) (node (lf 12013887643) (lf 1144040757645852724) (lf 12013887643) (lf 12013887643)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 7969759141945038684196) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1143997876691959832) (lf 14966579355) (lf 14966579355)) (node (lf 6778560517) (lf 1026940568519524424) (lf 6778560517) (lf 6778560517)) (node (lf 13208364209366475784230) (lf 828744804740546580) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 126455515504774) (lf 139646433034280) (lf 126455515504774) (lf 126455515504774)) (node (lf 6510223433) (lf 1103496267982045206) (lf 6510223433) (lf 6510223433)) (node (lf 140753461969072) (lf 7305658333195195957270) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 11879456909) (lf 981879286095626284) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 9150611975841031946284) (lf 26941189365801) (lf 26941189365801)) (node (lf 12765696389844702937114) (lf 972874284790382640) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358887615) (lf 8781442897289941483546) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 972865490711134356) (lf 1053962168901124186) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953575583) (lf 136347495497782) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961569) (lf 6125012663782550487052) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244315) (lf 7305793448880598712356) (lf 3244315) (lf 3244315))) (node (node (lf 123705863954585) (lf 1035911484024619032) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 1117021358502264904) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 828750302298767380) (lf 1892581) (lf 1892581)) (node (lf 3342667) (lf 909831590682116158) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 1053968763756265512) (lf 11745452195) (lf 11745452195)) (node (lf 5570600981) (lf 134702523744288) (lf 5570600981) (lf 5570600981)) (node (lf 2023651) (lf 7674638250666331865110) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 123151745187851) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 105557948629044) (lf 12953460881) (lf 12953460881)) (node (lf 1843421) (lf 909831586588475454) (lf 1843421) (lf 1843421)) (node (lf 2105569) (lf 828753601639006240) (lf 2105569) (lf 2105569))) (node (node (lf 10805797013) (lf 1117018061242564708) (lf 10805797013) (lf 10805797013)) (node (lf 141300197744825) (lf 1117019159478976566) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806307) (lf 7674611223571009454092) (lf 6778806307) (lf 6778806307)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 3422871587) (lf 9371972893730832941080) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 9371999951612480929882) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 8781415872393642328084) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359067) (lf 936859785516154954) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 1071971072872398928) (lf 286725)) (node (lf 15235063971) (lf 9371999915328597213208) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 9371972933313251541088) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130857655943338) (lf 855785094202769428) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3020038157) (lf 3539327) (lf 3020038157) (lf 3020038157)) (node (lf 26941055131685) (lf 1144050653250650152) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922480205844) (lf 1103475378200330276) (lf 186922480205844) (lf 186922480205844)) (node (lf 1728691) (lf 891813891356016662) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 136347495333899) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 1053947873035026484) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701903) (lf 1103490773510832196) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 7969759139746015428640) (lf 3195139) (lf 3195139))) (node (node (lf 14832328845) (lf 1117019160754192486) (lf 14832328845) (lf 14832328845)) (node (lf 1153027620231119024) (lf 981890277923422272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181459491) (lf 7453277316283856453644) (lf 7181459491) (lf 7181459491)) (node (lf 3244331) (lf 1071957877524906022) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3506533) (lf 7969930296323065118788) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 119852807651368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495254455284219916) (lf 134703328747588) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 13503516619794991923246) (lf 7969903248337021779988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 1035911486239457304) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 1144008871808253996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16577716375) (lf 1071946879522947108) (lf 16577716375) (lf 16577716375)) (node (lf 2023655) (lf 8191327228716233981974) (lf 2023655) (lf 2023655))) (node (node (lf 1252030385236402194) (lf 1026926274868150283) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11437512784544503480342) (lf 1026943867054456884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202833862815) (lf 1103503968992739416) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260681) (lf 8191246169420499304480) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 8043555118842196099096) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9150593972437638709312) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 7969903243938975268876) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 882806693443436586) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 56628003266595) (lf 981890277923356712) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966989007) (lf 134702523645972) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 8781370837496880168982) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139277) (lf 126452897726504) (lf 139277) (lf 139277)) (node (lf 11879702695) (lf 8486484153190006341676) (lf 11879702695) (lf 11879702695)) (node (lf 53332287234073) (lf 936842189236469802) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105565) (lf 7231889373497756303386) (lf 2105565) (lf 2105565))) (node (node (lf 88520954929301) (lf 128652189450312) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465551409306) (lf 981890277923356726) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401054597152) (lf 7969660049559096819724) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 7969786163542802956324) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 1116976278525100056) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 1026943867054456904) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504007335) (lf 7969669061156398088212) (lf 15504007335) (lf 15504007335)) (node (lf 3522881) (lf 7674728336952530599984) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899282969) (lf 3539321) (lf 4899282969) (lf 4899282969)) (node (lf 3288670245) (lf 1117012562409111592) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 738675009538785306) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 8781397859094644441110) (lf 1007715) (lf 1007715))) (node (node (lf 936845490254913676) (lf 1116987274648551468) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 35737416572945) (lf 9371999926323713490988) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733373595) (lf 134703463465030) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708850118846) (lf 7453340374375221149722) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1117012562409111606) (lf 17114325151) (lf 17114325151)) (node (lf 141302345375905) (lf 8781343810401557757964) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211553) (lf 8191291207615796346916) (lf 3211553) (lf 3211553))) (node (node (lf 15100813457) (lf 8412697165899917639704) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852103) (lf 8634085152666482901082) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 7305649324896429572116) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 7305793463174249873470) (lf 548875)) (node (lf 12013887651) (lf 864785690750451752) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 9371999954911015813216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 893035) (lf 972878684514615316) (lf 893035) (lf 893035))) (node (node (lf 774698310208405636) (lf 123154362793995) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 1008900880973856812) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352151) (lf 1103486373316771876) (lf 14564352151) (lf 14564352151)) (node (lf 2023543) (lf 999900282413105174) (lf 2023543) (lf 2023543))) (node (node (lf 3556941843) (lf 9060286518) (lf 3556941843) (lf 3556941843)) (node (lf 1466515) (lf 123151745351732) (lf 1466515) (lf 1466515)) (node (lf 12913153249393756454942) (lf 1103503967650562116) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293443) (lf 891813892027105312) (lf 3293443) (lf 3293443))) (node (node (lf 14832279693) (lf 1144050653250650123) (lf 14832279693) (lf 14832279693)) (node (lf 1597507) (lf 1053947873035092032) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 891813890684928012) (lf 15369789603) (lf 15369789603)) (node (lf 3375405) (lf 7305793449980110340134) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3424615) (lf 8781623064364780814404) (lf 1597579)) (node (lf 125905692565637) (lf 128649974415400) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1103469879031496716) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 8191327227616722354196) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695889) (lf 1116976278524854283) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8412580083304722071596) (lf 1433647) (lf 1433647)) (node (lf 1108007568621060246) (lf 1103489671985922086) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 206716307161176) (lf 8191075029336124031002) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1253401) (lf 1144019866924613643) (lf 1253401) (lf 1253401)) (node (lf 136352328261784) (lf 1144037459110920244) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202699612367) (lf 5682263784414951669772) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 8191327234213792120864) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 83567715975192) (lf 6375858207) (lf 6375858207)) (node (lf 565315) (lf 9371972915721065496640) (lf 565315) (lf 565315)) (node (lf 15369789605) (lf 8781623033578455236620) (lf 15369789605) (lf 15369789605)) (node (lf 3424567) (lf 7969849217236121141290) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794660253730) (lf 1053947873035026472) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 16040714443) (lf 1103472078725873686) (lf 16040714443) (lf 16040714443)) (node (lf 1958065) (lf 7010501420816051503126) (lf 1958065) (lf 1958065))) (node (node (lf 270353) (lf 136347495235595) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930329) (lf 101166881923120) (lf 136904298930329) (lf 136904298930329)) (node (lf 69826975227999) (lf 828759098794573850) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 119307817394327) (lf 139647037456456) (lf 119307817394327) (lf 119307817394327)) (node (lf 69823350956079) (lf 1053947873035026486) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025179345) (lf 6124994649384040972300) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227927) (lf 909828290805055524) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808763408) (lf 8265006119719660945432) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1468216364308684866) (lf 1144037459110920264) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16577781959) (lf 6125012668180596998164) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 7969885249331675054128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989886728962052) (lf 3391869) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 90068884478223274941366282) (lf 1053965465221333032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 134702523695130) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 7674611229068567592982) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 105562444922932) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681310224) (lf 119852807667764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999920078253867210) (lf 114361558327376) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067257) (lf 8191264180520473935898) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671579283) (lf 1117015861950873696) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 1117015860944044086) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005126304) (lf 8191075021639542636556) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178789) (lf 828755801064947750) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454609) (lf 9371927857734559154200) (lf 123708011454609) (lf 123708011454609)) (node (lf 5973286981) (lf 8634103167064992415834) (lf 5973286981) (lf 5973286981)) (node (lf 58830516477995) (lf 7010510426915794632724) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342673) (lf 999906881764573252) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 9518817198302440800260) (lf 3490145) (lf 8191327250706466537534) (lf 9518817198302440800260)) (node (lf 29140078338083) (lf 1026915279751708712) (lf 29140078338083) (lf 29140078338083)) (node (lf 7315480645) (lf 9150639028225121796196) (lf 7315480645) (lf 7315480645)) (node (lf 892973) (lf 7305793440084505690132) (lf 892973) (lf 892973))) (node (node (lf 647185) (lf 83571943850008) (lf 647185) (lf 647185)) (node (lf 11068532859376786292748) (lf 1116987273641361452) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16577667271) (lf 1103490771363348516) (lf 16577667271) (lf 16577667271)) (node (lf 8523800679) (lf 7674737329858134196246) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 128651921014838) (lf 10268876947) (lf 10268876947)) (node (lf 1387137825643986964) (lf 136347495497780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321435) (lf 1103500669249847366) (lf 15101321435) (lf 15101321435)) (node (lf 3416479) (lf 1071957877122252832) (lf 3416479) (lf 3416479))) (node (node (lf 120956615032972) (lf 1008889885857480728) (lf 120956615032972) (lf 120956615032972)) (node (lf 5570650179) (lf 8412697187890150195264) (lf 5570650179) (lf 5570650179)) (node (lf 15772442819) (lf 999900281742016524) (lf 15772442819) (lf 15772442819)) (node (lf 3522861) (lf 7674737338654227218470) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 8191291226307494019142) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 119852807667752) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1103489670241091596) (lf 5302214727) (lf 5302214727)) (node (lf 17114718439) (lf 7453178242589612261398) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 9328558120) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1008900880974020652) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 6494001596149522546714) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214797335) (lf 123154362794056) (lf 2214797335) (lf 2214797335)) (node (lf 12819259563) (lf 1144039658134208564) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 14966595743) (lf 1035911484024455192) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715013) (lf 9150639008433912496192) (lf 55530236715013) (lf 55530236715013)) (node (lf 61029808365607) (lf 6124994653782087483412) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 882806693846089776) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3162487) (lf 13221798021) (lf 13221798021)) (node (lf 95668720124038) (lf 126450682888232) (lf 95668720124038) (lf 95668720124038)) (node (lf 8781650092566125297862) (lf 134702523662358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105521) (lf 6494001593950499291158) (lf 2105521) (lf 2105521))) (node (node (lf 5436088337) (lf 94561624227851) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 9371954890327439704108) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 909823890007081008) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902398014) (lf 7674638252865355120666) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119309428007061) (lf 1026940571136852058) (lf 119309428007061) (lf 119309428007061)) (node (lf 11732696719620923834398) (lf 125351037042742) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025113761) (lf 7453160222693544607756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522841) (lf 7674701308757696561188) (lf 3522841) (lf 3522841))) (node (node (lf 10805829785) (lf 981868287690866712) (lf 10805829785) (lf 10805829785)) (node (lf 1468229558850871362) (lf 1144039658134208584) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 135805726941351) (lf 7674539170375017906196) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408201) (lf 8781623053369664536624) (lf 3408201) (lf 3408201)))) (node (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 1053967664244621352) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 936833393143447578) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 7231916392896497319958) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 119852807651339) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 128649974431796) (lf 106114751766673) (lf 106114751766673)) (node (lf 999919527894007962) (lf 134706147819630) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105593) (lf 8191327230915257237530) (lf 2105593) (lf 2105593))) (node (node (lf 14698111123) (lf 1053967664244621323) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 1117018059967332406) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 7969786164642314584102) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 7181295691) (lf 9150621008329054142554) (lf 7181295691) (lf 7181295691)) (node (lf 109412288167125515646877738) (lf 8781397857995132813332) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473749) (lf 972886383511928902) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 8191246189211708604484) (lf 1335429)) (node (lf 55528088969221) (lf 1144008871808172072) (lf 55528088969221) (lf 55528088969221)) (node (lf 5436383245) (lf 9371999958209550696550) (lf 5436383245) (lf 5436383245)) (node (lf 69826438324271) (lf 7674737328758622568468) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 385055) (lf 981868287690473483) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1008900880973873196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967005335) (lf 1103500666968145956) (lf 14967005335) (lf 14967005335)) (node (lf 17114800375) (lf 7969903249436533407766) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238650343447) (lf 105562176553024) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437260579116744491030) (lf 1035947767908483124) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321423) (lf 972891876976427088) (lf 15101321423) (lf 15101321423)) (node (lf 3383707) (lf 7305793446681575456800) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 1116976278524985368) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9371927879724791709760) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520101) (lf 7674728317161321299980) (lf 59930162520101) (lf 59930162520101)) (node (lf 3309873) (lf 8191327237512327004198) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3211631) (lf 8191291228506517274698) (lf 303109)) (node (lf 56627600613411) (lf 128649974431784) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731143) (lf 1103503963892465676) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 828750302432985110) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695903) (lf 105562444922920) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1116987273641525292) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 134702523826218) (lf 8120901705) (lf 8120901705)) (node (lf 1007707) (lf 7674593216869081333786) (lf 1007707) (lf 1007707))) (node (node (lf 48930482233365) (lf 125353654517832) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752142506) (lf 1117021358502264884) (lf 12752142506) (lf 12752142506)) (node (lf 53332287299617) (lf 7231790286609372577804) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 83567715991576) (lf 12819095703) (lf 12819095703)) (node (lf 15302435010) (lf 1035947767908483144) (lf 15302435010) (lf 15302435010)) (node (lf 13208400238163494748198) (lf 7231799298206673846292) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375425) (lf 972878686393663536) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 1008926169741606952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 936831194120192022) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007735) (lf 7453232285785140805654) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 1026915279751708683) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 9371972904725949218860) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765696388194831515674) (lf 1103503966308384816) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310388927) (lf 882806692369694746) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7969822190145161576596) (lf 1117012562409111563) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114341567) (lf 139646433034294) (lf 17114341567) (lf 17114341567)) (node (lf 123709890896033) (lf 6272586616372495335436) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277083) (lf 7969876235535350530084) (lf 3277083) (lf 3277083))) (node (node (lf 10805780625) (lf 1053925882802536472) (lf 10805780625) (lf 10805780625)) (node (lf 1035941177349128326) (lf 1144042956669141064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711999717) (lf 7010483405318030360596) (lf 16711999717) (lf 16711999717)) (node (lf 3375437) (lf 936853188446388286) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 15772016811) (lf 1117019159478976552) (lf 15772016811) (lf 15772016811)) (node (lf 5973254165) (lf 1103489671583268896) (lf 5973254165) (lf 5973254165)) (node (lf 2023635) (lf 7969786155846221561878) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 125353386082356) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 981890277923356724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 1103496270666399806) (lf 1826911) (lf 1826911)) (node (lf 2105537) (lf 7231871362397781671968) (lf 2105537) (lf 2105537))) (node (node (lf 10805797005) (lf 1144039658134208523) (lf 10805797005) (lf 10805797005)) (node (lf 106115691323553) (lf 1144040757645852726) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 7969759128750899150860) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 909828290939273254) (lf 3457321) (lf 3457321))) (node (node (lf 6644097059) (lf 8634112137980363456536) (lf 6644097059) (lf 6644097059)) (node (lf 120410416439491) (lf 9372063002007264231514) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 7305703368091958116372) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391835) (lf 972888582535184458) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 999917876880851032) (lf 548869)) (node (lf 11476983971) (lf 9372062965723380514840) (lf 11476983971) (lf 11476983971)) (node (lf 1053955576127045770) (lf 8634112177562782056544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 129207784521898) (lf 882806691967041556) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9887652990688889487364) (lf 83571943604235) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 94561624293420) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922882859028) (lf 1103478676735262756) (lf 186922882859028) (lf 186922882859028)) (node (lf 1108019663920054450) (lf 909828289865531414) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 139647037456436) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 1116998268757737524) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701855) (lf 1103492972534120516) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227907) (lf 828759099197227040) (lf 3227907) (lf 3227907))) (node (node (lf 10805747853) (lf 1144040757645852683) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620231119008) (lf 1008911876090298432) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106993846205060452603936802) (lf 7969786150348663422988) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260715) (lf 7231979452087373643814) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3539301) (lf 8191291225207982391364) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 123151745187880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495254454881517580) (lf 1103463281961631756) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 13503584176538449985582) (lf 8781559987581718446100) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187975) (lf 1053925882802143243) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 864785691287486508) (lf 96768634470540) (lf 96768634470540)) (node (lf 16577519767) (lf 792724802137096230) (lf 16577519767) (lf 16577519767)) (node (lf 2039929) (lf 6051252716781923729434) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 1026926277485690944) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 1035951066443415604) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070927) (lf 1103512765085892696) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 8781541979780278698016) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 8412490000317058220056) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8486529200181396406336) (lf 15235375299) (lf 15235375299)) (node (lf 13134568224772871192612) (lf 8191264172823892541452) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522869) (lf 891813892698193962) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137507) (lf 1008911876090232872) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040730831) (lf 1103489670777962516) (lf 16040730831) (lf 16040730831)) (node (lf 9372022478413690945710) (lf 6125057705276382412822) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214731789) (lf 126453166161960) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 8634058105779951190060) (lf 12819243183) (lf 12819243183)) (node (lf 16711950553) (lf 972870986255499306) (lf 16711950553) (lf 16711950553)) (node (lf 2007261) (lf 7453250302382673575962) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462613) (lf 136348502523976) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 1008911876090232886) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 8191020978444014092300) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227925) (lf 855785095276511268) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293663) (lf 1143997876691976216) (lf 53330676293663) (lf 53330676293663)) (node (lf 15302434948) (lf 1035951066443415624) (lf 15302434948) (lf 15302434948)) (node (lf 16577847527) (lf 8191029990041315360788) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 7969876242132420296752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469110276) (lf 3187075) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1333091880732508196) (lf 1144034160575987752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 745555) (lf 1103475377529241626) (lf 745555) (lf 745555)) (node (lf 1007699) (lf 6494019608349008805910) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 9372062976718496792620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066955) (lf 134703731900490) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 7305793443383040573466) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1270031589404983306) (lf 1035951066443415563) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1144019871287591070) (lf 1144034160575987766) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9445746397716005191888) (lf 6272613637970259607564) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244321) (lf 8191327236412815376420) (lf 3244321) (lf 3244321))) (node (node (lf 15101075617) (lf 8486484142194890063896) (lf 15101075617) (lf 15101075617)) (node (lf 5436416071) (lf 9150593986731289870426) (lf 5436416071) (lf 5436416071)) (node (lf 59930565173323) (lf 7674584206371291693076) (lf 59930565173323) (lf 59930565173323)) (node (lf 3244369) (lf 909834889216999492) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 8191246185913173721150) (lf 286739)) (node (lf 15235113123) (lf 94562832187432) (lf 15235113123) (lf 15235113123)) (node (lf 5436432453) (lf 9372063005305799114848) (lf 5436432453) (lf 5436432453)) (node (lf 7315742765) (lf 999900282278887444) (lf 7315742765) (lf 7315742765))) (node (node (lf 139275) (lf 83571943735320) (lf 139275) (lf 139275)) (node (lf 59926672416805) (lf 1026915279751774252) (lf 59926672416805) (lf 59926672416805)) (node (lf 14967054535) (lf 855774097408770084) (lf 14967054535) (lf 14967054535)) (node (lf 8523817079) (lf 7674701301061115166742) (lf 8523817079) (lf 8523817079))) (node (node (lf 3556974613) (lf 4832280587) (lf 3556974613) (lf 3556974613)) (node (lf 29140480991253) (lf 125351037042740) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913288357932669026334) (lf 1103512763743715396) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3318163) (lf 936849888300892192) (lf 3318163) (lf 3318163))) (node (node (lf 87971266199692) (lf 774702701744554008) (lf 87971266199692) (lf 87971266199692)) (node (lf 4765294659) (lf 1116998268757803072) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 909828289194442764) (lf 15772475619) (lf 15772475619)) (node (lf 3391789) (lf 7674728331454972461094) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3457383) (lf 7674755370644922777670) (lf 1335443)) (node (lf 94569074278532) (lf 136347495333928) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1103472078054785036) (lf 5436465223) (lf 5436465223)) (node (lf 17114718443) (lf 6051225692985136201750) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302667) (lf 1116976279800709144) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 8486367059599694495788) (lf 3288719403) (lf 3288719403)) (node (lf 1108004269683425430) (lf 882796794684669990) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 25233924184) (lf 6493992588950267789338) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143619768341) (lf 119855827861576) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644513944) (lf 1035953265466703924) (lf 16644513944) (lf 16644513944)) (node (lf 17114587343) (lf 5903624713299868942348) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 8781623044573571514400) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 981868287690702872) (lf 10805829787) (lf 10805829787)) (node (lf 598085) (lf 8634112159970596012096) (lf 598085) (lf 598085)) (node (lf 15369543845) (lf 5682272796012252938260) (lf 15369543845) (lf 15369543845)) (node (lf 3473719) (lf 7674728333653995716650) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109426215) (lf 119852807815208) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14966972615) (lf 738672810515529750) (lf 14966972615) (lf 14966972615)) (node (lf 17248936113) (lf 7674584207470803320854) (lf 17248936113) (lf 17248936113))) (node (node (lf 401425) (lf 136348770959400) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 8486511174787770613804) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007576) (lf 855780694478536752) (lf 136354476007576) (lf 136354476007576)) (node (lf 69826438225983) (lf 7231916395095520575514) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119309428007063) (lf 139646433034251) (lf 119309428007063) (lf 119309428007063)) (node (lf 69823350956063) (lf 1116998268757737526) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345490649) (lf 6272568601973985820684) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 936849888569327652) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164884619280) (lf 8412580072309605793816) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106405347394) (lf 1035953265466703944) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16577781927) (lf 6272586620770541846548) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 7969903263730184568880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989886728962064) (lf 3416479) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 10994736874783114616842) (lf 1117015860944044072) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1728707) (lf 101165405528090) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 7969759134248457289750) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 9060286516) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783085) (lf 123151745204276) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867162) (lf 134704671424600) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105599) (lf 8781559990880253329434) (lf 2105599) (lf 2105599))) (node (node (lf 1302683) (lf 1117015860944044043) (lf 1302683) (lf 1302683)) (node (lf 175926223028256) (lf 1144037459110920246) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397715736690848) (lf 828752500785184780) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195173) (lf 828759099599880230) (lf 3195173) (lf 3195173))) (node (node (lf 8265006124671624741008) (lf 8412724187497681911832) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5973352521) (lf 9150612001129799385178) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133265261609034) (lf 7305658332095684329492) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375445) (lf 1071964475802632260) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8781650082664010203198) (lf 1106053)) (node (lf 29140078370853) (lf 1035922479140667432) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033730061) (lf 9371999957110039068772) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 83571943997464) (lf 253963) (lf 253963)) (node (lf 11068532857727317475340) (lf 1144008871808237612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564253847) (lf 1103492970386636836) (lf 14564253847) (lf 14564253847)) (node (lf 8523800631) (lf 7969885235038023893014) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876933) (lf 128652189450294) (lf 10268876933) (lf 10268876933)) (node (lf 169328347742228) (lf 139646433034292) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195727) (lf 1103503967784779846) (lf 123710025195727) (lf 123710025195727)) (node (lf 3449251) (lf 7674701306558673305632) (lf 3449251) (lf 3449251))) (node (node (lf 120957017686156) (lf 1026904284635398168) (lf 120957017686156) (lf 120957017686156)) (node (lf 13356277955) (lf 8486484164185122619456) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 7453340366678639755276) (lf 15772442787) (lf 15772442787)) (node (lf 3178801) (lf 7969885243834116915238) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3441003) (lf 8781587036667273412678) (lf 1089541)) (node (lf 1026915284114751620) (lf 123151745204264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1103490769752735756) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 8191048005539336503318) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 9060139048) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1026915279751938092) (lf 3154468903) (lf 3154468903)) (node (lf 6510288969) (lf 1103503965637296166) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302812229816) (lf 828753601236353050) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48930482233367) (lf 123151745351691) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259547) (lf 1053968763756265524) (lf 12819259547) (lf 12819259547)) (node (lf 53332690018385) (lf 6493920523659648335884) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 7674593222366639472676) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1053925882802372632) (lf 10671579287) (lf 10671579287)) (node (lf 827461) (lf 9372062987713613070400) (lf 827461) (lf 827461)) (node (lf 61029808136231) (lf 6272568606372032331796) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 891813893100847152) (lf 3309887) (lf 3309887)))) (node (node (node (lf 882795696851353733) (lf 3252619) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1035923583015338118) (lf 128649974579240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 1103489670912180246) (lf 1712209) (lf 1712209)) (node (lf 1712305) (lf 828753600967917590) (lf 1712305) (lf 1712305))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8486529189186280128556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765696389844703002698) (lf 1103496269726875696) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544365527102) (lf 7969786158045244817434) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119309428072601) (lf 1035947767908483083) (lf 119309428072601) (lf 119309428072601)) (node (lf 11732696719070564040734) (lf 126450682888246) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 141302345490593) (lf 7674521151578461880332) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162395) (lf 7969849213937586257956) (lf 3162395) (lf 3162395))) (node (node (lf 12953329823) (lf 1008889885857742872) (lf 12953329823) (lf 12953329823)) (node (lf 13893165251) (lf 1117019159478976584) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 7969687075554907602964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 882809992917844030) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 3539325) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 1117018059967332392) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973368901) (lf 1071941381964808218) (lf 5973368901) (lf 5973368901)) (node (lf 2007251) (lf 7305703369191469744150) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 119856096297012) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 136347495350324) (lf 12953460909) (lf 12953460909)) (node (lf 15101305051) (lf 130854232744046) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 828752502127362080) (lf 17249018081) (lf 17249018081))) (node (node (lf 1794203) (lf 1053967666459263076) (lf 1794203) (lf 1794203)) (node (lf 106115691389105) (lf 1144039658134208566) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 7674593209172499939340) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 855785095410728998) (lf 3227943) (lf 3227943))) (node (node (lf 6644080675) (lf 8634103130781108699160) (lf 6644080675) (lf 6644080675)) (node (lf 6107521091) (lf 9371981937213971415130) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176132714901618730) (lf 6494019607249497178132) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3490133) (lf 999907981276201030) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 8781541999571487998020) (lf 1597573)) (node (lf 29140078338053) (lf 3624304680) (lf 29140078338053) (lf 29140078338053)) (node (lf 7315529741) (lf 9372063008604333998182) (lf 7315529741) (lf 7315529741)) (node (lf 69826438291535) (lf 7969885233938512265236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 1008889888475185176) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 1026915279751790636) (lf 95119232770189) (lf 95119232770189)) (node (lf 14161600663) (lf 972867687720615972) (lf 14161600663) (lf 14161600663)) (node (lf 2040055) (lf 7969930271034297679894) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856673923090) (lf 981890277923356683) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11437512784544503578662) (lf 1053962166686400564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603743) (lf 1103503968455868496) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 1143997876691861528) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 8412724209487914467392) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 7969876222341210996748) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375413) (lf 8781623047872106397734) (lf 3375413) (lf 3375413)))) (node (node (node (lf 565253) (lf 3244399) (lf 8191327260602071187536) (lf 565253)) (node (lf 30239724216359) (lf 136347495350312) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449862223) (lf 1103512759985618956) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 7010483406417541988374) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 9060286504) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1144008871808401452) (lf 7449468967) (lf 7449468967)) (node (lf 5973286937) (lf 101166479269930) (lf 5973286937) (lf 5973286937)) (node (lf 1007725) (lf 7969741122048971030554) (lf 1007725) (lf 1007725))) (node (node (lf 5972893717) (lf 126452897726536) (lf 5972893717) (lf 5972893717)) (node (lf 12752142490) (lf 1144042956669141044) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401457315920) (lf 7305577262904345001996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 7231916400593078714404) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 981868287690719256) (lf 14966579351) (lf 14966579351)) (node (lf 13222035588) (lf 1053962166686400584) (lf 13222035588) (lf 13222035588)) (node (lf 13208400242012120989734) (lf 7305586274501646270484) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408193) (lf 999900284157935664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2751602693) (lf 3449251) (lf 2751602693) (lf 2751602693)) (node (lf 26940786663461) (lf 1026940568519524392) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206735) (lf 1103503964563554326) (lf 15101206735) (lf 15101206735)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1035922479140667403) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622121) (lf 9150620983040286703660) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825607806998102042) (lf 1071953476592713776) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310257855) (lf 891813891624452122) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972878684850667668) (lf 1144034160575987723) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140200686117039) (lf 1008926169741606966) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345441489) (lf 6493947545257412608012) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293467) (lf 7674737337554715590692) (lf 3293467) (lf 3293467))) (node (node (lf 12953329817) (lf 1116976278525247512) (lf 12953329817) (lf 12953329817)) (node (lf 44535120453701) (lf 1144050653250650184) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040039) (lf 7305631310497920057364) (lf 2040039) (lf 2040039)) (node (lf 3391821) (lf 972881985465417790) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 15771984035) (lf 1144040757645852712) (lf 15771984035) (lf 15771984035)) (node (lf 186922882973764) (lf 1103496268653133856) (lf 186922882973764) (lf 186922882973764)) (node (lf 2023603) (lf 8191147084731138834454) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 125353654517812) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1008911876090232884) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 936853184352747582) (lf 53332690034767) (lf 53332690034767)) (node (lf 17248821441) (lf 7305658338692754096160) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832378011) (lf 1053968763756265483) (lf 14832378011) (lf 14832378011)) (node (lf 141300197744801) (lf 1117021358502264886) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 8191120057635816423436) (lf 6913024067) (lf 6913024067)) (node (lf 3522857) (lf 936849888703545382) (lf 3522857) (lf 3522857))) (node (node (lf 11208532131) (lf 9150620972045170425880) (lf 11208532131) (lf 11208532131)) (node (lf 129206509461699) (lf 8486529217773582450784) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207851638955) (lf 7674638249566820237332) (lf 129207851638955) (lf 129207851638955)) (node (lf 3440987) (lf 1071967774337515594) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p38014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f348d151c5a22a1c7a389c0790e2646a28e1c7590f95093e12780a2a1e70adc87951c18282073a8dfc0e3237b01fc16180c088130204204473781461cdc433871f00d6001411c510b85f203023a4d10b0e9146ee05187370e76219c42b871f0f9a46e603491b7800e0f32206c08108191f263e488670fca11728dac05b058a03028d9d14903a146c60d2807523611dee18d877aa36303c418d912aa35f17a438e473f81461cfc8d6c80b108a18a28d5d1470f0946a62168393234f0f9c1e751a581120aaa8d0d1a10145468e1f383d2a3431cec8a3806aa2d300f40fa916904e11d063a080a2a33f0524267519d826a0482838c53b20e1466e39b80a2a333176c118519785060ba211cc23904992136437884d0ce14656130803d00cd464e8a3879aa26704d4066826305621dea897c36b05d943f629d845c8ef744bc405877b0496003c00290fca25f1c9c3a89132849f44bc12747b590861ed28c8c28305f9463e3a6875aa21b0054051910d0e091e264058788a31b08c411a918b84020a9a8c4c0f9229d1f4e3dd87d2a30f013414f9185840208ba39cc7390145443e051910f02cd41c6051845d20e21cda8c1c0db05f946068a481cca2ff0bdc153517d818a021c034917ba28e1cba8bcc0f1023d43ae02d90ea84d701dc135477da2ba1df4430517785c20dd28bac74d0ecd1e1e4218786a2e71ad419951718f12202c399516f81b60a8417e516d90ba1f02387c70f0fd945ae0268194a2d31e2400a880b0e1909561628254a2cf1aac8b2c6c110b621bc436477d90921df413351638f4a4586424877ca1df028c8778068a2bf119c26090d68e331c643fb50eb858a43aa8aec68f0d55456e43e87fd90de1ff28acc4fd0959217642f885ca2af1cfc05147f190de1fc28aac12f06251c5638a86c090f321ec43c90d2a2a7111c060515188a614ca8a7c059037a04aa3c0c8670f01450e3499142a29b0da4176514b819e44aa3bbc8570eed45263b3914790ae1c8a878c26321e14516070856103dd450e1889141a1a21aaa878c03b00cd1cb6434872ca0bf43c4174471d8ce21b0482f884a8dab1c7436a513f80ee07e489a826d0eea1e0e4348782a25f44bc3bb512783ce0e2a3b9c0c9051a0ba2389c7d30e1f028c38987408e071dcc3bd87030e1e1c7c3e89126a27b1cec051470981461cdc39d87030e121c7c3e69127a24e01aa89dc38f01460f3c39d913990ae1f3289bc77b10161f4289ac1f9049944ce0338003023d44c60408441018144b689680a28e9b215c3a6512f90ae1cea896c73d2116047a895c0a30e761c243a68124a253028c39f82eb0f3b1c3c3ce5127800e0f3a892c8670e91448e01e80cd026a4486033911f814643be877871ea23b0b4488dc05b04a94466421875ca1f343e43b9511790ce1dca3acc8690eb1445643387c8a227028c39d91118e121f341e6510f8eb244364348738a2171c0c884c763039d441e05482fca20b03c4881c0a30e764406384874d024143fe07c812a8e9f1d3c4218778a1fb047c03390fb8e9243e6433871e8e8b21a43a250f78e1e1dea87ac87d106b21bc41a42398ef6028c387873e846308c400e8238a1e707e412550f181461e5c877c8670e6d43b602d82d121d707fc12a50e980b60b440ff8256a1cf1a3c86786d2a1cb140429f50e3803e4386019822ea1bf1a5486ec6d30e3b21e438e886b90d61b0286dc3c9095d413e347904e8f631bbc31a86e48e371c6c3d850d98412082c34350d789021ab63fb86ad0e331c6443150cf90f21c7486750d58d221aa2869c68f217d434642d87a190de1e8238bc85d0e2e1f041b650cf90b21aa2866c2d906d9432e8408034a19308040268232a18f1a5c36a50c583920dba861c7bd0f5321ec3d450c18a7e1fc44378810a17f1ae436a47a38f460dbc38b87c0a17b21e443d879ea1770c4c841c6c121061e8a85cc301216f090c18f484f909e19c23f9c85f0fe542d634e86e4a1671fbc3fdc87b0ff542c63fd887b10b142be06f82fca15b079c2b850ab8e2e1eb419050a9867e0d041858280a14f217c3d150a58712428e17d82f30181166601780310b3142861658280a13f14fc42e885f1025427634b834b063d426e00d8031077d426610182010685425e19f834300fe08041668280a12b128c24d810889630e7c2585093810211241cf840ca1230acc17583550f2e1ece43387b2a11f017435283dca11b1f3c845c8430e9d17361ee85c30b9a1a1a844c0b3017200d2843c5a9210b1b04410908390be21c2840c203040a1a1a83fc6b520fb055c267507b88a6030283cc67b0d0212b283bc6a3181d41d60a984ce900b219c40250738d121a7435b507190ce1f92258c08108921012255c4b10cfa12aa2b2c5650aba1b222a9c5530a921b22833c0810732419a837c44320db01741cb83dca0d706d42aa9069888a14ca833c44108094196360836d10da21bc3df471590e21c5c3d1886d0e2a216c823415d893a12240ae50638d7a0fe430684d720c31b043fd905f90f621aa82ec6bd0c1a0fe42f9505b8d56168c82cc85b103f21bc40f50578d7a185482ac2930d821e4c4248872a0a71af41fc84dca0a3175c12e504f8d561b4c42c904d90f621e2825c4c30d5d412634986aca08f1ab480bc6630621403e80b900f0b6e3e2a12ec20705960972822c24304cd) (ReplayFast.packedGroup 6 0x1b7c19f52b18ffe4abe42e86a8a55b111423080c0a55301e403b86170c5e4aa2955c5770be94aa62f9897ea54f1bfc36452a588ce1372951c7d1227243dc89e800b04994a8603c8439102d4a7e03d80d9018148d60e69235010d4a760288234a5370f3c94cd1c500d5471e0da80e1238d4a5e3458234a52b163c300529389f6065a948c03f07c60f3c947d1c500d14a367e38fcd07da3f0a7e3c3e307d23f1a933c04524cd4a2e293856f88da13b22b4c56f0d8a15a2944c36b250f067c8c0528583520c6c08f5283856e07e4878871f0f0209c2940c5af078949fe23684f70a2a13b293ec12b0926058a8d3c2b703f2469a8f4c189240d40f60d8837d03dd40c62cb91e8a05f40c4218843b205d40c681e842f206149ee28f856687430e8c1d08686a4f301dc15c910ea2f343e4126474f863645e43a7824a9fb720242884e879d0e3f6a1c1c3830d9149de0c58658a4eb110c1ee52738c721b8a938c2c701be0df417e526f88ce135a936d099046949ae0f9919521f2092a934d1e70525499e10b8112a4cb1bf41c352638862205a930c059037a030292fc55503dd497635186f10a3e1b9a92dc3ef00d2496639487ed08b9495e0df812aa4ab19543644e9b8cae3a6a327c64f0d91494e861836ca4a3056c265832aa49f190c371524d8c5e18128eac05923a9492e2ba85a6a49302fc231524781be49162b28462a48713440b5524182ae158491fc6b5099d48f61ad80c08cb31964364523b858e07048e4507b838241ea91cc38f079948de31880c0a46b1cb43b2507b85aa41ea919c039018a469a918c1c5031d48be18887a10f7e0db2916c53d039d48ae0909229a1161c2a913c44308c548962f08230a3bb477438f5223872e0efa910c033078146de40b87410e3e1f4c8db521f85c2073290ec7250ed2073a90dc3ef00dd46de8db806aa43314e40e79175a2ea048290bd099045d442640b9108a42b04848c7d18f02d5484e8b88086a4230094117520f8316483632986c8a417062c364520983160dfe1bf86c8a40f158c36451b1819e0abc14291b0a40b20643cf520386f20ca2900c6a30dc547fe07c812aa3fb068c0788120a3f71f1436051f98082021a8fbc6e105aa0d9a8fad0850b4d1ace1bd86b2a3e71fec26b51dda24a219a8ecc0dd0119472e1cb83c2a36307d401e826d2356019a8d3c08722e209b28cec79705d1466e360917d8f8a0dba1cec39d07361a1a8b4c1a7102d1ace359832a8db70b5436d8366a0e71bb4839513f8de21a8c28f86e2a26f215440a853ea2670384231512f8fc621523bac77522471cb404350fd8ef2422c09250e7a26e0f3a863c039010d1b5635c86d48b9b01742e6504f80ee45a2389c4350e2521ee0ce91228ebb0ae43ae4877886243f243ac2b3225d21ce15e91b090e301cc8be486f8d72413a436c19d23b921a602e91ca90cf06748ce485f833a44ca42bc42f234d214e15b913e909f014411748498d72439a423c6b9218d17de35d85f68be71aec2f945f58d7617d22f8c6bb0be117be35d85ee89bf1af426f44db8d7a136a26bc6bd09ad059e03a816684db01dc136416b80ea05aa043c073010d09c603b827087f701e41fd46d18d721b4226ec6bd09b9136635e84d88da71ae436946d78d721b5a137c07704dd05a603a8168908b052c8ec484390be213a416c85f10591eb642f87ac9043217c410483b90de214a3efc86f0fbd1e3e437878e8b0f215c2c3470790ae1c1a3a3c8570e8d1a6e433869a8e23219c388481790ce466a380c8670e011f1e433883a8f8b1f1c3e247a78f8e1e9a3cac7c70f291dfe3e3877e8eab1f1c3aa4815902e2052401c81710051fde40b87f68fc7205c3f147d9902e1f6241cc849107120be424882e8fc321243f047d790921f5a411c8491045206643d8818906721ec419482990f620a23ddc7bb108d20363dd880c8fdb1eec3f6480b901621123b8c80b0ee1202642188088ed3210c3b4470590d21c123b7c8690edd1b0643b86c090ab21d4360485390da1b02428c8730d81212e43886c08d37215434d467190a619c240dc8510ce1206642586708b0f206c2c347119032161a00ac71100291c3638680148e171c2c00a47078e0e0052382c70500291c063808014a30303348c051f18336033c09d8263007646028e6c19b2399095602d8254a14301fc850440581021012046c07b0119414602d9050880f0204203440b8102102a12cc05b04b1095e02d825684b7016c12d428180fe0a021eec05d07b904ae02c812a8b631a2c2d846b78d121ada8f7c1472311097602d825ca3db1bc436451eb80b206c40a5812aa303460403350ff836201640a290fea39b01d48e651e98b2a00d2391c72310ae1e6c17651e78f4a1e4e4248792a1e3033c87851e58c921b228f1c2b301a60dac173475d80ee06943ae81668f9b034c3e65179834a0c6c8bc475d8eba09c28f0c53323bf11b427947878c5e1bbc374475d8f0e1d723dbc80b0f6d3a1e7be831b1d0d1f6e3dd87da8eaf219c3ab404380e603241468043010d4776074812f023d476e03e81bb2391476602d81b10255475e02d85cb04ad47560d880c08e7b07fc11a40a381461cf442188090a19474e1678646a3a3111432d51cf8e7a028a8e6c0eb02cd472e07184430181472607191c7888a03023e6c36b03991cee051873b10ae)) (q (ReplayFast.packedGroup 6 0x16d419087ab109a03dc382838d07b919c66ab8d4c872b00ec13190f103f21c7c3c09117226a1a64190871b04e201dc2f286bb0afa424c6bb85eb1c7219c407583950e0135de74e84790ce135360a5868502ae19fc25681b306f247dc0678d4c985306cc1bc91f70d060cd46144d4d86160c3419b833505b219fc3428157029612bc02e84ad089e05440968683036630a405882ad05a20d8c6a68dfb006e35dc7388e311ca603ac6fc90f10a661c7c268875702d137e673785350aaa39b41f7843324b2388a6bbc6850cfe12b42578dfb025a37e46bb4dfb80ba113c01a839f1bed35de33f8685095e12b42278683006e01346fd8785228e389c6bb85551c45389e3018d629c4743c40348e5f07de39826fdc2711b8e07e47234df98cfe1a1425784ad089e17946b18df783c235da6ebc7050e4135de0c591e09ac7113c1cf84069a9b35646a78d4d21e207e438f878104e217942f58d55212613840ca4c2986f206cc0e28347253e03046ac8c291a9e02043048d550bd624a415388e30c2a466a6abc68502ae19fc0a584ad09fa12bc0a8812d06f206cc05280ab0186038406c80df06ce1b2c29486e1066a0cdc186830b1bee358c6eb8d2b1a9e355c6ac82af1aee10cc38f87c70c4e17942f590931aa9375e1e4805d1b0201046eb8e6d1d3e0abc1438871010e0fb43958e930f020e5c6ff803500aa393a6ebc04100ba371473783ef083a21c4734828d072e43bc7244dc5850e010476a8dc3a2461c826c0cdc51b6e370c1f782af050e00e4034871f0f0209ac0fc911b1b69358e6b18ebd00e636046fc8dd51c560abc14381a301e20484881874b08721e0c98e8e229b0301cc6eb8dcf1bf6068c07882b51b01375e03982af050e389c6eb83ef007201a4393879d221e446c6e64e27834603c409091030e9610cc21687831c4e4c7613785e521253af669a8d491a5a350c03b82af034603c46c0c4332205358e0748ebd1ac636046bd8d5d056a10cc03a81a32205358e0748d630346048484587251aef00ec8788ed5223635da6b1c2af1ac6359401d8ed508661c7c3e38627235717942f590931ac13af67e8931d1de63b2475e82b5050e07e487891ab04d53af688d8ebc9fa301040748ed50e3e1c9c892879d024202740d1910f22363f42887c26305d2104c14384b11d8d3f4620984b11d753b56878806900ce0fbc1f5826522363ce47c88e7580aa16bc11a4df79bee39d47ea8e7d1f463f4476b8433057603a403b81a3221d39d601d8ed507de01a438f87571cea3b0c73380eb0346059a76ace7b1daa4c76074931b834644043ad81669ceb01743c08e031d020aec6a88dff1cf639d4725839721df015401a4e038f8e44943c080e90242027404f81a31db6380c138862b03f216cc12b8eb49c0717942f590931da537fe0fa828904d537de7008db91bfe34dc7018df71ba20fbc039803908660aec0d190ee9ceb354420e8e749b8f0abc0fa828504d9250622489409b8b37146e3848f1b7d255e4ab853ea633197c368531781b6023298ad0a70f814c4e1218f76a62315d42d1530f90522072986c4cd09f615aa4c1c6f90d91259e16683668fbb0c9c35b47878f0e260c37a87dc92830e7c1ee47dd9282259c3ee52bf904220da3eec787257e260a1e3c7dd084d0ef61de801f078d4c2e34486f50d914c260278399077d4c1e18087a706214c163fb8854a57f1a243644967a57e13ec4b352bfa57e01e403988010fc2116c1d78422a5bf1f8421352bd8a02150295ac85b25b11e1e3c3885b25bd25ce30592b48f0f1e1c95e861112e5261e03a807925491e1e3c389870d7220ea977c7f1103e1684335847ea59b0edc21352bda5be216c3fe92bd12ce4b3497752bda57a0ebc4a0530382ee065295ed2df10b61f7c03c8073257a108a980c60f0be721ac41985f2a5ff0c041a58320a5fb0ebc3f9847ea5f7214497cc8390be94b7e96f84bd12814bde3ff92f590ba1aaa979c27906854bc625a8566a5df1a2c976c6fb0d914bae2c48600a5d30d1c19f52e789fa4b5a3eec8330fb94abe28084da90274abc40952e580ea01e4952846725c71ffc3f98480a5c311b496bc4f925ad4b7e3c3898725b31a3c35452a990b61aa24bfc6fd0d91255e40888130fe2217424086610d511e1e377878691bf11b427747878f0e25fc46f896725b2255c27b851925524b7a3c3c8df12ce4b644ab84f70a324b6c3c3862f09de1b8c33d83390c054b6646f89670a3e4b62885c2f122154b6696c88011072480403b86170c5e41744bf52df8dc619cc36452a9a5b2200441c92a90c1625cc96ec68b0d914b6e33b86c8a5b3237c4b380750a3e4b64232867d0dc618bc4bf92db20a6255a96dc46d25b301d403c92a512ae237c4b3851f259a4b5e0bb84eea5ab18ec31c80c103b211842b652d38c760302968c6a9259f45b41b741d983ca076406052cd80ea01e427b92d0a57f01d403c84f925a1237e9678973257e183430a897f11be162496652d1a54a255a967c611257d4b3631792c584f2180a95fd2bf258a255c364867702ee14a427752cb82aa0642964c6c10cba1aa2963c5290dcd4b1635e807500f24b0e83092a4a58309e419e52bf80ea01e403984f912ae4a9440087e1084a4af622d8940a5771f8440052b98c5e1b9295bc20105014ad603c807725554ace8b286a88dbf) (q (ReplayFast.packedGroup 6 0x4cae3d388650d514ca603d801900fe00ac11a82a8a64f01ec03f82a6a64b168c991c8230f494c861808312a53301ec03e9298a63f1a4c355531d9016455a98dc5770b454a6627d81e703254a0e1fc84d6a48f12ec8d8c467090146ae1fc85f4a34f12048bfc31322e31e9c3fc512380f600a400c807d0232063a887c1df065d43be03d807f055117062e08686a1bf132c855c6f51d5d41ae94b82a8a09f0c9c7574fd190a2208c2d04eef85523bae00c802b04693ba603d807f22fd3b56040807d09eb11b429484f49d9f020403f924c9d97119c28090629d8b1a4c7624ec9a15621fa75fcebf06413b1619086a91d7f1c6c4324ebd90c6412275dc51f0ad53ae628084d89d6b020403e91de9d5f1a7c35b4e9d908621fa74dc2f7071539c6982847e9cdf18bc32d4e6d8d3e132c37c86b69cd70b147274e69809e023272fc6b90c1e186486f420f841a083c3434e5d8d0e083c1a14e5380ee0abc8ab4e4f83fe095a724c1f30e0138e62db83d29c6b01e421b88169c6304e40914e2b8a6e1442713c0db053a0232711c5e50501380e34a86d29bf7037c6fcc1b3018137de06f8dcf836a03026e5cfeb07d640026e4c2c30c020a026e2c36f0f7e1f043d0885d208d21e643c88589b83416435548e380b2238a6dec5770b4d36de6a780c100fa0d0a6c0c413081e34f26a5cd4b066135de1d883f9204135968b290489a971a7c0d98d4a9ac70e4c21a83e91aaf4a3c1e64d4d9a8a04e46954d4b83de31d626386f712530ca435b48e380ba12aa46dc4510dc5150e07080d91a850c9621783e725320f4a18ec31d0cc60c9220cc2b1056a37d2036c37900da0ca21cac05102310a2e0fc808722e209aa07bc5d704ad01b6341867f0d0a055c0a584af03660de425691f7089e01746ab8d4f02a20cdc03680831a960fdc096854308320a2c07b8413007239e474e82c707de358a07bc6830cfe1a1425784ad23ee0fdc07b84131cd503de22b80c50d0a19fc25691f7095e113c17f834701ee0b44104839481ef0a1c15780c50072236c6e48db504c603da46dc0c50072370c711439588ae1a1433f84ad095e0f2427e8dc51b010a2e6ab806d0a8606cc1bc868502ae19fc0a584ad23ee12bc227805d1a9e1a0c0a883370106352c1fb860909fa0e541b380c10a3e0a2c16c82a712520a1c46d88e308ce418a494c44f08c639b2145c1b31aae1a140ab867f029612b4257854300ba113c6a7828b1cce195c736428b8366355c1bc868502ae19fc0a584ad095e0cdc03681510106352c2a183950616017422780c123ee353c34183f70c120bfc0e2834705160c743d687c1125231d42f58e7904aa397263ace8104aa3992494c37312510a2e1bc8347051619fc34284af095a113c63a8e9b1cf131d633c85eb1d02491c751428b818a00e48d3895b12520a2c35e9064872b1a0c0d9837923ee113c02e8d4f07ee052c0a8815705fe0d1c15682d1058e0e5473d836320d50e560968d4d18ea370473583951cb935367388dc9072a399263ac439018a00e4227812d03c214cc3658c750e5e1cac8a387c700ce098c6a88e5298eb031401c844f010e0a1c6a68e6c883319fc3428157029612bc2568151066e020c6a58419029606cc1bc868502ae19fc256833723ee1a0c257844f00ba353c0a880831a960fdc2098e348a8701b433f868502ae052c25784ad1aae05440968543082630a406280390d0606cc1bc91f7089e01746a783370106352c1fb8dd31d8e3bbc77583ef00d21c7c393879d18ea0d9c365830b1fa2380c6b1c2fd050621c263acec70576031416882c71d76443c7694543825a055c0a886850cfe052c25684af1aae01b461483370106352c20cc1b306f247dc227805d1a9e1a0c1fb860909fa07140f0853306c603042318ee91d923bcc63a85eb12d6150c20c8d5f902a21526a6c55508c519c6068842d220501b60368d4d0ce1356e06891949aa317ac3134d4f80fe0b340604d4d825a30a6078931a87ef180c849406d8ce20de434281570cfe052c2568d57095e0544185911d066a06cc19b91f700ba113c096806d1a9630a416c82c707ed352e27c819480db0c2c186833503660cdc02e844f025a01ec94f82c706c635346fd8037009e01b4227812d1bee358c2f28d4f1a9637326a7c2631aa24a0c6a78ec49aa3373c8d88dca9a9f4a0c6a7406d80ba113c94f82ad1d863ad46e88ed71d9e3abc03b81f901d20fb4130806d0e3e1e043808271072217946b18ed29a9f11f47654d4b9d7e11f475c4c299aba357c6968d651ab646ac94143f7836647dc34182ff068e0d9c0608529066a0cdc040860907ee1ace07480f11a590fde040931b1aba35946b082bb07ed19c60d983790d0a055c33f814b095a47dc6ab84af00ba113c0a8868305fe0d1c3388c290d6635646a882c706ce03042948335066e02046a78d4b0c12355415d80eb07ef17ac4ad892912060fdc827922e9a9b013433c86850cfe420403d81b3061a37ea359c18b0cf21acc3644c29836636e469582c7253d19c634281570cfe052c2568d57095e01742278151025a0b6461480b1055a0b4416686711b6a34ac6db8263019e06cc1bc91f71b920174227867f0cf20bfc342834702fa36bc07b8037007a00fc6d98dbd21020e5c620c30d006903de033872100ee07e462080670e3e445c89a85b30d32) (ReplayFast.packedGroup 6 0x2e4053805b0b6e118c7cc53e7896e116c0a8805d00b640cc7cb865727ce3f329ebc45b02a24f5c25b805d1c3a195c6fe805b1bde4f9e13188cb213e1aba9ebc45b07d20f8c9d68e1700b637c40a8939d1bce09849eb53e3804e005c34583c3188d4f86697819d1a55131601c91208913116c05c80a70912118c705448989124f840a984c4a7c3116c05c80a7096e4f82262c151099d12260a88059091204b426284cf27c54f9674181351e154f8e74581351e21122622d81510172029c02c848902c222ac26193e188c640029efcff327b30f8c7f44489896a116c02d8059004e005c9ea83e327b233ac8018f7f1d123c3c7f48491091203340ce83c3273a16ac7a78687232a1c7c8928867024603c418d8ee1066e3f729ecc3e300b64f6432b93af273a4f767bc93db84c63ed29d7d3a9275d4f6622d815127af255c46553d580ba4eb47f94fa79f4e0a1c7db539d8b5e4e72773d00d10e63b9a9e9c68f0da14f3e37786c8a79b0de40f753cb82aa133a9e4c6af0c1e4592882c1a322094ee60138017077d4e9e42d93418f420c42948c2210c2616a2917c0b5014e04b40f78efea40b1ad405a80a70046005c26581ef113e046477f48938026001494d415191261ad40a848c58c264d02449c15109962314449805d004e005c44b83e707d617841e18fe4a09f01747b8c3e707d6385277fc0591bb523164498eff0bc2054435a8027002e0f0c7b8890d118a22fa7b8c05d1e670f9c1f58fe49dff054435a805b025a016401180171cae04c408c8dea91871c7c88a83cc912b043c243415182a2224c44a85e1118622fc02e8027002e0ecc1e183e7203522de8ca871f0492205a44ac05d00b6005c012889507ce3e5c2f08261046a3d8244ac5e100b6005c0128235112a3ce4477821b1271054645b81510df2413c9e748a3860248ba0a8c8a302a1231612185df127d0546449805d00b6009c00b83ef118a3dec19489350a7a3bfc0a88def08fa3e342f083c2918b10bc06883ef00ba016448693cb0d3e12bc23684650bc223bc02d8027002e009411a89390786231410d8f331e6b0e3c948496180ba016c452cf3504ca3dc2449d3b9114a25844494f7380ba01642574e2980b63cdc1328f7292c31a7c02e8059095e1a7c9d888b7114617842ef8e29122225844b24e298d3e4ec445b85df1146178425b890d127e25862948465002e009411a805b004e005c1e188c5096e23e44b0821b07663cca462c69911de24e44978301043615d435e9205062122de46084b7117d228e44a85df096e38a244ac5df274d224e44a812d114a4ee444988a291674c8c18848a380b6005c01285e1046a228c7cc8f390cae192c01e88b31eea3e7c13280cf056a4f4403348a3802e00942f082350bbe22dc1308f6304c6228a45bc05d116e231412493c90c96195c9e68fcd002e009411a805d019e4f347b088b3232a4f468c982e8a79b22fc013801707c616dc1e1902ca79302d402e80591d3e40cc18d85b7202247dc82053b1817202d402e8059279214ca451c017004a195c2f082351e89225644983292761224e9d893b900b601640118017064e22549e68e610bc2224c09881191be5224e449888f00b6005c01282351146086c79c53cd8046005c08c93cd00b6016409c813f1b6922569d88327112a4f3e9e593cd913e12dc44b53cb897e12ec49a4e299222090c4b24895a7620c9c9dc80590046005c9d68e9f023238a409885df112922969dc88e2912b223c4528894a79311b42574eaf8df23aba6edcddb026a04ec6dd4ddb9bb604c471e50fda1fa09429e3c023002e04629e2c6f927654f0e0988e88a7830d2c42393bf86da4ef63e28884a77713e40bb8190a7731ad49d848a5848622929dbc29b05f94ed61ae8388a76713e436453b180ba016c0138017004a17841e18235275a3fcc7bf8fe91e9e0f8c13088bea75f016c7b782651e614eb605c93ab814e118a9d4c26304c23cf29d3c90d048624fa9d2c2392747004c1ea53a180ba09847a5539f84c63eda9cec017004a08d2272c4e508094e6e2f58270a7331c943e783e723714e5e15882388e071c0c126539583e64e4e15f824ca72342241ee538f88a20f729c6c5d11c9d49ce3779272a71702f4056814d03dd4e261cc8404a70f0ad4064913ca70b436488d538389a605aa9c0c1ab22ad4dfe23783a70d0d4df627484b0a6f70adc1284125835204929bcc1a301e204bc90a537784da1e2c3dd8624a63b4c7431253758d0e4dce22685f9074e101a9b8c851107217ba47ec839100122ce45988c3042e23f2459c221043222ca9b7c05b04ae00ac060536d90b6207c2d0536b8c6a1a8437153698c2a10829b1c61126c54d9e2bb85a0a34f198433191a6a6cb13ec2b65363876216829b0c1b31a9d4d7e2f790f50da14d761d992ee88f719ac23d85a6a6b715d430885a108421f8c412535990a21f8421453578a02135a14cc61304320b8414c535586960dba9a9cfef07c63fe29a8cf7907c63dea9a7cf6d1efa17ac7c2534d90964d2e8538310a69320ec3338480a2f345e403553478d3215f438e5345868e1ec635087b0a687104c7f45341843216a299fc08100fa4cf627c84f0a67700ac88d53399abe150299bc4c71d5d206e40d93358fee11fa999c07b0052006403e811903294cc61db847ea65f185c369532d8626)))) (q (q (ReplayFast.packedGroup 6 0x4e84953916e911b0a2c22d83ef07d601740138017111a0ddc1df83290656406c2669204911b089414583eb0aa63b9c75080e9033a04ec066805d004e005c3268655077e1224806901f0d920af418d843309f644b422d888c9dcf017402d8027002e0efc7c64ea180ba01646d0c027002e0efc748428b8aa6089402d805d1f2a193481b82bf00b2017474a805b1f2a04ec066803b002e009472d91951ebe08bc14182a1053636841458fb09cb703a48ee4c59a3ba43c244fc083031d15662a982250276042c02e80591fe6056422d889e8aa715640ce805900ba068474c8c590aa64eb22acc0b9014e156423149619f9201744b08dbf84c23d022acc2250ab21d9c8a3813b00ba016c02c8dbf1cb637be07491009b7f04ec06691951b7e377e27d92ec9b7f017400b8025252e32522afc0172421156629a8225027603340e7448380ee07e43824225a7b6017402d93e3044a3dec7508dee844b120c01f93e327b6089402e8ee723d215642b0855f1bbe06846df8dfd99ca1b226dfc0cd0a6a017402c8ea11b7e195c6fe82631c29377e02e8ddf1d423c328f4c0b927563b9e24183eb27c64f6c02e8ff31d42387274bc31b10bd385609a8e9689074f8c9dc93db044a01747f28e151a0a4ffc773848323d23c72241c05d1fca40642188e1502aa0164748813509053b9e02e9019086203440aa80591d223b9c78f853b026a227a773c05d00b63e3402c8e91016a029c0f7837902f63b9a9ffc05d27724f8c7f293db1c2a055491f93b927c6017402c8e9127b6158478e813508ae3f9470a8155096a0fc435a87d711564ff643086ae890706ac25a8535098e22ac357885b0fe2120c2358467024214344068752a7f7119434353e387ce0f8c9dc93db0172029c02e93e3278e0554264846327bd4f8e9f18e17275a4fe632985590d914fde3e2836ca7eb203428653f380ba0164340867b09654fc62b093aca7df1a149f6c67f09654fae1d787198e3211fa9edc22527ab13f447153cb8d564344189528d819e098c158926b902e440c38f800300cd230646083e907ce4002460cff507de3fca2a7cd1507da3412244cd1107d63412112c8c10a9e08941f383e307d212249dc902b0a924092244c2251182153c244503983f208e274bd21d00cd38663098de584420c5c3ead3230b5112261f183e925da23e468542258a9e0174112848907da0fbc9dc90188913017481983eb2772406a18cc2b7226908962a7805900ba40e474b88c11c3215547918135019a016c7cb8489044a406c01f831900ce098c32b928c8633016402e8e970aaa3c8c0ce8135019a4872112c54f00b2017481c8e971182379470c85551e4604d4066805b1f2e115c01283ab27de0fc47b087d5007a09840f99195103e1e84390876f0cae3f3442f831926420a3c112504f84c249aa81cc3ed1182153c70c8027002e0efc2a4805d1a0a48327e4c2d904c6258270cc05d20720fb49dc901c9bcf21e48ae496584be4e5a47cc027002e1a2c1e1454f918237942a783e307d60eac02e88f90a9a386247cc05d0046005c4b293de8a9f23046f2848900ba009c00b88f90a9a151c2a78fc902aa379c7998fe89f934f1c6f24f1f9e3a0f9c78f48f991f24f1c0aa81531e253f1e81385611e4138667508ff691f30174011801711f23fdc4b2c155023123e647c83e712ca15642af8e189f37195c7e44e199c323fb4750c155278d386601380171bcf4b741e14965819a016c02c90271d423e6c0ce939d27d23d9247cc023002e04b408c48c1891205444b68de71c3212d446089650d221aa442d87a10fe20f8c25a84830cde0c4c47c48c1891237946f38e19004e005c46085db078538861308f4e91830f8c1f3805d00b62304032889f02aa4f7c7bc865727b53866244815112da12f46f383e71c324e7402d8e209c330f8c1f3805b204a3e4432b8df11f8d379e244815112da379402e805b1bce12f470c8f9720360fac81986571be23f3270cc15100ba133c0aa8f3327a9379e2448de5209e115c0a8805d004a4f2c6f38e18a797017402d93cb1ef64e749d088c0a09f12240a8896d1bca12f482793cb27a9413e02d802527de38867cc88c09c3f198c1894e1b90b61e849904de7a7de386c6f34e1980ba016c7cb83ef1f29379e7b083ef1ebd37962448de700ba386470e8e1f00ba413c02d8def273a386c6f24e1f9bce017470c8e1d07de387c068904f1c4201646df805b1bde12242a88ddf033a04d49ce8de527d348748ca4e1980ba379c7108e1900ba1524624920c9c3312246f3805d00b637bc32b8df11bf9379e2448e19275a379a6f8c2631181379e1f183e71c2e37c49ce8de69be3016c6f88e1b84c2230270cc3e307d20f9c01380171c320efc70d4e19804e005c70c83bf1c2d386601380170a9a0efc70c41fd83fa07ec40c53e78d52206442c44898a6a12229ebc7cf2272422c89e80090241255e2bb860b0b45232e340867b095d12269eb88cb02a24f2c24448cb88b64f9c1f4895711950c660f982b1007a033409a885f00ce0c6438f87210626445c3b78229049a15d42d04981857a1dea465d3e707d20f8c9eb845b02a2016c01293eb13024fa49f688cb27df16bc94e53eda04a192c81653eb80b600942ed929d1197232c7ccd3eb04c209947cc86571ee94fae79c8f6304c6195c7a253e987d2) (q (ReplayFast.packedGroup 6 0x1ae49bdc68f256545968b286aea6db1a3c3498af8a6d74b649add04915f117ce35d85f2a66f06dc259530d896e12e458a53018d721aec59f528180aa4a0293ec1bf24f948660d09218a4f3069493c4f0381a23c0a720c44d1c814bb60689398a52f01cc9c3524587624d6a8e0c0cd238138ae2188e2a864b0344192474f857a1d3a389c0d10e2540f606f903ca483069c9c1523f83c24c3271cc43d1c7137ee1638dfa9d771bc475d5235857209aa43bc0d510ed21d6069887490e300e4438456f89f215ba773c0551dcd38a60dd8e289d371bf474d4dbd8c1636f207bc2d301ed48461a58846a3ef07048fb48878b8a221a902c6f7266d47a6377936a9cdb0c9c73650b58dda42d28b6d16d011a007400f8281017e101a8f1c5b70e05477633584dca37705dc8bac4ef0d0a0d0a8b6c0ab015a0a040198406a26b114c16780c0a1f70ce41c450f18d722142867c6b90d7a257a850c67f0679425e1108296a06f079c9b2503383fe446a810c6bb2601406e10c861326214066162825aa01b00bc00d82349f9346ec000800d1aad3f1e0ff82589f6300341e64fa5a1f601a26a5c3791a953e6e09d803b2511224e14291e28e07224c3814f9388a6070437085329e4307e49bd4f1f8de21b9a78ec0e301be15a2784c3430536425a6dfc0391b7d3c0e1f7853d08b93bfe0f982bd04953bf61db8acc9dcf0a6c752c5af1d43080411945938b2600d270ac68f1c293a7e37e865a9cc317249c74e418bfa101a6e1c207214136fe0628dc300cd229645282631b7d38a622584e90a6523e6080914e9157037c6ef81ee9137007c08c488f837a0d9a446c2790545221e33d86750d02436416282568aa718442d0428b8d2215d49b686aa848b0c0438e42258aea1aac42d881f109a1afc2d041fd8b6e4e4a012c0b9014e0164145802503fa0fa41f38e9f08c601640fe805b004a0a2c11283e91cc20f9c74f86571cfa098c08593d51d4a15540ad8e410276223a0fec245004a0a2c05c80a7004e005c23183bf03f915461418086848b0094145824507c64fe402c88f918ad09161458025277207f602c83e307ce3a4a012c28b00ba07f49dc83e307ce154c01282451e3e15447e381ab1155091601281fd05160f8c1f393b90aa6226c02d8f8f044a04c40ce888d11563f14813854724a900960fe80250d6a0914267455383fa4fc412281fd004a48fc12282250262221c14583e3277207f402d85350a9a38a40ce80cd11563e4c4468552915714d4112813105160f8c12281fd096a03a421d83730ea6131c40688ab0a1a1c143574e2980b63c8477e81ab0876195c9468f089c47119c23f470590b6119c3824e15a19e1b424b2c1f312c937f638b86ae9be343dc1264d5f9abe15126d0c6770ce612ca490c19d1241360e11785b098b31bbc371496d839e067407491749163031c91a47498a9a118a2a9c19d01d21d241b98f9a848b09140fe84c92759091614583e707c6089401d81fd004a055c096805b113609142a980cd11623e3c72d806724aa4e7471448b1819a0f8c1f3889b111a25b472d9195116125b61f183e7113603a49ce925518b23f12458d2551e85154e1f1805d27723c7a122c28b004a07f41f18157025a017401380170aa64ee412247058fe211fa122c28b07c60f9c02d8f8f033a0334112803b01d202e401384f9080a408403c84350726219c881874b0ea61c143e9824507a9226e47c8d0883fb0a2c1f383e907c625b46c1822502620a2c1f1803b07d203a4085805b00b236840ad888727aa37c428f85151162226c23386b908fe1fbc3fd84d709b210d41c981a302421d2c3a987590e0a1f4c1ea869503fa47347814df185160fa41f193b9205536866d08d8385160fa41f183e7275a25b69dc90249243034c881491182fe1b22012c225004a04c4488828b00b20fa47454911844a042c0128eff051601641f393f12785009601280cd019e031414583e707c624447dd8fb51b06385478349118cae0a2c1f3805d27724f7a3b8c771044d009614583e700ba016c012892127be3dfc8ca891092430894012828b07c6016c4908f7921e2195c7da4921844a00ec01280670cae4e749d74911a73a3d3a012d3b9004923060ce856381d20482244c1a1039d0dce0d58120804b0a2c1f1805b1ef20f9c7f487270f3a1c7c3e39117016e0174012864b0cae4d4c7da843d0b6e0ad413182e9226a18941418e231f490a2e244805d051623041b985630ab637f21b9c48900ba0a2c02c8e8511824fc47f984b500b63dec0a8845b12da37c41b9831b12210dce02e8fb7038a3f641be892106e645b43574df180ba122414588c127e23fcc22d805b1be23dea460c05d09120a2c4608da1275912269dc84889c2b23e4907454f8356047a244c28b00ba153c4b0907f00ba0a2c2a789610912156c9034da18aaa238a2a7c05d1b4249042a74da18172029c922496192c20fbc1f6901892c3406c1f590328ab306a44c0428b851601749dc83af1e39154e1df8f1e8517017402c8553051615640ce8e9507d636822acc2250276017402d80590ab23e5474a8fcb111b03a462c4559844a04ec066803b00ba016c1f5845b039e1d9c8a3806712c21564878939d1f19156602e939d1f850a2e06682250076017408580b700b60164145845b111a33947bd8e850ab2067470a84fb2526) (ReplayFast.packedGroup 6 0x5074a5d84670d76387ca66860b0aee4dc49c3886b04d21fec26b92a50d9a0594a634e1f88ce1aec34792f728a2182c2bb8e1f10964e0c38e847d1042532aa28cacd0c1e51449c154bb87e652ec564944b299952ee35d868f2976182c2bb8e1f10964e0c23c8821108611f4a65c30f1b7952ee5618be10c1e52c625c9382a83b52c4a5d86bb2996507459554cb88ce52ec35d868f25ee2c942bb92fb10d61c7413487fb05fe532aa58d4bb0d762c64a3e8b208ebf0fcca5894d70d761d7c60c8ae70c165376110884b214e52645c1475f88ce1aeca6e860b26e24e1c70f884b10d60aec086885d0ff6135c952843f034e059c3af880b293e18a2a6ec6bb15ba301430784b929b74acc3498b76a9af1aec5f48bfd17e22b2c25c860b04421c52a58c6bb297652c45a054c7a98e1c72a6acb1b292a2a2aa60cc19292a2b9a97cd4c1152d20f6970883d0dfa0bdc850d47b081120f6970883d25f24282a69c34705fe0cf297cc28307e64ac430692f91bfe300a97cc60d050637fc7658beea5631834a1550a1907a4b8484983f30812102c30680bf074a4ac45998b2108ce4be4a69826921414ac69588b251632119ca699399897a2c32958c4b9256215dc82cc3b720b14ac625c868f25622c6a41ed2e129aa1aec1f98409085620f460c860d109620849cc8956907b20f4306948d180920f641e94d6a9b3043c8d3483d8506182c25c86bb270e212c9b890a710ba0aec86a8629107a1e0c13581f5208d535e25c86bb17e2119c3068e71075e2f52a6ad2e107e62cd45918b41165a119c25c94d38c160edc23f87f510461f8441c8957084e4aac109808304d20aa2a41d4830811532613494c8a9a305941a054cf9592504c56954cd8d76300c56d8bef0c1e5072a25c22128cd387e35d8e1ea82b4e1ca0a8c128be74e1c35d860d28962eac5f785f308ce418c3679064a99751241a154c982ca531e17f8342a98b523c58e9413164d484e8bf84869bff0edc35d937110a24e1c30e88230fc2255c2138421044637fc0659212a987086c50e54958d765252a60c6bb292a2cd2a5fc5750d22416aa5ec3010d322062a5dc60b0c1e2a3aa5cd323062d52de147836ca96b4c2c60a54b39066523a9d3d3a720914b6e0bb92daa9632be45968693286952be2ef8a729c3f182c70f54ad838a0dd2a55c4bd270552a625e9048a94f186459354a58d3a1b8aa51c82326cd528630b85eea93f1a44355549d88ae185c32d549b844252661808310a92f11f46de5495876e183442a884b270e1f8c41084270512255a8ddc4f92375524e4288839291d520e0569482a923088418b4d838066007c6c1548f8afa18642f7548d876e522e2bb86bb1fa1522607182fca5b74b6c2775307a60e1b02a43c6110c2a2b62a42c22112ad520e37a80bf05fa51ea6c1c3a70732360aa40c3bf0b6151fe012890ca733086c5425337a8fe0c528d3d1a72731428625a933709520d9c850547f8cde121282cc55320b24b6295ad2ef256951f63479434a8f71104226865aa8f3086c988524588b64912a3bc441080d51d61db828b8c220a2a9c9d393090950563069414a60b4c142435473873e11242035471945628c451686191c0545f68be8884a8df2d0459c9353162942c685892a4a7db182c41d5337a7da4cdaa36c1af03660d02a35cb6720922ff29f6c1b9037a4fb41a15337867a0d0433f9336a84f119ca135469804a24d2a33c6bb0aee182ca32d0850b454e9e18093a6a6e31aec2bb860b26e1518e1808ec4a8c302f41b3481390261502a2fc6a30d0d5176376939ca8b700944a65459804a251a48ec0251239515e1a58e10928700944a1489b8062226aa2ac30106295136502810f09825132a29c10f0625514625e8bc4a89f043c8af544da34e457a955c60b2555512e9c38c18a8930594952544786663222a22c21b14c5510e34b834b0da551060ea80c0a5f32ccc5a092f9165550fe0708192a87b1a942ec54278d7615f4348884d284d4f6e35d857d0d2a4f6aa1dc7f710494346868915c89bb23f426e51dd90d64bec3fd91dca5634ac4a0953dfa7be21faa1cc4b9097a2f22a1bc127006950d625c92b2a7331aa442d87a10fe24e62a19c66f090150c6109942f875616c2a16d3a70d5d50ae35c93c2a85319fc254542790b61aaaa12cc2117f21ae4a0e52f58d1e4bd441b52f9a5f2504aa11c85b0d5d387e41d884b10b6429c70f86aaa843059419f541fa60a1212a0ed06128254d4e30c9352a8371e7c18854199f763c1c29d8fbea82f0e94018869f025612caa0ac57d25f5504e2339356a5ef119c9ab868f25ed50463519272a81f00d418684710d0d503634e9272a813119ca0492a4a81712d42555409a16611fa9fbd3f70ff1501e977885aa80b11c40845403981614045fc480f8ff6203aa00c01f04694be62bb92f910014ffe17a82aa93071a244c151fb86024d1a1b8d1fb06e14fe602882aaa7b74f6c2fb487990f21aa22fbc57d0c3217da9f8c2010b614f8e356847e9c37386c82452cf8ff21e9c9904e11a59e4122702ce051c221b3c70753df90ba45729edc843106d4f5617b8e9ea78720ec42d915ca5f71aec97d48ef804a23ba9dcc4b709722f4a9d7c4b709722f6a9d5c3b31b794e862439171062d4e7634e86e6a70f1aec3059386a73312049c9c66f06254e1e2bb92faa707))) (q (ReplayFast.packedGroup 6 0x4bf6a21834b277d17d635d886b0ff6214441c8501255e4d5c0b2866b0cc217d436a826925f92fee35c86bd17f552d608581c5032152ce25b94aaa95f085ca4c54ab8d7a52eaa52c6910d262de2a49c6ed2949523e34786931701520e8ae947da0b6216c3369340a06b198c4595027a04e0f8c81a544d90ca4122a25cae50c26305aa22d3232621284e110821b14255096564949b16c950765b28b9b06962ff2a0bc221260d505611094118436286a9f8d3eb0cfe17641208dc305a20d029f5c343067e0b3414050378dfa40da99ac45b0a7d4cc61108a10a5f70d0413492faa5fb0d1c1a052f98d060cf2978c0530781452e0859320a1eb085c53450b181a6259282cc5010ffe21fc9579043a1a6059497450298696419280bc2e120c93ebe853949895732ae41404dc18812102c220844d27aa360a6cec2d90e2f1c5c3554c1d8d76459a451c34b11452b863058dc126cd20f6a4790f5298d1d7e34583708eab0ecc3af4509a66a20921a6c221043628320a1c3a50285011e02392e128221022120d11b0bb1011e9708047047b424c204840b017a0e9434f8143a82e132c2544047847a17cc02340f3821e1202023d2e1008e08f437d883d04822b8423392e1107a1bec1f98c1d167a262427d9365206e159c0e281e1176a12d4501810f09021fbc3fc87fb0f8a1d543d384d706ea0dbc0a183130a1614241a6834b01e6452a60ed2e1107a1bec3478c1d289e20f437d84fb26ca159c0f084b513ee18449c14c1d88ce2cc427d8567096a1aa442d87f126612b8637d8241163e2fb45fc868f09f64d942b381e1096a27a408786a910b61e84a22831684832fec59f8c2126ca0784a26423d808e4b8411e94b304812ae62c693f084830fcc55c8ae1183a2b8c60a8c0b0c26090260ed2f718022b4430994ab17912b8635c8ac717da2fe45f2861328f92ae660b871597f62cfc5728c21181a1af4309822109721c523bec7a7202d1b361db908684834bdca12423da5c2011c1f9828315721b34204840b088251ec1d383990bb60b642d88c1d04260a8414d904317f22f945318bf3177e1df41d7845b047a09047d792331b391b36970804707e62b845f68c170d9a305255cd2e1008e0fcc55c8409081602fc22083a70732176c2d88e4f0caa3074814904388ce410c6058bc928724fac8ae504388ce504c97b93af0ffe4bf45ed502997ca298c5df83af08b63f141318f8e983b2fec6108c1d17ba119ca1c941c95734b8402383f315722b861f98ae12052410c6ff8c0aa0872b8497b8611284940a65fc8dff8c2250aa570cbfb1842303435e846709722b3e30883b71ce12ae63628bed182e52d4366d2f7180117de25b83b308fd011e02386f525c237fc2f085f7107a40dca4145f787e61024205860d017e11042268033003e0e642ef82370502095c36685f70aee512c57083b70aa6207441288330fc6523c2108ab908b62b3a570cad5157e491457045f78c1a410c81485f7295e2b5c5e78bff042e116c2808f648bef119c35d857d0c321a54a4785f7106e21f442194d30da5410e6028bd514f2304c5bb8ecb875e116c1218f8e9bff011c37a868925c21b242f084fb07e6102420580bf017a1104226839927aa177c6ff94c90d7618348148ecb29262ffa814cbe1177640a45f54dffa82a532a366c60d0d9a37fc821881d076e4d9a821c7fb106653126ffcb2516362c3c597850108b6186482146cd965a2cd459d9245162d011e36680470be71a2c6ef437189f61b22023d2e10d9a20f402383710be520f6220840886e31bec1f98409081602fca3d803305020b6437d8dff107a40dc30686bb09f64d9436481c50cf20cf41a383711756512c5584dff8df64d940f394d7298117ce02386cd25c20fcc204840b015a1104018801f011a4be4a6a85f3152a525459945f38df613ec9b281e10ace046425a819525b2059485840478d9a4b84a6f80470df60fcc20480bf017a1104226947b05b24f54141883d1bfe183435d8855299a17ca6ffc60d1bfe2fba41ec6fb0c1a4e0c25a874789f6159a023d4df0d9a4b8437d909307e61024205860d08561104226838d07324f5427d8567096a011c5998b2108ce20f2023c53520b2119c34792d910b61fc43fe85f7090211fc26b92a501d6011c28581670eb61d8489c87470fda0f54089812d06663fcc79980d108b9416637d8b1b0aee13ec9789058a9bf1b3497094dea9c301541e154df8df61024220844d28f64f5416c860d29ae523460c54d78c1a1aec41d87bf10b6535ca468baca9af1abc1ba84b5038a15a2a0ac60d0d76505442a94cd84d2200c952816506ce0d02a65cbf12993182ca4654b39b06102a97ad2f5291d17de2be84670d761ff441a884d254a53242fb54a3897a12e45e654518d224aca366c6cd0d760fcca2892b1294618342ed886b29663022a51d2e10812102c220844d0732176c76594a2a98f186434a86d0a9472fd45e090298c320ebc22d9028a8a31b3435d92e128a2528c5ef8bfd181e18341d784b72977119c73854a3a5c2102c1cc83a70b62084c35d94a3179a183425e8714a9474b8425c86bb08160e9c1cc85b10426183438a5451a5c22c8c5a08b2d08ce12e42ed8b3b162e50761d7871921a94f9e18093e6a6e30edc9774e1f8432416a41ec3b70ebf528c3fa847e8d9b20f497083f30ebe) (q (ReplayFast.packedGroup 6 0x55e41db94b32af72d6455d9417162555e623386bd10aa1f8c1db83f920c652acabbc537084155d65c4861d1751558e1109562aae7043c54c55718976268aab7c45b171155b625b84bb13b91d5625b8754aad71834a4355698ff62072aa2c7fb10665512ab3c3b71c4650ec2d455658d76558e8428956aac312b4257844f0a65408e00e802f2a9d367e1d790252046104c6cf5217a42e4e441cb85b0a5bf4b7c400555f8322064caaec04b0231556e0879212aab3085c9d05557817a118aaaac61709fa524aaa9c46f28bd55462258408a8930fcca24554f823254da9a4cbbf13d2116c0879348aa9b0ebc22d84b721834304711554b8ffe1fcc71155498cde52eaaa3d537248f013c0ca517f821e45fc923554587f2414c26d866b09fa17bc30b9492aa7f54845df87bf1022116c29f84fd28ba0d1ca868a62aa7b13e49855527875e39c2870c05521c20efaa5ac481296a4ce2042c5e10109259e1a18967067d4b2e0ab92caa9d70b849e0427b821e0c5a042c27b010953a641d887d0da153661ae94e8a9a720ec408817709f2357c29f81c509fa064c8ba916d09e153361b390a8a98b1ae435d8c20a69314fc40887f1269109ee0bb84f925c209ec34284f31b0650c6225840684f709ec1a152c9a59254e275ec10f248d2a6618090ba8b0b1304a6c458389fa1b9a1fac6bd1096429ca4c80450602215440182450b0a1af4831884320a6069c2c180eb25e90216042953d261a2a6475e8b1516422cf423383f907e93af60428a992a7a4c34a7b8ebd26b3359457652c989fa47ee35194e49d7b54f4a7b8ebd214b35945754ebd88ce0ebc1fa8e2307f21fdc75e8af4a08f0b0c1c44a99a61a2c345778b2b23f62c624a4c16f02fe429230ec46707f2140e25b83f5875e116c23f842107731f843fa4085810a187436583b9299a53b441d88550d8220443f187f70f4e140c5e08b6517f2257456484b7075e116c73884871abe14fc210846908d604440d083f50a262a644034503a99a1b043d3885510061fdc23385032a2e4ebc25b830120c64d1c27e91e917ad140e23384812956043408883af075a2d6c4a48abd17b6418c829850302ce1d6c54cc707042a52621dcc4b907725314a90885b209212e4a758b5110aa0ebc3fb847f121f198495943b989721af496484670d7a12e4a9094ab10aa1b046b2885b07720ebc1d687f710061e9c4878b59153212048299063021a140c0b3875b208e085438352c9aa8e1a4ca1851fb875e2d7634992c88c3b549c30e939917ce302c8fd9063157313f48f4461daa5e549c36087a710aa200caa284bd2872542c5dc8ab5126e0fe4180869308ce4a9485d831120c61c740758111042a069c2c192f4810b2ae45fd8b5d299a2154360886b0fc61fdc40a87a71066534c5e08b6517f225745648bfd096e0ebc22d83011ce2121c9ac853f084219ac234846b0222021421b85070622085414487070be2187489e54d390aa200ca6984b72a75534e5ef953f17b52d765fd84b916ba534ca62868f2862551e30a860d154150c623383010d52216c3d087f1109a0c44711857328612d7625c8bfb1aca2d749c18b6696bb12e46b294ab075e2d74a948b589573549c55c52c98d5a388a55ccbfb10aa1f8c3fb880325922db45e58c0f12de4e645f38c0b15720c041d7869720c61c741fc8427090a069c2c285830082043497ac16722321c2a964cbfb2592551425e943917720fe497a85db178d551642a87f71aca2d4c5af9543875e388a84fd09f0d5155068309538aa7f0fe4a09553d8c1a1854549553b875e52aaa9cc46709b12ae69cc8be720a6302a13dd3eb003a00cc13d83bf157154de0c8819501b20232a9ac46720a554ce00e8033077d54c61d79408aa431fc441d86bd0cce1aeca90847eaa5f1af435d8be4aa5b0ebc5c2552b8cc239c2a94c3f925ed2fee35d8bfaa5932f345f49523097a52aa331d2c90f4e0c4433486632565531630694c49d73119c75c55278c1a185456855258a022aa2a91c3af1799225e02c922f004a056444b5521875e2efaa8fc52925c1546ea8d9508aa3b12e425e84c113ad4f8e337866327c547eea768b6d18124e648fd8c0aaa3712ec25f8bcaaa330c2c19e551796da12dc5ad551586021a4c18f551387b650f2a88cad3096e2af2a87c69116755436170836ca733119c5f3530da61a2c5425b8b2aa61b4c349cc550b897a2d4aa84c9f5096e277a9abc0af26ad541e0128896804301f40109014aa0b50245f3550398820cf2a80c07d015e02c41b39014a9ff1a3c349869116f953f659f8501163d53ee20494f988961134a4954f78d7a1aec58f480f8a7e203c26d546fa8de2cf29f9c0b50a664fca80ac33f068201fc620501380fa01fc1a04f1b81b639a278bcf17202614f478d4f178a7214dc78b4f199e32404429d901498830c2c62054f580fa01ec0ca467180f219c2a79cf19202a3e24a78c1a127d153a61a0833f00fe19fca7454ef8322065406c81eea9db1af435d8bf8a9d71af435d8b62a593219496454e98de60d74854834129cf0b3c37254e58de60d7437354e390d61fec82954df8d164f3aa6bc399080d53561fc85f4a9a7183430a8ae4a9a3116c9b454cd8c1a185457154cb84d25342a64c1e30711531630a8ac6a9830bfc18853bfa77e1b4aa5dc21706214d5e05d81c12151) (ReplayFast.packedGroup 6 0xd1c00a8ad70bce531442587f309f247cc970953709fa042c1db86d50cc21212964c04709e147ce5a082212ac942963c787be95af184c3058ae29573140475c915b108d2a7628089ea8bcf2a7404285e70d9b2c945b4808518021aec566860f0d99179e8528a9d010a12e48f98ad9151e547c561846725922a7c35d904915d6216c2be85e70ffa2b5c55c84d6a5932b6435d8d65153d47ce8528085153a547caa291f316e612e4ab58d64a3e7551425c93c8a14b2a7400a808515b6305435d860f214a53640b2817717de418496450a5810a00545998adb182a547c5f78467214a1aec3078b7506024d1c3d88c10a14b2eac30786bb068e41941708a76953b47cca8f90a52a5e4f145688a8d1582182c2bb8467153a1a4c12253c58c26547c852952f278a2ca4a0b8b6aa78b547c85291f32a5e184c41d884b10b6429c410931b263e2bba98dc61304425244a4b8662a14b547c8f990a5263612e49e293e708ce4ff43058aa106022bac2ce942ca7fb12e48b253e7a6362b1c54d860b1ac94f1625c8a8b150e412442d87f1076e388a852c61323e612e4a8f934b26b212e435e861329560ecc852534b8c264d2c9acc2210cc54d2ea7b9358a3e7547c00a94ed26960054a8f94ed0c2647cc42590a72b0e4ce28f9c0152a3e53b48f9534b952a2b8c551860b1096429ca089498a6732cf4a4d8b7ea3e7184c5909083284945fe37786e49dfb208c9fe4e5fa6e2216a72ec0d7056a417a575c69327cd2aeeab48dbc94d3532406049c7a3e62072366c3011096429ca5d8a68802b1b3400a808516d21b3400a8085159a300430786bb1096429c59290f529311b3600a8abb15a2184c59482210d9a2dac18089c72a5e4d324e3c68902ee13e4a6c869f25c211b473685270a56478472e830d29651b3600a8abb15a22ca44e382212a5e184c3664abbaa7a0054042860b15763bf4a454abb8d76182c42888232b0e521458c49c7a5c21a2423681770d3e397418685272a3e13e429591e11d6a5334055827b25c2149c23681770d3e13e42659473080e12bc00f9537011a05140c9427b83de557a00ac0851cbe39b413d801516622dcc4fb8301138e45fc5f649c78d124f1200ac27b010a397c73680150d761834a9e89c715761aeca6a8b612ae6279255dc84b0fe62fc475e89fa938f2cd458d85012a7d09ee72f8015010a54f45fd827b138e2baca438e6d1096429c3f9954f1d7a2aea575c60b1cda212ca6a90a715d6088454d89a5208f0c04a294aeba14e4d2c18b8301021e26fa4e3c27b002a54f45fd80851cbe39b437c89c7163e53f44818af5136e521c34b86d5068e21ac3fd8eb90976059499c83412152071482349c78aee182c13d80152a7a2fec43587fb138e1404a4584671d720ecc0b28aeb107621f434b88470e3a0d1cac149c79516519c10c8a2484f70054a9e8bfb010a397cab8827b28962b94a0b8b8084f7182c736884b214e1fcc13d89c706024d2c4f6c2212919271e75e89c684f72b2c4f6822104f555c659f8a9714620864a33533184364cc2aa7cb6329362b1a7d7c2211f5d530e0b28190a967101c00f954ea91b530c54b53198aea213272fc015010a55c45fd956b291a52cc72f95890a02535441d887d24222dca2f8d3190be15626ab58c170c3a2f5272fcbf115862fb42ef8beb1cbe0d2c5b054b397522eb4a6a8b94a91b0214ab594b32919561e1fc9494ab0b08841708292a983530419f558385fe0cfaa46c0852ad655c4ac1948d158d560eab8801517f60214ab588511046560458f8221177e0ec42d45581810a55aca46557f88b62f0aabec66109b1532e280883b299621f498c557b8976043c42590bb0fe650caa65c501107621ac43e87fb10661b5c75c85f1068e532aabcd211217b42f4a4c55758aee17c2ab8c0150d1205dc27c869f1d6a4b84236852b0a4e13cc72e9473080e0c3400f94cd2a6e02ac08c808d0996064cab7c145095d397672e93eaaadb1a5436a499184322642ab1c4b70766388a98dc6bd0d762b1a459c8b32635551635e86bb17d950ee8629315062516e612185b8a69323f42f74de5890a50ec9b340158d3a021400a94d929ca05940bb84fd1cda3794aa2956b2ada4d24aa694d3076e2f42aa2cb132a9a2c7a6f2d56b0d763794aa284b72ac5551635d8bbb2a8a21aaa9fcb0f2a9a2c6a6f2d53f1bc9558e22d9136aa9708849a6553f896e116c29f95211021534eaa595389bcb534c1db953f13aa2acc0878de4aa7f0edc1fc9409292a55c2a69cb0b135a0edc1fc84bb2811528610b8a749abf4c941884c938f520c8255dc9a92936270a1fac3f908410056042956b0d121bb455d801517a20ebc25b94ab27662fb200acabb192655ac36586bb07ea528425b94d32a3e212c85388550fc620ec40884b712a62d8456183012932116c1d78313043e08546af853f1ce24da408681c7086e144c234880d0029534eab58b1b08b6534aa50d56b161e2adc5aa884b214e24eea4c821714a50fd6233861d0d762c3c49d8b5507f20c04831886b217613f441983f52926197ca504c93aad62e245d4956f2aea12dc35d94d317292aee1de956b0d121bb4a599563291a0edc55d84b7276654fc5634abb95762c4cabd82210462324aab1c6892ad652cc376956327662e62ab1c6bb2af2558ca8f8aa8aaf3547c57e54b38d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc1d450bda17a510aa58d30b09f21012a50c2432139525e5cd954d171d5256a168c0ea9235244a4a93df162a55345905495962e5534591549196563854596548d8a022f04a25c45b2895521e57f8afb15fa1404aa6548594de090c60454838112064a9f3c47509dd4dee355915d2a1d45d62c482790c064dec9f3817709f245d48fb8340a8a707041b353e7a6f6162413c86030c0e1134040868b0962101401383a50c5e192432686330d920a9c044818506860d0433f93e6a8970ebc25b9024a84b0d2c55c53dfa7be4f4aa0bd42d1645504604482a6a7e30d2c42453e7a0f6223c259537b8d16167c13c85890c0e180c226935901021014013923d068205bc31980c0a47b0d6491e536b82de0d029adc4fb254d4d6604482f5054d4d5e25f89b6a6970dbc554531b869621ba97ac4bd0982268a96ac4bd09822772749c30f09093a4674983e71d2149ee2579257095149a6aa88046a28705dc2795053851a36fa55dcabb20a542a605580a906cd40d656f82211671408e1d48c409d73117c2308db69cbf15dc2f74ae59bbe0052571c4fd26c92b4616383669543198c00a4a9386960db2474c51f23d1239626481e11d75079637b851f03ca49723eec87f28851c561ae925c8d9b1bc493d46638a2a4b822fac4fb261517c60f08d4a83cb13ec2639205247e15ac0f28d4a8bdb1bdc26687dc8bd30d940b7833e8bcf0d8c31d86e487771bc427d92d50dc509ee1b194e70679021637884fb0a324b6a00ac27b010a1b3413d8015010a0eec60a84b9010a09ec1dd8b73010a005413d83bb182a2b6459894a1274d0eee04283bb0c1a0bfc2fa827b0bce198c2f684b90e2a140423385e88bdb17d425c808504f617d42f383bb0cc64b8427e868f0d521a1427c817709e62164431904d102a42fc2a08347038a0d048b681928bd31a3c35d86a925ee216c42c8835109a41342f685e90be1238637e83888e2b1aec561860f0e29198e25c86628e2b35945b046638d762b7430794da8777179c2fa827b010a49a41dd860f15ba2b0c25c934a87771aec25c937b166a2b74331821714f109ee00a871505fe09ecac08b2918162b445b58221228509ee2fa84b90bea23a42f3948f152609ec5fd88e5158e2b944708aa108ce140457586a90af215ec42d88590fe21ff48268e2309023ae486983bb021a397a472cbfb0c26505c8118b8084f71c5413d86790b3f13e44bf427b95261c542fa88e90bce523c17f808504f61aa45fd885b25661e843f888e506222b8c2cf8e229cbf069497a4a9391d217d42f38a930c26397c9b548e98bce17d425c860b0d764dec35d88e891fb17bc47e84da9c3f1aeca714b93821642ea2c9d0350b4516462c885928e2b387c38a8b9315a2088430985f50bce3034347948297271c5470f85e70bea2e4c30585770d1e284c82d4b938c161aec56a884b214e208498d49cd9726513c4e64e1f8e2a2ca438a8a8d21524d5c3478e1f144d4d5e38a85e7165942a638a801516551c562fa84b9215217d438a934b8a021a3c8d786a8a6731fb43b551af88ce410e42d88590ffa413482184d89c3f15dc3058e1e90f31a3c43c4efd9dfa168a854c5f50e2a49a457150238c264e0a75ac68f0c260884a414ae395c62b1c30594b095c712e49a54ad782ee4b84295896691cb182ca2547158bea179c00a88e517f61c5430593fc91d3182c42888230d821e9c41d885b26b6359498d8aa491cb17d42f3808509722394572944b26b22cfa472c5f5097205dc1a1826909f21aec305884b270e1fcc1f984f30ade119427e94b48beb179c00a8085298a239460c8c0315b6305430788e90d0a0bfc341830b16ea1a5c41d887d15ae2fbc23385f5235e532a56bcb750d2e30540bb84f925ae13cc27e94c70da2304430b947327e123a6042801511ca300c2f38c19182a2b6c307926929aa2fba472c01511ca2b4c595822118162b5cab248e5802a179ca628eb520462b9c54a8ae30aee4ce4342867f0d062a8c4728ac908ce4f243ff83f9299d239600a8ae311d22b9c56b817709f24b5c27984fd26ae149c1f9883d15be23948548341059e370ca3985d891cb23a4472834706b2211c060887d03c61f7c0c983b70106109a99cc01515ce53149348ac908ce140499c81651d721ffc55193c986021a5c4215339867e2a8c1a383010d2e3a74423526982ee4fac0bb803309f24b8423691f38a4e101c27950238bce408c17f8685002a2b5ca6291f32a960054a628b3d15ee15dc34b92691642119c28088430ffe4a0a934c015167a05dc27c84f307e652528f9c2ff298a552c5a051df84d20ce41c482d924d20c42811ceb5002a2b5c2f394c52046477c8f98bf90a0220ec435887d0ff63ae40b2833f16fe0d1c42351f3802a2b5c9e491dfa98a53745a0502382ee0d0c9f584f92046077c0c9916d23bd3ad600a8ad70bce3ad48f98ae715c6535456451f3802a2b5c2f394c50d821e9c99c80150bce2b5c75a91f327935354ab2822116414f16a898bf4a3e72b5ca62885110462d041108dbd07662f7a75ac01502ee13e413d834323e609a4571938707e6477a13dc4f902ee179c342867f061a4b5c2798eb50a4e14aca6680ab04f6101ca39801f2a6e02340c981532add47ce00a85e7298a2b5c360879502ee0d0c13491f3167a2ed4ac28a80a3e705dc9f5801d067e) (ReplayFast.packedGroup 6 0xcac7f58f112002372c0668897031a060436483431dc61954324825d00ea066c7de90091e0e0ad4219905e912f3c440b188971c1a00d409d91f313c2275c4ea840f25ed4d4e192959922ea022c3458ddf0bb601ec109822b053e16b4ad084cf06563f1cac6810b031a06040a486c906860d0432482ff068e51c442fc85f2a1e566a42fc85f09fa123c5ce887d0f420c5458a8b3926a62cf25ced0bf108e2e7242fd4c5008e15bc5cd885f1fc72cac5908e031fc6553458a485f862a42ec3cf87a1209a1efc1b6885f0c1a500aa38c6af29fe216c42c87a1209a1ea418a9471294e2be485b8b3aa94f21bc6f384fd008e15bc7f194a6ab1b225cac68159006a125c93e848d008e0ea2ad1c619127d5686ad0832b1fd63c448008dcb02c6383409d89df13c2106c9c155a185425684357832b1f8e372c7de8f8104c62962ad0c859209a216c3d082a1053e084c085818106860d0417f8347062a0cac7e394712b3f3ef41318f80ab331a2c6ef80150b1216c4026822f230e4264301818523c9564616882569daf0b543234eab9dae0dac7555525889e0f720b6c16d2a4a0642551caa315a62ae4564552583620422a91c79f0f4e1ea4432915d2a2e4bfe34b92fea9cf2a04a148a6e9557291c10b952515552aa655592f715513f2e51882e1152d2d1e5a28501168d1c16a7387049f8b3f141f18fcaa9fb2fa4a918e22a7e742249f98034a3e713e48f95007896a01eca2c951b006a049cab8811528093f7e7ef90070d9e40228f9c47502ea47cc27c94b509de101c0ba9088a94f529c59454d382e213baa35c6c509f24282a14ca650c3a29627f1d4fd0a02186458e4fdd8d163efe8f292ea9f370c34acc8c409e2b00d4766c0251e0e22fa192c5db06493b265a984b916b53afe43e887f0fe2217496c95909c1f3854a698a6494d721743f98e2328d50c963458ddf064a00542c493090c0e4bac30b8631009e0eac8c3864d23ca41b404684f9031a062c0c283bf01520e6c299832b12ce097417f867f066a383c7839429096a12cc08d8a6b1c0b28745338a7f8c2a52aa535ca371d92291a192c04f077e45d4044868b1bbe16bc192920d0c96195c231958909f206340c58185054602f4195839b072e259c12e8f0705fe19fc19a942914fe381425a84b3023629ac7078a370d9e389c7ec8f770b6e29f2713c68f1d7e4b62707ce0f1f7d29ae7e08fe31f363c5251ec18d0316058a192c04f077e0e6c1cb909b1bbe3b3419282f11c4e49540c6818b030a0d0c1a0867f111e0cac0ac84cf24f50c9602783bf07360e5c01380892612377c1d5807b0546196c139825d0d8a450c535839d1fba0cac7838325292e2ecc8cf816f2ae20304a8d845509fa28f28cfc33f12ce223cac943259f023fd480490011ea216dc01e83249fbb022403d84b5099e1244195845520063c1c060816f03aa0cfc0c8834702163f7451b919f25b229bcacec50114c9467e42d88590f42413499094709fbb2a149f18a7e94d7450c12e82ff0cfe0cec19a832b1e0e29fc5359565292e12a427e8a3d14b212dc5374a3d9bce4f7c1a58a3b0c3228f2535c3ab096a29ac0c8810b233e12cc27e8fdd284f4b6442d87f1090d29ae26784b5038a053425984fd14d63f7652c8a6f2a9a2992535d2d91c2a218c40a854114d618645364ecd809e0efc1cd83970066377c30b864d23ca560415184f9031a062c0c2827323a602f42298ecd2852259a766c4b5099e04b4195896706ce3b3478382ff1c1e29fc51b8a4706964fc47ee8a8394b2116c5374a47948e14045224a7f950a29fc53394271505566e9d08b40ab33422405b8646ab2f00ec03454a3899e049c08a94a302115656074819d22054ea67118b229e0f3c1c9d48f3084cf085c1335593838212aaac8ce2314c9563e25c8ab4a3b353fc9594fe1809e4762789c499091a1a1a707cf531c1e3c4c7f08f071f3556360938158ab172b4c2808ac89e0f09947835589888a118aac3c025117d56061698256aaff130425c89d6aae305f40c0832b02c55256a4a8b2ca017116c2a250039f063fdc801900aaadf04ac25555698666457c7c082611ea155968008ffd1f023f7c7fa90091dc60afc2db81a50e25557e9e094d4a9c72ecca71554f974618645d0554b969a18645a5553f892212940ad552fa00a1b3c7ee50038b6e400a30ec60d0c393a367468f831f7e3f8474b8f1290bf3a347c18f132422217aa51c17d02020562a48c85b10c61ff440a92af0a7e116c5c2515f950a29fc5338a31133e043c348915e946f28d42808a3697372e6c5d24bb3a9462eca701cb2b16421404a4846d78dae380c5fa95138a023022a87c3af17bd539e1d78b90838704a40e153439b164d0c7f354e3a9c61abc5ef8bfd2a9a303aa71c85b10c61fc440a8e2317d255fc29f54dd9b7e364aa4bd497171e12dc5d25497897a12e45c34bb397be12dc6074b9d8d2a2dea5cdcb9b292d1c165db8bb3173a1c1486a4fbb9fbe3ef41b58f109e0f4ea47b74ecd9ede3b347838fbb1e7a3ecca0c81a501aa4fa2a6dcfb909a63b32a6cc0530231400e7a98f831fee400c01e93a906492e6e5cd8501174953565b28b5b2a9a2db2a67d3df292e2e92764c69728860d2c76454cd8f5a21fa07fc0fd01fe1a1aa65c0ad017a07baa20c1dd2881531e0c98153032952d627c84eca967)) (q (ReplayFast.packedGroup 6 0x158c3a9880d1c4614326e0c12d06d2048c44b87d71b82380c6e28f6b042e383a6e2c1ad0a0236d46d98a650ac655626e0c6cf1b5e20443ef87fd09b653445e047d78fae14045908bc114ca085c22d8f548faf3d647c5900f04c229f2091c12d06d21a3c354886310ba205482c87d71b5e4f7c0d68db31b6a048c6dcc563063637d26dacea30a7639126d9c74d21161d9c6e88f2b25da3c9a6d7c2c10d9e150429f819f01aa07343b387630ed21d346d781210012205a6d7d2ed1d311f5e34786a910b21ea43eb8a25163a2bb49f190b68faf21bc34786a910b21ea443087d70d7236bc6d8c61523b136be54d8ab3158a545422d85b707e12b2600a84f9150a09fc2c485b12136176c1928339031e014c8f781552902485c6c192eb1f2612aa542c5890c06181c318874b9b061012338c2f7055510661d78bca864b0c9437e868b12fe062c20c8e9b07163c6cacc44199592176c192868b12fe06140c58dc506b2096c1ad8347031a13e46ef836906ee10642c491750b6239a47f083ab009e4c241df80ad1d3e181c1cb839b0a66185c19a86870d1a19c45d9930d281621bc08d951706020c8438d88850da519c6346832f025a2a144378671029e1d2c6f44a858d1a36bc83b8ae7150a2d045ef8c1f1706085c22d82431e6d36be354885b0fe24ea4a718aa31b6a518c649ce2316cd2a8e21b902e8ce321bc3388aa30e972b4c3a588969547324c6d9474b90de1b4c70182171d7d19c66148aa30e96376476c8ead1d823bb477880e9033a0ac4338474b83561d2c6ea8dd3085a37323a5c1ab01d204843a5874d0e8a1d9c7258ad324ce567220cc3250d1625fc0c2832f025a062c5648dc506ee176c1ac825b068e063427c8ddf06d201ec00a8dc10506022404582a304d20cd476483ab077e16ac013839d247a1a34a9f842b083212d40a78db11dea1aa442d87f129c636d46d78e25192536d661481ab1b9a03a40908753101a388c2894db18856005414183691c76391c6d78e011cfe38dc73191f11c8536be6da8db91b5e36c406682b100ea066c8944e47885630a47008ead1d823bb476c819d1c8d38ee00a836910de379ca5392d90c2e216c43193d50fe2205422b8e3b035630a46e680e902421d4c3a6880d0ece388c2868dd10a89392e7538dd1819a07326e6cdd31b9a3744723c079251938ee96c88590f52216c3f88de717f6121c649830f0642476471785010c1a2d8a717ce2316bd324e7238e2f1c9647c471d4419aa7e1a340ad811b08322ecc9868c932a2e0c04190871b110a42fc6f0d4031be61404369861917e91066215868d002a0a0c1b48de91bc23acc20c8e251deb41dc716cc2117be18745fe4e2597f61aa442d87f127520c3c76292b30c1a2e0220cc42b08323806a018e010c2e1864a8993c49c03500c369887d0c1a54826f9d39918122f9c1fc93da9bc337cc6f08e011c4a38b41588ef488330054141836910de379ca53861727aa115c20c830f1c4e3e6451b44199bc2380471284191deb0684069807922513b26192868b12fe062c0c28ac91b8a0ddc6ef801505460cd413a808b065e063427c807b0b621a042c58ec9029e04249f94ec9865e056c02c94369d673f4c77a8f2d23e23e726f4cde91e8a3ce477c91f11d65371637e833f07121a0c17b80db1cd216c2564c3250d1625fc0c284f91bbe01ec026918721320d0c1a0822f0d0a1a0c04491751b82176c2d78ac9004e0ea41eb923c95930c347cd90891b89225e564958b112d375ea148a8095a72b4c53782171655324e5d994ff22ba2edc42c83011925372e2f5826c9b8b118c9ea43a5874a10125c3cb8715a52edea8584c31d912e465ef953117f92e1e5e58be70c2a54ea4ebcb9b283a0d2c5b6850129a927569528ac092cf0ebc5c34897aa9a2af2192c3252b321a2c6ef8897292e4c344ea8213053e275ca3681c502fa259c1a082ff068e1e8a4eac68b1bbe225c5d984b5064a5664045807b0b621a0c2c5858d13aa401c1398b91067e05dc0b993f297230d1c6f384fd111e41e24ebd30d292e2ecc25a917504260a7c19589d72ae2546c95892d493af12d41a1834105fe0d1c18887a30f4e548c432811b026e45740b09508912f0c943458ddf112e05f44eb84cf03aa2e442d8868312cd2e461929599112e1a2c6ef89d720fe062c364864902fa07148ba85db04260a7c1a183410d0a0bfc1a38b911b8a2d043d18bb69b8b37148a192d7128213f45ce887d268251ba6e2cb9b1fc61e8e3d183109723372c6eb8b171b8a2e426ebcde7294e13f46e280470ade2e1c2808b849b971abc43188151b96402ca4a4dcb8d5e216c3d08311294d275e19295990d16062c36486490caa48340be82831bbe0cac7f590011b963ef48048ee3007e034421982b500ea275c2d88f510d06099419f8a5b20be296452883470a0e379a4ebc1871c1a05f477180eb00ea062c045807b04560a7c1a1834128da3eac186836729de43b405b812d1f0200d403481f9071a375a44bc3252b32022c044868b1bbe01ec44b8463244e483405c80bd088206144b386850d06408a44bc3252b3245d4045868b1bbe176c03d93530b621a04341858b0b1a225c4ea829d04ba0caca518f1493ab0a8c1a18655030a1b2244bc08b00f6225ca2c803502e60d0c14e825d0656372c7838a58912f022c1418ddf00f6) (q (ReplayFast.packedGroup 6 0xd02555c4fb002a16245c3817f09f613e43628123150a09f48578db10e964bac30b85db0d5e21943e281c504ba2aac6e982131bb20dd41b78fcb068e560ca164dd98d5e21943e293df27e221241a3833f05fe50b451b9177150d374e35788650f8a218c40a885b0fe207142d883ab1ba63814a7e91770a8a116c55f4dd3a7be4fc41958f07146d2aae357885b0f421c14a67948710922aac1a394c094ff543c53f4dd18152555a5c3c6c51b5e13ec00a84f91b621d2c975864b09f6005427c8a8504fa1b146d78db1064a2e1c6dc8dd100a205bc0c74b87824613e427d86c51b5e00542ed8db10e964bac30b8dd3150a37342c483250d1616c45c384cf1b2640042098ffc9ba7525c5d9930d1b921ae44eb95112a2e1b5c180887d110a1e8441d87c5296e0c425c3d09b0756371412e84fb002a09fc03f84f9170e0d1c19c8335031e045c01a839d1e0e1a347028ebf0da52e1e1d5825d09f613e45c38f071c092e1e6e989d7170e225c6eacfb31b120a347a34dd39c2a13f496c8e1510b61fc46e993f1146e38bca0c850105c22a6a6e9d487168e2aac9d34dd1950a01fc6dc801701ca03026e6c1230655203e4eb8b871b9a14044074dcd97822fd45328b65075e090c7c34dc9a6362eda6e2d45b123a5164012886f069624326e0c0bb220d36e68c28a849b5f048c27c84fb002a36bc54282c305fa02b46dc918494ff2b9c53f8bfc95974a945654db9803e101432692ea9b5f16242d8864d25d6180c1cc82c3080a1d4605682fc82471a2c6ef86fd0d16048c364422f9b7227d2091c7510246077c0bf84f90dfa0c94197822f050645d417b90a1054e0e1413485db068e43b45f484cf1b5e1ee46cc959f1bad36e65018db393d618744ef4daf899e36bc7c08fbd04c6457a6d7c8491dc63e046c98fbd1ffa379c062826300ea069c15f843720bd08be09181df02fe1d4484c81d703c613e437e8015045e2a1400c80171b5e09f40608db18c6251ec9754daf899e0df419f86850cfe0c3409595609b5b364c800841d1fd536ae0db8d6d820204aa5fcc64d0c05048e27c875104261bf4192868b02463ba48ba822d05ee08ac74d82a7071209a41a390ed066a0ce4197818f021604540a3815517f22ecc9868d6d2a2e516434b8301006a0c542c5846f0f3e1a1c82686a51bc2211a6b6cbb70602434418a4bf9868e1d448ba84f904262fe43dc8b9d8bb653fc354885b0fe22e725fcc32505ee0a9c1ad834704d213e48ba87510426324c2ed85af1b322fe47c9864b12912fe617b93d517f235b42994d999656302c5b683011be52fe66eb8bf90a023e741318fd297f32fe45fa8b650c32090c7cf4d6d888611142554c93a5b2216c3f885db173b50cca3841238ea20c940918b9d17652fa6a8e951a973b00542c484f904261bf49868a85230a0804028818f02ca0ce41c4864d1b920fcc5c895111926545a5c8c4b917d1048e091801509f21d4437e8325150a4614028818f06720cbc1c34949a91a35b481f4123802a162427c875104261bf41928a8500fe4614100801700aa01442ed818f04ba059419c833b070e0e244a486570c9a10ac6e483f3089238a40918b9129fe1aa442d87fd254a2c8c9d38b6682470da409184191aa614044078b9d1adb36ac20e902a973b1064096814f173910665f3841928112e766a98501255e535440187fd0d2e220c40886d11b5e2e726a9cbc117ea29947658b6482471ae434792d910b621743fe89d520b2048c6ac944b1565048e0a7812293ab35644ea4123a5b2217434786b920b2048c6a98d598c2a4aca6a9c3af15651d4637e868b0ea21b22569c39900691d46192867109f21d440ef81e3065e075c2ed80150b122a142d8807f04ba09f484d812b15a6133c97584b11b06101422584aa95a718c43268ecd01812b261cc85b08ea30c9433886fd0ea20e1c1c584f9002a162454285b104fe0ce43268dc9031e360c02994808f7338b460747518ea20cba3dbc61528551d462ed83250ce213e400a8a8504ba16242d883ab0bca1bf41b4812d15920e2432b864d25d60fcc2588d83077e101401b80530856112c0c7816506761d440ad811b0f6e2ecc98687b917d2545ca888ad319270c0430a91de97d3457442d87fd097a4a945dc47b99e2e1ee425c95172a220d4c1a88be91ada3c9479480cb07d23f225f4c53d1eca085c8c047b98a721b3c29b8f2a8f6f354c3dc94ff0d52216c42c87f10f5253f49d48c931e320c04a718323035a1edc7b48be91e5d354e6a98d591b3206b40cf8f2c9b3336643678dab1ece3cb47ce8dd1207d36667b48f2f1f3e37346d64d599b323d5c80880cb29e5354e78c8d531ece3cb47ce8261250d354e28386cf1ed23cbc7cf8be984c246023a8c12d06d212d40a78d530f721d44a048be88f7350245fe47518d5e538c42d88590fe21ea49d48c931ab206b43a887b71b7236d23dbc2c106aa189c3dd87b88ea306b43a88db30f6e0b041aa4d598602545476281ab1ab2158c6ee853b1c2535663a88db310160afc3134d53825a3704a8286b90d1e1aa442d87f10ffa38bc6a98d5909b636c45604d5986a61b3c6ac831b1b8a37d26accd591d4639447228e651ba3032c9f44d538d1e1aa442d87f11bce354c0d58dc51bba34ec6f18ded1b9b031c9f44d539aa638fc72c8e4d1d1e032ca784dc58356) (ReplayFast.packedGroup 6 0xc562d781c380ae1a2c0ea86c9064a1954155405789f207548ba92690386048c27d832500ae08b41158315054e0b64a7f85ab0822075419282a7045608b48ba812314d6516c52345ab89f613e4341858b0b5627549f94a6b83aa0c94153822b045a45d409185ad148e250e0128dc52b46250a523ca47005a5402523c2f10426259c23783a907ae5104885816f0686063c1a082ff02160d1ca384967988200d40b98f08862b015c10984fb29fe1aac42d87a1062a213e9869499176d0c5609184fb03aa45d4362805705363734a7f86ab10c6205442d87f10b5a51ac139807f045608b410981c309f20c54a2d870529fa203c32d84571ba2151429f8367038a3eecac6810b03062e7419f836b05fe536ca0b480f80fe474c22880bd06ce203a18ac05709f607548ba86c5053616b4a358dcd04ba09cc03f822b045a084c0e1812309f21a2c18a884f0cb637441b393ad0e3211bc1d483d7288214cc7dd8497092a5634746868702160bfc649942d06961b3c57a8aed07f23ffa427c07f0c2e474c22888491b8a0d1c407d4b30e310c5627d86c529fe1aac431881510b61e84a35807f09f22474a4383150cb6115c6e883670e3211bc1d483d70a66203c4b390e52a591c6601a817320290c5648e825d00fe084c27d84f90c2e474c2288e1510922d1c52383470602567c18a810b2b1a05fca59901480af070c0ea84fb09f20c9415485b100fe09d42c585ab00ae4fca26ac85d2686259ca9690590a02410c26a8863102a14fc20794908b571a0c3408173022a049e0938108838716bc09184fb03aa0c9415582d929fe070c208d4971b0e2eca0e1c12309f616ac2c58dcd03aa0c9415494ff0d5621943e282ab0c9a195c17c82d904e60e5c1cc8027005a0eac8ba84f90506104438294e309fa0dd438b8455038a0d1c8de816f03851046096825d1ade53fc355885b0fe2193432b82d907561a2c20887190216121a208d4ff0d56216c3f884110216213a208c25d0cae2e441d58411008a509a2d5c3ab1b9a048c27d84f9025a075414183250d160efc116811705520aac12e82d91ae62ecc3828d6f14d61f041ba81c5031e056419d8499091a16ac3434d73864a07541df822d05560b6409184fb0d1e35cca4b8d878e2e35f61a58bb69ae7075419283bf045a0aa412e82730556045c01b8017003245d427c840b1b9a048c27d82830b56104616c868b0cae19342084d6f9ade3d42208c3ab025a10445c887191adf53741308f808e334b64431881510b2413442d87f10e3248447178541038a063c0ac88b186763c4a38cc8650f8a13f46b987190d0e0ceca56818e8e33122c2468d6e8823426c1d5871909fa10447ef888f02bd1c6696c8863102a04b470a8de72a9e552c1a98541038a22c40ac927d1b29104696c84fd168e35cc38c833b066a063ca97814d1d0e10449c14719a7f61c626b9c499092a35be0ac845528812e466b78f4d08263d3a542ce23163124d619c818e91bf1404821484f8902121c233952c83ab176c0ea47d7804a12e449a474b8c66180a20cc51511bd07563458ddf0832075419287d702ee1d2c5d947d7802a16240ca87d70b62426442747d7802a014c7ee8d83077d1d2e00a858903aa1a2c364841902460c945c887d70b62525c986864904264bac4a0874b0896502c08d95172a4652623ebc3250246075420c8b91002a2a142c4868b0d921b5c870951b2a22192497589410e961f5c2258195032e502c19c814b13ae37525c8c0150b121a2c3648d730b6219246dc92eb00a20fcc5c84d73802a162434586c921c2192497583f30fae2e460ca8165172135662648332883317cc20c4aa987ba14cc2594a378c5a180a4eac07d00fe0d0a20cc4190029015e08b8056883327540ea8419181e2f7c573868b2a1e18544a483f31f7d252622d85030842199c89748979f563ef41438d92901f3f5c7f686cf1fdd10660ea85db0b12275409183250d161b2490686490c064bac20c8a370faf16c40298aa8883325041f9825d032a065c0b28e2902ee0ce420c88970fae43844a4907f13ae203c7eb841d1b111f5e4eb87d695a702045694acb8a6638a4564c1c1067d2aa6564948093ab275400a4a7f94fe3e8c6c382891e8929fe53f8285051a35f253fcd73050e3cea4eac1d513aa360c7ee49d583aa1a2c4ea8fbe946f01448c249d593aa1d2c2c481d5064a1a2c8f28603146e46140289302946f075419285b12902014c98149d58bb625041f981230d5e21943e28863102a216c3fe87f10b12075419286310802112c220860304ba275438294fd146e36e40288197032a07140b28acb22ee402c52d4a3790ca1f1442d87fd0b6252041d580531c0a065c0ca81c502ca45dc56549d58b12180c0918a7f03aa0c9451b8db900a2065c0ca833b038a059434786b90d5e21943e2885b0ffa21744ea90591552356454d834b26952aa634786b91ab22aa251bc5b12902014c0cb81c506563c1c8018a3728ae291a6d7c0a501620bf25c3c17527cd2aae8f084f08ea302fc3a84a7f83aa1b5e345925483ab13ec53f8bb302462e1c0bf84f90d8a374c00a9497038a36c42ed91330cb6185c3198dc92a3651640ee81d50dae03041a3901294ff2aac5c3812309f613e43628daf002a07146d885db14fe44cc32d86171736275c36bd17d0dad374e85782c3058e)))) (q (q (ReplayFast.packedGroup 6 0xb9e8c982e69ccb45240334e638b8a1a1a72fc26500cd397615e88169cb300e40344e518882535a726c07700ea3572725c433051a3972723c1f3049939160df90689c8703549164e3f840e0b2c88d4dd99bb2096c08280bb025538ee95183cf1c6f003400982389c5f183c3124e2d873250c2712c43f086614fa702d2291c09384e169825a8b27384c32f85929c2751f43554e0f819e4f440354e0d8d0213bc27983a72861381618f832303520482701ce9d217d380635186e30a5237d622584049be720bc4404ded880613b26f4c471095d238617b88e095a701545694de38a5215ba6f0c61118290e4613e8273002901261c880490e1537762fe80469bb3436412c4dd78ba241b26eac03b01d603340b5822f00d1374e0d585629b9b01fc16580c09b9310d41c983cc9b8b03ac0cd816a9b7314e40d091c09b6316243014dad8c5e180a2c1c3470b053666067806a9b2b0334436803b1f49364e2c792c49b1318449594d7382ee23ce342833e8d1b1a7ca34868d0972516236fc67f0cfa05dc36f92d68d1b1a3434f94588d1b1a34a34802511e635cc6c448f391e61a326c4c6a3129923ce33e92e68d1b23cc48e86a30d1a1aa442c904d004a2434908894c9b0f05dc19f4d7d81ea03a42404d738a0224ba483c1c5102712e440948f381721a8c05a88f311c635f429948f38d3e516424884b50d461a3433f94691ae6241c35492e111e614048d74d73804a243434684b50d52216c012869f0d461a941808d731afa361c35e805708ce4c6449c4d87804a24ba6bec6730b3d35ce012893e9adf1a8c02e805908da14a42594d57a886533484e4d53a61e16f2649c60b103e20d49888b4d042609a41514bb78c5e4baa5ced2c504f24be25cdc42f25d9230609788c0954713f455145e78dde179a5c8c60b1cbd2e1e27c9142969b182caba4b478c164d9a535c6f7247d291e06391f8901f1bb4407441989ee10624ebc4f9170d273635d934692cf04cc88049438b6e439c0fe491787d600fc03449158ef21c9403380050499217e09a92ed07ce422c43380110006355a427c07522091ee617a82ef018107b627d81ed0f721bc428f856c901f1a7437182d527391ee6325913e8e0b132475d46b7899a1ada36bc053077d194e070915283db147c35184fb038a1bc448b89150dc63c7c93991e905aa0d1c0d981ed01822d340708567096a194c2638b7e8ca7529496841ed83da16aa31cc63925a5191e1648df68b570d841af80c089ab1454a1c44859c1a04c474543258a02211a18ac08927fd008605780b106ce0082093cc41006a04540b98471024d065627c8194845f1d6439041d583ce4a4a0e1c46709090656a5a84f3251606ec0604123976e545a02bc5db045e048c02b81d5064a1a2c3648ddf22ea070c116822b062a05dc0ca8395006247ca18ad269099e0ccc32985af0b561352117c05709f6133c09184f906660754192917524d208bc18a82a704ba16aca8d959f29cd16ae26783332a3a3ff46c984171fd50c5602b81d5062a45d427c9269024613ec267833305060c9414d8e6b0c9a191ca8d85aa8c8f39ac16c82130c9a16ac9869497176e228c5d945ab9f563ff47c08d9320120adc0fc85eb24650c5611781d522ea015c27d84cf09f2048c1998283064a0aa415585b104ba0b6432b86830b560c5426ad51b1b590c5626a8347067e060c18a44d58d1e13e493484fb1bce529c38b89cd26861404a96422f83aa45d402b8123064a1a2c2d7909b29b213e493484fb099e0ccc14182a90556097413985ab09aa546c1178f811ea238340878261145d135612e84fb062a063c45594cb1ba2191c26a45ab899e2eccab444d584ba13ec2678315031e22aca6581b3036206d4836940b2ac90c5627d84cf02fe0ce46d58ddb1ade0c546be949680af075419284d5054e09cc8ba868b1bbe1c14155822d0402097403f826900ae5164091832b0b561c6423786d702ee450c1fe944103251b5e3dc8d9913ae1b5c6eb4705864a075426a82ab09f61b148ba85af0b5a015c27c87b924d20a9c139822d040209741349459024637344078d9913ae196c6eb8dd106ce1b5e7d982631eed135636b87050b5a193409181d5053645d427c926909f6015c3dc8e6b045608b410984d505e20be4a2c83251b9a275c427802d08de0ea41eb80c1288205bc094818f0686058408582ff096a217a427d50112cd1c1609184fb09f213540ea82d900ae0c94154826904ba45d432b87b917361ee46cc8d530a02557a26ac5af03aa0c9426a81c2862b3d1c6c483151b7d13560ea9175064a015c0918657055209a427c84fb0f722e6c934825d07560bc416c84d50216060c02983bf072e0cac5c88d9913ae375c9fb8315090e0cd425a919e89ab13ec27c87b904ba09a41958d9913ae2e446eb831506720d9c208c1b3031d0c561308f7683871b5c155405783aa1a2c6ef80570d92048c1928655054e01fc13981c302ee4b8456b94c70326149c33f93b12881070e0ea917524d2015c0e18dcd064a048c34586c9045a08ac18a8655054e53fc13982131bbe16b490686ab10b61e8442785ab00fe1044a2d84d50e091046a7f86ab0b56250c20845ab86720d9c0d98192882301fc20884d58e3211bc1d483d72882064c7dd833b092a1a1a208c07f123a1c6423783a907ae51040c9833b09a9) (q (ReplayFast.packedGroup 6 0x1ca40788c3d881e325a078c2f705421d3c64c829d00921fb443b8ca1089603c433a8bf9081103c626884e901e2318a3a7c6890e9d03c60cd80691baa1c7c3928c430eae1da402581191c8605ac64e80f1029231321e2c2f705e2195c0b6803f00921b1c63f8c3b185e0fac14d83c520d601a439487ed10ee30f47778453081e30e420284e903253bbe33a86032862103c61c4c7f80921a2c34482f7050631fc1f583e30bc63264688829b1de23466a3984171a3131fe39a841d193131b6034874f825a511a39ac871078b04b409d839521f505b663c8c7f22de107461640fb8d160be488591bd00f63bba024c68905ee05b40248115066501260b68049019a031463d81871865012601180290092442c0b680fb0d164034644803d0d8e19e417c82f705060f140c9829d06850f16018801b022a10ac345818703de30cc29a845f010e33ac39a87ed08ba0fac1e18ce280931a2c8068c89007a05b407c8c55004600a401782f1050602f4024813518f637ec0c38ce11866446c062808719521cbc130831b0eee3bfa024c0bd02da03e462a80fb18da068c345900d1912039c018801b004600a401786c70cee0bc43a781c11bf633cc2778c6d00ea1b1c3458193053a32f41e2840503ea338c673804909a6400a3a7cc5519c2446c654826103e61d3a0b6d1010cf219dc363816ca2030bc40118029221600bc32686890d16178c1ed86750ce6090287dc6890666311287ac0d124b512263b48488a1cf1a2c154906b29c1439612e8e6b055141ae019801f20d543862b084ce9ed3013c7b450d1986a3414a3984131a0d354615d8d50a113440c9eb907f80220f3283bc34303720cf2834c0dd2b11417634185fb0685416634383350c0d410e23392e309ad2aae2998aab018140fe510834d14910a5e30a8296a05f13847434e1f8c1a387a815c6110c1a25da811c4fb23d9275677489d5002a1a0c7ff50118c22507a760cec12421403e1fc860d2692135a555c0b3015e020403e8aaa804300b400c8020a00f4a740c74fa7a27237226c6cfa71b19400e88c816a9fff020403f86069fd716cc1ea4fdfa38649027eed0fb054d3996294920083a739940e94f8b8d8e1b0c26485709ee70edc5a34eb585aa180a51bc3e71929164e3088592844b0de48fb415f81a2033c66b415b946e056c112815f0d12077c19541fb83e607ec1884c879932195c643415f896a042c0af4a37844a056c0a58eb50d161a2423e8f8b1ee612f49868c03146e29ba7b9c689261a294451b8f729f17052c3458689096e12e498693b914b228de10d8a369d6b056c0f0822499871a4c8a0949894d3289c59282191519056e25a82250216056c0b186c70d863d645348689261a11f425a82250216056c0b1812d0d8e1a2c344811106563d641b481971fba3e2c7ef80890116330c25191cb0d1632446868c7d054208d40d08cd103fe46041318cac9987016425a868b0ce61b0c33b84a91fc6324463e8d05230e0a8411a80cd19860e2466881ff07d20abc83d8cad1d6a343a7f1c68b07793f7e345823118f232440668fe1009e32648e5853d192a074c3b48b9a9f1712d477186c7032e1a240b1832b0d863f7c1c48f8b0cf20a7419e4fdf84261a2419583771f160ce41514f8b8d16284c25c8f8a9427284c87a8acc9fbb3d64344832b00b21b1c36185710ad63f7406e851d24793f76361868906560e240948f5900b21b1c2b5851d21453d7e336831094d315c42b584a314d13ad61318ed894d306fc02c868b0cea19cc36186890bc64ab432b864b0bb20b441c4832a844b04fc112847d0d1226e434589f9133a086c344832f146f1a2c6718c8900aa488411a4225844a12f44d646538f7229a2112c4bd08f211f47ee8f5f0cea194c34782251d6a2b844ed92f513ba09e451b4fdd8d1612f44ec4653896a3d5cabf865313c13f4e8e28dc89e77184c79d46538d8e497489f86cd1d760b547b386529f97079c2b5430f879212a2112c5750d221aac112885b061e207c2d24fbf87da0fbc6844fbb802609327d9c1a90ac53eae068891683b71b1c36181db0a4314842b5474b8cea1d2a7cfc60b29153e7631c913e9f3714bc9394f8b8d124c34345951104423e1e9dc8c029ee71a2c3448f6ba7722f127b4c68b23953d9e3398677036a06c42564f658d120cb61968ce29ebf042c36394f49eb319e44ea4f578ce619dc7b948fd83c215aa26ec8fd07f2417433584dc91fb18341fc88fc9eab163c30145b98d3216e27a8d16304cd3d3610c89569e8f083c1404f3b8442164a79bd2ef25513cbe2ec8f2da1b24472795c27506853ca61f48f5e9e4f00749104f258436164a323c4530c8d3c7e35185310dcd3c6e1d7861125693c66229844b25292b260dd8ac89e2f11b41d24f15891a4e12173ce5f04ca0b9a789d493247642d277cc50127a53bd602080c70c2a021a5aec4b916b9271e2338577076e154c1fc89c69de3163c51b4eed8c5a4a52771c6c703213b6621e91e29d9703140354ec98a0241343fd957d0da13b1635d91dc9d834ef49aa4ebf8ace03842b54eb394ee28bc1108a1a9d5b085c10c8b32950f2a1c5788217153d2a1e10d8219150d3a9e2f589449d474cec0604e5f807a397a74ec03d00d13a2e0a081351d153a6613189149d1f03c40b54e8d889613a49c44e8788964e2273fc20723ad) (ReplayFast.packedGroup 6 0x11346908d489e0b150c1f38265007a3b8a77fc3771a713bbe3678e2a9dc703440354e3d81ae11726a8cc951a6607fc41f91391a4216cc12c4d2187ce1e2e21e83d2869f17ac15780771b8e0a143c587830f761e6439c8d51069e0baa68cd0331a61339e15d9376997b01dc81c4ca19a6a0ce46964c9d892634aa64bc5b7087a44e43bb83cf002607f264ac0d7057e098c63fc3e71db1214e12f828510a531b62749092988717943124c3f856208e48ab905f03e207e440582831a6a189419c85e5066a4faa61ec1ad034a351c2748d2c987734ac61cc4a31a8d30de000800b22f11dee6958d4d0ef530ce2178c37107e44e41e7838f186634f261bc44b0102016c0cc82b501ae10bc31286290bca1b2c61b83cf22721f9c22e8535286238a40188d2d034a066c0d18d3b1a5e34ac16880c1111e07a40954c37871a50c2619ce8709d234b40d18d2b056a035c217894387ca34e2420c2651a61120e24984828f3734e42f8c14f09070fa46a243e5890634bc8f5814b0062039c08181011a5a069c0d28d471a76425424983791a9634fc6a291f7015a150c85483e51a921b2c29484051a8237243e587d10eb2202c0b483f90c4d120e0cd81a1033e34b46a38d3b1b5604b40a784a31a8a34fc1f484832272451c8dc4483893a1294613879b09063cb4699448389460ce469a8d3f1b56053c6a283e9025a120c6a491f706d20ddc69b826305d9120e02f8e39000e4a3a02fc43d0b6e07e403b82bf00b2309c4a183cf04c609843e591390fa634dc698872900be44f42f8812d02963cd40348d2f1a7a00dc0cd81a1033e34b46a38d3b00fa0404252849d21020cdc1ce803480bf033402f8d2f0906039c8f545f19b5634b40cd81a51a5e34ec06f85f12079171e160843307ba128c24b85b31a8e351436781ad0c5238ac404884084d70a1413545c18b8e1702618d50d262a52ea617c6ef018218e48e89272985b0f8c1f3902497f30dac7824a37892a122c34347758936128486c474f9e2204e471e473da0922dda39ac5750b7914ae295851c8e5f10c487a4571894e1a1a28ec4f929a50f163778f1e865b14ac258416d8d161cf207dc15b19dd03c6217853d07ca1172024c68905ee0cac0b68049053a19e40be834280930cb429a8049025a31ec32b80f1019a33ac62a819d039e452439740f180b20cb43638049025a05b414e80f10d8632f463d81f5019a195c675856d037e03ec2158453089e33d4672873507ce1c7c74e4049865a05b402486c70d860bc417b955d18f643ec09d8ee3078a15c42b5950723b50f16024816d2aba0bdc63d90fb01e23b8c19685350d8e1b0c32b856d0376124c62a819d078a009428e80fa878b04ec066921d1d390cb60b680490d120bdc196955d21f6056c2678cee865b31ec06680f102da0a7465e81f5025a0f141308ca90cae193402d8ceb19ea10cc39a871f1d3a245c1f3832d19c51cd615d807705061e0440b826d033206842f580fb19e6112c673472f8d16245c22cc3bd19c50f160968c7b019a03c40b6829d197a07d401e828300ce1c843b782271fc60edc671432d9ed233920b6c2f702da30cc344832a82db05b45fc832d01a205b4078803d0d120bdc141812d06660f14043872f2272451c03582611952193487285d119ea16cc672843307a50cb634482f7065a04b4199865719d50cb60b682830659115621f8816865b21c43a7416d81e21a2c34482830cae19342f185b302da30ec690832d1962174468883e3077a3422196c0c5007a09843ba939482db1a2434585e30c9a03c402482f701a20fac1f783e702da0cb422a812d06663d946778ce529b243ec24b813118a91156344868b0bc6465422a85d1077a341222ac689065632a2196c3e707de0fac345871f100a116c22c8413077a341c6858d05089212c402e848f01f6134468681990a1905b62d983c5187e30dc09685d1186209848ca90f9272903c6078816d065a115c22a83eb0c9a1cd222ac32d01e205b414d906b05ee11541e2868b29c204b40688c35081e245c61c871f0c9a445433a8603187e51cc2199239186d115619680f102da0a6c83582f70506310c20e84551ec90cb6078816d0536439c51b832c97f30a0c4384a3782da0a6c078868b0d12178c32b864d1de21cd461d83e31a323442196c0f1065a1d3e32b8c3a878b1a241998c32865b03c40b6829b20d61a2417b8283078a1d3c51b841710e204b41964a3788aa1a241998ce68e9f1a24a3b8871025a0ccc67543c5853619d45fc416d81e20bdc1418c2f02da0f1222ac12d10e105b634582d9190e0fac3a740f181e228dc150829d0d16022c32691cb192219d43019473187903c63268fe305420a746428ca3057619d43018a37192a0f9c217845702da01dc03d80f105e20bdc648803f081e325c22a80270172101a22ac455089637da22acca1185a32346fd804708a930b634481ad102e1c7c6364a3785420b64643416d85420b640688c8681e30bc417b80f1019a031463c916f185903c632b80f102da193463f82a1192232647b48a3698ff1a2c39a874f877a324239ac67505363f8c3018d0907ce43420b6c0f100920bdc141816d0e9e31fc63e8735186931fe14d906b18871a2ca70474f985e0f163a7887082db03c41508fe3192103c632b82f105ee00fc0b683c5054232641f5874f00d2))) (q (ReplayFast.packedGroup 6 0x68469d8d2b1a5e3bfc3e485b30e751f261f3843d109e1cee06880bb184e22ac0a68d450a6e1f222e7c43d057601dc2e7873b109f16dc80c8d328e7701dc15d843d01a21cea2e7c0d10e821f4c89443df87be44ea196c2bb1b9506be9eb83cc817706bc4498d4301a221cc69f80bb1a6602f41f783eb1a8a34f4836848f0b66172424b8d471a9234ac4c085cf057e31b44278d3b037234b20d7c8931a8606bc2188d4710e634fc216832d1a8138c615e8c6c835f06bc69788931a86034405d8d331c6201d400080091a5a06dc0dc8d2b1a7604d47d292849c6302ec69991d91a9238c48ec8d491126350c06891d1017634cc0cc87370b8f098c2e351d99126350c06891d110e634fc05d8d330332173c15f913d0e6e451c130891700d234c469e803723af16bc8e541af9126350c06891d1017634cc0cc81b1035e06cc6958d2d0d6634ec03a82bd06361cdc89682630b9e47567968d36a3a316cc4398d3f1126350c05e91c587ba25041cb91c39b0235028dfd06d1a7921ce05d8d3310e634ac0de8d3b057a06640db8d2d00ea224c6a181b11a5e03540df8d4707ce41c28dcc3df24711f263e483d290e7224c6a188731a5e467e21780d510bd21ce4498d43085e02ec69981af036634b469d80d110e5260621d919f1a7d224e4c08d3b036606f40dc8d2f1a561acc4499185a116219a449c9811a7607046a381b9036634bc06688931a7e467c6968075033246148e7519f887e10dc6a491771a81461605d8d3305624342449c9811a7606e469680750382351c0de8d2b112602ec699819908764a348684981930243428bbc39f1cc126064c08d2b036234bc06681b71a5a01d40df8d47017634cc13180bb1a660af40cc864b10ea352422a8796930326042e7912b8c9635224c0c0bb1a6626047ddc26321a1260605d8d330332260406790d09e2b125c6954893836606f469781351a5521ee15a82ec8bab033c72f40bb90f602ec61388930b9e3eec6a4825b0baa3c52449d17710f606c469780cd037e351c0de8d3b2256066405d80670e4e451c3ce911b1c7e07fc69a8d311126400c69b843f086235243288d42a2ef02ec01e8d18a2c7174412b487b9a5621ec05d911b1a5e06cc0d78209040e0d1243dd12b019a04d443d8d49230a07fc1038d311a6a00f4033871f0e4e44943ce916322ee34ea8b1c199233d21ee43d912b8176446c0ff91630b9e44ac6a4519f824206e43595195887a35228b1c0bb04b602ec88d81ff1a6234e48b191878bbe0caa8b1cd3904ca34dc1c0837722c634ba8c2c0bb23ad45f60de9592a2ef224c2e3512b9a6209942e345cf8b9e3eee6a28d4d028206c469745cf8b9e44ac69745cf8176309c09a8d2b1f7634cc12d911b0b9e123486c4fbba2fa04d469584971a7e03340cc81bd1a760b040db8d2d00ea44f43bb913922ee38e41ea80651f7545de2db9176a25745f40d881af036634ac6968d3b225634cc8b78872a2fb10fc8bc8d47037e35328bcc43d087e34fc2478d46a2ef125c69f512b826a34bc895916f819e03448358d36a25706cc69d82c1036a351c367843f035e34b403a819901761d043dd86290b66096a43dce3f1a6a0aec03b80bb223607fc698825b10f610f48955163819a34ec0cc80bb206638fc12d8d311a6a17442e582651a7e352469b843d2006451c74e83e720d5457e71f80771a69454e3288d36a29303448d0512b8ba234fa882c2bb1a920abc69b85cb220944a62d991a2a1fb38fc69a4f5581be4752718c2b10b8d186e3258d428ba70e841ee45c78c9a34da1fbcd490866035c2d982ad017e171c69581a918da34cc16585d31a6a394c40586250c5217ac3678d411a8e0fdc247861a98db06a418d8853227a44ac3bb800f04a1214e004800b21f9171e1ec85c68ef301dc0fc8263272d186e25185151a5613a469681a30d6613446a285df17d204b490a44d59a9210f421f84391a7e351c6a0848f1a8a3bc484985150a52177c5d9861b09aa2f6c25b8c0a820f34ac0d58d47034634b42d981f91a8a1de469d82c71a6e0b546a486a5017e02dc0588c27095e0f647aa8c6d1a8217ac4298d31210200d408385cc8ef30ab40d4831b04a21de48458e309eab09a43208f549c8f16cc6a282ad00aa34c46a680d107de3a7438f9117225234d41658d3304c2391a894cd310b6609a48948d33058a34dc8a1c2a5050a09945075141a2020742897c2af050a0ba2894c1f5056e0984126510781c6350c2178431187234fa882c0df1a5e038c6a180c3015644146999129220e095a894c0c301c6350c06f8d2f220a34cc055912f1a7e44a412b512f81be34bc0718d430186217a894c033015a0f72883cc27085e10c469f87751a8d441603b8135033a0adc130887b130210c42198d391a76351c6a4837723ed4406096813521f704ac695426b855e09aa838c43120e143e68768d30a1cf123c6a250e5801e0932868c6571a6d41ae32b8d42a0730f9c1f48d430a9a3512812c19f0566205a801c077057244f27b4c2b1056e34dc8df8d349e5b19346a44e7f855a0abc15882b51a6a34cc73f8d489e230f9c69b80d704ca00f4035871f222a3c446998c951ed13c461f38d3701ae099401e806b0e4e1e7438f91151e2216cc7968f699a9211346e48d409e5b34dc13280d7056a09741748f1f850a34d2788d1a91a82) (q (ReplayFast.packedGroup 6 0x33c04880bb228e01bc096812b1a991e6669e840f0ef725046a047619a5606a43bd4737928249d41d186008e0f0fa41f68d3f20de34f2359c5890b6118ae0a7812a8b8f0b4c2e5936e8b830e5c73045718f02185c05d82d10b8234d42f585711a7e17449c68d311b8e34dc12b802b0e1e21a46a145c18872097488a85b30ba20d1469f457188720e4c88a8feb0bd60b443c0825703e209c2173c1a11c69025669782e7012a454a173c4e301760b9c16491c889c702440158019005a02046a084351a7e17249c84095826a025404f80910176016c02e8d331a7e3a5c1318435004a34ec6a0806f23ee1b8439283690b821da43598d2d228214d42e342e79a5e34dc2718d330c5634ec1b58571026a025405090331a62172c173825d1e3d18ae69784e31a6615c461386e10c561c1c7148d41086a34fc2eb877504ad1c1e35985c71a5918ae05d92ac89c715c405d8e971a7234ec8fb837b09c61acc69692ad0b8f027c7c984d1231e219a271c0bb184e4ab47c984e30d9117060ea8e288ae30b4c16a8d331d2e34ea048c09102e634b2206c5b704c60fee9518e3707a90246014802301220594018801b188250121a2c39307a90a0669d8d4f1a6907f6207937d1a8104160f78d2e81230fec0488d49059e040416a810481230fec0488d3702020b1c161810582060d12048c0911a66040c082802f0ec20962048c263019e10346a3843f012204046968075050244f489c915721ee15c469f85b7274607f22b8c3fb017e04140818031184e1732241c737234216cc01f91be881b1f6c0678091020234b403a8281227a128c69f8483192d02461fd80bf015604046968281004600a404881a7033606946a38d2f1a7641ec6fd82d11a9234dc6998263094634fc2418ed887f7040469687991a7e0fec0d38c3887f700a401180bb07f603042068d2f0a8617046a48f551a6e10cc2e380c31cc634ec3838d33020234b403a8571187d10362e08d490fb610322b8c7991a7e0fec0188570881b0404696819b07f61e6469f8031081a15c62d983dc881b1c1c69981011a5a01d41408029004602ec1fd80c10186473c88c87991a7e18ac6a085c7020a040c0738031184e32f469a816b09a210342ff85708f3317046a485c70052008c05d83fb0182030c3838d33020234b403a82810b6e10f43cc8d2f03364a8c9d24799818631fc2a1462b8b82352421c8029004602ec1fd80c101860404696807502060a04073862b1a7e42547848d468c5717046a487071a6616dc71d45c1820204140818c270b8218ac82e86868c5718ac1fd80bb0202040c7318d3b0b823da46a085c70052008c06080c31a5a0a04073836706d2428c69b82ed0f321d6492084a51a8d3da62fe83428b8318ac1fd8e631a7604140818c270b823b5a71dc5c70052008c05d83fb0182030c3838d33020234b414080e7086a3da46a38e3b033634bc2a183e70e0538ee2418e3a9ed301d4784c1a7239e4464920462b8052008c05d83fb0182030c7318d3b020234b403a810502060a040188c270d961b7437086871a8e069c8ec8d41086e134c8e788090a25171e1fd8105020600c461385c70b9a34fa2e3c029004602ec1fd80c10186398c69d87071a66040469680750502039c01885c71a9216dc131843d1a6e37ec0718d2f1a86066c69c91cf22ae1c4c1bb911910163504854816b0d96134431585e50819171e38385c71a65310e2258d4087f745bc2158281128610ac3838d33020234b403a8281239e455c88c880b07f635247848449089634fc2db8c43008d3c260808d2d00ea0a0421587071a66473c88c83fb1a9244f489c80e71a8249046a3844f088a34fc6a185b723510fee0738453089a0fec6a34e6382020d1c081833e8fb7040c080843f087a351c84a8d3e8ec3309c3528e6285030a041568707805e446a1fdd2411a810a061568023005200bc05d8d3305620adc69b8d3507f61c1c88582808e0f34cc15b8d35057a34ec19c80310052008c00d8c41057e35240178c270bf61c1c6a38471281e129408447079a660adc69a82bf1a9217f46a082bd1a760ce469682b11a6e00a41fd80231bf634bc7b48d4301420274073853b09a649049fa876087f734cc15f8d49089a35042288d3f0726114c6a38023056e34d41588d37057a34ec050809901ce00c400d802918820ce469684d324821d6c3b087db07f617947848d3103e600f43834f69857e352405d84471ed13f7e371867b0c01223e27e8c2711f2453c69680e7020611c424b84991a7e1a1c1f3888f1a823f7c6e4488fa29e00c415691d11a6e0ddc44791db29260cc28edc44d23b317e420351d1856a0abc6a48e411a6944ee04e83e497931fb471e472f8a6e1cba387cc270eea351c104820b146e3514103803307ba352469a82bb00ee03442248d410c1217ac285c53708660fbc5e4913f24fe2f745df845d0a161c3a894c1a120e13eee219843d0872350c69f8d41010221a27d2c0d1184e01a41f383ef1a7e35144438a369b9710cc160913c9b3334ec0d483e51a5532761318d98912710bc0688f35026a3272439c4b1109f134428643e187c23eec69943e1807e0e3c21e83e10b660f3c3e98729227212d432b8d37019e099415a80691a6235348768d3b1c7e0f948018d348f9303340a080688e7705348a245cf87ce10f42e781ad0356) (ReplayFast.packedGroup 6 0x350473a8c3307be34f21aac05f019e04141658d3504a6350c1a78d3f07ce0a147e38d30869f094c6a18105017e375c2e88798850b00f4132806b0e4e1e748974253820a0b2c69a82d31a92017c1298d3f0ba249d44a083a31a8218242f58fc71a6a0b6469882a504ca0a12129c105059634d403b82d11a760b4c6a482ad00be033c21e8253069e3504728839920ce17946d883c1187a01548ab8d310f12371a1a7c105059634d41698d4904a610f41688d3b00be033c1aa834f1a610d560ff8e7484a734f41f18253020a0b2c69a805f05b23f1c8a18d3085fb158483e4253820a0b4c6a4843d059634d403b82d11a760ab402f80cf0b66171412983551a820f3c69e803f071e0f8c17e929a879f3bc472843559a9234d403b82d907e617ac1c9860905fa295c1f18d3d1cea34c41528285850a286217ec5b3087a033c04880bb04ca34c469c8e751a7a0f8c1f083cf1a8a44e4315913d035234aa082c05b00be02ec0828d43226235042a38d3f06aa0bf22a3c1051a86016c05d8443018200b42e8927485fb04146a1805b01760fcc17e8d47088a37340608d350c9635242f5864b0c0a232217ec1051a86017c04880bb05fa0fa43258d451a92151c0d081ab1a5e34ac0a6812a8a8f0ad41c9843500f2033c89e913907aa0ad406792a10f2e1c7c04880bb0b66393c6988e5f025a3c54196c2b5229a451217ec43500f204146a1805f019e192c6a482b505fa1c248d085b3007a393c69842fd812202ec0d681ab1a7634ac2b8812b0e3e04b403742c98a8e34e2082c05f020a34fc16485b30b96352415a82fd065a0d561328d18865b033c2858037000e00fc01e88571a7a34c43e885af03fe1e748cb823285fb1c7c88a8d208593041469f805f0176095c64b936e820b174438785d1017611449b7405f9a6e017c0828d330ba24062082d0d11a8634dc02f805d0176157c0828433085a35246a082c901020302082cd371e5a34dc1aa81051a6a0adc8688d4301a20bf403b913d0eee3c843a0880d0abe34e402f805d012202ec1968d41010203041638d3b063634ac095814f094635147778d46865b34dc1aa81051a6a0adc8688d4301a20cb417ec55f020a34d40fc82b71a7243446a180d11a6e017c02e83550176027c6cc82c706ee030432682fd010235241418d410bd6339a2afc1051a6a0adc69c90d11a86034469b805f06aa10ac227844908a2351c6a08d49065a151e89d81ab1a550cb62f58077263904160828d3904c234c48688d4301a234dc02f805d017646f43f58ee7089e1124228838106ee34f46a38d411a9234bc69d83eb00f20afc0cf9070820b43446a180d11a6e017c02e8355017634e419691bd020a10ac227844908a234c46a38d411a9207cc03c9395057e43dc2af8238865b34e48688d4301a234dc02f805d06aa02ec69a8077056e0c643bb90f70a8e0cb4060842b089e455c6a3855fa2764e04695432d9a6a0204463832d1a81151e69a807701a20b241638d491a7610cc6cc8dca865b170c2e486091a9217ac4644105a1a2350c69b805f00ba02ec8de8ee70892470a02fc6570f6a34fc05d8d4300be35040828d3500fe46d4699864d1a92360415f8c7f1dce098469841059a7e0d546a1805f1a8210bc068832d0a8e34cc15b81050e26250c69545478f6a02ec02d82c51d450cb6134805f1a8234fc6a183e70f6a02ec1968d33110e171c8da86091d4e3522196c35523521f2c3c1842f01a207e415b87130c9a34e46a48d99065a0b1c8c84105885e034415b8d3906ee34ec6cc831b20061ddc790405f8f6a02ec04091b51a66350c69f864d1a920afc63f82611a62017c17b855f2145017e3268d491a86195461386c9057e31fc1308d310fd634d42e78d471a7210bc1f380d106aa02ec8178d3d071e3cd402f812d1a9a151c44981048fd70b0c9db47b59a7e0d543f5864d0cae35246a187b5188634ca3dac28308560afc63f82611a620a6c69a85cf03f21ed263fc0d118fd310e71f90eb05511fae1aa864d1a92195c6a183e701a21d44215809101761fac69988ab1a6234e41c083771a5e34ec0cf8e3f220234d474e914720051fae1f3842b057e34e41c083771a5e34ec0cf87131a82112c6a388770d9e46b43f548aba33239aa3dacce71a8e17ac621450b87ce3b8a1aad06b06aa19346a48f091a6616dc69f85b31282350421c807900ba0afc04880bb184e034428582c3237a0bf4227829b0caa351c69886c904c200f43da8d451dfe448409688ab1e2b44046974eff834206ac6978d2b0ab64e2a3dac3ef0a6e4964771450b81a20d543268d491e1234cc2db8d3f0b6625046a0843900f20afc69a81f90bd6103c69e839720da54943a88d4705061814196850b0f1235149c08f1486ab3c2469985b30c9a195c1798d491a860afc2db8d3f01a202ec7dd83691e2225042278d411a8e01e477f8d3b0d9e06b48e787b506a93c7e7e9806a9e230174060802d07b93c262d990189d2f0ad489e4e639a7e34cc15880d1085632546a4844d08a635046a3807907260f9c8898091017606ac6958dc90fa61ca40378e3b825a04aa71bc1a11a5d325e16c81ff1e2234c2387c70f22c51dd6613877504b130fe38f87810156393c698825704ba07c41358d34987300f406187c900d634bc13280df1a6d21a625a8091025a453c6a647db84c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b9c2d78d3523960adc69f842f07ca3f22083c00500be037c69780e31a86125c2498d3f1a8e0f9c43b4105800a017c06f8d2f01c6350c06181051a8a125c2498d3f1a8e0f9c21781a100de041c09682bd1a72223c69d410587de0504037405f9a6e0414699826300be34fc24b849f094e128c6a28d4702ae1c7c3f282391a8610c41f785371c7908e600280c3014e02940488c2701c234bc0a0806f1cbe019c3838d31006e0f64865415780be34fc24b8d451a6e041469982b104c60014061823907de350c2a181571a5e1c1c3b481410b66245211cc05f1a7e128c6a384971a8a34dc0828d33000a030c3ed87670fce055c6a184310a6e11720abc80500be34fc2518d47092e351469b81051a660ac400280c301c234bc0a081a10a720b9c0e88d4106d20dac69d90a90d961444287843f09a235244a0863d2125017e69b81051a660ac413181570e3e445488b805f04720d3c126801307a108e6002809101ca47ac69c405f82ae1c7c69b81051a660ac41f383e91a8635141a7849300be351a0abcd37020a34cc13180050186024405d812b025a1e6c0374107800a030c1fd834f1a860f9c0834105812202ec082812a820f46dc000850a820b00140558c27020a34fc24f84a7270904160968d37000a030c05581050e3e397c68c4105825a34dc00280c30156445469c85f1206634c472f8c3f0b660f4c21e85cb1a91017e21d9115000a030c1e983d507ce00342a18e37102d001602f80cf04a634fc1428157000a113c1648d46800b00146a182531a7e017402f81051a66098c06780bb047234ec6a78d35049e16cc18c91170e3e041c24b8d4510d2486a083c05f020a34cc13180051a8602ec1298d3f00ba08e469d8d4f1a6a093c2d98319222e1c7c1078d3d02ae34ac0d181ab1a5a351c03e849b091e03047238106849f00146a18253238a34fa11cc15704a60b2c69f4157800a350c14282531a7e017c0828d330562098c06781571a7a00fc1f591a1186e01e42d9877a82af094c69f8397047234d403f80051a86094c69f805d00be02ec0ab83dd1a9e030469d82cf07ed055e02f80cf020a34cc15882531a7e11246a08263089e351c71a879705da0da405f80bb02ae34ec12786cb06cd093e02f81051a660ac4067828504a634fc2248d4100f21d043dd880d04c600146a184511a92417c141844f1a8e02fc11c8d35184e38ac3138d450bca122c24a8f4682af017c0828d330562033c14282531a7e11246a080790e822034131844f1a8e38d43cb80051a8611446a482ed06d21b3c43a8e2b0a2234e46978d450a6a055ca654239800a350c14282531a7e017c0828d330562098c067807703f232f4729913d0b661e248a3820f1a7a0e5c4a0938f1a824e6c6a4420f807e0fac77140058c96094c69f8005184e489c1078d4703421594697420f894615549f04005841e350403c82531a7e110c142805d00be041469982b104c6033c05d8239197a0014140423980be041469982b1019e083c6a08079050a3524950879704a634fc2218263090602ec2d9906f0e0e34f46a2803f092e4484695812d026a0cb46974005850a017c0828d330562098c0678091017608e412780050636448471d8d2a859706a40d68c3a841f094c69f89410b66041405d82531a7e0174898805f05b2352416582d71a760e7c0408443050a34cc15880cf0122309c8478c6d1a56127c251820f0dd600d401b82cb1a76094c69f828500be033c0828d33056231b469584a31a8e1b3c0d6826305a6234489042d3812202ec71d42cb84a634fc221828500ba017c0828d3304c6033c05d8d4f1a6a25042d983cf06321de469e9117007e1c7c64e83ed1a8a125c2478d2b0356351a142c2531a7e0b4c1428d4908721dea142c0bb04a634fc02e82d30856017c0828d330562033c131828505961d8469d8d4f09a90b4e1698d4700be041469982b1019e098c14282cb0ec234ec1298d3f00ba138c83d42d380be041469982b1019e098c14282cb0ec234ec1298d3f00ba02ec218843f086e350c6a48d4105aa44c2165c2531a7e017405d91791a920b2c6a38431086e350c6a091310c6e2502165c253091e34fa142c2531a7e128c4c08d4684a70b4c0828d33050a350c1a7805f0562098c067809101761c0c1f48d450596094c695812b0926053471b8d4684a70b2c1298d3b00be0414699826305620a146a1834f019e1c0c1f48d45017606ac0ce8d471a5e34e481c81572799047604880bb025a047487d434f8b6e44aa169c43b1a8e0a146a1844505a640e423142d3850a350c02f81051a660ac413180cf1db244aa165c05f020a34cc15880cf0596352421e840c8597186c142c3c900be041469982b104c6033c05d8c951cc60f9c2178d49050a34d403f82cf0182016469582d3111246da142c1051a66017c13182b1085e033c1f387030b6632546a483c91cc607e41428d3b05aa0b2c1698d2b24c201f469681a71a8e1b842498ed70fb617943c2827085a7309c0d1819d1a5a34bc3248910859704146998077085e0f9c02f82b104c6033c8db4285820a34cc03b842f07ce017c1588263019e46dc2178253835234ac02f81051a660ac40678942820b017c0678105055a0b4c16582d11a9234d469d807704a6350c219834f1a7e0f9c1428d3103fe35441aa85b30c52189436785eb1a8e) (ReplayFast.packedGroup 6 0x15d411c4485a1860c7a241c69322cd0dee1ae837b29c9114610d8410889320b42dc442b8fe23a4c426441190a21b0441187a71ebe168a206c5730cbe4cbc30143f7a062181a16ac3f7032605dc7c9819705aa377c7ab84c9278d0f960ce81ce85ab0b540e083f7032605dc7c983e500fa4ab432680e487ef13e427d8f9287cb1b840e082d520f601f41b38193253213e48a843e1827a390a1efc13b1ba90f462d583c50c710f3e2e58e1286f71bcc1c383850c8e1b921bcc3b7075e294a1aac44108090d3e2078415226d0cb60c9804b03210c6e028916a8633212c33285a085af0edc6f242d3a3a63b5c19e42cb8c22183460b42c98c5e0ade351917e850b18543088ac28503146c28e426b83821ec2129c279055109463168d92849f18cc91b4239876e154a112c66520b5083e99185a4841302042258dce84033a240988e0a83ff121409c813f1b7507f617b838483eb3a2c3a741b9aa3e015a0abc29123ce0c42092d083295d047e069905e823b19ec33f8279017651241a141078696543205dc2790c0d029e1bd86d906cd025635e954081230b546fc406d81a63a5a035c6c5032d017e0dc841080130354931400580da34cc02f8d2b0012001403590eb1a62441487e406b80d600240028d3701ca0ad4895406fa4a20ca2036c00905620afc8ea406b8012001406f8e7f1a6d002602f8005018600240378d3f00d601b42a18431086602546a38d491a66123c3b08d39044a34ea035c0a71a6e098c0358d3280db0024053800501ca01b46a08d2f00de34fc02f8d2b012234cc05d871f224a445c4a085b321ca219a036c05f1a5610e421b806c817734bc0488d3300be34ac09a80a7000a039469b800900de34fc061806702ae000c69e906f0b66461474c4091800a02ac68c805f1a5604d40538d37000a030c72f871f0f0202ec0488d3481771c9c3ce871f0f8e029c69b800900de34fc00280c304ba41442d98d4910f60ba443a8369050634ec8548dc30d961794311406b814e34dc004806b1081029e0048005015602ec7dd8f2c812b01bc69f84310866351c6a485d70ee901be02f8d2b000a10bc21e843b1a86150c036cd49012a351a035c1ff000a02ac12b938d0b96465469f4009801201ac699806d00be34ac00280c30156096c8768d3104ca34dc07180df0ba2350c697885f1a7d01b6004805f1a5601b409681351a72480c697406d80da01bc38f878100be34ac0d18d2d001201ac699811f024a34dc19c8d3521f202460fa826a80db00240358d33023e00140618201224101ae0488d3103e600140618009020e01ac38f9117049601b43c082091a6e09ac69a824d00be34ac08f8339116e068c696406d812234c40f9810700d61c7c88b824b00120014061811d023e205a035c0911a6207cc01e81070012017c6958005018602b4613806700d6353409a8d391a5e150c06f820f0a1634dc69e8d3f049e0e5c836848b0b6617349cb806d10a5024602f8d2b012204d469780091a720de46a6812d22e5024608380050186082469b809106d21c8c08380050186019c0378001047102461048d370012017c6958005023e08e40d5819d1a8e34bc2a180911a7e32548fb8d488123001402f8d2b033a34bc2a181ab1a8e068c69680a7014a0244613849b04a207f469e425180aa0e5c01a84a12101093e002805f1a56067469785430356351c1f790e680df001402f8d2b033a34bc2a181ab1a8e030c03783e707de439c69f4239841234dc02f928d1a5508260838009023e049602f8d2b000a037c697819d018649aa083c00900be34ac00280c304c6098469b8d3101c6037c6a18d2f026a067408f88170e3e041c0019102823f01dc03a8ca0820f0014061891700d234f41f385af00aa472c69f400980be34ac00280c3015a34ec0d481071a6e038c06f8d431a5e04d408f8d330636413c0048d30823f041c69b8d3b21d634c401e800500be34ac06f8d2f026a038c6a181a90186095471f82091a6a400c8a38fa4820f041c1328263047234c40ff8d32820f0014061805f1a5634ec0d4811f227a1ddc3a681071a660c6c127800f0249041e0838201807a34c40ff80050156446a083c05f1a5634ec0d480050186047c40b871f02ae34f40558091017644848808d2f2066041c6984157807e055a08fcd3b00be34ac00280ab014e024403b80790002002c69a8d41023e34c41008ad31a7a08e40ab871f222e093c8198d32849f0c6c1254239800a02ac131911b1a65055e00280c3012202ec10780670a863c5208fc05f1a5634ec132915f1a660c6c45c4107800a02b47828dd71a7d00260048817227a44b438f87770006003c48b806904a234f41f385b320da34fa004c00501c6350c02f8d2b018601dc0048d35023e3b9c8458d3d0e4a245a082c53b0a21017e02f81051a6640643528106820b001402f80df1a5e055c69f84a31a8e06840718d430862125c6a2853d07de3c7408280c314a22d4c49b823f102d055e0829115000a017c0718d4307ce38e47964107820a4454002805f01c6350c0558c27203216cc9c2849f1a7e441c8d1410580be309c0828d3320321a940838d45091a436412a4107800a017c0828d330e3e038c6a183ef187243ac69841058fca1c7c002805f01be34bc0718d43018604141308d311a72041c6a283ef02821f2448b80371a7a)) (q (ReplayFast.packedGroup 6 0x2e1435d8bbf126619743178797068e0d940608d9d130105462ca8df481731a8c35e80b50d762efc1ae8796816b14a48fd405d802e46ec96b8275143101661a3833924620dba013c3e31f1d005e00b81510bea005a012c65d0cce435a00bc0172b0d008e37f9126802f516402c9469004a04b40138023002e0cbc08c81e716610166012812d00b2008c00b8535099e0cbc08c81fe804b0094a83405b89fa146a012c027004a1bfc2648f5706e10096a838025121a51a43eb8025004e017402c904900b61a3405a88cb09661194236892f23f6237c4a640b5a8d2412442d87fd0fe21a4c01284fd213e02d46b7892f08ce388c20784d6816b009c0ef80b9016a20b429981552775016e82488590f522184417885b0fe21a4c012888b00ba01644778893090224bc232866b0cde11ac2348d6f129a016c27e909f102621e470a843301aa0d441a98dcb220644e41e68e8480b71a4c012805d00b6016425986a5127e090c2dc88bf1f0523be013810b03be2cc2471cef71ea614ec7a748cb80ba01649f744d98a02136245fc6cf063d21d621783cc86eb134420240b78c1a459a013c025121a0dd44a388ef004a22fc05b86b5123a009402e8059004e005c46588e309fa054428f894d2af2084c10d94811271217e35e884a8adf18442b7437590be02da0b0c6110aea3f4205bc3751662042c05b945900b2008c00b88ef0232058425a91a686eb071405b9459004a24744868b3706ea12d443a4b37816e51640e2891d0fae0dd6477904910ca1f149d3837504260b6459b487591c613f428f8874966301640ac8ddb2a0d02de48e80b7016a2cc41b3947f0bbe2cf41a5945a967b009402d893f262622fa59bc05b1d992cc68398b31099a0542598d5070bea4f1c9174b2983c6520a58fc27f06852c4e02992468db709e497983410cf21a0c0e086c90db64b12582c33b0d0d0dee1ae901306f516ae79e86b51e890f4630b90bc856f0f442d582b694d32d1c95f8b909427284c5344af58d860e2a48bc9172a212b5e5f78501180506be844800d035d2b2e03980791ac1139e273844b074929463438a1988ea2862516c1e109f6064250cc473006927b6219845c81231bc404849d58176113496249b7809a08d24c0c4610cb508be6e2822f1201259e2cb82770c05258613c82a6928701fc89a493780ea45a2494c57504361692433c86720f1245e25e958e922b27b4518821904362a5a2afc6b90abd1826059840109e213cc83d86810c1124463408600920706f40d892651b81191e37286470dcd240601d80cd0276019a47ec077055e44f246dc6f327692346308861515b5232683183f92aed1216242836e917345c48d848b78d460e5c3ed83dc916712f43574893897246c2447c573285d160e40887bf039243142c1854091130d1c1644887a24a230243dc44d080921d6012890d1d822532434c61108a1219ea9288ca90bf1a9c195485389620e9425746cd80aa475a048c6e70d9a024475d470984361c22420c2bd05723db2416c68d27611fae3178e648fb714bc46d462b833618aa3e8c61126e10246070809087bf066c1ef40f181aa03c23dac1b524bd1c0e01787028f371ae49e4451b8dfe146a3ccc42f23711e5e37792b88ef70a7c86447798a9241a239dc1b10e751dde94c89d483b713240ed4775818a39623b0c2f705451d3e01c8eca826704cc6e947478d463e6a39fc0731c991c8e35c93068e2703a44b3470f88962b2a0cac46d03291c2630588b28e0f1bd44944143873e050a381c01b23e51bae30895668db3547c56b46558c26425a324c4f925b518de02890ca8c57031c0e74629850e431a311c1a922ad0b3e16785fd256d186e09b92188be306b4367873e8bd725841f48c2c8b973ccc7f942d185a2096a2b7c3b709723cda1a7c4b908ce2154a558803069e135a0b8c171162515968c682aa82e3159459885eb02e22cf430885ca8acb15943f885eb02e22c4c0dc9543163d15962f5885b0aca176c59b456582e2435459e4503a80e1aba0b8cb130bd615941d7817116521afc33394f70a0611fc1f987f110224cd427e856e8bdb1eb418f45eb82e22ca425b8b128baf14b493945cf85ee463433845cba6ba508a2e3c08901c915c602b85e28a8713ec85644d988ce46c426c810b2985146e27d8fca8a1f12f4aa144198aea16e2048c447012105c648089030df6143c589851b02e2106459e940d28ba203ca4985e10c96159c2b484f7036602441de94fb253e07ac9ab8d9e883305c4287851b0df6240448185431d7e15ac92e81b31f3905c60b884c7167905c658983af096a143c28d91e9166e240448186910d461aa442d87f11c462c7c20c81710775146e5898b3f0ae22cf42e384b50a35171e2b88b3d0a86171c4db850f0df623f22e3cb3f162612fc2b8851b167915c658993010acb17842ef8b31166e157e2ba8611210a4d8a2a3c57526c5150e589850f09ee2c7c25e83af1c461fdc43190d5166e47a496c8b3e8a3b1bec3a3451b9e36146a287c51d0a1e2cf428a851f29ee2cfc34780571b122cc228ecb130a1e12f459e451b80ae2cc2287ca2d1626143c03289b68a1f13f434f851f167e177c59b85e1166215d42f68af5160a484443e881f047107f637e81fc898b01cc06284c489c71a2434f8f170d0d084613f821089ab3bec09a8e56893f) (q (ReplayFast.packedGroup 6 0x184cac241438d3e050a497d013125d23261b283631191150627c93bb26060714045854109fa01725c0c6bb03da2e02150c2a1262d32763d394ae992f27ec4e0834b139d32561b5909098ff01440c741098d021a0c33d8109037e06f43734c758a624802636c6930d222dc214dc569053641da1e2c3650789310e2339282977f13045df4c41806211bc93d4c3f89722dba61ec1d722fa0e222f8c43f0be12e0635c86bb170130ee1dc8426856f0bdc15b4c39a9be015a61bc0dd054d30ce1a58a5a912730b44494c2f8f3e1ea484e4c2d8cce11fa08fd04910ca1f149f8843f28ae2a4c0d0811e984f1a4c180810f09824cb260bc4bd16a9095e12e8256832f0134028819697f33eb45fc8fa284af095c16282a297bb07042994bcda862011a5e5c6a700ad2efe25c89ee9773184441d42338066007c119452b88da14aa5c8d33114492e2e05480ad0a652e1e306861117a12e1609a8e88936f0a8c4db82a696a7117c0604b4d809237025a1c68f0a02427a59fc1c10181024628f86f101212cf635c90dc966f1ae435d8c169663100c3004b178a021b5257dd2bd1789190637f81e70711016e02d8de68c7f18fc32080c095a70a9c84089b695570e842e64aa78c9a524a1a7c6a30dde0d3a534c6a3258d20ce40e88331699024604886e28f7305bc3dc4a518a5e0302527ca4f14a2104c2078d8a94a33f9c20e8d8e949f36447fd84171fd128665118221141d250e0de84b288ef0a34507411d823a0d7480982b705f607aa15bc35d20261bcca6481eb8e8e0ada08ec1eb171204744a180250bbe2e2c5a18a4315f6222c10d847708f251549918928928704740f58b89148654f41db8b850d1a388c5c687f51432208c4628aa68a33086480d82e10503209c3bf904483d707ac08e87470d3a1a24012951f050214643178797292618440a8884b066a208445f94b10c0215cc1db85a08a33009430889431096208422885188503547c34e8025161e2eec2338a53149e0a0400a4a4f804a177c5e78a1917a218342be886b297a2d5250cc62f04f20544a49494396161a340b842818f2e2adc1a38615202d04760f58281023a4c3200bc0171285271e00b8a5086f7005c1bd4091802e024231bc0170c6d191e00b86468c13005c30443f7802e0fda104c0170411164600b8590849f005c12742b7802e0ada4c0c0172261253600b8ad2928f005c6174653802e194a4a2c017155524fe00b940e9273005c789492f802e540a3dcc0170f7118e600b86388e33005c38c4127802e049a48ec0172881065600b8194921f005c91e490d802e3ae2483c017188123be00b901491cb005c9b048df802e37da465c0171a9d232600b8db6905b005c6fd4569802e442a2b3c017253d076600b81d889ef005c8e344cd802e41ea060c017018100d600b8034823b13347b58351004a2f2c308885510061f8c42590a72a3e2f0423388c917b6047448b949b024513367b584b90c2213345a9428185022f4c1a886112956547c5e0428183d613dca8f8611004a159c425885d20920a045a84567876e232a27bc6a30dde2f14a8f8bbb050218543068ab717a20d3e317827910590a060128d6528a20d3c27e8280899b00942414281a3d22d5a0f5c28111ca147c46f8017099a1bbca49945d0c5e192c1b285670ad213dc0f5863912661a344a248e9905616e2472c281127a132446fc69d18e9132600b84c8823b1bbc3178279023a20b60a886e285030a0427d88e4850320b427d9333050223a446f89df28ea276a46fc82d11be2c545e0810f08ce00941a890108503005c14048df8982161458886910fa1132628f925d227e13241b2863908c207ac2b4482d97a613ec4168585161d120600b869d0a3e131c24048cba9562ee245fc5952aa514667b98a56877702e496242818a3211b435182810775224e4878e708cc30edc2b7865f0cc214242a947d18fa24aa2445c21b0aea0c04a5e941a91133bb42f1482d91ca2762409c62f227d1fae06d819282a349340a88dac8faf163c7768f190962101401982408d1b0edc1fc89c72aaa29a231ec7d128450e9633e83a509ce493a294ce6d13b11206048913e804b009435c86bd178613e401286b90d7a2f0c23686b9004a1af45e181770d720094240868b0d762f744bf86bd178619a432e84ef0bc2296c5ef86ab10b61e8436d8abf29762c5a291c27925f202ea240c0250d721af45e1846d077a009435c8bd5076e309435e8bc32a7a377c96b8bdf17662f3427e8481162d135e6b98b8689031ae435e8025178619748d3810b120e4eea1a9c6ef0fd50d461db8bd283ff005c50c8ded006902e600b9030804b547c01240598c7a364a012c6bd0d762efc16480170d7a1aec5df86ef06a212043e0835305b2196c22b81ff177202e45c2865d06c60d9426b8bc10972009484f810b09fa1b8c7ef867b2262180c06e805889af1af45a883630bc2177c5dd8a4f04b62ef41de83b7048632ba240c6bd06a219a432e885d0f5a1aac5e090b50bbe0d1c5278bbd216e2d421a9c6bd0d762efc05c8b8511120db21a8c6bd0d7618bc5df41ff8d461bc435e86bb177e0d440ff8523249d0d461b186450dc907fe00b86bd03fe2f0437880b9170a1aec5df89330cd2197431787970bbe293c1a38365177a2d44060824313020c7c16c925283ff005c37886bd0172) (ReplayFast.packedGroup 6 0x28c21c2c389221e0e126c4c1770c924ecc27e867925d2379a6c0d33910ed082e10586029ae71a9c2f14d6f80fa02042784d4d89722b32142c6a910b61fc471182849a9312f41d78c2d985a216c354865d2a5530b63f88c2c874b0e9430046e98dd235240f68ad9856e2f2a374c6e915b20052374cbcb0dd235343594a85961a0ebc5424d498d4e162435980570dde35ba374c6a70b121acc34586fd00ae4ecc3178d490c024f546c186e89adf18bc30083991c013596023933c8dd30d743744d618d264caca574d538c5e36c26a8c35d0591353631786ef1cca3532616cc2d1075353e05e956e9a9b4bac6a4865b0ea24e226a4c64b20ce4baa6a3c68f0d72459c6a2c6110c2a28526a1c089287d35061fc89ea80d701ac0c783390dc934fe0a784b29a7b2fbc1fc8c149a770a4c852950c906720cc4ab4d3984fa0302322c31b2a6d190e322864301810a8602682a09a6f18346f04d358d32090c6a9901a9927097c18f4b6b96e619845b548e98aee324c4744161876e0582699c2591c7e082c6d649d193a23f12695c46d28bd0d461d78350982f11343714abb876e2aea603c4bb1805300630186050b2a1012285c03d0a151ba62028e870dd1093e127860294eb29d45284b31806a100c1fb48a9915201fc05c8b3100692fee32f9464973318443604b8d8d721af45fe4b81875e2f525bcc1bd067d2d8e30b935e96bb0cf483b836696b30edc4ec494392863c2a575c17709f211cc20184f28cfb02fca3043a98cfa19ec1d4447b90a24c14738882308f51b4e8a884aa8bdb1a5c36985ed10fd2b1e7b584bd1f0d2a0635c94e894eb12f44684a518c22185455b494387c63c32374c6430dd10ff633f86850382250a0cac52b07fa06522ecc5012085164635285910bb128dea398ef1128128b606a8e308907120c54045c38b8628da502cf711c2e0f8c70e49d187d60f9c7e143c380620f0a4d4c18b07110f3e71f83cf1b610ff61fe80c08a8b15147484977a1d239ac1c249759f0204e472b496b9de236c42f1495b9ef60f9c7bf48a98c06181404080b89127095488e838884cb099413082631e8909967ba82651e71223e7b183e71ec121b67cc826107d63d72382c3bd0bd519ae1de854085db0ac417645cb9e960f9c7a742ed819e098c033c2ed2326019a2c2cf9107c63e5a013c02707d60f9c7c64027804e3e522b7c03b007200120e8c0cd03a115161f583e31d2915062e58f3327b1120e1fc8a6488373d3c1308f7e882b214441183b30b4219ac738433b89f24b7218cc36b10da39520ecc1d9065907de132912083db0c640fb833b0d4e07b45028b7283db0cec308831903ee07b4a478b8122cd0cee0fb831916d612e4353866116e62d6402b83af0bb62de486a885b0fe2388ca8f8b6286330c6456c81f70c1a1aec8b3916510a2197c60b882304710c660fb860d0d761a9c091916483ef0c642f981f7115216140b8831906021a4c9e5810b0d56216c3d0885d03c24eec53a8f3b158e55ac42f4319802a07de34986ab10b616140fb88a90f4226a451687f10d4e0c64502861102ee2e1c2878bec863307dc18c868b2046120c3318bfa863307dc2c281e109f61c1434986ab10b6207c241866504722cda0fbc1f70b0a22a45c686930d56216c3d089a910b21ea40b88319060225ac2ed8c0714da0ceca508c0c86330c6435f81f70b0a22a434986ab10b61e844d486a702e2330c109888f0372256c4e84319915250e434986ab10b61fc46b28893075e00920fbc8a90d261aac42d881f10ba07dc6008611076e0c620fbc8a90ade1a4c355885b0f4226a40b8861112ea12e481586bf0d261aac431881510b61ff43d08cc326420434088854114a2119c5ae8aeb075a106c20a81f70e1615149529119239915be25c88a90d261aac42d87a11352218c40a856f12ee2e649594be589f205dc7064b998a8255125c6c8a90d261a9c5cc8a0517522e3425e87d097331a4c45486a7174612e4354885b0fe21f445d48b8d18720ebc27c8e231731223e25c888e8b7315f430c85b895b31a9c502c4fb187127ce1218bea93a3015c19dc747078a1a8c2f389c3045a08ac3458569123a030409380890b16554c0c7833b054d270e8778569234a030238bc6bb27d9161638b92d50b0926a68a581708e2f1c5c4548585097a26f24cdc4b9136122a635d860d09051c5e260858597ca1c5c4e1858502e11c5e5f286930d52216c3d08d3313361c5c69a89a88e2f2f9469989d1133605c445486930d52218c40a88590f52216c3d0949926421c5c6988d2b0426042c1a5868b140a408c4f9854113d21af4447c46716ba223c5754a7594ea52bc56c4d35a95e05c2699cbe50d261aa442d87a1208e05c2698c21b29312f963068be48e2f1a4ca4c871704be5452697c24316050f661ec85e297cb1aec8b2434d869a40fc10c8a8894a32f943308bec8a6314c45284d2d8c2a0ebc4494d2ba08e27da4f6c57d29790246351809080bb4cfc02e46618972198206bc0d713d918a60628628844b19741124105886204122a1c6ff0a85348627c93028fb71a8c3ed47b581c21ed2381c0310e052f5608e8bd4959701d45654d1981964672673c6b91c0532f6305872285af184416b41d3819a074a4a4c3af1291089635f8224995f034c812400983420022082c1a102091d5630587549943)))) (q (q (ReplayFast.packedGroup 6 0x261433986750d8e160c3718dad258a18044ff844b06aa0ce456f9035123a308c0c88613172509ee71b85e90de61bbc4c28c1b002a1aec3058851104638e4339804904f6251c05689c317ae084c9d54e398de6306c3058c090dde1aec42587f310a21f849d983b717ea0fd471184670a6e418a71bc6f318121bbc33c83b70c2238d460d93b30d762fd4428846720c652ac1fc87e12aed38d634182c9066a36b2379c4fb1872178a2b8c6f306ba15c2379c6f303fa0cbc37981df11c12cc613982a682f305e45984e318c2a212a715c68b26b51bce56f8b390c2a2dec7188c110d1638ac3d390a70d82217c35c8bf50de6307a718cadf167218545bd9035076e1f54a4d4e2ba95e29f270ec6b92051385e06691089c2b043c9d04e138b5e0ef2619cc3314651c16382811c9c1b178408e4e038bc20ef26ffc03b21e937ee2748df49bf302f46fbcddf08c52cfe2228b3e85ab133403d82d487a748e41e98fef0b6e3de26f6c1e30181379e7598de71d5a505454a4a9d953a281a6f3ca771d5a2b6a6f2c6a726191ade37b86b69bc310fc15a81a105c644226ebc26920ad1df6360877d22cd375648781771651373e34b831f299a211a6e6c301069650ea6e0c243295e0b847a84583821e12ec2c18dbb8f421fc46dd448189f612026ddc3130cde03ca272c27905ee1d844b089b7201a29b4026820521320fdc4ea84e4817729b405d4d9987ce3662447c88f1b6f0fbc7944db19e820fa47a24d9f8bc2015a2a7c0e90a9d36662b780689a4301e421a913c873b03e41ce86369717284c0e4834d869a40fc58082171559222625784ab08da2e2a202c13303d90d569128d99002a367c44480570b5a30e4377862f06ba180427c90e306aa10143a88e6e9113367c19c8d99002a4894750801f00a2013418d8d21031e1b146d88355111136c66d892710cb536c631685e29b3f366400a922504620b2402b4d9989f6489461c82308faf18443eb4d9186ba1ee26c7c90f067d1bce37993b289b70fcc26d4d8982ee4ecc33c83429adf08849254d61898212e44ca4d4d8942126c84040c9819223f26a3d125222a10ec83f83729a7700fc0348fab019a3c0269ac2e11a7534568778dae993b532c89942a59c7e406415243c380360f0a61fd37f0809305e0559248981b0b4470990b49273194449c4bfb9b223d225dfc6c507152e467bd843b1f052dbeac8958121692dae2b382aa9687409c1f383eb203916362c6822b0b6115f62be900e932318643078a80931f015401a466797aa14045dd42d788ce0b5a2d3cb9126620864545447b876611ea2d0c991131e086c4d045099686168223dc47b0cca199c28485a69687199c5a18824932308844c84b5381c62d4a1a6c59b06992d6613b81fe96871fdc2fb417584ea546208ac01b02ea0454a9b4b3782e60d0a0ffc4f913ae07fa56ac173022a064255fc209182d1ee63dc8960933713044cd4285850a3452536c033280124be9ac890e8fa324bc38c45cf9b5604ac186833e859747bc47c81908267166c099823f856e2b32099c6fd0d4e166c56a82f71482016c1c28213068e173c09982cb157d04ce2cd868f22ba21bc6f3885b10b210fc40f87a10f52255c536817116d61844180951528aa52fc190823f0c4a20fc3a681330fa1173e3538ad505ee1bf41c2805b0b364ca427d81e7032e173c0448b3708be243a59bd3d5099a40da520c59b0d4e016c52085e295ab166c566c23100b5082e12c825d04152a9613c8b5c925f09fc4974a419de209e41184a1d8dde39ba108c30b04210e9634083a493ef090c59748938b66178a3ebc61515991ede29891fa8e2b0ebc4ec460987662d622f8c5751a69065601681948423165c10845918c5a1f5a28dc2c10be10d8606a912883ff35bc0ff435f815a1822142c3e31a15016e374805b0de61a9c14282f71dd20c541c2836106be251c35085e2850b0a1400a8d5100b50a1638a805b850a290402d8a1d0dd2146c165c7b704360b2c2c885771dfa416c3498c3e8b231984606451b80b60a1452086e9166e301416593fc850b0a14353929903ce1d8456a8e9b11c20ce427d8b292596243c2a184450a35016e6ff82850ce2022c18a8a1d00b61d8417b86fd0dd2362444682750b222efc449915d10b241345528a5f0d1e27dc032944f177527de4f2952913ed224e3478be1289e27ba2c8c6fd1dd21a9c0ef88e111260d1c487886f0c2e049c01883d70b22178a05dc0bb13aa101255fc6611659287650e86e914822afc0b84ad583ce0cbc74d4abf966a4db41db8ae094db198453647b984f2148c1a08b9d089a1ee2552cef9293a2d0a520c8c5050928761428a1d2855016e27d81e70d4e1d844708e9b068e0ce419792cb00b528763068171118b0bdc4464225844a2fec8b347b78cc229c2142c6e9143a0a1437487b71ac229041db8661118a2cb45b78c9d104d29063308ad48f6f1ba41428dff0f6e4574431885b0fe235345668ab7102a0ebc99a8e2309fa4b845614285850a1ba450ecd47143a29e45208a31076e363c430d32325210a1614286e91ac22a944308a74954b2a9434987d1097a2afa6b0cb3516ee2b746b084bd17a9218641188610d563cec9b64d9187c63d2a142c6e9050929d61db88c48b530edc2d44285a8561a3c37f86a714ea29446c483af0509363e50e8a792936) (q (ReplayFast.packedGroup 6 0x1ce47be841d00263de47c28399056a01547078783a5023c1a02acf7f083a3de47b78283051a0a1c7988f6d00aa3a9239cc0e71efe14ec77d80a9015602b42b3826d882635d2004c0e71efe3e0c4398f7b001235d41b08efb019204162098f7c81930414009c0df1ede01cc0738f7f0862146c06180ad0152107436e8f791eda0e6415784070bca004c3c287830f12451c39c93810eea069c72b812d1ada3ada009c287055e09b46e381f100263cc44a691110192069c0d58eb70202395a36ec41d1c820e647bc43618342039c7bf8431015a0d844038413083a3df47bc884f27110d860e2851b01ce3dfc89c91470eea04b426a813b1bd603e43cc82d3a9b23de2082cf8505a63dbc06f8efb0a36039c7bf836110ee1f9c3f286dd100a188408246dd8a3644e43c543619df601cc0738f7f0a360d82169c07301ce3dfc218851b018602a415a80d70fce1f948a38817126e06ac75b8e570eea040471d400990e63dec7c180091efa039c7bf8f83081e3de47be839301b23bec0d080db1ede039c7bf84310a36030c1698f6d222223f2169c04f1efa036c0738f7f05a6142c14f8ea48a173c1c2858f3085a70e4c0738f7f0862146c461400981ce3dfc218851b0186117406c8efb01ce3dfc218851b0fce1f9489c82d31f620022169c0db1ede039c7bf80ad19520acc15a82af1eee3e147b685fd080e0e349bf88570dba16cc16948739f0625b44ff8f7d073e21cc6ba80db131d21ce7c1887312d9263e4c78f6e90e727fc7be8a471ede037c4394a47873e263e15a82af1f0a39047b6487393fe3df404e80e71efe10c44c7871f100a21ca4c7cefb0072146c4c749ff81ce3dfc218851b13fe1f9c8a38a471ede036c06f8d751df600e44c7c7750f92263a523c2b51f0a039c7bf85c1081e3de24ffc51b01ce3dfc2098d7501b638f47b7496d81ce3dfc7c184310b8635d406c86371df6039c7bf851b018625b40a0898f89aa261624b8f8092db1f9c3f291470012000403446378a36039c7bf80c308b9170e0738f7f1f0610c406180730c6e395c0d585c28c6f039c7bf8f830862030c05680ab014a18dc77d8f551ede261449b8eb71ede146c0738f7f131e1dd439487ed12d9263e0968daa930b146c0738f7f0fca25b606b841d1f0a202e2e08f788de7039c2098f7e8c6f3e0c0d0807301ce3dfc21880c30b87028c26884130b85146e0738f7f0a360fbc7c045c389623df228dc63701ce02b428d85c90de5146e31b80e71efe030c0568ca9130a3e0c4c78f7920da0e5c2d985c3092e395c0d5851b1ede037c77d84d50a7625b46f58053014a241a28dc0a50a3635d402789068a37039c7bf8f85056a3e0c21980c3015a01cc9c0851b10163ddc31285e5066a101c9a7498f81ce0fac7bf4985891e18de073895a8b9b0fb41f48f7907a717047bd40e781ce192c7c24233a9b24d42073c0dd1aea00e407080c3046617347c080e71f060f4c9a8863700d21b6e24984d48c6f0f4c7bd843d01ce3e0c0718f6f056a03746ba807301c23bec061871f0c6e205c0cd8eb687a717347c080e7091e3e0a073c5cd1f0208cc0718f6f056a185c06e8d75007201cc0708efb018610fc0d092970e72205c89c91470e5a1d8c1e993510db644840738deb243e291a073c0e11df6068406e8d7500e610fc06180e31ede0ad42e68f8104663de494b91470c2e44e41e993510db6263c0528ca900a2125c72b848b092a248484080e7006a0e7c20b8f7c8db7038424b84d487a71dd426a849707a63dea2e6c2331ef2038c7b782b501ba35d401c807301c23bec06183ed0f921c7c2e68f83087e068440b45cd8186038c06e8d7501c23bec1198f7900720fb43e487250ed21c84396914702823dbc0568ca90c6e3adc0cd84170c52073494b8f7d1eda0dac21e84e71eee3dec19a839f0b9918de390872d0e3e038c7b780dd1aea01cc0708efb0c6e32bc7bb862906723db231bc43d08723dec9be8f7c8467038c7b782b501ba35d401c807301c23bec0618ca9130a3dec21e82331f020fa43e4871f0e42445440b872d0342066c0ce8f831d6e395c36d810101c249f408080a5094a12741e6838d0c6d263e03987390e5a3dbc36dc0431e6108ce0708efb046606840ce8f830926395a119c9851ef610f40718f6f056a03746ba803900e6038406180a90e721cb411991210aa304b436d423381ba35d401c80e301863c1c2d7805507821544119498581c63dbc15a80dd1aea00e403980e11df6030c05680a519520e5c8478985091e125c2458f831cae135421f81a12242248478380e72102263a4c2c39720de038c7b782b501ba35d401c807301c23bec6548f81028226142518e5713fe10e47be90671bf6134475b93790bb64bc46f549ff833a0e5c06180a52242248478380e71a9a263a4c2c0e11df63e040a080e31ede0ad406e8d7500e6030c7c18539087e068488446f39efe256c1f5906d1ef11b6e77d84d5027647fc6f545e98fca3c0a2b8c1770ae1162615582a301162d622b8c6db25c109ee13d8057182229f413d8c1f0d7221a459c427b8de63024377827b18221a2c9d98bf50ae2306c30e8bd68ae31bbc13d8c110d164ecc2c4862f1c6a0e94a2f427b96721bbc13d8b7b0ae24ecc5fa834f0c22217c7d78ade8ae32ce4379827b05922dec18083630c5e302437785711762) (ReplayFast.packedGroup 6 0x2744ad8013077902767b780730b821b347c28f311e0e392a009cf6f1aea16bc7988f07055611da003c0f929b1000e0e2814109aa3e0424b8003038a135404e8b79013a07140a08f810db604ec6f584d501f204b4003955d1ae9001e75b8b911ef63e0c0d080cd01f201d400094d9000e3de491c84172272004c7be409d838a05047c086db17223e0c0d0813b1bd61354066812d030235d47bd80f9013a3df4a6c84171ef1027603981b701f20004a6c80071ef248e489c8013a27a107415689811efd001e07c94d9092e4d42001c0031aea07140a08f810db63e0c0d0813b1bd6135407c80cd025a462424b8f7b172208cc1698f7700e6105c91c8f7d2272400c89e8f6d058237747c24003838a05047c086db1f06068409d8deb09aa03e40668551037a06dc75b849717223dec03a8f77009601ec654818d0006083401a838d000e0f3489c913d05660b047b7864f1f09001e0008ca91bf2256a001cf7b00ea3db442092792006455c008800f22721e2491a83cd0506256c7f093508003000c6ba80db1ede00047c180131df6039c7bf853b0862146c0038bc90ed5001e0008f8300263bec0d080e71efe14ec06180a90aa2073a001c0e71efe10747bc800301ce3dfc0568413000d004e05480ab015a159c6ba800301ce3dfc20e84131ef2001e9c48f7c800713440738f7f00023e0c218851b0186000c6ba80d71df6037c7b7809d0a6e004c7c08f7b0192125c72b80fd1d1e001c75b40fd807201cc3ad9119228e1cc48e7874f05b6021a003c0df1ede146c003817b10e204c46f540c98002004c7bd8f8301ce3dfc29b8f810356125c72b409d81ae3bec0018d7500023e0c07e809d0b861bcc7bd80c91ef903f606180e71efe146c0008f830862143440487e908b9035e0008f830342039c7bf853b038a000c6ba80c301ae073c26a8db91f02125c1b08f7a81af00047c180e71efe146c6c0400381ce3dfc0008f830862000c06180a901b23bec29d80d702060684095850d025a20343b581ce81af039c7bf80011f06036477d853b01b63dbc28d80c3015a395c26a83e50ece1d8c3b591471a8e1fb469d8f7b01ae3de483685c91f09001e00186830cfe1a146548287000d00060738f7f00023de407e8fab0e3e1c9488a91250ed21e647bd848f09463e0472b81af23fa3ddc75b8fb3035237ac101817b1df5080e29e91c081fb04b400180fd0206495a07ec0011ef2039c7bf80ad015202ac26a8567013f10746ba400181ce3dfc0008433085e0f4c7c24007960a3db2000c00301ce3dfc00080071f02123c2498f7b1cae03f45cd908b013d03f60968003026237ac07e94d8800f12d4003814112ea04fc77d8055a1fe37aa003c0010006039c7bf80071df6080c72b84a31ef62e6c3b48e4303360152101c0e71efe001c77d81af0ea61fb478141af813e000a003c0030a3602b405480ab0ace35d43ba871f224a001c72b809fa3fa015619b8eb6800f000c08181dd24ad000628d80e71efe02b405580a51eee00046ba80071df6237c7b782b300aa3e0404f81a503523adc72b84a31ef606bc3ba871f222a21d46e4838d1bf63df20d7c13f02f637aa04fc03900e6000c28d80c323423c1c1018e7480ab3ddc05280ad0156001c77d88df1ede0acc0008d75007201cc001851b0186123c2498f7b1cae06a40d78741234204c43e98f071bd6372410180fd129a3df2003cf77033e00046ba851b01ce3dfc01c80091f0214f43e487250ed24702000c51b01ce3dfc06180db01b23dbc77d836b033e00247c080070002107a004c48f092a3dea003c53d028246cc3e4400381ce3dfc0048003195210cc217842d1f0a3dec7be849b09424dd2001c2af1aea01547c080d91df605040738f7f0a7a43d404f8f79055e35d406c8efb0012039c7bf80a5195200ec01e8deb1e62000c7c280071ef6467c72b84a5093a0e72003c09f1015000e0018007000201547c082af1aea036477d814101ce3dfc29e80db1ede002428d82b501ae24843f38e572272128c1e68f7a883f32bc2f4409f80aa3e041578d7501b23bec0a080e71efe14f406d8f6f0012146c69d87250e521da43f680d71f0a18dc04f81d106d20dac7bb86e121510abe05280ad001202ac2fc8efb11be3dbc03984fd0a36039c7bf80c30826107c20e8f7d1ef20e647168dfb0bca3adc1578f8508660ad436e87750e3e1f1c40b86270c4a0694ab646dd80aa3e040968975027e1ce46f542af8012039c7bf84131efa10747bc83991c5a179405280ad015617e477d88df1ede1b747b682af050e09bc3c087831a311ce605491fe8bf300e402a8f810012146c0738f7f0a7a1f240a087250ed218ac75b85f91ef2104c3c245f981ce10747bf450b8946395a273c3992501015605280ad001202ac02a8f7b0e721f9477d88df1aea039c7bf8413083a3df47bc839909ce451c940850a89cf002439c8d7501ce3dfc2098f7d083a3de41cc8dfb1d6e38b427380a5015a02ac02a8f7b0fca3bec46f8f6f085e32a424884930d0e395c2fc81a3252e3e123f2c0e7092a3dfa3c5ceb70f0b3a347be473981ce3dfc00480551ef6036477d84958926467c72b448b8b5e3c1a02ac48f0013039c7bf80ad19523e0c00485371f02004c7bd849509162aaa009c0a9015602b40738f7f1f0614ec77d85671aea00e406f8f6f0a36))) (q (ReplayFast.packedGroup 6 0x14f414e8f7f08fa3f847bc4029833e000c06587cd0051013e0738f77033e02b47c080391efa01e40048deb0582013c6ba8041018e040c0048deb009e35d406380e71eee0b040cf80ad1f023e0c01c8f7d00f20fa489e8f7b0e26142a027c0f11ef202b47c08153009e00041f783e91efe3dec04f922682a7039c7bb82c1033e02b47c080391efa01e40048deb00760334081d11f0f9103c6056818081cf02b47c080091bd6039c7c181c1000203c422288cb1eda02b47c080391efa01e40048deb0006033408183e90b9a3dec7c284a30576565472b4103801237ac01d8f8303820004078844511963db40568f810f921c8439681031aea18a4091c6571edd040e38f87810382000422288cb1eda00e403d8fe1099a2cfc141934f055a09ba078c0ad1f0200246f580031efe14f46ff40ad9f06123c056895b1f0600042228748815b3e0c2478f7b00723df40048deb092637240568e568073048c01c40ada11a230201ccf7f00723de400180ad0e3e3eaa056c0391ef202b488a91250f3203c47bd4039815a4c2401c8d7481fb11f47c040ad9f0200246f580ad1aea11f49848f78815b00240008083015a05ec0658f8301fa3adc0dd898109d21104204827d2526054471440fd815a3bec0048deb01963e04075819b08fa040c7bc876520ce1d6492140ad9f0202040048deb0006054c7bd83e90eea061c75b847d015a032c07e8f78830f3e040bd8f83001237ac27480cb20ce039a0a9cf81001237ac23e81531ef106067c0800908fa37aa0bdcf81001237ac01d800302f61cbc7bf417b820a05ae7c0800901ce37aa0b3c0091bd600ec001844108863df46b18f7a820b384c79880030002195c3258f6f1e0e3e1406782b50baa1c9c3ce877305d235d41418e6881e3123c06b8f82819700246f581671f02039c7bf810502a6059c7c08f7f019600246f580410106000c7bd84131efa02041cc80f11df605ac6fd8e871d6e13440568d9882d73dfc7bd842f1f02000c7c1853721e903c62098f7d0196000c29e80f10fd21da40e7862b034205ea0b3cf7f083a3de420980391ef9035e0048deb0006125c06b40699e62000c7b78f0720a500e60a9803902463dfa01cc0cb02d63dec21780091bd601041cc8003173601a488c871f222a0f3400881811cae124c7c180391df6061c75b81a702cd00e629d8038830f0e647bd816b0196000c0048deb008201a4217871f222a0f3400881811cae05346d5418180062e6c84591fd06e605ee75b8dfb1f0505ae22b895a82a725042ed83bc815b00246f580eb0e3e1c843ab872d02d600040d381a51f063ddc22588e5105a02b209fc8c11cad048e2208001195237da081cf81001237ac0cd83e11efe040c6dc847d1f063de425190671ef613441f483de8207066c0048deb01d6395c389847d0eb63de40b580fd89a2419a073c47d1ef1035e6e98e568193104c1df804f1ae9031600181bf036a395c1f28efa801332a46ef800880730314001877500721c942448f82815b3db43148f6e813f13ec9028c39239501567c282b51edd010e15680c08073000c3ba87250ed2104c315878a8013002401c8f7900863dfc02a809e808700240218055831a4c2a021c0391ef235d400084171ba2305c4c08f7c8013015401c8f79000632a4267907502923bec72b80cd007e02b4034871f0e5244943f691fd00123adc7bf8183030219646ba8f6f008621c2056c0391ef200041f59351244e3dfa004c00910ee3e0a02acf81215600e47bc83ed00aa04745d9810b015a525c091930d01870c046179320815b00e47bc8f8100aa42ac563813306a101568558f81261a042c01c90ab1ef23e041f68cab00aa02b448b860f00ae030c359862f06aa25aa061d43917b502b601c8f791f020fb48558be90506000c61c8871147a35d202aca99024500e602a8f7b000200e41de80ad02a6132c0a48efb1cae467c7bf84630e8e015a056d09b29b102762f18657091500e67c080551ef60fa400180010dae0e647be80391b9235d43e7818703021da477d8eb71b72066c7c18e432b123dfa02ac053244500e61f48013872610d446187748007000c77d80131f0225d409f8054805319447b74013805235d401c80c500e6004c7bf80031df604b432586571f0a3dbc15a8043010e1cac399879d05d60da48a287b5033211547c1404385060a1c1468f6d06aa3cc2014c0031df6062c0098f7f19524832009c0291ef610bc009845700063bec09680011952061c0be818b1bd63adc075895b01a204c409f803b1cae3e040d8804303de02b404e8f79071e124c7c192091eee0f3403a87cb22721d6489e8dcb02d60ab47c284d30ace11347be40ad834e124c7c1409d81a201d4654837f07063ddc7b7927905663db48a48f070b5e1dea021c01300063bec0c38deb027e3e040c58ca9240d00a600980031df600a40c38dea805304c409f89851cad004e04f8f790026395c0988deb1aea104c7be83990dad004e6ba8013020a000c77d81b1025a00042e781b1025600a4163837d105a40f433e86a30de22afa009c12d00863e0409f8deb1136027c7bc80431f0204fc6f583ef00264bc2021c457013a395c021849712b5010e6ba80391ede02b47988f07008645ec77140ad813e3de413684e71ef9027604f8f7900063bec0988deb02f63adc0d18d7508ae) (q (ReplayFast.packedGroup 6 0x2962011c023156e2c3c5aa893b004a429c4258a51004701345c480d717a624f44c184e517a21a2458786fd2a7a17d40808bbb178a1ffc3fe846703761fcc408802301e60c9c4ec40d7809a2e2417b8bd501ae2f448ae885b0ffa040433c817909fa06dc5e28641206e0d641ad890c82f321648268bd521a646bc1a38d871775040637e93b30202310c5dd41019bbe06dc5e240d784a235ca026c93d023a0da40de8bd303da094413c81cd01ae2a949799077015602fc31982f102f6093c4b3888d009a1a0433d8595077605e40808aa881af0da40de8bd303da2f545aa834b0d06035c96241cd823a0da40dfc1ed1bbe09e433c874b154906f65ea8b55069600940e68b0f037e419416c81bc839b2f545aa834b17a254f42fa8bbb178a0fe4192915b282506fe5aa8a5317aa0d2c1808b8704a22f3ca5087ad037a1f0486641bd84f222344db821307a2259a011cbd505ee3a6c9d98023038a2bec5dd41bb897614a20dbc4fd25c2199a0d8d48516d906be15b8d9e8353090c0d74187834e2cac0c381b1026606a20d8c1a716562c9c348818702662c940d38b2b030e1bf419d8de50d5a2a120d3c1a7030d06be0fe82d10001069617c8530830f061c0cd8b2704a205c458681a5165618346a441a98bb62c920d2c19b0bbe2c9a0cdc5b315fe066c59681a516564dec42c904d15de510c908861709fa061c0f68279173a4b1433e868125ae30020d2c19b165a2c342f0855f1649066e3778187033618bc732834e8337066c2f0817103362c94346953d1631066e59585b303da34cc0cd419f8c1a46aa0c3c1871656178459281a5164e06a457f819f15dd06a60c38b2b034f289c58680651cda26c20d2c1870bbe2caa0cfca8d144e0b840cf41a3a0364c3c2dc419f8b362a345138a130502406a0cdcaef144e0cac0494187951a18540cd8b270d22067c0c38c1d02e1061e0c38d5306aa379435983ab1859067e5928a130449061e54686a7033e066c5938057030e2c920cfc61300ae2c920cdca8d11f6176c592861315de04cc3498aff03362cb435c834b27061b5470e90dd233613046f0419b8bb62c943528133080a47a42f38e350db216420ccc4db25d5061e50994be8303024c13d417b85e22cc20b5c3b10c22086c3ea8d3082cf1e846984153843629920a4c643077504fe10d899c815b054c4d9813f015a26e42ef89b5029226b20a9c5e113721ba42f989b10bc226e44d6904b10ba054c0b886bb0c1a212a0a9c13f1aa609e41aa413f9376059c2f08153027e26d20b3c9b900ae02b44d94153936602b42ef89b8827f26cc2af89ac815b1a9c056813f1342184c2cd800304490526308854710420ec442f8f9f135e0d4c0b840ad815a26ec0a489b50c6a44fc0a9885b13361aba0a9c71702e102b64dc868f015905264dc8691015b0edc056413f84a251d44da41239c7e43b41514105921e07b2081c6190b7237cca2140fd9a82280a078c695277d039e2ad854b0a39035e30b886e81ab2a1c50f8a0b044228e2068c91514f22b7410b8b34800f052400340038b42000a066c17709f24f3c36f86ef0cf201242eb86491b0e23248fb8d430cb5032e15383390325032631f8d92818b09cc1ac8340815b2b840b8409f8c2e20ca049c243000101f63a3856880d3022c153405584c63f02027c25d20320a8a021c8e103fa0cbc0f481ea80771b2c02b403989f215c2014c5df1819004e98888270f4e0c44334841080130fb41f78f3f20de3d0a001c9a71366085c4cb4001802600e47be8079001237ac001803b1ef2013c7c1843700020fb41f58f811efe125c72b80e9035600a432b9103019e3dba000c04f1f0600ec7bc80091bd6004c0008efb000632a402a80d721161c947d595970eea3dfc06780431ae9015601d816a809f00ec7bc8013001237ac24780fc807704147bf804f002732a40008efb0076004c9a8920f1aea195c7098068802700246f5803b00723df47bd80011df6000c65480131b9235d43e987292b2e033c021d2771edd00ee4ad8f7f01a200e47be8f7b1b921f4c39480091bd6000cacb40178aaa5622000c003002e06840008f7f01aa14ec0e78767008600047bf803b1ef2013e01c8f7d072e0322021c0011ef6256c01c8f7d072644e400088751efd00ee0008f7f0072103c7be4001800200ec7bd9351008500ee01d802900723df400b8437034201e406b908b019a473a021c029002e068401c8f7d019a3e9c690403b800205aa014c6570c960152000c017034200246f580030002395c460874d21161d9c392803b0126073401489008077005c0008e57001237ac07480391efa10dc0d0807900060334881400180723df400b8437034201e40048deb000600ec066804f1d6e01f40db80011f02125c7bd8393013e4484690913907aa16cc701809c8003033401c8f7d002e10dc0d080790006000429c81670086385a04fc07d00020ab406084471f0a0ad4091404f819a00246f580391efa005c21b81a100f2000c269822f1b8a44643ab91cf0ec60734014c2df0245005e01c8f7d001237ac7c180ad1f02005c21a84391ef63e14014803b0f921c7c89284a3027d00a62e68f80802f02b47c0804f1f0a17340278f8501ce3ddc0cf80ad1f023e0c01c8f7d00f200246f58001007603343e481030e4a0acc42087691ede005c01480c51aea) (ReplayFast.packedGroup 6 0x1dc066930b05a60d3ca7d920b1d8e3aa414e8ed3128e0d9464a8ee4828754f411d85e1051618444b1814312490a2e145807900e60edc21387e121e10a2e03a896312a6140404a423ba19e01d403c895f254a1fec435860d0c22262c8ba897c82af1834762414380ea244ca1289528197050c205400d830a4c2a005c00b01ae0032062c9d5013309e4497400d8132003400584fb03ce1bfc1ad8359254e0bdc33c80cb121a02249b282d51d3d02d62f9897881330264466409b8caa3ebc3c8409991ce002c7158979001a13ec37f821900ea01dc3648231190a0ce4631400d920a002c0f388e10016190416c81e70dfe01c403a807900e601dc47388cd042e0a440ab878d0cde0bfc3fd833f067a361c0b782c312ba2d4c57184de801701c403a8079016a08ec062895d051622b495287ff214e002c482891903be236c46694af11ce0bd417787b6801702d411d80c5120a01e403a80b5047603144ae92a51006220c4c683b9051622b448c86970da20c941a387ff08ce1e6c0ef83d511c201cc03a8079254a20043c9800d001601dc47380150caa02642f28587107d026604d809900ea38bc04a43d5816a08ec062807500f22574952898d12321ffc233879b0aea015c4bc43b9816a08ec062895d09fa14048fd898c851708ec05a80c512ba241408784bb25c9031673680c50516006c25a807900ea50241d788f0851701e403a92a50ffe1fcc00d84b528123af41d78898818b39b400d84b511ea2274498810f00f201cc062423b816a25bc4a8801b096a39b40d388a1021e4b92062c45b075e121c1dc8422816b08ec27c80b500ea01e400a8177018a2ca44bf92c90cf231c4564844b128908ee57580db82ee13e4038807500f201cc03b86fd12fe192433c8c6718e230ac2258d8f1c82036c06e8e9e83ff19841db840504de1844145823b156a09445e3419789f216240cb81fe86a70d4c1a7426f8c2609bc25c83d39e76061a1e8c4cf17d233ba1e7c2770469065659480c503290f3656982a287331d1c1cc43bfa3160aaa1ddc8cf0126246a1cec32b149d09de019859704ed081611a820504ef09dc1ce43ab806a241c795439d8c0621ec30343998ad20aaa1c9c6c506350e3e32b8c3682eb05d400a438d988a1b221c4c18b177d0c9e430949a820313e408092e10a4e375200dc5df00364c2a018c3010d321ea441494bd064616f4232811b21b5006e0188eaf064e1a241c48ae50036398493a83dd12823a7c05e860106ee173c433401b8d120e2457284fb04da1ddc27c80310d3e3abc37c838d005e006c0b984711bd223bc49f84a906ee4174722865a871b13ec27c86f90d3e3abc193927b0d020e34300864d187a04ac369438d8d3e49ec342868109c61c3c6a743898eee13ec27c80310df21a7c2f08eaf064e1a2417b82b709ca09f461e8389025612ac44491512b124f521c4c02f0036166449f427d9cc249d49ea40318df21a7c2f08eaf064e1a240168031003e11bc62083d714da0e8c1d0930b04fa2b9417b87610ce20cd44d4427d92821be434483f70c02416413e864d071253240eb8f10870740341ca437f8b0a0fb41f48f8c86fb0df481d83e320590df61f683e9203d0dce34492a71d36039e2ae80e686c3208c4944355905a191a175c63901821b94163865a85bf1f6c2e942db8d6a147c89f864b0a390b4e37680ab101e0bc431d865b0a92562215dc3012af20d2c9e0825f1b9d0ace1d98e14855f1e9c7af42a58ba23f1a140c1a1087e01b2139c5751a62086c9924233aa92549a0d1c7470d3a1bb431786e318ea15a432d877912c102de04881a30466008c05b89dd137a0cbc2ed83cf0126276a0d1c1a3046708cc01280ad04e6268c309841084e708cc05b89dd004a09444ed85750c225192119c2330159068e2f08022816f068c05b8273023a278430c8280834709cc08e89e103462724011860b004a20ec43e94431379068e13981a305ee008c05b8091137a23a414041a384e6008c08e89e1012202dc4d189bd03460a062ef89da84e7178405b42338436024205bc9df016e009408e802313c2182c9e140b793be00942ed89db0d2202da048c233132e22443088273096a0a044ce8d6109f60244a15899e850308cc4cb86890bbe26640b086b90d7a267c4c984f90dda1b22139c233132e03cc13986b90c221052139c273133e224424080f3132a0a042ef8998850308cc4cb83b10a8e491441283f30fee378c711899284e72674119863d132d09be1db8c2c84db354400a424f8426270a11dc4bd0a0508ce2f985e1133a3584345803b133e1bbc2ed89990d221aa442d87f12766264c71183af01e5089645c9320841b04c46ca42038c2635ba0fbcfc7054907a67ff824e802f038400b41cd9a7e133a0dec23b10d900f601e81f6837712f469641b78c1a0fd20bcc4c1180d040629592e10a4e05dc062865281e7013401285e10bbe008c0b08a5481af131c2a184fb0d124832026ca2301ae084c0268a570c1a2964012877c81af013452b8a590dd204740118a5b0d1e0de4570404d94b2035c10986e90046286452c80d704261ba408e8a5b0d1e01345218c331b3a223206bca2314b200942c980230efa18548ba8a0e809b2964511805b042600940268a570c1a1df2026c04d00462964511805b042600948ba8a33141e1854983404d8266))))) (q (q (q (ReplayFast.packedGroup 6 0xde29688de801700dc01d80150016274c37e8071007622bc08080fc80e301c4134803b140602b4048807313f24aac10d88371042255a039c00b13a61bf401b89f50076280c19d8db280e301c4039800b13a60bdc00589d3065e1a2c153838912fd01ce038800b13a60cbc3b082f71d3626dc153817d213101c601d8015006f17cc039810b13f2002c4e981e709f600ec50183b7006e020c0c9816500e227ac0e190b32a6901c600589d300e6226c01d851524fe51dc81b403780e6226c97889f9076e042c00589d303ce01c429a803b015a01d4381955d023235a46b880370436074a03ac03b140618344f580fd1876070a039c9f90016274c27d81e7032205940ea80830076280c9dd89eb01fa18341db92df2a6901c6038881d0ff601cc085800b13a600ec50184fb03ce06449dd81652a6a27aa039c213015a52e4038c5f313f200ec501821312ad017e13c858f019203149b5403b815a01c44d5803b13f2002c4e98d51140e271435c8faf1c6100ee02f80570b6618bc01d89c480e3024400589d304a209ec4e2832f035100ee048832f0416024a005c03b140601c44fc85770c16002c4f5885f104208e2038c00b13d600ec50186bd015a183443584670bb609ec4f689c480bf176c13d403b801627ac35e80ad00763bc412882691356185436087950bb627e4650899c807709ec01d86110c2a27e48ba89aa8077002c4f5885f104200ec056809122ea51e44fc403b8076281c34a80ad001627ac35e86c10f2a217c85385e5135601c42f989f501222a7458b821729760b8402f830506061d741494071935602b400589eb10be20844fc83b7040500ee056800b13d61af41a789c5135604944ce400b8016547c503400b80760da403889ab015a00e4005407193f21ae4056822100e252644e240718c22420a02fc6950d7221ac4c88a810ff6280c30b8198801727e4501813f28cd0016002800b10b61aac34887870bb6017c038811c80bf0014005885b00bd01c6002800b10b622ca02fc0851166253a005c7df0f1e017c002807900e601dc038800b00ea1ba446e8615052a109441d82d908ae1ae450e897c80eb1e843c78213012a234ca4c88d4801701e403a87fd254a017c0058369013600e44a9409ba2ea017a04ac07300ee0a5a038c7df0129017e002800b06d207b2005c05f000a026c005405f80be01c40024085800a1a3c042409b8266017c4898693010b1aac00240718bb6527c3c3405f8016017c0388084812b01e4039809480e31bf4002807100ea01e4039807709f205dc4bf8c2b0c92036c33c8c7118ce112c5758d8722da041414f8314810b216c41a87fd000a01d403c808512e629049528958810b01d403c92a512a5017e042805e811f1384023408595b2001202fc00500bb1a9c2f9826d00ad002e002800b0be6249447581ed1216017c46b805d102624b202fc07300ee026a02ec0050d9606fc005c05d00be249400588ea80bf084c374800480bb23ac002892309724e9c485400b843622ea002c07500f20014005878d0ff60174952895c80bb001402f8085131a002c35c879300ba17cc46888508017001402e88e700be002c49580730be625e414c88cc80bb017c03a8073016a05dc02e8c2b1bbd0176002800b016a00e44c4808f1072220402f8085131a24ac045805d09fa484448c40b5800a01e4039895d130e20043f08839011e26248ba8979012b1844966408f800a017c4b980b480bf001448c8005120a00144b7808f11ce001403a807900ee017c4c4938712f2183476281b912b9017e002800b125600e44ae805f069e2632047c00500ea01e430a808f12ba1af4961408f85060054005800500e201d403c807709f205dc0478c7318d231bc20085fd072209fc198891d022a0cb4454408f800a185414183011c6242ec853810b2936551c32286b312f1001600580790bea0014a9e808f12a2236430a89491261023e00286bd00ea01e4952880310aa185430885e111b9017e1a5807500f24abc8ad8324801b0b0ca444005801a023c02f807315964c2c0c1800500f201cc26585e11b4a0ef423e8d9a811f54f404782792aa208f2047d53d001a1cfc0b7808f01765544065408f866e023ca7c867c811f1a242048c3f12c21a74568405faa7a0034344809500be1a74a7c94fb187e09e405d83370e7d017e04a808f2a7a00340398077017a04f402f81431afe055c2048ad112c1055e0068073000a01dc22094cb1af6359c29d88a1021e069a0a1c33904f2063ca658408827b0034a9e8095017a08f405dc25322ea2e749b980ba817b01d403980772aa238a413c8d5c812b0034039808f000a54f403a807900ee35e4565833904f2365c09e8143299635ac11d81571b4e02f444e88a70c1a02520abc07500f201cc03b86cf1b52111c6d1853b12a2055c4b44143801a01cc03c8acb00ee35e419c8d9702de54f403885331b4e4c2c2b4823b02fe36146b5836b123e1404491413d95961a2403a807900e601dc376945d216a13f430b86c902fe35ac05e889d09ba229a05ec07900e604bc09e8d5509263692047c00d011e2b2c0c1930a811f54f4006808f017a112c065825322ea0ffc0288204811f1024129827722ea4a72006c00d011e050a04bd2f304f20c341a083650291023e376869d0d9602241418689011e025c038807500f2) (ReplayFast.packedGroup 6 0x411c51a4085801e1a7403c89bf0bbe1ad401489e70126024203cc01b0e0d01de25f955a80eb0ecc33286bf0a1101c625f82b28087003c0218e0d1781010e353807100ea24cc58585db177a1a4403b804d293e21643d48b510602090c18f8347008501de58586a71566013410b8cc316a101d60998a5f16c24c7c58d830110b61e84a5d82b7158501ce5f083d3158101c603880251616047455986e90c2a084c3be4071869e07b2008c1750e31003e533800f17fa01c45f88011164501c600780568083043c6dd400f8bc22fc45918a67001e2c8c5fe80118c223c92007cbc307662d9c5338d310f4a208c2ef892917ed003609d80c70342240439087250e5a1da477a81cf001a003c21b8948801f01dc04281a1018e24043928769039e14ec6dc8dbf008246041b48283038a131415682dd00f2025400780710cae3f02007c0b5016e5224779807520810036002800d010a068406389010e4a1da40e787210e5a36e477a876f0e8a1c7c88b8dbf008246048a380730226004400780e901de03b436088511ce22b3c38d882f1072105c114808720ca0a1c16e9021224210ec282809b06420c7434c824c8137445c125809a810f068488b87b30f024a2482a90030a0a021a04dc09b0b7e197c2dd409b8e22459434d871c810f0ae41388357139a17bc126865f064501ce0d080c712021c943b481cf0a7601cc03b800d010a1c843968db91dea1c7c3d98dbf008246041b491471c62214485387e10142419403c8095010e026c14482b92006526428283568137415410a809a810f14ec14181c526d20b9c15680b5016e021ca449040816f52246da40b59db63f5403a8e8081370434002809a8143001442887e11c62429c0638041051a0b7418882e7021a0c0c210809b875a1c0203bc1a1018e24043928769039e1c843968ef50e3e36fc020918100ee0b74173894901e501de0d080c712021c943b481cf0a7601dc325807080ef01040d0918112021c843968ef5001a41943268076812b396c4804087829e024203bc0790342031c48087250ed236e438f91250f0201048c091471b7e020c0e28077010e028421d84371182026c71980951d55026e04d8fa314fe3f3473e8fcf096251cc27585e519b2129c84080f71eea07e4138409b80ea39e451b8e76810f0d1c89284c520060d245fc8ec30a9e01d4733407992021c7c3ab91cc80ef001448087250ed236e40d080c70e3e01dc15e8e5d0ab20b9c21d808700f201d404ac4971da101e67e680791f9d021e73c8e7700f30e7c720407792021c943b48db90e3e449403c843b118201dc0439051092e395203cc1a1018e24043928769039e14ec6dc871f224a44546df8283008246040e2810b098a0d242a7807900ee227c04a8f751b8617f412e8fcf0b660d1204ac0750c9639ea03cc08700f2125c7194087a0a23dd203cd05100ea0c6203bcfcd1cee3b4403ac14f1b55003604281a1018e24043928769039e14ec6dc871f100a1e04020918106d2451c6df82830d721af403a9289001a01dc03c8cdb012a021c6e185fd19aa10dc2894095800a39742ac843b18a6125c6694079800a194468e8079196639742ac843b012a125c68940799b86081c316958080ef01e435d8cbb0572400c138843b03e207e403b8cd280f31aec3288cc50572400c138843b03e207e4689807781ee021a006c6bb0f020a0c66f800d19920a2415c8ca504e222ac0fc8cb8801b003469140758d7a08bc04289010e4a1da46dc81a1018e1c7c8928dbf050601048c08075051a0a1c16e82e7118201dc05a8079013631dc19c8d0280f333046638c6900f2314205acc9f191e319403c8c4e81370b3c67d833918e501de67b8c8b197e0b3c6744075810a068406389010e4a1da40e7853b0e421cb477a8041230201d403880770ca233da03ac1a1018e24043928769039e36fc020918106da1f043d687bf0f1e1af411780850a761c843968db91dea1c7c4029117224a0da403a88870cd2197435e86b9064243cc149904f0142144a04acc610ca2317203ac6690cba0c7c2a7808700ea336c6298ccf18d601e60a788f880eb0a0c1628079291201d414490ed1935021e6538cb30ca232e2042c00503422404390872d1dea1c7c40280412302451c21f8281098a0b0483286b90d7a144a03cc07500f232eca448cc480f3081c19c825518d501d6667948919fd01ce03881a112021c843968ef51b7e01048c08369050601cc15682dd00ea0b04a448077999a419203ac28312021c843968ef50e4a1da46dc82dd00ea031c0208077199a3f0483282bd06920ae4000820d1f42370c73985fd092e3ee478f8fb680ef0ab41b48283291101d66788fbd20ca1944160900880e7001403881a1018e24043928769039e36e438f80411b7e020c0e2810b22420b9c21f843b09fe08bc0398ff51ffa40241cf86511c82225a039c075092e01cc7f8407582b202da039c0830932125c2468ce51ff23b7c3289373160a3632038c1a1018e24043928769039e14e48008ced12021c843968ef50e3e1d5c8928dbf034201048c0828300e60b74038906480e7001429c900112021c7c89280c700820684890843b1fe6230424b8e8880e333ac15e834905720b04000854f239a3ea48028dc31d123b842fd88b080771cac3a180871dea1b043d3803b01de549a01dc2330225)) (q (ReplayFast.packedGroup 6 0x52663c8c87189a32346518c83086628b2094c6c70d16035450984d90d16297c58d94af1585047e08e83770cf238fc19e40998046195c3268f590d1601241188689191233d46758de7097a33bc04c811d0d1601241188c8905f607ac068804d07b6123c67986cf121e338208ec049169a1a24195868b046232246f3834d01aa00dc56880d10696338208cc6c70d863d9c2904101826a31ea079c68902520cbc481405380a6472a075cceb01330f9c672404d8d161a242f140258a020402011c04d0bbe00945ab80eb004602645ec8b11023203ca072c83b0d8221f40724119843618443914025809a1784011802502c104062338ce681df1b043d3883b10fa1eac34a8575048a510c990834b25fe466c70e80ef0c42187c09780e281d7178402640999c1a0136075804d0132008c08c805681d7013420280998132008c08e804d026607fc0a480210cea0ef41db80eb1eca117c23081db1a7207a2075c1ff02660edc7b281e11f1502660848056812f02642c789d4809b2c54063802301e6086c5ad8301009a04745ef8697012e2f040128467111609ec1288bdb0aee206440e8956809b031c0118abd0c262d6c0128b15024a0132063c04f023e015a04bcb1502022af426884f90372008c309822102ee198c00a807b012e009442587f30d821e9c0118351077a47d499b8eb10af615e4075811102d24464063410182e62f6c027811d02022f7c5c7817709f24b2427e860d004a20ec43e921116b505ce13c8173171e1bf46c4417386d200e2080c94b0dfa04020a4c023027b377c0ff4097863608da03dc30b163d01ce03d80890116025c0b9816f029100de35186ef023218bc371879703823b3c2f3807309f205dc2eb80c1006e287427b80dd032500de27c80370fd501ce02e811902ce1a8c2f3805d027a07fc08c81090d461bbc31786e309fa1e5c1a3859118da1aac431885d102a01cc25c853f08ae287416c8dfd155a2e5435e8e3080e71f5c42f807282cf00e41a741578ad250444a341438b0215fc3b88094827b204c08cc05d03d904260278118813b222c35f827280bb01740d7823e80bb017411f408f83560322027c68b009e16b48ba8d9f0dde4f3c04e808f14d234ac19b84f4813b17848ba8d9f009e176c7e381af065607b413d83bb0d161bbc2d785ad045608b41e286a30e8e15a449f85e70812554c4a38089054e0e7419a864b0dc901d609e8a20809f17840d7832b0bb6013c08486e90bc2176c2f98075000206c404e88cf00ae0aac377864d18ea0e6204ec00104f6090c04e8b5b08b6388203ac1090dd217842ed85f3000206c402b80891872426c984818b031a13e45db807524fa050c3a384628287238c1308a8309063fea084c1430bb61784374827b0b1a09640d785b10b160cac1dd867b0be6015c0448c3901161bbc0c2818d006a042431c86e32b1214bc17541438d660aac32b85b10b1617840d78bcd07390396a219211087e0d2c18087c50f4e1c6c1b6836f2932427406981a101c904fe30a86c0827b34bc574411f8be6005408ccbb71b0618bc3778e00800b0014915403d800a00f208ac005023d044e0029108820b001485840fd800a188a036c00500d9028e00280a281ef001470240ed800a4432072c00512c9038e002892081b7001494640cb800a3922064c0052205031e002870a818b00143a040bd800a473a05bc005102d02a6002913c812b00143864087800a417a03acddb02b2002a037cfc7009d00262cd80750462177c2d3800914c201d40048a11012a15d40548a3480130024365808700ea36bc49c804300de172c49c86b5111d01be0048075010e1d44365804300de1bb445b83dd00662dbc05b86b5037a3ce205bd073091e2a9a04ac00905b201d458e8a8b0c264c44413877f016d01be00482d9010e01d436580430dda1a742cd84b520e6177c3268657046236bc3a8949306aa36dc1ee894109460e8c300809500de209c085877f0f4e0c5c58e80b7944a41145764009810e01d436580430b36177c05b8afd151608c42d38009144902de05b85750d96010c03a85a7017a184c98888250fee031486f8d5f05b619bc18085f716bd031603a85a7016e02f43099311104e1e9c2cd8231010e0ca4a4d8f3d168a0b8451a40bd8d9601d450885a70b3608c405b85750086177c6068a9b02ce024c34c824310561ad42de83e91e7102ee376869d0d120b7a05bc5df163a021c03a86cb0086166c5cb8ac5044208c4530800985c23cf435a85ab001236c2054c61304424c94a4c40a184d647a2043c69d010e0dea04dc6b50a8101d603a80a105b6026a050c075010e0dca03ac0a10dda1a742cd874726524c2c1698075123a0f1417585690b8d01d6365859b26521d1c05b80a903d601d205bc6cb0b364ca4376869d05d615a404480e503c601d2050c0b70d96166c05a80a101c2038c46d8074816f147c05b40b5816a374429280b78c96524a05ac0b50142037407080e3014a0e64325838f077e42d419c9006816b1a7416d86b68143118cac4940c813741cc36584cb098e01d204ac611076236f49888bf2810f1ad400d4075801e021403a85df0dda1a745f18b1d0b062e5a03ac0430766003c34e8079096a021c47b819b00ea10547cf861302e22a2c0d1930a810f010c04283b3001e1a7403c84b5112a0acc3fc821b0f4e) (q (ReplayFast.packedGroup 6 0x4762cd8101018e046606d804882030034024800f0dda1a74004808501320dc42c18be0810b01242fa8085018e26fa042c0850091031e180834b018e040408c87ab0f7e21f497f909d06da0dbc90882b10a0a14e40718d7d01d24b3a08cc34b0d721e8441d949926420464109810d023a0db416c828f134a0a8c306827913d104760e581c706021f043de87c30f5a413440a92ff213a510c908861b1c4a0afc0644119a6420434a4c804506961a5c18080491d8212141b7850703f61f043d692ff000a11a43cd859d0afe27942ee89e68203043c6e640c78696278c823810f0f3e1e84061904d0f7e510c908836d06de0afc0d0843f01a6028a04cc5e1009301240078037018d01260068101023a1b2c06381ed00ae377c0248beb1de218b494a858f0d4a0e4413f84b10481012600686cb018e04641418057023a377c5f080990d96031c0808057023a2e545b0804904920c041a58c270972469c713945727e221e408681cb087e023a08cc00d023a031c08081ed0232377c08f8129172a2d845f0834b009209445f58243049212e408a88788253013c08c411f82320474063810103da45d458d411d801a04f406341198d96015c561800d018e377c3308ac08203031c09980c700ba015c0638acd12aa031c02e800f01de4ac45f640ef801a13944bf40c79642031c5f7815301de03ac5f380c717de184425b847a81f7184435c91f5055e2e62077c043018e2fbc3088b210e462d92075c00d1bbd03761d9802281b717845b040bd81de039204cca8b04de2c6a033c21b0565014e2f08b1a809b18445cc90651fa2421c38d866d1925012e3dd80c480930c041a58693090a373ca8a85390e36513201fc0d30342021a006c00d007e128c026802307da1a2c0258049077a315c006855518fa0674080864b1a1e0ad409c80cf089e12d4339851510a6341c21c80db007a32b41528c908093012436180528097013401183e9096a003402486730d8619dc03384af0096014e32d85c11f7d012e339804d096a1a2433b800d00460fa403384af02b61a2c563930d07da0ef49138c4701ba386448b804b00a5019e0ad868917d2128c624814719c9014e024868b0ac9012e024804b27f10136345803f007601341de8d0a809b123c006403f80460ebc011868b077a013400680490d12060c6688d05002e15343258c7d099e343c249812d056a10f462b80e319c603a40aa8c46801b19cc33b800d007e12a2026c28507da0fa4682403f80ce00340298023009a03ac363868b0d8600fc29a84610ad60ef404c83ed0d861b1c2b586730cee12b408c815b029647fc62340998c96033c33986771a4e0ad421f84ad0296352c68081ad0d9e3f6c05e403f80ce03ac0068fe3009a110c01f868b0d120f6201fc0230ce61a2433b83dd095a174401f83ed17d2056c0a38c46807f1a246858cb5007e0cbc195812d06d20bb2033c00d004601243458cd9077a0402006c68b077a03ac0268053001a00ee1d78022801b047c63e804919a2033c61284b5004619cc344867700ce07342678497244e04b40aa8c5701ba311c61a856f11820034892803a80cf14d40338099087e10dc68791771a0d026608f8c7d0a6a019c04c864b1a1d026624b8c57026a14d40d0804919a2033c34482b5016e1d8c0b483691ab1019e08f8c7d0342012466880cf1a0a192c21d8d0f00da0ad43a680c5101a019c62b811d026a05542b18c4680cf31f40d086c7029e144436782cb19f1014e011804d01d61a2c0298c5f00ce349424b815f1a2d019e011868b07da0522029c6730cee046c256811b00923374345868900a6098c2f18cb70ba23682029c11f190204d40248cdd0c9634a415a86891fc6343401f806706d20caa026c04d00a6008c345849719ca0f8c22c405380460264363868b0d861a24677856b07da0fa41e88ce319ca014c0b1409981d6013404c868b0e7633bc01183ed08b102660248af50d161a24011809907a215841de812919dd02660248af50d8e1b0c0a2814d01f60e32033c0cf00cd01363398677095a03ac67980490d12315466581ab0c9633d415a843f013204b4870804c8133012466580cf016e1c7c05e908b0d8e1b0c2ea856301b632241c680990001057e1f18149877a3432094c3ed19c503ae0b9814900921b0c32d868b030a03ac094802307d60ef40c541299a36125c68880231a3e10ec675804919ae057c363868b0d861a241f184cf1a1215b41e18845229e32c467e8263056206b444983fa81d70124361865b02e606140a480eb1a36125c0a7812881d7008c02486c30cb605cc0c281490ce619dc1f5818b0b8212a40a780ea8317342c24b8182830b316c6d080230b820fac62b41839a0a0f9c684417382360124361865b0d161a246d0816d8b92178a0a4c6730cee12d40a4811b095905260a48c5b02da056c625416d81f205b40a38cea82db01243458689072a55746758c9905560ccc02d8de6828b01240a3814515e905a60d081d082930fbc011412981d6008a08fc68905f9047634484cf0a9a3682080c04907da3342079d307147d0266028816c809b040462a4049823a01342d982d90d1619d4344804905e60bec1188f5903d6193432b802301320ddc1c0832f1f16047ca1e83db018203cc0a48de7026612f4068868b0d12379c8ae885b0a561e843f887fd0251) (ReplayFast.packedGroup 6 0x24032815b032a01c430e8213111a014a02cc1190011014e02c805302a62a840044053850605340a381a302be06e40b8819b06961a5c029819910d641948cd86d5167a03943d480d3038e141431090b9010d014e029815381d601640a6815f0332051c0d1819b06961a5c58b405982a6070a014c02900b101ce014807281e700a4079400b8052002a0e6c02904f5072e0148de6838b00a454141c3805234da0dfc02906a106f60148b8c837700a446841b9805253120d8c02912e106b60148ba4835300a458341a780522bda0d1c0291769066e0148b7e833300a4605419780522d3a0cac02914dd062e0148ab0830b00a4573418380522db20c0c029181d05e60148b8282e700a45a0416980522a520b1c0291435057e0148c2082b700a451741478052016c004814d184201bc6059403028d054e6cf814d81d600a4a8f800918160054a76804f00b234dc1db8467275e39c201bc9d7001100a601b8028829738fc12c82d12a3100a65e58028822f045c0c7414989da0022092c6110b5104560d9882d16d5043e011848f002e150204cc4cb016a1c1202fc935054d01660928099175601bc02c8c0316660454005800901322eac60c8179021e176402f8d3c822b052404c8bab00b203ac08a80148293026402f8baa8133026402cc0591a6e049400486bd0292002c599957316e9052609280090292300c02c8c150c3a008a0a4c97b0991049602d8bab02321bbc04ccc1901d6026208acc19180604540928009028f5534011412583be25ec27c93bb0e0605dc08b81950755017e53b8b3312f601645ba8c190d720494462809304f20f3c13b9359011601a412a805f0f720ddc0c0412595b62344092409998062dd408a80991d8207244fc409996ea04b40a38c03022a211c760887d10fe07143d087fd0f5a2ccc97f93211852042ca9c8098828f0d2c5ba41158a6a13f49708ad6812705dc27c827900720d049ac835f121d01ce3d886e70dca09ec27e86170af9016602c811515b501664bd805900e6364413d81f716ea0cac0498a76822b547c00486bd0d462ccc14185e71c6a010431781151bea2dd42c888d110d6180413d84670ae652f20a2ca9714622be45848519167504f67f68fe709a63b72099cf5b07d23d7208fc5eb0045003600683cc823b00349e74119801a4eca08ac00d117d040e00689c68203003479740ff801a3762077c00d2415036e0068ae481af003407f40c7801a0e8205ec00d0cb10256006868680a7198c00440499be20252014c02901d607fa020c62f18b100a60248023008200dc05e84bd00a6216c3f8802903762ab205ec12d006e02f45788b35069612f4a548e1110f2212443284fd034210fc3e28a9301a60ad4089850125c2002205ec12d006e02f425e805310b621943f880c703762a7a063c7f1006e031c0dd8adc818f386c18087c528ae4fc41a588791c4e2a4c21f82b50342034c6f780a8817b12f401b80530052216a056c0d3010d00a63f881ed007200a2020c0370092008c25e8041166a012401184bd00822bc40248023097a010401b805310b61fc405681bb151d02b60248023097a01045808049004612f401b805310ca1f1442c904d10b61fc40f68a932886515c90882d90c2e071427e8967032e550c0044041806e02b405e82830082014c43287c510b21ea4826885b0f42270464b89cf24225264a8a8a930562097c08a40bd806e02b434786b900a6216c3d088650f8a216482680411382325c4d389cf242252641b688491c22068414782e305ba10fca1a8112808300dc029804110b502b601b8b77184e27ea04cd3bb00110176006897e80b700342cf4053a5b21cf2024c06f00a604cc02e804900b62dda03bc1770011016e011805d180a412c431881510b61fc43d084c300b6084c8059455038a042c9dd802880930124011406f801a4d6a029c0230266017459a8049a2ba216c3f8800d0dfa4ecc014c50f001301242f0805300522e5452280091396003e03280228013008c0148053148a0124004800f0d722d141d9869f0996177c5cb8afd0aea090c49480311039014e011804900de178402980db16360ebc180807680a7012400d85e1077a008c1d880530462169c35a8f4880a7012400d85e100460ec4037812d05ee3ba4029861108b612d437c80ef01323dcc41287e3102a10a48058083038a19c47ee8383031d0266011806f00ca298a029c0530092006c03784b500462d7c0c38301021e0ebc909406f815a02640378090815b012473689be813301242f0806f004602b40b589e480df39b4024405381ae0122021c541004500a6014804900a600a40248009001e1ae42ef8161163900a601480490012003c02180670c2200a2033c6b90179010e02480290012003c51a821b076e03ea014c09900ce0124265804317c20464014834b0d960c041b4804914be30c456185df00462fac03784b70486040c2f68f8917da185c33e82791801010e08c802900ce012453584fd0576297a014c049001e178401481e517c100a6007804900ce178452f804302320c040148ac31b8230c49a28bea805301242f08a5f016a0ef401485df075e116c4f98f8e810b003436440678202021408e811f018e2d8409e802314ba12fc033413d810a040435c86112af504a6180834b0f45047e2fa8048823b012408e86f70ebd)))) (q (q (ReplayFast.packedGroup 6 0x15d419981cb00fd00b619981cb0059014e0608209036623cc004404f83ae37b201cc07300fa021a00fc01901d6007a013c05f0011007e0278029004e014c2bb801f00ca01dc3088039067e1a1404383f325f5009e00f807700d1007e00f802700d309e401c8340804f007c027802900a6184401c83f90aee4bea00fc165009e00a43088027007201a435c80f300a62e7400f861701ca3b2443540f3809e00a430886b920c254d2034c04f005201a4308803904a2014c2bb80f307f24bec0b2805308ce387a034c06901e7019403b804f005200e41a0833f04d209e43428053010e0fcc9c34069809e00a435e80f300a609e4308803925822e741a082ff0c6218cc0b7824f00d103ce02780290c161af40e6857508ce007c43594bd02f103a6a29834081cf00ec93792bb036d022603b8065011103960c081ad00ce060a01ec03d0e2903660508e08819b11041ba40bb914a027c132402387e2008a05ac3cb004502861f18022813f0fa4011409b87d6008a030c0610045018e031802281330ed40114095897e008a049c4b7004500262778008811313c4004408789e60022041c401001101f6201800880f3145c004407388e60022035c4750011019627c800880bf11b400440479306009a01ec59b0c110096067803c803f006400f8617004a00e45ce401f804e06a46cf802902e61ae45dc801e808300646cf401f90fa007a012c0390082135c0048019004e06a4075818700a6013c014857702e6069c34b834b004a2ae417f9420808300e4075817500a6013c01485770c1600640b983f3179a011c1d3839f09fa38a441e833f0682073433f8391034e090434b8b62803f510c0d3401980e6008c34e85e100fa0da400c80eb0bce0ef40209329003e0ca43a383c51386055c536900d072a0a7c1ee85410c963274035401f808201cc2f093290d3a179c05a801f29265034032864d123a171a00fc01f008201cc34e85e12652179c0448530803f01cc2f080410032017c00f95250131017e03985e100824ca434e85e7034a1592020c0730d3a179c00c8c0d0bc201f41b480eb0dde08c400a862f1d9e0b240208e35023a0844a9e83a5012a05442ca833900be020c50e9183215e01e2041c0730d3a179c3bc84f700f3045c093405f803201cc07580151c6a02ec34e80410bc20ef4606802300fa0da419480790136195c02f407380fa0da437786a300e61bbc0758019039a005408480290232002435e816080fb03ac03e80830352021c0c580150212065c01483b7064d021e03e80830dde1a8c039c1190072059c004805308ce01ca041c0eb004e09b203ec07d056e1bbc03e81190012008c00c80eb01060ecc1a78467010e024c3468ba28127119cab187550fea2ebc1b08a4c810f061c3aa8170810701f437781190012178401180eb173e18741a78ba880fb17841188023003203ac0a5826d002a38d41a6862f077a02ec03e8a4b16962c0c0b58ba680ff322ca32407d97f61ad41be813306fe16dc1f68f6080e33c3435a8f2280cb1bbc37186e706ca18e202fc2310f6a250c7838bfb1716024200cc7b106ba176c3d880190bbe00e200cd1870bbe072c0dd823100321ec48f4863501d600b400b802319161a8402f8f0700ca17142e8800b02022fec1cd92f102b9017e079815a805b008c2ef8f4f0b9607142e88f06803318d43778e650e8e00642ed85df0052002435e8023014215a40dd81cb0762421a00cc02301d600640168081014a02cc76784631daa00242ef85db0362014c01483c108b635da01cc07d06a601f401c90ef0126017c03e803905460bc415490ef004e01c404583f716ba2b4425883fc80fb009c02f803905460aa417890ef01d6013c03e807f24d2022c0048b5d0cfa2b44195833717ba0ff44838397037e04f203fcb5d15a20cdc0e08d6480fb017c01c82a321de0d9403e403980be00e41b28363009e4ca4351874702ad016e22d80228073017c02d804f004e00e4014861100fd00e601c81bc80ff00a477881cd0aea084ca324069a69a05ca02dc04f00be016c0bb8d8921320e4c11a405b8426014c02780290012016c0b284671575016e02f805b068601a40458c7e80e30c3459b4069809e0c2c11a405f80be0a7413c80530672016c02780290326063c27c810b05ae002202fc05f00120ce402d84f900e2064a02fc279009e008c13a805b0052014c134805f0556020c034407184f2013c19a827506720b3403f80eb004e2f9406684f90e06022404592c90756040c1de81c1128a112c22783a880d315dc30583f9033e0ec41e3405f853e08d4028805e80b7009c0d9805b15a20bc417c804f26521d1c060405b80d24c9c043805b0366009c03881ef2996036408a82a712c2084c134805301ca1bbc027865b013e00a2072c027215101c699381b3004e077448e80710cf9025e335802280d3013c0344087809e021c034c2cd02f60a8c034817d24d9021e0d980e1004e0d9c038d32706c61a8c4a3405b8df6039c042402780de1bf4013845705ee0e140d781bf00b600240148ee90bc601c404b805280e32d1c41287e3036d009e17b86fd00e2077c1c58385024606bc1de805b025a008c32d85c7010e0b542f18155029e18b42e48a050a8a42844e88027168603a406782b11546023a043c65b02da047a038c00b004606bc01482f700b6) (q (ReplayFast.packedGroup 6 0x942da802725fe0d2c18086b90f8221fc1b7836d24220684171884b051e0c443cf881901ea032486284670145009e1a586b9004d00a61a583010d724274013c7ab0f5a1e843e0949906da0a3c41d40258602186430f86210c2e00a4121800b025a00ac1a582bb2942009c3d587ad03421e843e09499004a0db2015c0410d9603640728085001b2e7496282790056043c34086830cf60a6c006402b911a2e749628279022e1a0c83b402980520104070402986960c0430f86210d2a005c84e92ff048e00840d5801d0f7e1e841899499008a089c3b69125016e01842b1401d86de00741b640219d824f0400ec19d0159005e38d87ad110a1f0485f836f007e0db2008c30106961a54013831f1b9e06843d587ad0f421f0469880ad06d9000604680008017026c00040078002023408f400381ba2e02000c053000e014c000800300f6002c6e8812a8017000c00486570002014c03c80ff0216125c02080f9201a0f0c783802d00e204ec048400380a6000424b8041012d000603c807700320104001807d0d7200040058d4500ae0de441d8f4910fa284c06a81092422017c035400b808203a4141801b077a0de40058189031a4f946df8d8a80173a0c7038131012236fc0ac80ef1b1500060018077008200ac000823114da4034141801b29c20de40328e8300160a846c58dbf025a04c41ca8e06801700647da82b1019e0ba43ce800b182e374493a80cd01a200847f28fe7086a03f2005c0e9002d000e03b804100560004074800b046229b4806801b29c2000c008801780864e3c32d401180ca0104a708eeb003201dc22b8c171ba249d4066864b01a2007400885230e320144014801702fe00d2014c1591bb627f402e802880070104a70865700a6000c0218941091e4e3c1ee800702020e546ed8072801701041de8077008200ac78386570006193408a8019008600cc081810f07ae002c02189410116293a019c053091e25041ee83a30112180406d856902de00da015c25b04b202fc60b80331e4e016200ec00100aa16dc9cf4011806600ac00e8010805f00bc015801d017209fc3014119803201f200ac015028901d600a8074822f00545684115802a3452089c0151549043e00a867c8217005439d4109802a0d32081c0150ea1040600a94ca81e7005447640098d3e0022074c6f50011039e00a8ba081cb00545d440e1802a292206fc0151179036600a892681af00545cf40d1802a0d9a060c015160502f600a8a208167005458040b1802a2c22057c015149902ae00a8ba6814f005457440a5802a2d2204dc0150651025600a8a4a811b1ad40044087802a2a22042c0151559020e00a8a0c81030054557407f802a2eb2023c9f715e1007e0048065261500463e8817480171f44008400789960022001c00921be002c00480071c263d3c00183bd2a66177404882570835000e00485e1000e000a005cfe90012001c2f0803c800f00240038f0f0016080400f81890d620212005c00b012a4002005c49700ae002a003c14102762e148008e0b000e011a038c009096a1ad403880a11e1501f6004930b001203ac53880650d7a119c0498acf00f9016e02d90c080fb178453c407b898e002200dd30b00110056004801b0d6a005203cc5df001101de902800880e7018c04d8f0b1fce3a0c7f78fed0872067415f853b022501661ee8042808f125c02140158012177c2f0801b0df20ef4039805900f6075c0f1810f00ee08c453680ef05ee07f4023827d02fe0a9c00a8043059a260403c813c80ef0ef403b407b801217841de8e9b046201de03c8f4880b30024039812d0bc20ef400c801b0df2084c03b80d100b20e1c1c59123058e0bec00a807d00f6140450984fb017a40da03ec48f167e010a02cc0090bc20064039821300ee03441de801b0df2079c0878a1300f6140402c407b877a3fb403cc00f06f101de00486f900f101ce00485e1077a1be4039803d012201dc7a4800300f33a6c077867080ef00242ef85e10df208c44bb82f727b901ce736800880df3e7c0b8405f8a02017a035c0090d3e13f428084b300ca25040a44035806a04f2034c077067d0176500850113e1015e7018008806b028401a4053a1560022027c2430bd900e601d80931c4500de04d813c806b3fdc76f84d31fe100b606c8e0680530fe4073402786021a5c24240219fae02847ec401f9d1204e4800400b9fd202847f940098032015c00486bd003e002c014861301ba072c843401580ca0172005c01f0032002c0b180570052061435c845102d1002e00f80570375002603b801900ca002404080a5015e02c40598021011201bc4a2400980ca021400c800b00de0054013807b00720024342806b067e0d0c01a82cd03b10026032803900f6007c004855703260cb4034808c804f0194013805f010d009e005806f00ca021400c801f004e00242ab8193065a45b407480ab0119009e005801500e6101a00ac06500f2009a005c065010a006400f8015005a002c0418089010e114c488402d87220d0c1a086831d69002e032801f002a00e403d802d03220cb438c8907006a0d0c01b806b01f22b540e08087001617fc06b8491014e07d2016c065005a02240da91e0805b007c00a804f123a019401c807b00a6037c070802d00d342a438c402d803e0054589831b0d6600a40dd802d039a) (ReplayFast.packedGroup 5 0x28ac04a801114f6182c0334011918e1b2c006400b800a1844005812d0d2e000435c8011069621ac70e86d523361ea415a80d3087e0684054804b0e9a1894a33825f213a0c7418481208023000435c80c1210634c2004c001000a002400880c1010234c43d2882314e90046000834b00222a443098107043234d43df87bd04d2207c8268f4d02e210342d1401180020c0410d82bb0252228c21f81a1056a034c02587090c4900265158095142e184c033400580020014003c07916e1001600080790d7228ec4348af28003010430c80050d72004400286b90002058451c40018d96185c00b86170b66002410580010176195c1de8006802f08c4775800c801316cc30b8619000a010435c8009002305845b94009928203a436587370c02181432d86830586044c07480090e6e031c32d810307b9001600880050c3205c430b8041016603cc2d986cb017a01d400b800d010d005e02085b3050617c410c82310142027c0008f391eba3c9c12c4011800a004430f8621001604b41a5801729d6041c12187c10f5a528418e80630612023a00bc0410d7205845144011800a186430b80110d9605c402088ff001a2a3a008c0050c32185c008859b0d9605c445a800d1411004600882430696007418e8575002e0c24121834b0c3e188434a80210b7a20ac418882f0fe21f14440836d06de484417281a101c603140978137039220348d8850c8043046c00083c9095613f476093c1026a038a00ec5750022005c184830704860d2c30f86210d2a1eac3d7871b0f5a207c41788850f821cd4908836d06de0b940d080b501da087404c85a4802f1a5435c884d0f565282008c00900020d2c30f86210d2a11943378011048652846e787af09fa20bc1878734802319bc1a586950022005c190401188ca0024000811b22b20082002c61f0c421a5435c8301000a15d401280010012008c1a580110486005c97f811b0042007427e87bf109a11942564023800a008c04e80250b3618643658617015e020c06f800c8047002400080050aea1ae401185b7004d008e00480010aea1ae401180278062207424f40238aea0374234846b004e088c065871f0aa6209441387d90fee1e9c9c9904708f2008a013c20f2931008e6ad8022804b0014a4d861304425112002c6190c2e0094002804101ca03a414183010b660004118810901c20c4412187a522c2099c16c865b005e1cdc12c80ba800b009418086950d7200a42da8247004e4bfc01590a71086526410f802d2782411c0d580f508d20012016c0250c3e00a401590a72932009c97f86b906024c841a5828f233606748aa8def00d900ae34a86210c3e))) (q (ReplayFast.packedGroup 4 0x3ac4f78093003e140401e805a80230044009800d0232010451c804101c200041419443217a21f43d09321008a043400f814308ce005a008c0110232004c006804100322b7403f8dc116ed0046009800d0d2a000400e804101c2285451c801125fa42f41478b3c803b0104011800d004200040098a87153e0b840788347003a0c4417f8024803b1ae400e402580d2375c19e40238082004c052802180021ae4009800d0602090c6ab8041010a52bc00ec7a7027d006e180834b009d004e006801b04361844009401b8032006c03e401780021e6c3ee400d81d600340c38093003201f40208a2901ba007c00ac50100b5003600a800d008201e459740158082005c2d9800d00322cd40008af1008e0d2ca2185ed10fe19b4224400d803201e400e8b3b093e006403c801d16762be400a80dd1212166c40e88290832185c006806e802b006400e80790029007600b86b900f200741a5869701ba013200ecaf300371ae40b04017803202c4020801700f2030200bc0b3017a000405384191056207c24f401181c20d2c51c400b86964c84061879f0f4241343d487bf2886484497f836d06de000421f82b50356034c082804b197a1892004c1f30091001603c800500020024597801b14e602ac15d80650a0203ac5ff4009800a000430b80090016) (q (ReplayFast.packedGroup 3 0xc0008005001229cc003830125fa42f412f8d5680130014006800301ba002410d80fb0019002635c800d000228ec180800b0d2e4bf4a2190bd1aae044408682b110fa007c00484670af210aa003c001000d000e0758001000601e407340038126000c000800d00f2025410d86eb003d000600980010082000e00c801f00fe03ac06b803b01260052000c04101d60034008801300061a54000801b003e2da428086d110fa1fc401c40038026000c00c8c048007024c009800f025a00340088019003e2ddc11283010222043400182430d32119c35e847f10361fbc2bf85810f5203da007c011001e010400c801313f6) (ReplayFast.packedGroup 0 0x10403c8019001a00040018c1316fa0464698821b0f4a208c0924003801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38014 : (runProg 6 (evenMask 217) (s38014,get4 s38014 0) p38014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h38 h42 h64 h78 h84 h90 h91 h93 h100 h102 h106 h107 h116 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u46 := (R u62 (R u42 (R u38 Z2365 38) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38014 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7759 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4897,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,Z5839,Z1911,Z1911⟩,⟨(R (R Z2766 u118 118) u125 125),Z7124,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5188 u84 84),Z1072,Z1072⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6338,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7247,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4298 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5346 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2404,Z6586,Z2404,Z2404⟩,⟨Z3317,Z7418,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z683 78),Z4702,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1649,(R Z5505 u91 91),Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z6981,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,(R Z7593 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3778,Z7803,(R u65 Z24 65)⟩,⟨Z882,(R (R Z5075 u84 84) u90 90),Z882,Z882⟩,⟨(R (R u38 Z1945 38) u46 46),Z5871,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2843,Z7155,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z316 7),Z4023,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5218 u91 91),Z1114,Z1114⟩,⟨(R u107 Z2232 107),Z6390,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3055 121),Z7284,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4442,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R Z1364 u28 28),(R Z5395 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2434 107),Z6686,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3352,Z7465,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4768 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5633,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7017,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3564,(R Z7633 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,Z7845,(R u1 Z40 1)⟩,⟨Z924,(R (R Z5101 u84 84) u91 91),Z924,Z924⟩,⟨(R u71 Z2007 71),Z6103,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,Z7198,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z333 71),(R Z4162 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z5285,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2258 42),Z6459,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7329,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4495 u100 100),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5417 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6895,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R Z4807 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5685 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2640 116),Z7047,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3616,(R Z7696 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3862,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u4 Z973 4),(R Z5167 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u120 Z2076 120),Z6231,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4239,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,Z5306,Z1193,Z1193⟩,⟨Z2323,(R Z6534 u28 28),Z2323,Z2323⟩,⟨Z3257,(R Z7357 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z597 u68 68),Z4650,(R Z597 u68 68),(R Z597 u68 68)⟩,⟨Z1589,(R Z5482 u91 91),Z1589,Z1589⟩,⟨Z2498,Z6926,Z2498,Z2498⟩,⟨Z3449,Z7548,Z3449,Z3449⟩⟩,⟨⟨(R u78 Z797 78),(R Z4848 u100 100),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1820,Z5817,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7078,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3675,(R Z7738 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z7765 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z5057 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u102 102),Z5845,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2771 u125 125),(R Z7130 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u78 Z287 78),(R Z3903 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1082,(R Z5195 u90 90),Z1082,Z1082⟩,⟨(R u107 Z2216 107),(R Z6362 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,(R Z4312 u90 90),Z436,Z436⟩,⟨(R u57 Z1251 57),(R Z5351 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2415,Z6610,Z2415,Z2415⟩,⟨Z3322,Z7436,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z691 78),Z4715,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1656 u94 94),(R Z5592 u100 100),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2538 121),(R Z6992 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z7601,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7811,(R u65 Z28 65)⟩,⟨Z888,(R (R Z5082 u84 84) u90 90),Z888,Z888⟩,⟨(R (R u38 Z1950 38) u46 46),Z6035,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R Z2850 u56 56),Z7163,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5239,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2236 107),(R Z6410 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7301,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4456,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5399 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2439 107),Z6706,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3359,Z7480,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4780,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5639,Z1706,Z1706⟩,⟨(R (R Z2586 u52 52) u58 58),Z7026,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3572,(R Z7647 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R Z5121 u84 84),Z935,Z935⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7203,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4176 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2275 107),Z6491,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7338,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z576,(R Z4507 u100 100),Z576,Z576⟩,⟨Z1558,(R Z5437 u91 91),Z1558,Z1558⟩,⟨Z2482,Z6900,Z2482,Z2482⟩,⟨Z3422,(R Z7523 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z777,(R Z4826 u100 100),Z777,Z777⟩,⟨Z1765,(R Z5689 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z7052,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3642,Z7709,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3868,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1023,(R Z5172 u84 84),Z1023,Z1023⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6247,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2944 57),Z7230,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u56 56),(R (R Z5314 u90 90) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2336,(R Z6547 u28 28),Z2336,Z2336⟩,⟨(R Z3261 u125 125),Z7383,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4659,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1606,(R Z5488 u91 91),Z1606,Z1606⟩,⟨Z2502,Z6938,Z2502,Z2502⟩,⟨Z3472,Z7563,Z3472,Z3472⟩⟩,⟨⟨Z801,Z4879,Z801,Z801⟩,⟨(R u4 Z1827 4),Z5822,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2731,Z7091,Z2731,Z2731⟩,⟨Z3692,(R Z7743 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,Z7787,(R u1 Z16 1)⟩,⟨Z859,(R Z5065 u84 84),Z859,Z859⟩,⟨(R u38 Z1927 38),Z5855,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7136 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3980 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1097 u30 30),(R Z5203 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 Z2221 107),Z6370,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z3020 57),Z7265,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4342 u91 91),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5358 u90 90) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u43 43),Z6634,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3327,(R Z7449 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4752 u84 84) u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5597 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6996 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z7608,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,Z7820,(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5087 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6050,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2854 120),Z7176,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4046,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2240 107),Z6430,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u116 Z3114 116),Z7312,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4483 u100 100),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5404 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u107 Z2446 107),Z6887,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),(R Z4792 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u38 Z1724 38),Z5645,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2611 u118 118),Z7038,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3579,Z7668,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z943 u3 3),(R (R Z5131 u84 84) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2022 71),Z6187,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2914 120),Z7214,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4187 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1172 71),Z5294,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z7346,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z584,Z4623,Z584,Z584⟩,⟨Z1571,(R (R Z5446 u91 91) u100 100),Z1571,Z1571⟩,⟨Z2487,Z6906,Z2487,Z2487⟩,⟨Z3428,(R Z7527 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z783,Z4834,Z783,Z783⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5694 u100 100),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u116 Z2649 116),Z7057,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3649,Z7723,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R Z1049 u29 29),(R Z5177 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6270,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7237,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4267 u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1212 120),(R (R Z5321 u90 90) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2345 u125 125),(R Z6555 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3293 126),Z7389,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4668,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5494 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2506,Z6951,Z2506,Z2506⟩,⟨Z3495,Z7581,Z3495,Z3495⟩⟩,⟨⟨Z811,Z4884,Z811,Z811⟩,⟨(R Z1839 u52 52),Z5827,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2741,Z7102,Z2741,Z2741⟩,⟨Z3708,(R Z7748 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z7798,(R u65 Z20 65)⟩,⟨Z877,(R Z5069 u84 84),Z877,Z877⟩,⟨(R u38 Z1934 38),Z5862,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2836,Z7148,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z309 7),(R Z4003 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1102 u30 30),(R (R Z5210 u91 91) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2225 107),Z6382,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z3033 57),Z7275,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4363 u91 91),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1355,(R Z5390 u90 90),Z1355,Z1355⟩,⟨Z2430,Z6654,Z2430,Z2430⟩,⟨Z3337,Z7457,Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z4763 u84 84),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5628,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z7005,Z2556,Z2556⟩,⟨Z3546,Z7623,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,Z7827,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5096 u84 84) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6078,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2859 120),Z7187,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4131 u84 84) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5253 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u42 Z2254 42),Z6447,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7324,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4490 u100 100),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u93 Z1487 93),(R Z5410 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2461,(R Z6891 u28 28),Z2461,Z2461⟩,⟨Z3384,Z7497,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R Z4797 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u42 (R u38 Z1730 38) 42),(R Z5680 u100 100),(R u42 (R u38 Z1730 38) 42),(R u42 (R u38 Z1730 38) 42)⟩,⟨(R Z2635 u52 52),Z7042,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3612,(R Z7691 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5136 u84 84) u100 100),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u38 Z2031 38),Z6206,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u120 Z2924 120),Z7218,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4223,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5299,Z1182,Z1182⟩,⟨(R Z2318 u46 46),Z6518,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3244,Z7350,Z3244,Z3244⟩⟩,⟨⟨(R Z593 u68 68),Z4635,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u93 Z1581 93),(R (R Z5450 u91 91) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2491,Z6916,Z2491,Z2491⟩,⟨Z3443,Z7536,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z788 78),(R Z4843 u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u107 Z1805 107),(R Z5701 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,Z7065,Z2665,Z2665⟩,⟨Z3658,(R Z7734 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1058 93),(R Z5182 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u42 Z2140 42),Z6294,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2953 121),Z7242,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4286 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R (R Z5326 u90 90) u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6570,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R u126 Z3303 126),Z7407,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4687,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1638,(R Z5499 u91 91),Z1638,Z1638⟩,⟨(R u57 Z2515 57),Z6976,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,(R Z7589 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z4892,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1879 38),Z5833,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2757,Z7113,Z2757,Z2757⟩,⟨Z3715,(R Z7753 u28 28),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7760 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4899,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z5841,Z1914,Z1914⟩,⟨(R (R Z2767 u118 118) u125 125),Z7127,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1076,(R Z5189 u84 84),Z1076,Z1076⟩,⟨(R (R u42 Z2160 42) u58 58),Z6350,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u121 Z2962 121),(R Z7249 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4300 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5347 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2405,Z6599,Z2405,Z2405⟩,⟨Z3318,Z7419,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z685 78),Z4703,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1652,(R Z5508 u91 91),Z1652,Z1652⟩,⟨(R u57 Z2524 57),(R Z6982 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3519,(R Z7594 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,Z7804,(R u65 Z25 65)⟩,⟨Z884,(R (R (R Z5076 u84 84) u90 90) u100 100),Z884,Z884⟩,⟨(R (R u38 Z1946 38) u46 46),Z5899,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R Z2847 u56 56),Z7158,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4026,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5220 u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u107 Z2233 107),Z6398,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7286,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4443,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R Z1365 u28 28),(R Z5396 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2435,Z6687,Z2435,Z2435⟩,⟨Z3353,Z7470,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4772 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5634,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7022,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3566,Z7639,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7847,(R u1 Z41 1)⟩,⟨Z926,(R (R Z5115 u84 84) u100 100),Z926,Z926⟩,⟨(R u71 Z2010 71),Z6114,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2865,Z7199,Z2865,Z2865⟩⟩,⟨⟨Z334,(R Z4166 u84 84),Z334,Z334⟩,⟨(R u71 Z1158 71),Z5286,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨(R u126 Z3200 126),Z7332,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4498 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5431 u91 91) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6896,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3412,Z7517,Z3412,Z3412⟩⟩,⟨⟨Z754,(R Z4809 u91 91),Z754,Z754⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5686 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2642 116),Z7048,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3618,Z7705,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3863,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u4 Z976 4),(R Z5168 u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6238,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2941 57),Z7224,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4240,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨Z2325,(R Z6538 u28 28),Z2325,Z2325⟩,⟨(R Z3258 u125 125),(R Z7358 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z598 u68 68),Z4651,(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R u93 Z1594 93),(R Z5484 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2499,Z6927,Z2499,Z2499⟩,⟨Z3469,Z7557,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z798 78),Z4876,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u4 Z1822 4),Z5818,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7086,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3677,(R Z7740 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R Z7767 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z5058 u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1922 u102 102),Z5848,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2777 62),(R Z7132 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u78 Z290 78),(R Z3927 u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1086,(R Z5200 u90 90),Z1086,Z1086⟩,⟨(R u107 Z2217 107),(R Z6363 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R Z4319 u91 91),Z440,Z440⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5355 u90 90) u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2417,Z6614,Z2417,Z2417⟩,⟨Z3323,(R Z7445 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z693 78),Z4719,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1658 u94 94),(R Z5593 u100 100),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2541 121),(R Z6993 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,Z7602,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z7812,(R u65 Z29 65)⟩,⟨Z897,(R (R Z5083 u84 84) u90 90),Z897,Z897⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨Z2851,Z7166,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5240,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u107 Z2237 107),(R Z6411 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7303,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4463,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5401 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2440 107),Z6884,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3372,Z7482,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4782,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R u116 Z2589 116),Z7031,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3574,(R Z7648 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u3 3),(R Z5122 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2018 71),Z6150,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7204,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4182 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5291,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2278 107),(R Z6494 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3211,Z7339,Z3211,Z3211⟩⟩,⟨⟨Z578,(R Z4508 u100 100),Z578,Z578⟩,⟨Z1560,(R Z5438 u91 91),Z1560,Z1560⟩,⟨Z2484,Z6901,Z2484,Z2484⟩,⟨Z3424,(R Z7524 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z778,Z4830,Z778,Z778⟩,⟨Z1768,(R Z5691 u100 100),Z1768,Z1768⟩,⟨(R u116 Z2646 116),Z7054,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3644,Z7713,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3873,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1044 u29 29),(R Z5173 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6251,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2945 57),Z7232,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4263 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1206 u56 56),(R (R (R Z5315 u90 90) u91 91) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2339,(R Z6550 u28 28),Z2339,Z2339⟩,⟨(R Z3263 u125 125),Z7384,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z625 u29 29),Z4660,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1614,(R Z5490 u91 91),Z1614,Z1614⟩,⟨Z2503,Z6940,Z2503,Z2503⟩,⟨Z3475,Z7565,Z3475,Z3475⟩⟩,⟨⟨Z802,Z4881,Z802,Z802⟩,⟨(R u4 Z1831 4),Z5823,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2735,(R Z7097 u28 28),Z2735,Z2735⟩,⟨Z3694,(R Z7744 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,Z7788,(R u1 Z17 1)⟩,⟨Z864,(R Z5066 u84 84),Z864,Z864⟩,⟨(R u38 Z1928 38),Z5856,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 Z2790 62),Z7140,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3986 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1098 u30 30),(R Z5204 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2222 107),Z6371,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3022 57),Z7267,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4347 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5359 u90 90) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u43 43),Z6635,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3328,(R Z7450 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4760 u84 84),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1672 1),Z5625,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6997 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z7609,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7823,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5090 u84 84) u91 91) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6062 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2855 120),Z7177,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4126 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5250 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2241 107),Z6431,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u116 Z3115 116),Z7316,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z550,(R Z4484 u100 100),Z550,Z550⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5406 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2451,Z6888,Z2451,Z2451⟩,⟨Z3378,Z7493,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),(R Z4793 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u42 Z1726 42),Z5646,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2613,Z7039,Z2613,Z2613⟩,⟨Z3606,(R Z7688 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z956,(R (R Z5132 u84 84) u100 100),Z956,Z956⟩,⟨(R u71 Z2023 71),Z6191,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7215,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4191 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z6507,Z2310,Z2310⟩,⟨(R Z3233 u64 64),Z7347,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z585,Z4627,Z585,Z585⟩,⟨Z1572,(R (R Z5447 u91 91) u100 100),Z1572,Z1572⟩,⟨Z2488,Z6908,Z2488,Z2488⟩,⟨Z3430,(R Z7528 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z784 u14 14),Z4836,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5696 u100 100),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2655,Z7062,Z2655,Z2655⟩,⟨Z3651,Z7727,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5178 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2126 121),Z6271,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2949 121),(R Z7238 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4282 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 Z1217 120),(R (R Z5322 u90 90) u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2346 u125 125),(R Z6558 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3294 126),Z7391,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4675,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5495 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,Z6955,Z2507,Z2507⟩,⟨Z3498,Z7583,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),Z4885,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨Z2743,Z7103,Z2743,Z2743⟩,⟨Z3710,(R Z7749 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,Z7799,(R u65 Z21 65)⟩,⟨Z879,(R Z5071 u84 84),Z879,Z879⟩,⟨(R u38 Z1936 38),Z5864,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2839,Z7149,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z310 7),Z4018,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R Z5214 u91 91),Z1103,Z1103⟩,⟨(R u107 Z2226 107),Z6383,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3043 u43 43),Z7278,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨Z493,(R Z4364 u91 91),Z493,Z493⟩,⟨Z1358,(R Z5391 u90 90),Z1358,Z1358⟩,⟨Z2431,Z6674,Z2431,Z2431⟩,⟨Z3339,Z7458,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z4764 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7010,Z2560,Z2560⟩,⟨Z3547,Z7624,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3818,Z7829,(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R (R Z5097 u84 84) u91 91),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6082,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2860 120),Z7188,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4139 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5254 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u42 Z2255 42),Z6451,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7326,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4491 u100 100),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u93 Z1490 93),(R Z5411 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2463,Z6892,Z2463,Z2463⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z4798 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u42 Z1732 42),(R Z5681 u100 100),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R Z2636 u52 52),(R Z7043 u28 28),(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3613,(R Z7692 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5137 u84 84) u100 100),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u38 Z2041 38),Z6214,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7220,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4224,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1183,Z5301,Z1183,Z1183⟩,⟨(R Z2319 u46 46),Z6519,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3246,Z7352,Z3246,Z3246⟩⟩,⟨⟨(R Z594 u68 68),Z4636,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u93 Z1582 93),(R (R Z5452 u91 91) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2493,Z6919,Z2493,Z2493⟩,⟨Z3445,Z7539,Z3445,Z3445⟩⟩,⟨⟨Z791,(R Z4844 u100 100),Z791,Z791⟩,⟨(R u107 Z1808 107),(R Z5703 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7072 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3670,(R Z7735 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5183 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u42 Z2145 42),(R Z6310 u28 28),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2955 121),Z7243,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4287 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1228 120),(R (R Z5340 u90 90) u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6579,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7413 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4688,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1639,(R Z5501 u91 91),Z1639,Z1639⟩,⟨(R u57 Z2516 57),Z6977,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3505,(R Z7590 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z825 1),Z4893,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨Z2758,Z7117,Z2758,Z2758⟩,⟨Z3733,(R Z7754 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R Z7762 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4900,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u102 102),Z5842,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7128 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u38 Z263 38),Z3886,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1077,(R Z5192 u84 84),Z1077,Z1077⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6354,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z7250 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4307 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5348 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2409,Z6602,Z2409,Z2409⟩,⟨Z3319,Z7430,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z687 78),Z4704,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1654 u94 94),(R Z5590 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2525 57),Z6986,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3521,(R Z7596 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z7808,(R u65 Z26 65)⟩,⟨Z885,(R (R Z5080 u84 84) u90 90),Z885,Z885⟩,⟨(R (R u38 Z1948 38) u46 46),Z5923,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2848 u56 56),Z7159,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4030,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R Z5221 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 Z2234 107),Z6399,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7287,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4447,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1366 u28 28),(R Z5397 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2437,Z6690,Z2437,Z2437⟩,⟨Z3355,Z7471,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z4776,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7023,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,(R Z7644 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,(R Z5119 u84 84),Z930,Z930⟩,⟨(R u71 Z2012 71),(R Z6130 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2866,Z7201,Z2866,Z2866⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4170 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1161 71),Z5287,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2260,Z6475,Z2260,Z2260⟩,⟨(R u126 Z3202 126),Z7335,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z573,(R Z4500 u100 100),Z573,Z573⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5435 u91 91),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6897,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3413,Z7518,Z3413,Z3413⟩⟩,⟨⟨Z758,(R Z4811 u91 91),Z758,Z758⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5687 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 Z2643 116),Z7049,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3619,Z7707,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3864,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u4 Z982 4),(R Z5170 u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,Z6239,Z2083,Z2083⟩,⟨(R u57 Z2942 57),Z7226,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4246,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1199,Z5309,Z1199,Z1199⟩,⟨Z2330,(R Z6542 u28 28),Z2330,Z2330⟩,⟨(R Z3259 u125 125),Z7364,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨(R u93 Z1595 93),(R Z5486 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2500,Z6931,Z2500,Z2500⟩,⟨Z3470,Z7558,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z799 78),Z4877,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1823,Z5819,Z1823,Z1823⟩,⟨Z2719,Z7088,Z2719,Z2719⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,Z7769,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5060 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,Z5849,Z1923,Z1923⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7133 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R Z296 u102 102),Z3947,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1088,(R Z5201 u90 90),Z1088,Z1088⟩,⟨(R u107 Z2219 107),Z6366,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3018,(R Z7254 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4322 u91 91) u100 100),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5356 u90 90) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2423 u43 43),Z6618,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3325,(R Z7446 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z696 78),Z4731,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1659,(R Z5594 u100 100),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6994 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3527,Z7605,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7814,(R u65 Z30 65)⟩,⟨Z909,(R (R Z5084 u84 84) u90 90),Z909,Z909⟩,⟨(R u7 Z1981 7),Z6042,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2852 120),Z7167,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4043,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5241,Z1129,Z1129⟩,⟨(R u107 Z2238 107),Z6418,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7304,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4467,Z546,Z546⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5402 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2441,Z6885,Z2441,Z2441⟩,⟨Z3373,Z7483,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4787 u90 90) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u42 (R u38 Z1717 38) 42),Z5642,(R u42 (R u38 Z1717 38) 42),(R u42 (R u38 Z1717 38) 42)⟩,⟨(R u116 Z2590 116),Z7033,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3575,Z7656,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u3 3),(R Z5123 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2019 71),Z6178,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7206,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4183 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2287,(R Z6495 u28 28),Z2287,Z2287⟩,⟨Z3228,(R Z7343 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z579,(R Z4510 u100 100),Z579,Z579⟩,⟨Z1562,(R Z5439 u91 91),Z1562,Z1562⟩,⟨Z2485,Z6904,Z2485,Z2485⟩,⟨Z3425,(R Z7525 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z779 u14 14),Z4831,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5692 u100 100),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u116 Z2647 116),Z7055,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3645,Z7714,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3874,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1046,(R Z5174 u84 84),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6254 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2946 57),Z7233,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4264 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1207 u56 56),(R (R Z5319 u90 90) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2342 u125 125),(R Z6551 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3291 126),Z7385,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4666,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5492 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z6943,Z2504,Z2504⟩,⟨Z3488,(R Z7568 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z804,Z4882,Z804,Z804⟩,⟨(R u4 Z1833 4),Z5824,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2738,Z7098,Z2738,Z2738⟩,⟨Z3696,(R Z7745 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3762,Z7791,(R (R u1 Z18 1) u3 3)⟩,⟨Z869,(R Z5067 u84 84),Z869,Z869⟩,⟨(R u38 Z1930 38),Z5858,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7145,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3990 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1100 u30 30),(R Z5206 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u107 Z2223 107),Z6374,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3029 57),Z7273,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4354 u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5361 u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2428 107),Z6638,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3331,(R Z7452 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4761 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1677 1),Z5626,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2550 121),(R Z6998 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3534,Z7613,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,Z7824,(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5094 u84 84) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6070,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2856 120),Z7182,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4128 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5251 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R u116 Z3117 116),Z7321,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4486 u100 100),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u93 Z1484 93),(R Z5407 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z740 71),(R Z4794 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1728,Z5648,Z1728,Z1728⟩,⟨Z2626,Z7040,Z2626,Z2626⟩,⟨Z3610,(R Z7689 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3850,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5133 u84 84) u100 100),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2024,(R Z6194 u28 28),Z2024,Z2024⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7216,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4195 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5297,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,Z6511,Z2313,Z2313⟩,⟨(R Z3234 u64 64),Z7348,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z588,Z4628,Z588,Z588⟩,⟨(R Z1577 u29 29),(R (R Z5448 u91 91) u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2489,Z6911,Z2489,Z2489⟩,⟨Z3439,Z7534,Z3439,Z3439⟩⟩,⟨⟨(R u78 Z785 78),(R Z4841 u100 100),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5697 u100 100),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2657,Z7063,Z2657,Z2657⟩,⟨Z3653,Z7729,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5179 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2128 121),Z6275,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),Z7240,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4283 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,(R (R Z5323 u90 90) u91 91),Z1222,Z1222⟩,⟨(R Z2347 u125 125),(R Z6566 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7392,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4679,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5497 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),Z4887,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1874 38),Z5830,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2744,Z7106,Z2744,Z2744⟩,⟨Z3712,(R Z7750 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,Z7800,(R u65 Z22 65)⟩,⟨Z880,(R Z5072 u84 84),Z880,Z880⟩,⟨(R u38 Z1937 38),Z5865,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2840,Z7153,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z314 7),Z4019,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5215 u91 91),Z1105,Z1105⟩,⟨(R u107 Z2228 107),Z6386,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3045 121),Z7279,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z499,(R Z4422 u100 100),Z499,Z499⟩,⟨(R Z1362 u28 28),(R Z5392 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2432 107),Z6675,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3341,Z7461,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R Z4766 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5631,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2567,Z7011,Z2567,Z2567⟩,⟨Z3550,Z7627,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3820,Z7834,(R u4 (R u1 Z38 1) 4)⟩,⟨Z921,(R (R Z5098 u84 84) u91 91),Z921,Z921⟩,⟨(R u7 Z1996 7),Z6090,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2862,(R Z7192 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z331 71),(R Z4140 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5256 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2256 42),(R Z6454 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7327,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z559,(R Z4492 u100 100),Z559,Z559⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5413 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2472,Z6893,Z2472,Z2472⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4801 u91 91) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5682 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z2637 u52 52),Z7045,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3614,(R Z7693 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u91 91),(R Z5165 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2055 u56 56),Z6215,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2938 57),Z7221,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4231,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,Z5302,Z1184,Z1184⟩,⟨(R Z2320 u46 46),Z6522,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3255,(R Z7354 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z595,Z4643,Z595,Z595⟩,⟨(R u93 Z1583 93),(R (R Z5453 u91 91) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2495,Z6920,Z2495,Z2495⟩,⟨Z3446,Z7542,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z795 78),(R Z4845 u100 100),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1814 u100 100),(R Z5704 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2694 116),Z7073,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3671,(R Z7736 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5185 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u42 Z2151 42),Z6318,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2956 121),Z7244,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4290 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R Z5344 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2401,Z6582,Z2401,Z2401⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7415,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4691,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1640,(R Z5502 u91 91),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6978,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,(R Z7591 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z827 1),Z4894,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1908,Z5837,Z1908,Z1908⟩,⟨Z2761,Z7121,Z2761,Z2761⟩,⟨Z3735,(R Z7755 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R Z7763 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z4903,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u102 102),Z5843,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7129 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z268 u14 14),Z3895,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1079,(R (R Z5193 u90 90) u91 91),Z1079,Z1079⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6358,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7251 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4310 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5350 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2411,Z6606,Z2411,Z2411⟩,⟨Z3321,(R Z7434 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z689 78),Z4707,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1655 u94 94),(R Z5591 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2530,Z6988,Z2530,Z2530⟩,⟨Z3522,Z7597,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z7809,(R u65 Z27 65)⟩,⟨Z887,(R (R Z5081 u84 84) u90 90),Z887,Z887⟩,⟨(R (R u38 Z1949 38) u46 46),Z6030,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R Z2849 u56 56),Z7162,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4035,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5235 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2235 107),Z6407,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3071,Z7293,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z523 107),Z4448,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1439,(R Z5398 u90 90),Z1439,Z1439⟩,⟨(R u107 Z2438 107),Z6698,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3357,Z7473,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z4778,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5638,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u58 58),Z7024,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3570,(R Z7645 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,(R Z5120 u84 84),Z932,Z932⟩,⟨(R u71 Z2013 71),Z6138,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2877,Z7202,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z336 7),(R Z4172 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5288,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2274 107),Z6479,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3205 126),Z7337,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z575,(R Z4506 u100 100),Z575,Z575⟩,⟨Z1553,(R Z5436 u91 91),Z1553,Z1553⟩,⟨Z2481,Z6898,Z2481,Z2481⟩,⟨Z3415,(R Z7522 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z768,(R Z4812 u91 91),Z768,Z768⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5688 u100 100),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u116 Z2644 116),Z7050,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3620,Z7708,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3866,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5171 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6246,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2943 57),Z7227,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,Z4247,Z387,Z387⟩,⟨Z1203,Z5312,Z1203,Z1203⟩,⟨Z2332,(R Z6546 u28 28),Z2332,Z2332⟩,⟨(R Z3260 u125 125),Z7370,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4655,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1604 u91 91),(R Z5487 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2501,Z6934,Z2501,Z2501⟩,⟨Z3471,Z7561,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z800 78),Z4878,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u4 Z1825 4),Z5821,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2725,Z7090,Z2725,Z2725⟩,⟨Z3691,(R Z7742 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,Z7779,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5061 u84 84) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1925 38),Z5852,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 Z2781 62),(R Z7134 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3978 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1089,(R Z5202 u90 90),Z1089,Z1089⟩,⟨(R u107 Z2220 107),Z6367,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3019 57),Z7260,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4323 u91 91) u100 100),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1296,(R (R Z5357 u90 90) u100 100),Z1296,Z1296⟩,⟨(R Z2424 u43 43),Z6626,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3326,(R Z7448 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4751 u84 84),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5596 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R Z6995 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3528,Z7607,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7818,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6046,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2853 120),Z7174,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4044,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5242,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2239 107),Z6419,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7309,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4482 u100 100),Z547,Z547⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5403 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2444 107),Z6886,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3375,Z7485,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),(R Z4791 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u42 (R u38 Z1723 38) 42),Z5643,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨(R u116 Z2602 116),Z7037,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3577,Z7662,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u3 3),(R (R Z5130 u84 84) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2021 71),Z6179,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2913 120),Z7210,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4184 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1171 71),Z5293,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6499,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3231,Z7345,Z3231,Z3231⟩⟩,⟨⟨Z582,(R Z4511 u100 100),Z582,Z582⟩,⟨Z1563,(R Z5441 u91 91),Z1563,Z1563⟩,⟨Z2486,Z6905,Z2486,Z2486⟩,⟨Z3427,(R Z7526 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z780 u14 14),Z4832,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1788 u3 3),(R Z5693 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2648 116),Z7056,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3647,Z7719,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3875,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1047 u29 29),(R Z5176 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6255 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2947 57),Z7234,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4266 u90 90) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1210,(R (R Z5320 u90 90) u91 91),Z1210,Z1210⟩,⟨(R Z2344 u125 125),(R Z6554 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7387,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4667,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5493 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2505,(R Z6949 u28 28),Z2505,Z2505⟩,⟨Z3489,(R Z7578 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z809,Z4883,Z809,Z809⟩,⟨(R u4 Z1836 4),Z5826,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2740,Z7100,Z2740,Z2740⟩,⟨Z3707,(R Z7747 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7795,(R u65 Z19 65)⟩,⟨Z875,(R Z5068 u84 84),Z875,Z875⟩,⟨(R u38 Z1931 38),Z5859,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2825,Z7147,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R Z4002 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1101 u30 30),(R Z5207 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2224 107),Z6378,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3031 57),Z7274,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4356 u91 91),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5362 u90 90) u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2429,Z6642,Z2429,Z2429⟩,⟨Z3333,Z7456,Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4762 u84 84),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1689 65),Z5627,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z7003,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3545,Z7614,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z7826,Z35⟩,⟨(R Z915 u90 90),(R (R Z5095 u84 84) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6074,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2858 120),Z7185,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4130 u84 84) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5252 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2253 42),Z6438,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3120,(R Z7322 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z553,(R Z4487 u100 100),Z553,Z553⟩,⟨(R u93 Z1485 93),(R Z5408 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2459,Z6890,Z2459,Z2459⟩,⟨Z3382,Z7496,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R Z4795 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u42 (R u38 Z1729 38) 42),Z5652,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2632,Z7041,Z2632,Z2632⟩,⟨Z3611,(R Z7690 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3854,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z966 u84 84),(R (R Z5134 u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7217 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,Z5298,Z1177,Z1177⟩,⟨(R Z2316 u46 46),Z6514,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3235 u64 64),Z7349,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z591,Z4631,Z591,Z591⟩,⟨(R Z1579 u29 29),(R (R Z5449 u91 91) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2490,Z6912,Z2490,Z2490⟩,⟨Z3441,Z7535,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z787 78),(R Z4842 u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u107 Z1802 107),(R Z5700 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2658,Z7064,Z2658,Z2658⟩,⟨Z3656,(R Z7733 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z5181 u84 84),Z1056,Z1056⟩,⟨(R u42 Z2138 42),Z6291,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2952 121),Z7241,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4284 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 Z1223 120),(R (R Z5325 u90 90) u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2377 126),(R Z6567 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3302 126),(R Z7401 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4680,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1637,(R Z5498 u91 91),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6966,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R Z7588 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z821 1),Z4890,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u38 Z1876 38),Z5831,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2745,Z7107,Z2745,Z2745⟩,⟨Z3713,(R Z7751 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,Z7802,(R u65 Z23 65)⟩,⟨Z881,(R (R (R Z5073 u84 84) u90 90) u91 91),Z881,Z881⟩,⟨(R u38 Z1940 38),Z5868,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2842,Z7154,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),Z4022,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5216 u91 91),Z1108,Z1108⟩,⟨(R u107 Z2230 107),Z6387,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7283,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z514 u3 3),Z4439,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1363 u28 28),(R Z5393 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2433 107),Z6678,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3351,Z7463,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4767 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,Z7012,Z2579,Z2579⟩,⟨Z3563,Z7629,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3821,Z7843,(R u4 (R u1 Z39 1) 4)⟩,⟨Z922,(R (R Z5100 u84 84) u91 91),Z922,Z922⟩,⟨(R u7 Z1997 7),Z6098,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,Z7193,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4142 u84 84) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5257 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2257 42),(R Z6455 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u62 Z3181 62),Z7328,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4494 u100 100),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5414 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6894,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3388,Z7514,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R Z4805 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5683 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2638 u52 52),Z7046,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3615,(R Z7694 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z971,(R Z5166 u84 84),Z971,Z971⟩,⟨(R u120 Z2064 120),Z6222,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2939 57),Z7222,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4235,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1187,Z5305,Z1187,Z1187⟩,⟨Z2321,Z6531,Z2321,Z2321⟩,⟨Z3256,(R Z7355 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z596 u68 68),Z4647,(R Z596 u68 68),(R Z596 u68 68)⟩,⟨Z1588,(R Z5481 u91 91),Z1588,Z1588⟩,⟨Z2497,Z6921,Z2497,Z2497⟩,⟨Z3447,Z7547,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z796 78),(R Z4847 u100 100),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1819,(R Z5707 u100 100),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7075,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3672,(R Z7737 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5186 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6330,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7245,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4292 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5345 u90 90),Z1235,Z1235⟩,⟨Z2403,Z6583,Z2403,Z2403⟩,⟨(R u126 Z3306 126),Z7416,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4695,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1642,(R Z5504 u91 91),Z1642,Z1642⟩,⟨(R u57 Z2521 57),Z6979,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3515,(R Z7592 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z840 65),Z4896,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1909,Z5838,Z1909,Z1909⟩,⟨Z2764,Z7123,Z2764,Z2764⟩,⟨Z3737,(R Z7758 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38014 ok38014)
