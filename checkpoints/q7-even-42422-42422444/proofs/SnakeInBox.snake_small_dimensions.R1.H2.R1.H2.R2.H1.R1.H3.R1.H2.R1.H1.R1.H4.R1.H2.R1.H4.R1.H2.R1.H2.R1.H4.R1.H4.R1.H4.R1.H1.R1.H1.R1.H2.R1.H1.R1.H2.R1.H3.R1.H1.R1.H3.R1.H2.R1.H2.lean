import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 94561892663320) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1026932871938015290) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304034852) (lf 7305793440084505690132) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 79791760605869320014209030) (lf 136348502523915) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 774704902110019612) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 9150612001129799385178) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17181819088) (lf 909817295420342308) (lf 17181819088) (lf 17181819088))) (node (node (lf 5436219409) (lf 94561892663303) (lf 5436219409) (lf 5436219409)) (node (lf 12416491669) (lf 1116992771199516712) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 8781388844198808289288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 126453166161984) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8486403088396713525292) (lf 1597507) (lf 1597507)) (node (lf 121510733439179) (lf 8781316788803793485836) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162411) (lf 114361558171728) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 4295442456) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 1035937872303685696) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526567) (lf 855771900197453846) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 119855827861528) (lf 1155085) (lf 1155085)) (node (lf 96768634470564) (lf 900805692213379100) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465227) (lf 6051162634893771505672) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 855780696961564720) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 100059450884107) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 918844280247222312) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352199) (lf 7010555456314998652936) (lf 14564352199) (lf 14564352199)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606860) (lf 1117002667811340360) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 900819985864540214) (lf 46734412161093) (lf 46734412161093)) (node (lf 761941) (lf 882793497290637324) (lf 761941) (lf 761941)) (node (lf 3424567) (lf 8781623064364780814404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 954873077803057176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7969930299079227113608) (lf 1117019159478976576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500738633) (lf 8191210135125922136086) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7526974222789667537028) (lf 981870486713761803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 8412616103305648078876) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 828744803935240200) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 972881983854805054) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 112155286781959) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 1035947767908483112) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917878626533526) (lf 855758702970912776) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3326229) (lf 8191246172719034187814) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489035404) (lf 1117009265149542484) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840344261) (lf 8043681236124437119030) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 7969786150348663422988) (lf 778271) (lf 778271)) (lf 3195205))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 1035953265466703896) (lf 57727649128485) (lf 57727649128485)) (node (lf 8043708269824413548682) (lf 8412670172889455689804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 7010510430214329516058) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 9328656424) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 94561892663336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 101165808287752) (lf 6107603027) (lf 6107603027)) (node (lf 136905708208312) (lf 999917875270238296) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10671546515) (lf 109955995140107) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 918828887084318764) (lf 4362592303) (lf 4362592303)) (node (lf 12691900403601361141784) (lf 5534689831825006821388) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3375389) (lf 891817192172601406) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 900805692213133336) (lf 14966579351) (lf 14966579351)) (node (lf 12027628456416746422278) (lf 9150620988537844842550) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504023779) (lf 855771900063236116) (lf 15504023779) (lf 15504023779)) (lf 3293515)))) (node (node (node (node (lf 548869) (lf 3473755) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 954857684640038936) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1035944469373550650) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909249589412) (lf 891794097059708948) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 109960357789828) (lf 9328459800) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055082509) (lf 8412490002516081475612) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 87970326421516) (lf 121509793849541) (lf 121509793849541)) (node (lf 17181573296) (lf 1071946882005975076) (lf 17181573296) (lf 17181573296))) (node (node (lf 14026940557) (lf 918828891043889196) (lf 14026940557) (lf 14026940557)) (node (lf 12349374612) (lf 116553870164008) (lf 12349374612) (lf 12349374612)) (node (lf 119311307530389) (lf 7010510420318724866056) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293443) (lf 101166076461092) (lf 3293443) (lf 3293443))) (node (node (lf 711654513434574986) (lf 136348770959424) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 8412634126500250615852) (lf 13356277955) (lf 13356277955)) (node (lf 122610245001371) (lf 720660612170072076) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 882809987549134910) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 119852807700504) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485861384) (lf 1026932871938015296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407143297191) (lf 87970997403670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 126450682494987) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 1026906483658801180) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 107764488863812) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1035937872303685672) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967054487) (lf 882806691161735176) (lf 14967054487) (lf 14967054487)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 1026932874287022156) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 1026920777309962294) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241820701) (lf 972865489838211084) (lf 6241820701) (lf 6241820701)) (node (lf 3506491) (lf 972886378143219782) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 1117002666804314136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211803272) (lf 9150503904843137646664) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13282196222757368004680) (lf 747685509408800794) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253969) (lf 1035913685262712860) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8043699236229295472668) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 675614717875765256) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 891820489096872004) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 116557561364538) (lf 10537312389) (lf 10537312389)) (node (lf 11584825526706189451290) (lf 1117019159478976552) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1108007568218308758) (lf 7969876220142187741192) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3277079) (lf 972868785957175334) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 7822338321638029361206) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376104025) (lf 936849886958714892) (lf 6376104025) (lf 6376104025)) (lf 3211591))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 10920940888539839889416) (lf 819740897712603164) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388921869) (lf 8486484170782192386124) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 6494019610548032061466) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433735) (lf 116557292929064) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 954857684640038952) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 936836692550746120) (lf 14698586323) (lf 14698586323)) (node (lf 892989) (lf 130852622024808) (lf 892989) (lf 892989))) (node (node (lf 13745439023113) (lf 112159514787904) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 1035922479140782124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762026697) (lf 6124985642184786214924) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522845) (lf 891820490707484740) (lf 3522845) (lf 3522845))) (node (node (lf 88521290514576) (lf 1116978477548142616) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736546106338197510) (lf 119852807749690) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 972865490375082004) (lf 1892579) (lf 1892579)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 100059450884120) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1117012562409111610) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 972858890352525332) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 106507) (lf 3892510731) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651596) (lf 819740898383806492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 12349341813) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 882796797167697958) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 981879282806915083) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 136347495383080) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 8191102041038283653128) (lf 119311307415701) (lf 119311307415701)) (node (lf 3514795) (lf 7010528451209908797478) (lf 3514795) (lf 3514795))) (node (node (lf 981871590588432522) (lf 954873081494143048) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253801626) (lf 7010456379322219577356) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506477) (lf 7674737355146901635140) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 109955995140120) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013063) (lf 1026937269984591936) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108012517094375590) (lf 7010510428015306260502) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293082253) (lf 85771235426332) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 954848888547180572) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 828743704423596040) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 118759605141592) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 981884783653765174) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1026932871938015272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005383) (lf 972878683709308936) (lf 14967005383) (lf 14967005383)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 1117004865827602439) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115943860034904068) (lf 918834384642506806) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832853149) (lf 738667311682322444) (lf 14832853149) (lf 14832853149)) (node (lf 3375425) (lf 972891875701358672) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1117004865827602456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 9150539933640156676168) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878251) (lf 882793498230161434) (lf 16040878251) (lf 16040878251))) (node (node (lf 647199) (lf 1116978478823964700) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 8412670146501176623132) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 6493947543058389352456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583272) (lf 1071964474192019524) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 125351036928011) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 7527091331768779194412) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 891787499989942280) (lf 5973385241) (lf 5973385241)) (node (lf 3490073) (lf 7969786166841337839658) (lf 3490073) (lf 3490073))) (node (node (lf 10805829787) (lf 1117018061242564708) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 8043735279319965663286) (lf 125908377182341) (lf 125908377182341)) (node (lf 193520355475544) (lf 7969903243938975268876) (lf 193520355475544) (lf 193520355475544)) (lf 3342663))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 918820090991149084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 9150621000632472748108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958095) (lf 7453340374375221149722) (lf 1958095) (lf 1958095))) (node (node (lf 1695919) (lf 126452897726504) (lf 1695919) (lf 1695919)) (node (lf 11289668611578869858322) (lf 100059450884136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (node (lf 2097372) (lf 7231871364596804927524) (lf 2097372) (lf 2097372))) (node (node (lf 1261056275853262868) (lf 119855827861568) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819218590) (lf 954857684640202796) (lf 12819218590) (lf 12819218590)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 107764488405060) (lf 3211559) (lf 3211559))) (node (node (lf 10805805200) (lf 4295295000) (lf 10805805200) (lf 10805805200)) (node (lf 15503794375) (lf 918844280247222330) (lf 15503794375) (lf 15503794375)) (node (lf 1859747) (lf 828753600833699860) (lf 1859747) (lf 1859747)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 10773096719422698307588) (lf 981884780365135896) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259970569) (lf 918844280247222336) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798918) (lf 7010456384819777716246) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 109960223064088) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8043600157037493141532) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 5460866824533992112136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 811059) (lf 999890387479543846) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1116987273641295879) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 119852807749672) (lf 105015777091763) (lf 105015777091763)) (node (lf 972894631594852500) (lf 7453250292487068925960) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211529) (lf 7010555472807673069606) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 1026930675532202056) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235375299) (lf 8486529189186280128556) (lf 15235375299) (lf 15235375299)) (node (lf 761947) (lf 747685508469276684) (lf 761947) (lf 761947)) (node (lf 3326257) (lf 7969930296323065118788) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 125351036977176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455598217) (lf 1035947767908483136) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498665) (lf 936849887629803542) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112710479093893) (lf 85766202163211) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1116978477548437532) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 666607518621007880) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 882809991307231294) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 4295442443) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1026937269984591912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 7453340364479616499720) (lf 14966907031) (lf 14966907031)) (node (lf 3178773) (lf 7969849215037097885734) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 1026937269984591883) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 1035927976698970166) (lf 117111747289283) (lf 117111747289283)) (node (lf 995415378645057692) (lf 7010528436916257636364) (lf 995415378645057692) (lf 995415378645057692)) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 1117009263874179096) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 8486529204579442917448) (lf 13758980291) (lf 13758980291)) (node (lf 15973761194) (lf 999887088542007322) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187975) (lf 3892641803) (lf 1187975) (lf 1187975)) (node (lf 35737416622121) (lf 9150566931048665137180) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 7674539163777948139528) (lf 14027432081) (lf 14027432081)) (node (lf 141303956054201) (lf 108862389420102) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256524826167014998022) (lf 136347495383047) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 8486322023603420708908) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 8191327221019652587528) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 101166881767472) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 85764591550488) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 8412697182392592056374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234467) (lf 1035913683047612444) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 8486529211176512684116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936145) (lf 747687708834709540) (lf 17248936145) (lf 17248936145))) (node (node (lf 3288473613) (lf 136348502523944) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (node (lf 210014640521278) (lf 7010528450110397169700) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 50031738724379) (lf 125351036977163) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028284) (lf 1116987273641459756) (lf 175926223028284) (lf 175926223028284)) (node (lf 12765561280206010400794) (lf 7674512144379207122956) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326247) (lf 1071965575314260038) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 119852807553048) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1035937872303685690) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 6494019607249497178132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 94562295316504) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1117004865827602490) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909316706469) (lf 7969876226739257507860) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 79174032212100) (lf 85770966892568) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 7379472334386467536924) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 9150621008329054142554) (lf 114912724082885) (lf 114912724082885)) (node (lf 17181819056) (lf 936838893184614436) (lf 17181819056) (lf 17181819056))) (node (node (lf 9731940489) (lf 94561892663307) (lf 9731940489) (lf 9731940489)) (node (lf 12349489316) (lf 4295442472) (lf 12349489316) (lf 12349489316)) (node (lf 102762974726246480931749908) (lf 6272640657369000624136) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 136347495432199) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 9150485875051465343020) (lf 4765294659) (lf 4765294659)) (node (lf 121510733373595) (lf 6051207673089068548108) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 118759604682840) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 15369281699) (lf 109955995090968) (lf 15369281699) (lf 15369281699)) (node (lf 99135754527527676485877828) (lf 1117002666804314176) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 127008828350631) (lf 891800697216483350) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 15944059559941) (lf 125353386082328) (lf 15944059559941) (lf 15944059559941)) (node (lf 96768634470540) (lf 918820090991296540) (lf 96768634470540) (lf 96768634470540)) (node (lf 5436465223) (lf 6272523563778688778248) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 891809493980594224) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 100064886734902) (lf 3422773267) (lf 3422773267)) (node (lf 135802505339063) (lf 954873077803057192) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352151) (lf 8191147077034557440008) (lf 14564352151) (lf 14564352151)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663780156267462668) (lf 1117002668079775816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55530505183301) (lf 918834384642457654) (lf 55530505183301) (lf 55530505183301)) (node (lf 761933) (lf 891800696545394700) (lf 761933) (lf 761933)) (node (lf 3522871) (lf 7969930297422576746566) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360931) (lf 981894675969933336) (lf 100617059360931) (lf 100617059360931)) (node (lf 936859236700815496) (lf 7822338331533634011208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738601) (lf 7969876227838769135638) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7527046280383705464964) (lf 981870490002604060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 8486403079600620503068) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 7453160220494521352200) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 999903581619077182) (lf 2040055) (lf 2040055))) (node (node (lf 10537312403) (lf 112155286781963) (lf 10537312403) (lf 10537312403)) (node (lf 11584834534455804051498) (lf 1117012562409111592) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1108007568621060246) (lf 7305793433487435923464) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162391) (lf 891803992664358950) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 1026940568519524363) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 8412616117599299239990) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 792710507210866700) (lf 14967070927) (lf 14967070927)) (lf 3227973))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 1117018059967332376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7305658335394219212826) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 109960223064104) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 94562295316520) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5704933443) (lf 855771899257929736) (lf 5704933443) (lf 5704933443)) (node (lf 140754200232120) (lf 118757994070104) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12282159251) (lf 112155286831111) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 954857684640153644) (lf 4362592287) (lf 4362592287)) (node (lf 14564368585) (lf 5682263784414951669772) (lf 14564368585) (lf 14564368585)) (node (lf 3391773) (lf 936853188446388286) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 918820090991050776) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 109955995140154) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 882793497827508244) (lf 1876195) (lf 1876195)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 981879282806915096) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1117009263874179130) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 8781541973183208931348) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 109960827576454) (lf 94567328481304) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538393350157) (lf 8486276978811053899804) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 792710508083281932) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 792724804620124198) (lf 974965) (lf 974965))) (node (node (lf 10805715081) (lf 918828887084204043) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 119852807700520) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7305658325498614562824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 855774096133701668) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 918844284206678088) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 8486421102795223040044) (lf 13624713411) (lf 13624713411)) (node (lf 120410684874907) (lf 6125012663782550487052) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 891817186803892286) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 125351036928024) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614661) (lf 1035940071326974016) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 6272631657866327261206) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 136348502523928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1116978477548388380) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 5682263782215928414216) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 108864000491590) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 900819990360948790) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1117002666804314152) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577667271) (lf 891813890416492552) (lf 16577667271) (lf 16577667271)) (node (lf 3326221) (lf 972878685722574886) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682651) (lf 1026932874555457612) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926090784102505085681668) (lf 1035927976698921014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 87970326315020) (lf 6241755165) (lf 6241755165)) (node (lf 3522875) (lf 999907975907491910) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 954875276826345496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8043735289215570313288) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 765699907918315546) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 647185) (lf 1035913683047514123) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 8412634117704157593628) (lf 16040452267) (lf 16040452267)) (node (lf 5436465229) (lf 720660611901636616) (lf 5436465229) (lf 5436465229)) (node (lf 2023607) (lf 936856485370658884) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670533) (lf 119852807700487) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834533905444192282) (lf 819749694074175532) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1777753) (lf 882780300735184904) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 999890383721447462) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 1035953267681312868) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 8043699250522946633782) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376071249) (lf 7453340366678639755276) (lf 6376071249) (lf 6376071249)) (lf 3227975))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929608) (lf 85765799608348) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 59928551710789) (lf 9150566957436944203852) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 828755800259641370) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695879) (lf 116553870016523) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 981879282806915112) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 972865489569775624) (lf 14295916739) (lf 14295916739)) (node (lf 761917) (lf 6494001601647080685604) (lf 761917) (lf 761917))) (node (node (lf 48929945346069) (lf 116557292929088) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015575691422) (lf 1116987273641410604) (lf 105015575691422) (lf 105015575691422)) (node (lf 136354006204616) (lf 6272559594774731063308) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178789) (lf 909834889216999492) (lf 3178789) (lf 3178789))) (node (node (lf 10805821596) (lf 94560953106456) (lf 10805821596) (lf 10805821596)) (node (lf 13490512067) (lf 125351036977210) (lf 13490512067) (lf 13490512067)) (node (lf 15504007363) (lf 87970863185940) (lf 15504007363) (lf 15504007363)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 100059853537304) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 1035953265466703930) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 1071938082557460500) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 221195) (lf 9328607256) (lf 221195) (lf 221195)) (node (lf 90673421238057828838834188) (lf 7379517370382741323804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 111061412782154) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 891803996422455334) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1026915279751708683) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 109955995140136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 747672311913824264) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 7453250308979743342630) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 981894678989979720) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 8412697176895033917484) (lf 14161600707) (lf 14161600707)) (node (lf 990912328639266970) (lf 7453178237092054122508) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178801) (lf 7969885260326791331908) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 112155286831128) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 1035944469373550656) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 6494019608349008805910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 819740903416971292) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 981870486714056732) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 7305577260705321746440) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 122058140024926) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1026920779927552054) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1035940071326973992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 999900281473581064) (lf 14967005335) (lf 14967005335)) (node (lf 3260687) (lf 7231979452087373643814) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682645) (lf 1117004867103031372) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713432342723) (lf 954863182198341686) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832804045) (lf 828753600296828940) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 999917871512141912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 981901273039798296) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 8412697192288196706376) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040681643) (lf 891800697484918810) (lf 16040681643) (lf 16040681643))) (node (node (lf 647215) (lf 94567328481320) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 9150539909450900865052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 828747002958528520) (lf 14027448525) (lf 14027448525)) (node (lf 1693419988264583256) (lf 936857584882286662) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 125353654517818) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 7822239236948668891180) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865737) (lf 7674755336560062316552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522841) (lf 792726999885283370) (lf 3522841) (lf 3522841))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 8412670160794827784246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 193520355475536) (lf 8781559983183671934988) (lf 193520355475536) (lf 193520355475536)) (lf 3408201))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833034) (lf 954848888546983964) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51132727140365) (lf 8412697198885266473044) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958063) (lf 8191210137324945391642) (lf 1958063) (lf 1958063))) (node (node (lf 7600842271574581133446) (lf 126450682626059) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 100059853537320) (lf 1499315) (lf 1499315)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (node (lf 7449862207) (lf 7305658340891777351716) (lf 7449862207) (lf 7449862207))) (node (node (lf 1261056275853262856) (lf 119852807749643) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015575691422) (lf 981879282807078956) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625001034) (lf 7231790286609372577804) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227943) (lf 936857586492899398) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 109955994943512) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 954873077803057210) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 7010510426915794632724) (lf 1876069) (lf 1876069)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1026920777309929496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57730333810761) (lf 954873077803057216) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798886) (lf 8191048005539336503318) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 109960491499544) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8412535038512355262492) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 5534653800828964536328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 91270203375654) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 125351036977192) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 7674611221371986198536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227913) (lf 7969786164642314584102) (lf 3227913) (lf 3227913))) (node (node (lf 10478020865789331144716) (lf 1035937874518523976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8338874188302428700867) (lf 9150611975841031946284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869909) (lf 765699906978791436) (lf 6241869909) (lf 6241869909)) (node (lf 3277107) (lf 936856481612562500) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 126450682822680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502109321) (lf 1117012562409111616) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500755017) (lf 972878684648833046) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 85771235622940) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 7527172387765978988572) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 5682272789415183171592) (lf 16040730831) (lf 16040730831)) (node (lf 974951) (lf 891817190561988670) (lf 974951) (lf 974951))) (node (node (lf 46731190542357) (lf 9328656442) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 1035944469373550632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 7674701293364533772296) (lf 16577716375) (lf 16577716375)) (node (lf 3195157) (lf 8191210143922015158310) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084564) (lf 1035944471588290644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311491) (lf 1116992771199598646) (lf 125907840311491) (lf 125907840311491)) (node (lf 1826911) (lf 7969759128750899150860) (lf 1826911) (lf 1826911)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 1026940568519524376) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698520779) (lf 9150611991234194735176) (lf 14698520779) (lf 14698520779)) (node (lf 15973564586) (lf 87971265839130) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302673) (lf 9328607272) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 8486529180390187106332) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027399313) (lf 738678308946083848) (lf 14027399313) (lf 14027399313)) (node (lf 140754200477912) (lf 936859783905542218) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10256632912558071889926) (lf 136347495383051) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356244535) (lf 9150404810258172526636) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 972852293282758664) (lf 5973286937) (lf 5973286937)) (node (lf 3277083) (lf 855780693203468336) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 774704900767711256) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 9150566945342316298294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 747685509006147604) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 9059893259) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452195) (lf 1116978477548240924) (lf 11745452195) (lf 11745452195)) (node (lf 100344237589254090412032012) (lf 9150611997831264501844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248936113) (lf 792723705108496420) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957261) (lf 136348770959400) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 981884780365135912) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 7231862342004387381256) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014103650366) (lf 7969759141945038684196) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85231410240267290920763402) (lf 125353654517824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047702576) (lf 7527172396562072010796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287405265141786) (lf 7969660049559096819724) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424553) (lf 936859785516154954) (lf 3424553) (lf 3424553))) (node (node (lf 3422904355) (lf 125351036780568) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 1117002666804314170) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280612) (lf 891813891221798932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 900814488306286616) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 981901273039798330) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369781444) (lf 882786897804951572) (lf 15369781444) (lf 15369781444))) (node (node (lf 900799099506311300) (lf 85771235328024) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 7527046286976412385308) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 9150621013826612281444) (lf 121510062301387) (lf 121510062301387)) (node (lf 15973613744) (lf 972867690203643940) (lf 15973613744) (lf 15973613744))) (node (node (lf 10805715085) (lf 94562295316491) (lf 10805715085) (lf 10805715085)) (node (lf 12349489300) (lf 109955995090984) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726248130400518164) (lf 6494001586253917896712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 792723701350400036) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 136348502523968) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 7822338316140471222316) (lf 5033730115) (lf 5033730115)) (node (lf 122610245066955) (lf 6272568601973985820684) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 7674728344649111994430) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 112155286781976) (lf 11611185285) (lf 11611185285)) (node (lf 99135164195684672269221896) (lf 954875276826345536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 135805726941383) (lf 972865490509299734) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 24740957921293) (lf 125353654517784) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119165653132) (lf 954848888547131420) (lf 95119165653132) (lf 95119165653132)) (node (lf 6376005711) (lf 6493884492663606050824) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 96767761514544) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 100064618348598) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 981894675969933352) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054535) (lf 792708308187611144) (lf 14967054535) (lf 14967054535)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149))) (node (node (lf 10478164998020038557708) (lf 954875276826345479) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55531042054213) (lf 954863182198292534) (lf 55531042054213) (lf 55531042054213)) (node (lf 761885) (lf 909815095054909452) (lf 761885) (lf 761885)) (node (lf 3359035) (lf 936857581124190278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 1026930672914726936) (lf 127005875298467) (lf 127005875298467)) (node (lf 972888033719779464) (lf 8412634141893413404744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731139051561) (lf 891795196571336726) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7527046286980976582794) (lf 1026906486007955484) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 9150485866255372320796) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 7674521149379438624776) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 104464342908990) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 112159514787898) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051482) (lf 1035953265466703912) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1108004269683425430) (lf 7453367386077380771848) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3211543) (lf 936839988938145830) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 1035947767908483083) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 8486403093894271664182) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 882806691430170636) (lf 14967070879) (lf 14967070879)) (lf 3342661))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 1117019159478976536) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 9150539935839179931724) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639370194458083372) (lf 7453232287984164061210) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1695883) (lf 109960491499560) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 900814488306286632) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 882793497022201864) (lf 5704933395) (lf 5704933395)) (node (lf 958573) (lf 1071975469308297304) (lf 958573) (lf 958573))) (node (node (lf 12282224791) (lf 112159246352448) (lf 12282224791) (lf 12282224791)) (node (lf 4228341815) (lf 981879282807029804) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 720657313635139596) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 972881985465417790) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 954848888546885656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736542807803314182) (lf 112155286831162) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789635) (lf 891800697082265620) (lf 15369789635) (lf 15369789635)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1026915279751708696) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1026940568519524410) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369535652) (lf 909808495569223700) (lf 15369535652) (lf 15369535652))) (node (node (lf 109960827576452) (lf 100064618266648) (lf 109960827576452) (lf 109960827576452)) (node (lf 90671650296583557193433100) (lf 9150359765465805717532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 87971265945626) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 101166211137574) (lf 958547) (lf 958547))) (node (node (lf 11879456905) (lf 918828891312324652) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 125351036928040) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 7453232278088559411208) (lf 121510599237829) (lf 121510599237829)) (node (lf 3350935) (lf 972867686445547556) (lf 3350935) (lf 3350935))) (node (node (lf 981871590655615114) (lf 918844284475113544) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161584323) (lf 9150503889449974857772) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253867210) (lf 6272586616372495335436) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391789) (lf 936853183077679166) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 126450682773528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1117004865827602496) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846534) (lf 6493992586751244533782) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 136348770959384) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 900805692213428252) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 720657313366704136) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 111063023747146) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 954875276826345512) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564253847) (lf 909828288926007304) (lf 14564253847) (lf 14564253847)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 1035940073541779532) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1116992771199549494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853205) (lf 7010501415318493364236) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 8781650087062056714310) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1026932871938015256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 8412670170690432434248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 101165808435226) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 253963) (lf 1035913685531148316) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 9150503880653881835548) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 6125012661583527231496) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 972885282389688388) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 119852807700491) (lf 14295474325) (lf 14295474325)) (node (lf 4362575931) (lf 819749694476828716) (lf 4362575931) (lf 4362575931)) (node (lf 5973385289) (lf 7674737322161552801800) (lf 5973385289) (lf 5973385289)) (node (lf 3326231) (lf 8781650069469870669862) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 1035953265466703883) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 8412634131997808754742) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241853521) (lf 7969876222341210996748) (lf 6241853521) (lf 6241853521)) (lf 3260743))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 85766202261532) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 7010528444612839030810) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433759) (lf 125353386082344) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1026915279751708712) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 999887087334047752) (lf 14295916691) (lf 14295916691)) (node (lf 1711431637323710524) (lf 828753601907441700) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48929945346057) (lf 116553870213131) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819284142) (lf 900814488306450476) (lf 12819284142) (lf 12819284142)) (node (lf 1794139) (lf 6493920523659648335884) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 936856486981271620) (lf 3195173) (lf 3195173))) (node (node (lf 88521290514576) (lf 100059182333976) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007083520195) (lf 126450682822714) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007331) (lf 6272631656766815633428) (lf 15504007331) (lf 15504007331)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 24741763391493) (lf 900819985864507416) (lf 24741763391493) (lf 24741763391493)) (node (lf 57730333745221) (lf 1117018059967332410) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 720660612841160726) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 9060220952) (lf 352267) (lf 352267)) (node (lf 90673421238059478307602444) (lf 7527091322972686172188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989769924) (lf 101166210785318) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974899) (lf 936839992696242214) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 112155286831144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573217476) (lf 8781397851398063046664) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3383707) (lf 8191120071929467584550) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 981894679258415176) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 999919527894007962) (lf 8191048000041778364428) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 891820485338775620) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 116553870213144) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125705) (lf 1117009263874179136) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755045) (lf 828759098526138390) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 85765799510027) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 1026906483658850332) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 7453151213295266594824) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 12349341800) (lf 991351) (lf 991351))) (node (node (lf 14161240211) (lf 1035927979182309430) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1117004865827602472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 101164197412872) (lf 14161600663) (lf 14161600663)) (node (lf 3293455) (lf 7305766428382346068006) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 981901273039798283) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853827) (lf 981884780365217846) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832803997) (lf 7453232280287582666764) (lf 14832803997) (lf 14832803997)) (node (lf 3440961) (lf 1071975465952804952) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1026937269984591896) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 8486484168583169130568) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 936836693758705690) (lf 15235375275) (lf 15235375275))) (node (node (lf 81605370723245044590002182) (lf 100059182333963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8412697168098940895260) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 7010456377123196321800) (lf 14027448521) (lf 14027448521)) (node (lf 1693419988130267224) (lf 972886381901316166) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 30238650343447) (lf 126450682773515) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575901) (lf 8043600165833586163756) (lf 4362575901) (lf 4362575901)) (node (lf 48933972287513) (lf 7969930263337716285448) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 972870984980430890) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 8486457137089800208438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520355442768) (lf 972854492306014220) (lf 193520355442768) (lf 193520355442768)) (lf 3424585))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994520702000933650442) (lf 981870486713860124) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162573) (lf 8486484175180238897236) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 7969876230037792391194) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 126453166161960) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 900819985864507432) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 6493992579054663139336) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652382) (lf 747687705076613156) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1261056275853246472) (lf 119856096297024) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015575691422) (lf 1026915279751872556) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625000986) (lf 7305577262904345001996) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260711) (lf 972886383511928902) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 112155286634520) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 981894675969933370) (lf 15503843527) (lf 15503843527)) (node (lf 57731139018789) (lf 7305658332095684329492) (lf 57731139018789) (lf 57731139018789)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 10773348923201055662084) (lf 1035927976698888216) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 48933703852041) (lf 981894675969933376) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214755541699262988326) (lf 747685509140365334) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1400971) (lf 112159246352408) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 9150404801462079504412) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 5682227753418909384712) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13651122103079349665842) (lf 855777398426681386) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812111379) (lf 100059450884103) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 126450682822696) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679573102740) (lf 8191120055436793167880) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260681) (lf 8191147093527231856678) (lf 3260681) (lf 3260681))) (node (node (lf 10478164980977407000588) (lf 1035937872303685643) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 9150620983040286703660) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 101165808320524) (lf 6241869901) (lf 6241869901)) (node (lf 3359031) (lf 8191327254005001420868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 136347495432216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013001) (lf 1035953265466703936) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500754985) (lf 101165136936982) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552966797) (lf 900805696441352220) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 7822320292945868685340) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 720658412878348296) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 909831589071503422) (lf 974903) (lf 974903))) (node (node (lf 10182728842672787832836) (lf 109960223064122) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 1117009263874179112) (lf 16711622839) (lf 16711622839)) (node (lf 16577519767) (lf 7969849198544423469064) (lf 16577519767) (lf 16577519767)) (node (lf 3227925) (lf 855775195645329446) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084556) (lf 1035944469373550603) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 7527172402059630149686) (lf 125908377182403) (lf 125908377182403)) (node (lf 778331) (lf 765688909446594572) (lf 778331) (lf 778331)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 1035947767908483096) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698537163) (lf 9150620998433449492552) (lf 14698537163) (lf 14698537163)) (node (lf 15168258218) (lf 6272640667264605274138) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433745) (lf 9060220968) (lf 1433745) (lf 1433745)) (node (lf 35737416572945) (lf 9150611967044938924060) (lf 35737416572945) (lf 35737416572945)) (node (lf 941365585509941392) (lf 747685508200841224) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200477880) (lf 972891879459455056) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256632915856673923078) (lf 136348770959418) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362592315) (lf 94562295431212) (lf 4362592315) (lf 4362592315)) (node (lf 8120901657) (lf 8781623031379431981064) (lf 8120901657) (lf 8120901657)) (node (lf 3293467) (lf 972874283515314224) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 85765799510040) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 8486529194683838267446) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913024067) (lf 765699907515662356) (lf 6913024067) (lf 6913024067)) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 100064618266635) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783720904639398026) (lf 6715389547731715719196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114947084) (lf 9150621005030519259220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040730801) (lf 882795697656070180) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288473609) (lf 819749693805658119) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 1026920777309929512) (lf 12416606373) (lf 12416606373)) (node (lf 48933972254741) (lf 7453223270889304653832) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105593) (lf 765702103586127908) (lf 2105593) (lf 2105593))) (node (node (lf 85232590831888008332066826) (lf 126452897726528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 7822320301741961707564) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610379350219) (lf 8191020978444014092300) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457321) (lf 111063023288394) (lf 3457321) (lf 3457321))) (node (node (lf 11208532131) (lf 126450682626072) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 954875276826345530) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678058756990325784612) (lf 972878684514615316) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 918828887084204056) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1026937269984591930) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369781412) (lf 7674737328758622568468) (lf 15369781412) (lf 15369781412))) (node (node (lf 900799099506311300) (lf 9060024344) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403964965) (lf 8043555121041219354652) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 666609718516678668) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753461969072) (lf 90170691747876) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 11879456909) (lf 900814492534374444) (lf 11879456909) (lf 11879456909)) (node (lf 11946721428) (lf 112155286781992) (lf 11946721428) (lf 11946721428)) (node (lf 119311307530437) (lf 828753600028393480) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 855785095276511268) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 136347495432203) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 8043699245025388494892) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 6493929530858903093260) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 7969876249829001691198) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 116553870163992) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527523827993837576) (lf 981896874993221696) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 135805726941351) (lf 999887088273571862) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42333143965709) (lf 126452897726488) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768634421388) (lf 981870486714007580) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449747535) (lf 7010393326728413020168) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 104465953980478) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 100059853537291) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1026930672914726952) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716441) (lf 855785093397463048) (lf 16577716441) (lf 16577716441)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 981896874993221643) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 981884780365168694) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 936836692819181580) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 8191327255104513048646) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 1035937872303685656) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819656) (lf 8486421118188385828936) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500509225) (lf 972859989864153110) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046286980775231620) (lf 1026906486276390940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 7822338307344378200092) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 1071961175657136190) (lf 2023655) (lf 2023655))) (node (node (lf 14295408787) (lf 116553870163979) (lf 14295408787) (lf 14295408787)) (node (lf 11584834534455803985946) (lf 1117018059967332392) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1108007568620961942) (lf 7674728314962298044424) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3227927) (lf 8191327237512327004198) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 1035947770391609434) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 9150485880549023481910) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177917086) (lf 909828289194442764) (lf 122610177917086) (lf 122610177917086)) (lf 3162439))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 10920940892388331929636) (lf 774704900767809564) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162635) (lf 8412697194487219961932) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 8191102050933888303130) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 112159246352424) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 918828887084204072) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 891800696276959240) (lf 1745107) (lf 1745107)) (node (lf 893021) (lf 122056528953438) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 112155286831115) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 1026915279751823404) (lf 4228309039) (lf 4228309039)) (node (lf 16711885001) (lf 6051198665889813790732) (lf 16711885001) (lf 16711885001)) (node (lf 3490077) (lf 104465953521726) (lf 3490077) (lf 3490077))) (node (node (lf 88521290514576) (lf 981870486713761816) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736546106405347334) (lf 116553870213178) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789603) (lf 936836693356052500) (lf 15369789603) (lf 15369789603)) (lf 3440973)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1116987273641295896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1035947767908483130) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 936830093333495828) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 9060171800) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 819740897981153308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 96767761621040) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 855775199403425830) (lf 958515) (lf 958515))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 126450682773544) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237781) (lf 7674593206973476683784) (lf 121510599237781) (lf 121510599237781)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))) (node (node (lf 981870491076804746) (lf 954873081225707592) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 8043735273822407524396) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253867162) (lf 828747003226963980) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457325) (lf 972881980096708670) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 136347495383064) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 981901273039798336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846502) (lf 828753600967917590) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 85770966990876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 918820090991345692) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 6124985639985762959368) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 114361558630480) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 981884780365135883) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 981896874993221672) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577667223) (lf 936849886690279432) (lf 16577667223) (lf 16577667223)) (node (lf 3211535) (lf 101166210678822) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 1035940071326973963) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115941660810297348) (lf 900819985864589366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853197) (lf 7969732107153134878732) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 972888577166475338) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 1035940071326973976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175202411205714526218) (lf 8486457146985404858440) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878283) (lf 855771900465889306) (lf 16040878283) (lf 16040878283))) (node (node (lf 385035) (lf 1116978478555529244) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 8043735265026314502172) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 6272586614173472079880) (lf 5436416017) (lf 5436416017)) (node (lf 13872496543863466164312) (lf 107762877792324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295408773) (lf 119856096297018) (lf 14295408773) (lf 14295408773)) (node (lf 4094124077) (lf 7379517379178834346028) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 7969885227341442498568) (lf 8120901717) (lf 8120901717)) (node (lf 3424537) (lf 7010555475006696325162) (lf 3424537) (lf 3424537))) (node (node (lf 6375858207) (lf 1035953267949748324) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 9150503894947532996662) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585318752055656528) (lf 7453376395475658784780) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3293511))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 900805692213231644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 9150611993433217990732) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958119) (lf 909828290133966874) (lf 1958119) (lf 1958119))) (node (node (lf 1695903) (lf 125353654517800) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 1116987273641295912) (lf 3691405331) (lf 3691405331)) (node (lf 1794259) (lf 87970057879560) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 7010510435711887654948) (lf 2105565) (lf 2105565))) (node (node (lf 48929945329673) (lf 116557561364544) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819284126) (lf 918828887084367916) (lf 12819284126) (lf 12819284126)) (node (lf 52232909905947) (lf 828743704692031500) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 972885284000301124) (lf 3162407) (lf 3162407))) (node (node (lf 10805821584) (lf 3892641816) (lf 10805821584) (lf 10805821584)) (node (lf 13893181639) (lf 136347495432250) (lf 13893181639) (lf 13893181639)) (node (lf 1859779) (lf 6493992585651732906004) (lf 1859779) (lf 1859779)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 954863182198259736) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166948361) (lf 1117019159478976570) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 6272586621870053474326) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 4295163915) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 7822239228152575868956) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 91267317694502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 972868789715271718) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252833928) (lf 1035922479140667403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 116553870213160) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573217428) (lf 6494019600652427411464) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178761) (lf 828759099599880230) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 1026930675263766600) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161633475) (lf 9150566939844758159404) (lf 14161633475) (lf 14161633475)) (node (lf 1810525) (lf 8781343810401557757964) (lf 1810525) (lf 1810525)) (node (lf 3309873) (lf 7969903274725300846660) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 119852807749656) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013061) (lf 1026940568519524416) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731273498697) (lf 882806692101259286) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 85771235573788) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 1035913683047809052) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 7674512142180183867400) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 130854233047150) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 981901273039798312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 7231979435594699227144) (lf 16577716423) (lf 16577716423)) (node (lf 3326223) (lf 7453340380972290916390) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 1026937272333533268) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571876035) (lf 1026920777310011446) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832738461) (lf 828755799320117260) (lf 14832738461) (lf 14832738461)) (node (lf 3473729) (lf 1071978764487688286) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 1035944469373550616) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 9150566955237920948296) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973761226) (lf 972865490777735194) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187979) (lf 100064886702120) (lf 1187979) (lf 1187979)) (node (lf 26941189365801) (lf 8486484144393913319452) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432137) (lf 7453178234893030866952) (lf 14027432137) (lf 14027432137)) (node (lf 136905775325369) (lf 999907979665588294) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84022336846697872777953286) (lf 126453166161978) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 8412535047308448284716) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865689) (lf 936823496263729160) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 855785096081817648) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 9150539923744552026166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520221225040) (lf 720658413683654676) (lf 193520221225040) (lf 193520221225040)) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745468587) (lf 1026906483658653724) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 9150566961834990714964) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 972862188887408666) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 136347495235591) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 918834384642424872) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652350) (lf 8781397866791225835556) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269787) (lf 125353386082368) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 1035922479140831276) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955624935450) (lf 7453151215494289850380) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3309863) (lf 108864000032838) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 116553870016536) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 1026930672914726970) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162274341) (lf 747678908983590932) (lf 59930162274341) (lf 59930162274341)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 1116992771199516696) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874249) (lf 1026930672914726976) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526599) (lf 101165808402454) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 116557292929048) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 85766202408988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 720652915320127496) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 101166882226224) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 100064618299446) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 136347495432232) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054547) (lf 828759097586614280) (lf 14967054547) (lf 14967054547)) (node (lf 3293449) (lf 792724800862027814) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038606868) (lf 1035937874786959432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 55531042021443) (lf 100059853570102) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241869853) (lf 855771899526365196) (lf 6241869853) (lf 6241869853)) (node (lf 3408183) (lf 972885278631592004) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 918844280247222296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882211819716) (lf 1117018059967332416) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 57731273269289) (lf 7305766419586253045782) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 6346382602072256233604) (lf 900805696709787676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8043681221830785957916) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 6272568599774962565128) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 936853186835775550) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 109960491499578) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 1026940568519524392) (lf 16644513974) (lf 16644513974)) (node (lf 1108007568621060294) (lf 8191210127429340741640) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3277077) (lf 8781532975879558823974) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 1117009264881107028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747322053) (lf 7822320307239519846454) (lf 117111747322053) (lf 117111747322053)) (node (lf 778319) (lf 7010555458514021908492) (lf 778319) (lf 778319)) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1117012562409111576) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698504387) (lf 8043735291414593568844) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 828753601236353050) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 4295294987) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 9150620974244193681436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 792721504474628104) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 114359947558992) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256632915856606773254) (lf 109960223064128) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 900814488306401324) (lf 4362592311) (lf 4362592311)) (node (lf 66526426767385) (lf 999873891047030792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326235) (lf 882809992917844030) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 85766202163224) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 9150611981338590085174) (lf 1630279) (lf 1630279)) (node (lf 6913024035) (lf 101165808386068) (lf 6913024035) (lf 6913024035)) (lf 3260747))) (node (node (node (lf 79791760605869319544422404) (lf 126452897726475) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 774704901707366428) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 8486529214475047567450) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248690353) (lf 891802896910827556) (lf 17248690353) (lf 17248690353))) (node (node (lf 5435957257) (lf 819749693805658123) (lf 5435957257) (lf 5435957257)) (node (lf 12013838485) (lf 1035927976698888232) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632900) (lf 738665112659066888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 126450682822667) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223011888) (lf 8412616112101741101100) (lf 175926223011888) (lf 175926223011888)) (node (lf 122610379350171) (lf 666609717644263436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522857) (lf 972891881070067792) (lf 3522857) (lf 3522857))) (node (node (lf 11476967587) (lf 136347495235608) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 981896874993221690) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076771388835266596) (lf 101165002719252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p37794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc289cc06304aa00ec03c47958e361e5289bc48f09b94336031803d083201ea851c063219a203c3bb82390022001c85150cd80c61c7c3a590cca187430c11f513586ca24e2899c7470eb142b600b80d5215a1c023c4c80f0f111f0e42687c28fa31ebc3e8476f8ede0352397c72f01a944c61628680a25f44441bf512d820e0ba2895ca1b06ca28aa85ec1fd217944a603180f7015601ec893c71b0e4d09be1a0826ea11301bc8445125812a09ba891c1db0675448688082670efa215a880c6ad2201447e1a982db06fd44761a6835d06ed446e43987a790ca1e9a3c3c83f0f0d44662de86f8a22f01ac026907ea1fb01ac87e51158fe61ebc3955113820e0a7417450d98132041c14e90d8a223214c3da510f822207ba886c211060d1c264078708a2170b0412451098da21bb4428886510c51df6422877ca20f036c07390caa20b16f42ba46d38d5a13842ab859b0da51c4638887faa1130b048445103a0661742880c6b50da143fe439880590ca2012839c7470f091e9687b87a510e241ca832d0651fa5214e42a88528e6b1cd406a47f790ca1fda87ec10d2195416e1bb905b0f4943ee0ed8374a1f318d47ee50f785da0d941a2508d820a423287ac22d060d1cee39d885f0e3143ce25d80f2a1e3131c2e350ef85a243b60ed8370a13301b40ef9098a1d7042c0f3478381aa42b43c1478190ba1e023b9c84d0ee51c6e426871a9fc3019c12c8fe0a14f075485380dd03dd020e0818082a1d3019406a90c502bd439e43887a4a1cb044c0f750e381de0dd2870c1d503dd3f8601c80788e4b217c39247938f260b7a423c69d0dda3f8442350df90de1be286ec6ad20da21be3768fe110dd436e7e5881ca1b3015405f50d190be1e0a861d0c30ee542fe03390d08edf1cb442e87228e1b012c02681be8e171f4406a870d0e6d1bfe3b787770dfe1c2c38b87cf217d435e39880d48e0b035439687310dfe1c1438b87cb217f42fc03e50d5909a1f2a869c777101e1f3a868c1f90475433e1c383e8a19b01e40028156a197013404150c9813e431e25a80f2a183430406a4747909a1d1a862c7472187213439850c18e6640740ab42e181fa035439a82e10f2f1c2c3cb50bf80120f8a846c099036242323a1c85d0e85423e03c80d5211e1c5a85ec2cd00de0c7c12450bb907e1d6a85cc42b07ad42de1648370a13f427c3b750b5859a0cda859c85d0edd1d5e42f8756a107036c84150b1897e171a3e3c85d0f8d42be06a8757215b217c39750ab83aa42a61618370831b026c0c650a783aa0dc2852c12502cd1d263a4883f0ee9428e0ab807921431d0c84fc85d0e2d427642f873aa1371c2c3bb50998642059a84bc77701aa1c2c39a509586420db2849c43b0111064604d8190a12307e411c4191825a06423c9c0d50f26423e42e872ca11b014c05f508b81b603741ba508983fa0922044c06b0111421e19e86dca10b01bc16681fd0495420e06e8370a1031ad437b8fcd0d9d3fbe0288feea0ff042c0414fd1813606421b7c6b51fa10db61b780ed06d941f60778370a0f70efc3d1c5b30a291c4e38987a2a0f3159436f5077840e082435546d38a021fec36987118e22216283ac5a50ba141ce3d88378a0e31adc31d86cea0df05e40cf4715909e1c54437906d8d6a1be281ed03d0f491c3e429870f0f6a0dda835c2f30609411637685d3208a218a833c6c520cd41a636286fd20cf0cf436f50658d261be2831c8170e221ee41bc506190de1c5440885d0a0bf1bf436d505da02600d282dc7150f6141663d8871510de414a82bc1ff00aa08b282ac4e70aca413a829c6bd0df1414627385b5209f053428b504d86f20c4c825c7b10f3b21c43ce50498b9e411e3fb904590ca204a821c6ad0da541062d786f09097212c34e503f8eca1fe642a87f88ea31c443a8480390e2200a81ec871109d40ee08882e8a0730b2413e50378b5e116c24a50358b9e40ce4298855102940c635e835f062140be00e803107a940b629c8531026d40ae035810d01053fe61c88ff8a05340a46aa84051a9d40a68118d5708123532813c0db01be171a812c0df01de07a2811c41b08063542810c0710d8e0fda042c06b02160212000c009000a0004251840307c2056480fc7cd203b20fc3a4501b83ae171a80cc0e501d600d280bc6af0c024056376882110aa219a809c20104061aaa2a0c6c70a8201c425e83f6a02301ac089843d0109403e26380f2a01b1a7c3528542a0171b0437050098b7a174a803c10b200b074c0f450038216400603580829fff042c035843b010907c6092815083d707c406d81ea9ffb03b40f64ffb80d604340434ff9813e12f423045478a8e1a842a04ff783ae07a27f6c09f07163fb27fac4b700e210ac1c483f69fe7075c7f8c4b90b8d3fbe035810f087202127f6c483096a11827f5c6ed06ee218c43287b29fd308ac11180349fcf1ae42ae86d29fcb16dc3784fe38ae61bb44018fe190e221827efc20504f93f7635686d10bf63f6e428881f90ca207a7ecc6ed0f1e21144344fd78d5205241824fd58c523eea7e9c5990ae93f463688fcf8dee3f364278fcb90e221ba7e4c13503153f1e35286a10c6218b416782489f8b1ab432385590da93f0e35686b90da53f0627584ed00693efe176835b1f7b0d341a14fbb840a0b1c1284fb9846e099a367c6ad0d9d) (ReplayFast.packedGroup 6 0x8ea901c1b523ad480625b83f6a3ff0b1488951fd90d609d28fdc2c3207547e62708572a1a7434c11e51f785e60c0a8fac435010d47ce16182e8a3e300dc209847123df01ec8f6d127015947ae0f08166a3d3412c1bb51e7803a40028f2c01b2001478e2f18604a2ff01b48bf51e181e213728efc5b30de147761a082b50eaa1e048ed801104e9476e1a081c702f5476615282e8a3af19fc37851d58586078c8b9500f83c6403a8e9c5e90cb947462b184e720f5473e1c183e0a39b19c407951cb8cda20fc3bc519b83be01b48cd51c9a19e0f628e3c5a70dd9471615686130cd9403e168900ea387178c32e50d3a1a60f9a8e0c75502f946fe0ea9178827b047409e51bd88e202b28ddc2fd0d5546e60ac901d002d46de24791b5896e13728d9c109036e124406051b187120f528d7c03307ad46ae40c87370e2e1f448d551ada02608b28d5c07d00120f828d4c23b0ef21f441f251a789fa04fa8d2c4c507120fda865c0fd083a432a8d1c04f200121ae4358784a3431eec376519985a21314079517583aa079a8b3c4d70d11453e80a85fea2930c2c1b551478212123c061513d8dda44a63dd8378a19f0e3c1c686aaa197129c26850c385a20dca371c6fd0dc5425e02690008673065419c502390c6205c2e7487182261372436c301233121ae3b990908eb71b2c1994339823a1d6a198c3310d460ce2434c23f21a60f8a3b7c0910edd219e033909690cb019c86146ff80d21bfa2a0c5410a851d6e15a875a84df02541374861812e459a42fc2b9229d217625590ce90ab0244894484d80e245d2425c4a3228d2116048914890871074811407d80c601f203cc06300f101fe031807e80f7018c03d408180c602022fec6af0bf917fe35785fe82f7024c0bd423980ce08e2057c091015d09c604a827082fb024c0be4181812606021f2c06907c90f8e03483e281570244055444f812e113a1f0c06907c10fa603483e887cf01a41f3417f812605fa11ec0670479090603382408477019c11d423f80ce08fa0afc06502bd0566032815882b701940ad415d80ca05720abc06502ad113604b844c815b024405645058d621412281c6b10a051406358850084eb025413a4451812e1142368c6ad0da11b5635686d489ff1ac427f4273812a09ca300c6af0c0117e635785f88bf71abc2fd484180da432a41dc855109520ae42a882a8fab21543ea47a190aa1e823bdc8550ef51d3e42a874e90432154410483390ca21823f2c8650fc91e36432878c8ec721943b14703909a1c0a416c84d10651cf6426873c9033217489e47d990ba20ea3dec85d0fb11eee3de87ba8f571ef43d5477f8f7a1dfa3b4c7bd0ed11d4e3de8752902f206440b480b9032202a3fdc8190ff51fae40c87ea8ecf20643b34829908a20b23f4c8450fd11f5e42287d69047211441147af90e220a2332c7af0cc920fe3d78842906f1ebc41b47f38f5e1fca3e2c7af0f89203e4078840906b203c41a42f1907e0bc2400c83f10011c0642f87008f83217c3e0476d90be1db2376c86d0dd9218e43586ec90c3218c376483990c21bb23cdc8690dd91c1e43386ec8ccb20e433242f18f360bc200bc707002d1c0e38180168e031c0400b519f8682071c15a8368a123019c848510b80de442a82ac5b520a941e63619078a073027481c4461813e1182063c099018d030e04c80c29fab01bc7ea424980de0922128c06f04a10936037824c849701bc125424f80de093a13ec09d04f93f7e04e8fde87ef01c41fb416780da059a045c06b0115030604c80c0817f026405f40c581320312043c06b010d3f2604d8fc88317026c0c54189813606220c7c09b031d4676360905e9ff7013c7fd4fff80a23ffa7ddc06f1f75466e16890f2a0ff01b483f5199996a0654654519783a6429603690a4a32b17bc01a478f908a1e3a7f0c0fd1fc1464e08281eea32301b40e98166a31f159c8c6c6c30db51d6e04a81c706821d6c0bd516d80da074c8b6507f809641fa846c27f2119462e0d881ea8eb71d6c13a51898b8e1e1e27785928eb71e1c3ad47ad901e1eb23f1c7af0fc51d5642e87548eef024407c8289008202aa384c0170e121dda8c3c03107b5461604d81dd22e5460e0938034a30301bc0e9832502cd45fe0e980f2a2fb0fc42a247838f0609d28bdc06b009e021a8bcc10b03dd1cce0e981ee81ab1ccc06a4083809601ac0415177809e400a815c04f20552bc65788af2a2eb045425b80f2a2e704548b8c4b901e51dbe3b780aea2df2a3c1af8a9ea2db059c00e907e811b0144046473f907e1cfa8b5c09521d11fb63e387168e5b03543f6872ca2d31d5c3e45167870e11428b2c6ad06dd430e86180d4a1230acc84851638f921f6e42f87daa2c3027415f80f2a2bf018c06a872d10ba1c5c03e8007212d457617380f2a2b704440f450c581be07ba3e5c0d5218a0562398c0d50e5a1cc442e884d0e2e1f2c03d800907c1456603782c101e5455e2648688a29f071c049914ea2ab21cc37a51538986171a8a8c30d2145453e08f914d861a43a28a5c46309a1452601b80aea28f018c20383e2a28b451406a47ed90ba1fb426851458e621c6c03e47378e6e03528a1c5110ad5450606d80ed05d144fe38d87f08e0b018c382513d8e5a035284bd097047544ee2de8ba69093053428d469d90ca212434e4af186ba)) (q (ReplayFast.packedGroup 6 0xb24079473b882e13f439d807aa52f046c08f8d628e771cec09f529582663f423e5c0650f954a4e08d8195038a05ec8998158a523017401a512583ee0a14892528f8bd64a3636486aaa5070aac0fb828104e149fe258861107c511f625e847ca4cf0b241b5524d820e030a4eac3651f863f3437c49cd8b6e02f40e049bd9f961bd24d7c2371e412676552835517cd25fe2ed85fa9197205c43b48a98dfa1b723c8c4ef0b1d15de093818888f749fc23d928f0ece22a223dd28f08f626f4358857724fe218a2bbc47b137a15dc4ea8791251922a64bf926711951e46374928f12fe232c04980910f2249340d147918ed2206c3b287f90e9e152c947897f119615dc4ea85d70ace22a44ce813b0a0a104c0ba447b8aee27542b2879108f64a0c2d989af0cbe273448bc5e310fd1e46947927f10c61e4448b528f92fe16944654917a4fe024404a86af139a178c3038211044e0a4c48b497f92fe15dc4ea928d8dfa15dc4ea918f08f52716352860492ff25fc4e2854b0126025c2cc85bd24d2201440985d0a51713a483d528189d214524bfc5b1250520261a6928088f715dc4ea86fd08f511f61c883f688f725fc09c899d0126025c04886f10b2e11ec4de85b30b6a16b44d788cb138a13349348809101a1fa43b4847d0dd2068a1eec7e70a090f4e1e9802107b925fe4ce897f137a11ec941c57713aa49ae37e86f0a4c7015c245924987160f52923c6a70c151f9e3fd886288f7165c049809701221534923923b2492271446585af135e13341d0847b0fce1fe4282924d827622a2923c597012e024440487e9248e27142d789af099a0e8423d5247900e1fe42a685970dde15dc4ea84e109fe0e741d289cd0c0a1a7c36d497f8126025c04888f3138a3e5c2cb85b3135e133493488090fd211f423d865f073a498a4aac5bd0b321742479c5ad09d2145a2bbc57710a2440492688f3139915de2bb86e90f4e024c04a928312fd15de3d3881f249a27342bb8093012a491c93586eb0b4616844d789bd09ce146c1ce83bf12aa26741a486410d3217e2935c6ad24fe20ca923c8050d5a024c04b85971066491c93552898fee207c2fc869709fd4a1e2d383a708fd4a16274851aa5072554940c35d068d49fe4bf834d12a949ee1138306a49b4934936c39d23c5499e04980910341493604b924d10a2201404985770fca499c4de923b138a16842a7884f1f961fdc27f84df24f626bc2d786b50bc6116c2c6926d0cad49f633386f4a4f715dc92688510fca201493389bd0b42025c048847f0cc6245c93cc5e3044e181a933c093012e024493c926724d227142d6851b073a0f141e5899d135e133423d52798b2e16642d189c5135e13a493bc3cb0a354936926899d0d6a156482152758d961522939c6cb0669493635a924d0aee1ad4821854f137a49c61e2926f89ce1462936c6670b761bd21c6c6a50c0e181402e838d07a93e5e273851691e7190c47945778aee3e5c2d089bc9f2f05347cb88caa4bf0f2c3054f978b4a15da6e8c5e30cad37362d7845b0b1915de2bb86b5115215742eb9033208515de2bb855d115121fe1e286048aef1ad42bb86cf10a2497c4de87630272024c048819d029a232a2bbd25f137a02446e88577138a3e5c2dd887f0b5a13a42c7858d0a22373490b8da89b9b049c02d81ad0916030406d818890ff132443f808f0126025c048926d1b9a14242c7858d024e158c4ce84cd0c8226bc4e6849d08ae1814029923f8bce00d27cbc6b51ceb440c82145778d6a024c04b85bd247e15da6e6cf971b9a39d428a8127035a162c0c7526d8126024428785ad0b6616d46e68e7500a6030409380db0315374692f89bd0992025c048839d082226749368449087e0134273851520f616b42da8ff91ba2040c060526d8822267492f8563137949ae4e292698b7a15da933c093012e137c27485791389497e09c854f24ce497c4e252678126025c91d84e1100e49963fc8500a4bf04e42a786b524be13243fb8505073a499481b89aea4cb0e741d39263a3c62732930c6b52085497e4289042a4bb204c40a87f724b7214c2808693208549662f385e50069490e2d29242a4af13242e752558a9e13fc1ce849d24a713242eb525189d216328aec2e522b948ee2cd923aa49f44441bc524d8a96410a925c14d060d492604980970b6a16c44e2923b1379491e2d888cb06aa25fa922c56920bd490e049809124830d540d0523f900e48f64299042a47713842bc5239859243ea91bc0670f9e435484d90d7001a08ea739c099020a03ca720c5af0b25386e02b80c09c3338640e28e409c33386c70c81cd1ce5386e0e581c7039e386a91ac11303d939060e481c71c8148ce39287c8a4630f8c917c7ed00f945c60eb811322e148b6032885d203e057a915c7430e4548a601e80fd04ca106403e52278bd2195a912c03d08020f8c6e9c7ed00f5373e6e986171b9d488e02580c0a443170c277858ca43f07640968188a43b04cc0c4521b83b2059a90cc1cb061a055a90bc12703a2069c0c45215845a0bd4182521381f6010c23880aea42306240c681350b19483e0888732a3fb0acc0fc8341061a47f28cac43d011518962f891948c3f187c31286aaa41b02640df520b81da07ba904c5b50de1481e04a82b50f061cdc00a92058fa20f823c1c095056a0d043c1509fa13e) (q (ReplayFast.packedGroup 6 0x152c4c585670aca4ecc9e193bb131e4efc4088fcb2752414a9ddc0e701b207bc9dd53c580e201ac69584051a694f06038806b27814f0e07380d903de24a49ddd3bb27714f0665c840519654efe2d085d0a77b411c2825231802a001c91853bb80e2107c2038ed8a77301c40358cef080a339a9dac03d00f64eb61d6938b8f821c6298cc66126313e9e2cc90de9e8f101c2098f689c4f1c5c3e383e099db3e9c4c584c900e201ac9da938b19da389c03793ad1e8d3e9e713898b271601c40358d59080e3e9a9dbc071080e3b529dac44711c5389e676898b083a1324038806b1c4e05b42238898a7671b1419e938c9c4f039c06c81ef00da4e2c7134ced81ce036403581ef271633b2912c38324494aa636193b08f2b1e5416f498ba5521b0c4c58e9981d6039c038806d1d32171a74bc06f1d2d4ec6038806d275f139c2a253ad84ba3eca9d5c7c107554e6e0f78ceca55301b44c592a8a71703ac073807100da171c3618e9989de15124c5c56713163a627dbc06d1f5a01ac6704fad9bbe05a470f4ed784821d240af48c99fca23224c5c0eb01ce171c2b285271e9a22a436c8ed7208201c4037802700320f547d68edf1da63b2c74a939b0c2a263c4cd938b13153eb60358ce89daf03ac06c904109b93a662b38f4d1f5a01c474c8ee71dae10344714fad80d633b27a6c0e71e9703640f74f419f5a3d2c7a086111e993eb67db8fab0c263eb27dbc6150c2e3eda4dec9bd10214ea61af895ea74f1b0445453a58b2e1bc29d1c35f20a64e861bb939f8f7621e2692c2531a494e761868ec4a7373b2c20c8edea7334e2c451539799ba096c66f539584ba09947454e9980de01ac74c8ced04ba3b9a9c9c29705d14e462d886f0a5ff01bc03592fea71f01c47554eff84b2095477f538d80de01b41798336a71701c403785e10c614e268009387803e09229c2c71d0f9a101c1f0800900f54e0e32986550c594e061569236a6ff0ab4433537d8dfe08ea9bdc5b103814de61c183fd07c14dde0fa9375857608ea9a9c04b26a5424e0289092a6e740641fb5371898a0fda752cea504b23a6a862c0ef21894dbe245936d871611829b5c11d032a05f29b4c2b101f2435a2c3c5871fa14d9e83b8248a6cb113c336880f0fc14d8e2b88180a6c3071408f815ea6bf01940e68734a6bb0e64355535b856609029acc05b07ae0f6c2888446a6af06b42bb53558396057a229c5af08a648829a9c103010d1e2e138878b107e19b29a8d24f0da94d3e3fc87b4936f05dc1a248c5936e04ec462534d80de092c01580f2a697214440f85f8a693139c9a3c6cb0d5541ee02680888ad315a483d534583aa4a629a1c3a5251113ee34b84fb0bfd4ce61ab9338a683116c24d533f8bc2181299ec6370bb6197c2fc84790fd62092924c6070c0a0174924533b8bc609dc32c53398cc602a499bc79b0fd2120299ac6cb0a7d4cce17b8147060d4cc62cc85bd0ae54cbe1db83c90069461e00e9186a65b19841a9821705b60a52995c35f25654ca602b80c6a3a7027c04e91d2a64f341c79184011e494c96413877f04cd4c8e11b8f2ea6433c044e8509fa13e01f271ace351e2e0c347ab531f8d5a15642d28ddca63b027c04e869f0cb94c6e30386a706054c6610b8600a62f1b0c36e46df8ace1b7a98ac0e3262700ac12453118d520c12987d29d0ba14c367e586f6a61716dc24c49ab8cc626aa984c6670ded4c1e3378682a5f720cc97ac8510da94bce37687ab21ed245604f809d0cbe470c48a4f01813202749794d9b9b364bc41a08f00a47b026404d85b5029a06fa8bec6c722f9479606b91e486df1ab41b2836e91eb48f4477863511e948f631e8643139d3c0604d92fb25e1377691e87069b7f0a141408dbe9b5b36b41418f009b37027497a8d9b032a37726cdc099013a366a92dc5a124b54c16383885324c1496e356854f10c61c1c3fd925a9357027c04e866113554c0e2a8930189c2140297ec09f013616b497e52ff9bb632b412e8deaa5fb13a42c952fb9c920c3470a52f98f42054c1894e498136392297bc79b104617e297ac09d0136392a979c227054921be43786f69357470c4d552f18132026c977ce4f1bc206546cf52ed8e26216a975c7fb10b23f0a974c09f01361e1a973c03700f6449c422504d869a1ae4176835b20991b7e36186dea5cb00a40708166907720ec43a5265a4ca1c1a3f3c7e709fd36a60ca8da8a5c70b1c102824aa5c3106413185f5164d4b7e16092d6a5bb015c06152db96722cb41d18b228417082c10686aaa5b302541558734a5af07f412552d589520e1c1f4916308a14b4e25683870c2e0fa2968c61707cd4b3e08f87caa59b16bc3c852cb812e12ac40c52c984ca3cba963c2b9039e435a962c0f9193d086612a81f504314b0e35d86f6a583044495fc1d501e54af608892bb83ae03ca95cc2bf052e4ade0ff827ca56b00c49478fc102a14ace1a98378a5630fac01a52af80da4aa2827c4e7209d26a602e91c893174abc4c583a513514abe1d383a1132d4ab623484651ae5374e6e983e0a55735ec0b68d60a55301c42a3522f822604146bc43178946101c91783e6861f0c3c34a8316a54f00dc952c46901594a8e314825082f7071408f817aa54315941ea529f85860dca89fd13f09a14a7640b8862a53703fc25087caa34f011c8d35299813a) (ReplayFast.packedGroup 6 0x5ac038806d0a8e16ec4c585591155380640b87b89a6701ac7a68cea9a5b34b41198139275134b60358e0d1a5a4f146974d2d9b4601ac6968e0d27d934b6035806d1c1a33040378d071b463f842318483091a34b42548387279e1d149e081cd1a66475c69a8e011a3e185412d88f0a79f1f6c22753c19c1a01ac119806d198244de08d81589fc30fe407580d909b93df607580d9226d38366d1840d080e38347c04f6989061372706cda3081a3da4119806f1e5e3f847ac83f91d6a03ac06c84dd1c1a475a7b4cda3081a101c1fc80eb01b201c438b87bd1ed23e0426e846309063df42548387089d4ede0e68158a733009c00c938189063fb4751c8f307a9368e7a68da2995f32bc20984191f49383607380d90b6e07b26d1ce0d046601c49c08ea31b464e6476c807107f203ac06c841f09ba3b4a9ccc07127323b626d1c0710072368c07b93c1276e1c9c055827f01d2036417453b780e2368c07b806f1d2604e49f38039276d4f0603880e7004a064c0c48e44a76f1c6c03c825d1db14e061198e0d00e204e40378e9304b24e029ccc41f08323b4c2478ec8a7034f9c4434f958b5e12627c8c09503f21c02709c6cb0675383e01f8195027d2276352851a846708cc44e8e0b1c1b01ac03893d69c1701ac7058f4d19c9382e03583ff1c0f3d346774dff8b66334e273851a996f01c403786c70c6132ae2029398913b32ac20c889d1c1932d6363854899670a240574caf9f22107c7ca4cab80e208cc709889d881a10047058233a8120fe407580d9004e0064659823307aa144444e8407081a1374707489d80d60fe4013801907aa144407580d92782137465b42338466502444e85bb07f2009c00c8cab0a220f6418092c50c0d32ae669889d196632ac2068f4d1bd532ae0358463095e039c0378061004a32dc657848d0906123c65a83871972185442e87c90fb611342b685711956062c7a681c099a732cc0358407080a32e2659c07100d637fc6698cb31c0d334e119940907f2009c00c851119a60f52388c7110da94b16038806d0d4a1a7c2a44dff87f208cca0480eb01b2137466980711e9a3792450c5bd114137ee36c856a99a7450c36c93ce846701c4037806b1bf64fbc6698d2b04661bc437e86791eee23e49ef93f699a74fbc1fc93b71bf601ac44e8dff196201ac013801907aa120c696848f08c634d41c3806b00da33040e6806f1a0e12bc0738061004a185442e87c90fb611342b6857119a6062c8eb81a71a3e4b1412d93809bff0fe40138019276e0f54a048dff279e1bf42b553b780d650240388511276e32c29f7c06b27de503ca068d2ea81f4fbc20393c4a7df01ac0388d2b1ee6107c7bb4dfb87f2502403886ef0a1a5044a0793ef1bf55046035850d0dde4fbc658540f87f2009c00c94090a1a0f542468407281b10347c0540b8d521a8c2a4400581fa096415688190f961c5c0028078a8132274a03c5bb255d501620484151a853dfe2038f7ea80310747b94fa380e201ac9ff90292802100c6ab4f939f463e4c2108f949f47105c7d15403880210342058f9ea7ff102c9ff540180e201ac8148d5aa7ff101c2068fb0a7fb07e443350bf856642fa9fdc26d1f7d4fe638a9100a7df009c00c93eea7ef18ec47853f59aa20ff46a553f384a64dfa9e7c511279d4c062cd9300a7e33abc2038eaaa7df4f3c1ea53ed9a6a0ffc6944fa388323ea2704ce09083a107c7d44e099f4610847d24cb39966107c70453db8f9a435480e90d7001605629ccc3ff1a8d37d6455904320e21b5435988a70c824e6244ecdf5113a262c9ed85d5102a214c3a78175110e3f1445553eb8bc2181a4e5c63b0c82272a9e8c6a50d3e1512692cd251a254f3e01280191fca05429d8c5db0bf1381636393b09beb37d41fc80e701b201c47028e0d084210649e781ef1da94f3e4c580712286384e7a68ec89c1b01c47a68ed89c0b10042068e051c173d347674e05881610346fa83f91316039c06c914303de3b8a6fac89d07f203ac06c806f1bea10042068e0f1bee381426e8483091a118c70684a9070e4fa470982bb0c2e4d92700c387095203ac073860f0b8e15b49e783e89beb22741fc80eb01b201c40378e071bea382426e841904ba380424693d11c164fa633c86f0a7a301c4704806f1bea199c30993df11e14ee62d98f96a76f37ec6ffc40d1bfd3da67b4841908023dda7b4cf69081a3dc2729c4011ed908ce038806f1e4a09747bb4157812200dc05687270e461c6c3a3881900f208cc0ab4e459ca606546d1489da772104c20e93d107f2262c038889d1e9a4edc8a18ec8913b22749dc841f27a201c403693e902d239129f4d3d12772107c0388e08a7cf01c40368e2327c705a46f2489d913a4ee29f0c76d04352276209841f083a4f4426683f9131601c4455889d0daa214442b884f103e20a47e593e127c6228a93bc4e70b6649da9f1cfa91f2a0f2c2b553e1a7c6229c9f0866727cb1ad437a53e38d6e176c30e85fd04aa221a9f0c07100de4f7e36385e90c654f7622d8656a7b715642ad88aaa7b316242e353d781ce03649eac1ef19cd4f4e05e849ca7a3101c9dcc0e701b207bc9dc53cfa2c611329e6c35d20d94f2e2da8848a7930e1c22652cf838a4b3a9e3c5ad0de14f0e6568c9f993e065466553a981ce03640f78fb699db3d1c695498b99da)))) (q (q (ReplayFast.packedGroup 6 0x368aa2ac56528a9539e2cc85a318d553965ed835f1875538e36485ed0d5553862cc85a515b1537e03b8174a9bb16cca6e4fa386a63e8aa6ec0b9079a1272a6dc4cd0b9d53663208b129fb7166455946cf9fb61b3aa6bc38b29ab016c1eb54d381520682a68c5a515714c163569304a99f1b1c35554cd8b4a168c56654cb86be51842e49059a0b20de2a64c5a30b4a2b2aa63c5a30b4a2abaa62c5ad09d2530e02e80590a35530616d8feaa97f16645c754bd8b32169456754bb8cc220caa5cc80f0f9d52de32f83a70fcd52d62a683a509fd52ce41087b4a96301741ec54af89c21f9aa56c3a7251152ae26b93d2a71304349c454a9906a1f3aa53c5a70f3548fe3d7884ea1f3176c35b90f8879f183430383cf247d524e3339492a26344c434454a58d920cdaa51c7bb223d5286361905ea93f1ed43a78174a93b04447fe82e88fcf1ac43f3549b814206923a9c7fd0ea605d2a4cc6c707e214faa4bc4d70d0151ce35b9472a92b0154063549385aa1a129aec39726b9524637e8680a91f0454174515785aa455aa46cfd905251fae05488630fd611fa563c5a10b4a168c563548b80aa0302a44cc250b562ac2a43c35f06f1521616a82a0a907042406054819fb61b52a3fd28925e951f61ac8376a8f705dc3c85479896a1304343547789f613faa3ac0a1054d51ce31a86d0a8e3197c6d1546f8d8e18b2a36d0150bf5508ea118546a8d7191c31d8b44a8d31b1c319546782f22b02a32c8cb0b9d518e2e890330d9d460e04f85150a2e0e2c8c149a182ae26824afc15712bd51861af9436a8bf38041bf52558a9e495436a545d805e3f42a2dc4f1006951668979042a8af1af41af86f6a4ab16dc42888590fee205c92a54558d8614faa29c7fb10490e661cc838b0c09514610681ff0c0d50d6a1a8874a89f1a9434f853ea89b0f0499f544b83b204b40c5544984a6186aa23c4e12661382627986aa90873824421544589e6058c93a544382021cb2a20c54f0a0950fe81986d4a87b40cc2eb47158e2a410aa1dc35d182950e602e849ca86f493c7e1543590a64402a19c1d101e550c64198851220150be2a6854f18b550b60ab88bc931f055c4c7540388624f7a9cac1d103d94d962569364a67316ac99c53858aba4d424eac6bd13a91e0e0e387828283011c0a04da38c6a368a9b4c0ff27093a96085808a9b7f4e547524dad9b7e36b299ec09126d14c8e31e9322a58f0e8c99e522d80ce4b1a18bc0ff062d41be0e6922ca05313248144e0f86a241ba659c11d1c1d01060208cb29f23019c7c8538985824e22655c40d19553e4ea018f92a607166c981536383924d8a9a0c5af2681086601d8218a5a312c496851bd81f646f2960c2c3258149a62cc9268a3e303ec8f8426f856a09ba430c4a910c12176034885c90ab00dc42a50098b324022a0cc20728314f1625093c4a73307749cc53d38b6e4f4a951c2cf254550ae1af9052a853078c861521b825a486a91ac1d72469211607b88449fcf1ab47f3458783ba161a954c565255124563318914a367014c8d94fdf858e3f7a9bec61726f9509e16580f2a84b07f41245423a66a465aa10c5630a29507e3c68290a83b18e410b866112fd374e160824e828313f40a047318e62000c0078dd2a8374ee41eb541986360932a0bc1fd049950562f18606a82703f49be54118d520cdaa07c38307c9503608480c4a6fb48c49be5409898e4ffe0f185c6a6b707e49ad499d933a0d341a88ab09caf27944f0855313d136a66d48e5694a7294c2cf89e4a053101c6574e099c1240a2421ce091aae210c6ad4e09a7fe3822a03c6cb0a720cda9fbc3a7074a2c822c3c1350b0d488e0819222a7e707fc11653ef89d2163a9f6c1dd0aed4f9e07d84a70edd41be2cf906ea7af17b401a53c5870a119422653c1826a162c7e853bb809210442fa83aca73312fc9ec5099825a42629bac5ef08b2195a9a5c2c10495382e02b80be9c0f103c238804309460e0c9bc87c90f8215441d54dfb8cbe17e26d1c6b70bb64d2c3684d2d8cbe3f72674c61726e9055e036806b02ae368c6748f4d197933a6206806d1e9a38a2464c2f3060d055e7a688c91b46103420081571d9d272e2d9851a9193368c0ab8e0a911f06a406046d782b21d1484e81408467166c27084fe82af4eec1fc81571a5a368c11980eb01b201bc03586d702d2223c46485651bf63d3466e8ce90c2a274c4e583cb09b937ee0b4807100de4f7c6fd806b1e9a19e46744dfb82d20fe4464850d0de12326013801907b20f546fd88c90bc232da464c06f00d6223c46486151e9a3372464c9bb02762322447c06b1c0d1b5e0ab888f0aca34b40ab888f0dae4eec1ce854b00e201b444f898b0b4216ec2a484df09fe1fdc40985d6911f0fe40ab888f0ad537d626f8548911f4eec0ab854b0466046c038806d0a0e37d442888590f4e205c2ea85d70b7607349db86eb0b4a16642a487450d961d5c446817d21ee223a94ec6f51f9a410a7f0c1f527e51c3e38786d49f474a742eb4f7d8cde4f7a699c4011f35055ea0381571a6608cc0b4898b1155055e1fc80eb01b23e8c26e84631b4634cc205823302d21034203811b027201bc03086d510b2205ca018f4927323df47d78dd5095203dc2ea85d7039a16940ab4fa39f46368a706c06d00e2151c07580e711e6171a699c2331a66) (q (ReplayFast.packedGroup 6 0x584606b80e305d13e860a18185037d3e767ce86f31f4155ee0c2957aa68f13bc9a3560581e25812b07c2bf058a1962b06c5e327d619bc95c8658ac170afc13e560980a202227b2c56b067e3d92a95c0db2a55562617b9588ac0716d42db9603282947ce84191f2ac0f0174302560581be0ba28dec0432379580e2f192492bb958060ed8fd0abff0e2c01a4bf38a9e2fcaafec54f144d57ee1cb8460abc71564af155d7a9fa57caa93c3532bad53f6ae895268d3b0d4ca7e456f8f4e1a742b78344abf3130c1fb52fb8d5a4bea78ecf1d23c557de1a6835d06f157762f195dcabeb0d3487b55f385e64d1aaf8c5e50066116477f55ef8ad64cd2af6c5bd17694fc69f88ce09a9f0ffc6a755eba4024dc434255e989e604daaf3c1830b1d57960ab8d1f11c5578e5df854f178d5786595854d1679577e59584cd1669451e7f495c7228d57761118efeab671b24a8186aaab2f089c9f55263ab2e56ca8a3c14306093c7678e827f282a180c111914724c63bfaae7c35d174154062a79500a28f451c02b80990b6a0f2c1de814d25ba542c06c80df020e00d4342818508c2573aaedc03900f557663318294ab830e24ae34af1ab822bc277fd5cd1ba1347e68f8cf71dfe3bb2aebc2db05192fce2ac8bf2aae730d41ae8c0a9e3b015c04c8f1d2ae6041c06182e9077603a4ae395cb0c063fa40a183052ba20cfaaeac405083e34aaae9c51f0a4e404aae8c6cb1c1155ce78e914700ae026434286890dde55cc931838b0916130496e864f26de0364303814d1fd20614a8555cf8bc61974a2895ccaae73c748a3868500ae0264ab995cb0446180cae6c65d0ce609f2ae5c6070d4e17942f383072b93050c01a55c785ea0bdc01a55b5877a56d2a81c2f92a05451e02b91468a4714bc29186aaab8b13bcac355ad96fa53e268fd5ad1a3d570e7da8f8f0de63ecaa81c2fb00693d6e25c84dc9e3b089ca814d239eb6350412c8f3c9a23348c78e82651a21348e12d825d1a4557061af8365160556fe0ab88e2ab7b0b3c12555bb8a9e15745204fcf8d6a3f3aadccf551f1e0d0473b55b7982e0d74620529d8d6a4a72002c067000956d60a695aeaa07540c82885112b4554b62d1952cab1b56348c955b397de0d945dd552d899a175aa81c057017a0f542f28606a9f3540ca9694f8ab630d349d1434786ba0d3437c911b068d56be999830705ea00d2ad6c25f04a6341aad5c35b069a50daad4c14d06113d6669a8f5904b23cbaad3c6cb09e60bec355513b8dee44ec37a41458b6a3f0401a81450a2d56962dd94349c2750242e381e11c25568e184830705e60cfa89dd45706ba44eaad0c0bd261553fea7f8bd6ab3f153c5d254fba9f6308c2a68c34a9f7153ca7d4fbd86ba3ef2aced54b1bd1347e78b8eff1a3d1cc60348730ab3706d4378559997ce0d945d9559786be0d745d655958b7a30eaac9c7a110e95646094812b0d55563e09786aaaaf355e478b825d1a3d56360eb81baab1716dc24d55899fa206e2ac3c5b10b1956160f781b8ab0754fc93585b108c15606176957f846e40c2abec12f0a891e0e0fc8782aaf713dc2c7557984b609946835435a86a4f925becb7d0aa6155c5024b7d96fa157c50455778d8e18baabac54523d614faab9c157120d55c60a692b2aadf1b243175569874e55a2ab6c33f060555aeab5859b0b3a3192ab5cc770b4e31aaab4c3a51891559e1d18645263155962da8516aac715241f8856a8d1b16f435e942b06be21cc86f88050d1a3f4aab0c6c70d564f5e2f593d6aabf538c01a555d8772146aaadc4e71f2e146c2b1805d07ae00cc11645758d3615d238ac6b50e295206a4085faaab3168459b551386a6544aaabc5631f2d555602e91acaaa71e343d9555189e217aca67554f89e24a3a87fc5a10b7a441487f9052aa9b16f452f5453a8a608caaa2c7f72a89552e67581691c494ace19f8304a3430d4c8d092b2aa930d7c1bb48a9867a22a2aa3c5651f2d55161d38232aa87418437c505f8d86159c82f50878dfa1b148435541a08e08caa9fc5b724d51b862b386e0937b26f42e854bf8b4252faa9ec5a10b3231ca625c5a10b32312aa9dc10b038154e611b861aaa6f1d3c3da55358272152c28051538a86454c2a25533859e4d9aa98c5bb27f14d3e9a785049f9f3f3c821552f8ff62164930552d8ab63142a95c0ef09b954a63319522aa4f13c47f44fa38d6215447d1552589e20fac1cd530da61a1fd2a91c3532a43528c376551f89e21aaaa8ed09d0f91546e19e906aaa3305241158306a77b4ef42e75049874213342a690490465201e40387f90465545ea85951580ae06faa89c2db274554460fe8630a2ab20cc8aa550f87e2199ca3746098bc21822a86c3f128dd541e2d09506a06b40d4821550b837606fc08280c2aa13007c01983d4aa0f168c2cc8c5ea51b178494655058b46310a882c4e122095406a80863b0c7a2c8aa81c55129f154066278647167553fe2a68bc6a9fb0b6c1bb54fb8ab2306aa7cca490a9a296244cc157113151062d094409d87166463b4ddd8d5a3772424c5b50c0a1a944244ebf9d86172c75f520d8136483294dc097253553de0f781bca32706ec8c981bea9eb4064a79c0e10b8d4e869d086f68af305dc2bc54f190661ecc1bf545589ce5152a77c1670a9153b63338682a9d716940cf54e98cc2) (ReplayFast.packedGroup 6 0x5b7e15686152d5d21a630a82b910d15b765f6836517714df6258937ca75b00f41c2846d275a5b6e07b807cadb33efc1ad905aadaf0e8c6fd532ba8ae4e7c9954e518d6216a44194da19ca206546d056d5832a3932b69c1951cb54c4e98980f2ada30994040424f849e092c1939076ad9f00b41eb56cd806e02aab65c11f02b145ce2f19172ad93047c0be5173ac1e45ca105c20b04f95b1e25f936c871f0e3c1eb56c5806e01eab61c0a9141d5af600e96bcad830bb41a256bf83ba06226c6c09501263632b5ec03107ad47f66b88d611ac635a48fe8d6a85c70aac17156bb9e4a0c347b0472b8f8a1caa8cac10f23295ae60858732957f16f455f4ff183c23fc275fcebf1d815ade10282c70491441e092910702cd5ad6a12804f01ba40028c9d19303a606eab59cc790a9e3212b58c61326ee1de441b864aad5f48dc1f196ad801e005443356ab8c220fa4a5cd4b90cd95aa6032806706295a9e22d8e40aa5f0b3c127530f8aae16a46ee52a181fa1e5403e5147894213425c5c5a5261d1b8636186e092131eec1be46758b5204ec2824425921224345738b8b084a19d45c686430c8e2e245bd93eb267e08ac1ce83b7078a571c8a38b85150a16a41828139140e155ca978504a1134e7ca2b4675884a4e9c5c5442597161b1c5c58ae72d4e2d442128b8d0c86191c5c48b7b0bc24fac99f83c505fa0e745c28a070aae16847f388510fee13fc26f86aa884b2e2c57396a7084a2e2432296a8884b46742a58a0716de1bf45738b510bc24fac99f822b073a5aac5bd807721121a0c34486670cea1324a1286bd06be1bdc318887507be1f542125089a11218c41c492a0ad574cfc9f585e1233a1bf421b842d0d1242243184b8b95ce2e2c31e863f171a5aa682f8b7aad4f5a9c8438b8cad4f0bcc484890d15ce18f43218b8b17125a962f095d727d520ee41d86f8ad4716c493551578ffa1fdc3dd881306fe455c2eb47538ea61412b50c4bf08c15a7e1aa9486ad3b05344794a098aba153c504569b9722154450756998bd218bab4bcfc10a2951e6a3c86710cad5a5622f858cad2713cc2a2569186a220cab47c05d1b81504e1569412a18f074404d8113218d4d961c3861126c95a3608084d0802f0e140248016a28b018c8a2568ba0ee0932469c09d01320a7c469479982020b7c26887f30f314eee23293baad13073489b5687895e4de2b42c4a9070e0f828f7c41708da47ba39dc0390e755a0e0e28158ad0307340af567f87060ff427e83aaacfb042425a848701820084230567b8bc619629f7c5ad27dd59e607e807cacef168c32f8ddcacd759ac19d56758f4e59ce3d995f6ace31b0c4c249b785da26dab37c5a3106559b62258656acd70d6438a41218242046c280566985da0c42b33c6672539599680a8dfaa207156488190709ceb16842a78e74acc705a4677566180de01b4353869f066d597e07e837cacbb159c957565b85da0d6c18856598d4e0ceab2bc6c92719595633d82a6aca718a4ade54eb86aa53aa9b4c4a326d13e862d88fa0ab1702f4ac554bd8b4252f2020c0f9008155ee2d8957aa50316b494052b580664ad2903c1c7240d430603290c0a7b701949ed5651882600f403d47758eea1c7403c800704754b3e04992cea9771abca5d564f8b3a1c1ab26c04d010d493e1088600a07f493c3684e0f8b3e138409d8501207e383ab25c2c5257937f66fe8d3102d238eab24c5bd20a53bee04d80991df5591e04c809f0935591604d809f0b25353e7c98d491a9e356ab21c1630a8a57e42a1564182c60cdab1fd5032ba1561604d809901ae0384ac2563d8cea1a12b1dc6a10d4604da059c0b3093158e608180c2ac6f17941de8604ac5f16c4b1754af8b3652bab1ac6a70d3e0cd2313c6270d5558ce1ae8a10ac63078c1b8562fab0e164c91081dd01e554162d09504ac5b12d426e55e38d9218c2a7fd5e329fd36ee93c8dbaab6b0f44ada562ba16e07540ed81bc8443179c1108606a4170374905562983a23f42b13d52b0b8d580e02193e6aa3f1b2ca8f55ff9e1a356c12a8f48a8bb08ac8a34807900e511a6ddd45d1b7548360e081bd028657fa827c2f3251d36ee6dd854b2c06413c6dd94f91b7653eca80910110b61eecafb8bf29f5b0ca43554f4b8ce6583c3434f1d9f5a33826ddcdbb2c063c740a681bf038207447a596031e3a053490685e32c520f2cb135629ac4a146c30584ed1fd1589e0a69625038248341e895b51fd257747d090c508c158961de84eb0a35588e7e5868b0df158863378658ac2b1a5437c4e098d8e3822affc09b006957c637b94f790f23d463dd95f69b7736ec4d085e31ea21812a2ec5e30cde19647cecfdf2aed3d462f196031ea257c47ce91c328a23bfa7cec5e31e3a027c2b586071fd2050c0df9399026a04b42a04f519ea20f541c595dd28293d4611594149e9f16842d18c649e073e747c34ef9a8ba09f26d6cdad1e9e36e41448ef89df7035c07094f69b83027caff4dbb8bc6580c78e926110a21fdc30386052bba0e2c6dd8143037e4e6409a812d0ad615026ddc5e30c0a0e74303809f24920e2c22d96151fd136be6d78f511b820a147814daf9b5e0a041448dba9b5f36bc1418efaac3f0d7c1ae8b4aac3b0d741a2561baa064d1ab0cc5a116e1585e2d085d6ac2b263c0ab82331325584e2d085a31849))) (q (ReplayFast.packedGroup 6 0xb40f780990056008c04d81b9117e48342db91b501c6027445848bf8dde3bea42ec0a50d820384014885d25fa1594273915311c2059a442c099013a0a9242ec01b0052054446b80d7010e03840f680a501c60264015809b11b623840b3824906d6230c1748f0110ba231c4428645193e22fa470c6c105e60cf43ef83350a5a402a461d19d01c60384015824911b6006c014815111ae035c04381ed014a027c04c809b0a4214942ca885d110a344464f85bd1185236e00d88d701ae021c07081ed210e038c01582490052006c0a8885d110a32b246bc3f1014922c618082a505d21a22442c25d1109217607180e106d6026404d88e11162217497748bb850a0a0c6f748b38d461a9c31644818152120242ec35d10b91c2e2068cae814b029465290870e16236c3858cbb117622c446b88e101c603841ad836b1166233418092f0919b038406b81e69167038c070836b0e16238446b835b01ae026404e88b29177235c47080e301c2035c04c809d2b0a0c041b588db06b622ce8ec893311a52216014801b02a2038406b81e70132328407180e106d64b9445d88b7116622141ad8e3102d237ca385c0e301c20dcc132802301ca035c989809f0052006c015809b25ca1c2c2dd886d25fa23344918fc712f6164c37e85b103da463c0a888c70c8a24ac49f8d9b117d248e49a89812b62255a466c86d25fa4b9407180e106e6008c07280d72626027c014801b0136183c31f89230b261bbc2d881ed231e24ac49f88cd02a2366a491c4ef10d91c2e04f809b0e16165435287e08e17008c07080e501ae038c989825d197e0dcc04f809d01361c2c72e8f131e2215c44a7897506b624c2385c02301c2039406b80e32626097465f92e501360dcc70c8063013e026404789231cca398c6c58e610956103407b82b50e165a12491c0e301c20dcc12e802301ca035c989809f12463cdc79a8571081a417c4ca4cbf81c603841b9809d01363c5479d89231ccd32ee37e931d0db932a612e826504c63baa652cca511f5329e04c809d0545329604e91c313a218e4b1089d69947339c30a8cdc994339246ed81951b3132767228de4993733cc64d8ca10502329264dc283050a33d2052d1c3014925ee07185e10d8218c4a1293ea919b22c4466863f117d24ce04c809d1b59231e04c809b037224cc4638d9b12a50dd66b385f51ae502968f28375014a25ec84389d692f70dd405293d50c2a25ec31c908711f525ee07180e10056254c1b8897b06ba092c6844375814a4f541ba86151936027c04e865a993724d435e8667130257c44ab437581c600ac12880e1013a026c6818ccd06ea3424491c341127621761af89228fc3027c04e865c814b02943efc0e301c20dc20bfc51107b102969ea8069013e0264047809d013634748b492e5194e327470c885d1976326c65f8cc7198615c4257838708a20ad42b883410fc21f7c3f1878921761cdc9b1817f014a00441374c9d994e039401680e101ae027c04c801b013a026c43692fd193a32a46518d1923121bbc2d7918f09ba0f6cb938d1a99530d0404d809f10da039407080d7231216c40f48cca993b21b497e80e5005a038406b809f0036026c8c486ef0b5e463c26e83db195624fa436c0e529e521768b493a7194e217407080d727352176307809f005a006c04e809b095e217466b8d1906820ad443683e907ce0e0c1fc8d4528aa0f62436c09b013e335c04e8d19013232a43e490d10eae44940bd886d19f921763078099013621743e48757199e334464e8341023e4d8a667c85d0f9a407404e809b199e047c9b083651a2d3346307885d21aa12bc0e58069011e026c15a972521ae03e407d8cd119b24c5433e93de994f183c04f809b1a72335465397251a7d329e04f8d390132329c072802d01c2035c00d809b2312171c37785af25fa463c26e83db1a765c9e655846913195c962b892d4a2d31b044544d1d92ba038406b81ef13120d746714d17813a026c6678d1d10ba45a49b14cf3994633cc1448d16a7ab038406b93d4ae4713bc2ca489d8b660f2c44e925eae4316942d08aa4ae3f1694558571d8b422b4ab8dc5a50b422b42b8cc5990b4a2a9a7edc5a51fb5470e04e809f23855c5e1528107018157c61ae95f0ae2b0d5c2d28832ae27046c0ad482f8e2620ba3ffc7c70ffd5c46a5c83e68fdb1fb4b42570f8e2e01e2b86c7ed00fd5c2e3e387beae13123c70d5707839644dab82c5db25ed5c0e08882a6aca303fcb2857018d7240faa17d42f18f53136a178c4cadff157452b567f808e59fab7ec6c906755bee35e836506a221bab7cc5e90cb154e635f9538adef181430382fd00ba088c35590cf09ee00d2a97d52f1ba61a0a71ecf2f1c7a0c347b35485869a0d6c7df837704da5212b7ac0b1054d5bce1a68feaade3112c913557daafa55d29f6c05b2b45390672093ed0b1946be00f91aeaddf0d4c1bb566985ea0c0ab25c5b307961452b1fd63f00694bb6263964a9e3f0d9435c8ef58c7a349497691009a4b08dcb344cff9dea349467f4ef59dea096412a8f049deb3bd412f8f1eaddb03f413282e2a7cb16f49f256978b6a5a5ab1cc04b2c715bae02d8514add30d941768342adcf4c0c8239008ac4317a4b1056d5adaa3672b72c5b50a3550862739420adc719bc91344579ec21854790439b88ae0e6ab70c10f1081) (q (ReplayFast.packedGroup 6 0x21b434189910cde19cc33385d5198648d429285290a3e1b7447a88a905fa0c048ca86ab0bc632a4116805d197604ec5348a6d2656299a65dcdeb1bc2378c6ed8de51bae32b420c830d0c2a2f124bac663106523d60f188f48afb008c37e86c310da1a0c4c886730db632ec4ba80db0afa23d645483728afb1bf4378802309721b0c36d886d0d06264465d897501b6171c2be8933054e23d265dd195130125d60118f5b00461bf437885af10da1a0ca048933054e121447a4933821212447ad48f580461bf436186db198621b434189910cde199c4ca85290a3e152c26485bb126632ea436c5d50046330c91a86fd0d861b6c37885250a52147c36e854b0b2e12e426485bb11ea19f408a894f1eb6118c248848d0b5e12148f1886d0b8e5b8c32b865b23aa03b40ee824f0d4e0cec95c8307027225d46628cc9198e33544fe96e7168133266678ccb19920d541a688d70c8a2aa2667cccf1e7e34549708ef6999f095c12e8d00998b33147748ccf1d0d33166628e5b1b56065c534497585aa25d46638cd119aa3ba474d86171db1335665192e11da218447644cd195fe4e8c58e4cc79cfa39e473f8e81070a12a47448e8705765aaa4bac2d512ea331c6678e8719923344309825d178a2f741d28cfa99a33bbc7798ef107fe2662667cccb199b3a6c12a8cee9997098c12b8d091a16343415e9364999333247778ef30c225b72664c61304ba5b7467c4cc7998a32fe65f8e7904ba336a662ce29273a3a6a65fc26304ae33724bac975197d175601189950dfa1bc43618cc3133a1b6c2a58597099216ec4548cc50b721214b7185cf10223f2c2ea8bb32b32414a662c6fd00461b0c36d8995115212e43788cc3133a152c26485bb0b5e15f426e96e3022a1a0c33385970b9e20447e585d52b321bea661c4b92d4654fcb1345d58baa204440d8fcb0f7650ac1bf8bd505aa1aec93e8682997f16842e788111f961bec37a86bb2db932ee65f9465197532fe2d085a514e532ee37a86bb0d7a2bfa654c9fd13e227bc35d95f0994b171c97480f293231bf436d86dd0ce619bc28f824e930333fc4c88ca9130233fc4c88ca919e93286125833a9897043cb26499f89fa0ff4520499986be573a4cac6fd13271b0c2b286da932333fc130826304ae34124c0c25b19e10a4e331829292af583c491c6730d05008e37e80232319235e1aa834d154119c632f8b7a8047152c49185bb0d86159401186fd0d0219bc3338c4b20c21bd435d86bd11522f12011c56511ae478c2a589230dfa1a0433786670b761b3481b95050ce2008c4cf89911332263435d83a70cbe1bd494488728ce3248c2b288d7206e171437e86890d861a0433882d50b7623d48ae88a912ad25d6a2f85d092af199cb51897512ae25ee1a98355150525d6a828c1b16da30645d78be3155a1ac433196fa92af54149d18bbf169e2bd45de86b12a5124ceb2c86ab05f2573246bc6fd0d021a241ce854b124619bc33382d50b7624cc2b288d712ae1bd246bc6bb189e315411987fd1842235c5fc495790ee205c62585d0926749ac4bd86fd11ea14342d783d30d86178cb7b86dc92471bf4344897512ae1bf4340866f132624cc4c081e31942329420684051a761a24898899512ea07744918cd8995f0d745d549238aca248c687861505720c349b0874b0e9a426c3e8935b0482346c00a865307d212a46a949818dfa1a04337899312663294202840d0d1226544ba897b0ce244c447a856501e6248c0838d0f0c2a1b0c36e89810b8e01742b6941525aa0f4c22d8d52994332bc37e89931266328420684051989328665786fd132624cc6508407199132be37e8689132624cc2948994994b23d437e86810ce244c43448993126626544ba897b257a32842038cee994323d437e86810ce244c43448993126626544ba897b257a3b7a4bac6fd132624cc4ba8cab193e3e6c2008d56993f101c1fd8d4a932b210c086808700a2265420483ff080a3e624cac9951f360ff47d8499587f6100c7cf49938a4a14dc36d4933926623d437e86810ce244c4344897510863544657897b257a3b624c0c9810bc65bdc878498187a60f641c58f950b8d25ee00d802d238615941ec49758dfa253c34449338dfa1a244a7893292af0434046494f821a022a499c8f50dfa1a0433891310d12165495e893319cd24d692483d2926723d437e86810ce244c43448595257a107c7694931891215f4b634923a5be50544918251003e00cc1ec49238d8a1b741259419003e472247ac6c3131616ec038806d02ae16f42a484ef1325238627394ce91b71ab47f548d78f764472463cfc3207a3efa2cad1c3013a58842ca48c3a79e1f22458cda91bd121762d983cb2c8d165647a8022814b3d44376402381c2035c052885d116227242ca802303d216c49744023915a4bf44e08551118e4bf40118099005a00a400d802b11860542463c099013606e46f4813b11a1165604f809b0a4214942ca48c38b624832458c85d116223444ae8599115a038406b8099013626240f78efb069a06e42da85b7027227044d986b126061fec43189150cbe4c82458c56d10ba039407080d70136064c0f485c70b7a22c472c48bf813e027404d85950d4a1972458c17912b92176052802d0052006c015885d20be4dca42ec6c110ba22fc36e88d7014a035c42e801b01c2) (ReplayFast.packedGroup 6 0x3584076829f04920c2c3048c991aca07440eb81d51ac64a5c6be8d7123b25a0214fc0db003e400464c8d651cc607f46b3803b040a35ac04a9199038635940e881d51ac635c41a082b5053e19f46bf8d79083e03fc2529144853f35ac6b38d6d053e0a0457051d98e8a1d3486887d123b207cc0fe82051ace35ac137827f050240ec6b651d98496594c3078d751afe12bc20683e6a35335b495c8d6aa33318246bf8c9901da098c1328d671ada4b5c6b2903b052e58828c8c1d71ac94606955917783a635928b6c4b1096635d42928d7ca2d335940ea8d7103ae36fa103c0ed040e09228a8d6b7012a35aa899c67d1ad9400e18582489e7f018c15d861310ce2064003970e907f01c42ca80f325320aa416682c31ad635a46b681f922a208ec3bc883f23893bae07f91449c5b400464c4835a13e35b2380c7f30e9918260248d64887f04448bf437589420e1422740499c5a1c046ba82571afe165403580491af610fc6bc8fef1ae60e0c6b791772006007c00e918106ea1824ade8eeb1b01182612391710a8d0dd6801801f1afe1c046ba8e2d009235ec21f8d791fde45dc1ba82572d6e4e241268609106938b63808d7504ae45a46b88d7f0b2a01ac8bb8d6704c238b46b68d79058219f48b88d019b7e3602380cd7f04ae01ac08587011afa075c2ca84c301e60b3c8ac808b08661a12380cd010e013bce3798d809a03095c10396528e03360412b91690de635c212bcd691afe042c3808d811a0235b4815808b2002359c1fc805104ae3bca680cd011aea35fc12d810b011645dc1fc842f1ace3bce1ba96b08e0335a46bf810b0e0235b46808d752266022c8bb842f06ea183441a4d019afe096c0248d7b087e35e47f78d730706102430a82ad22ee359c0fa91a8809335fc0859195011645dc6bc84351ace01246ba47019ad23bcc185806b1afe1654162810b207619f413f8d790e0235d4262913325823cfc8bf8d6b1ae207446b081f91a013bce0358d7f0b2a0b148b68d61207619f413f8d790e0235d4262913325823cfc6b58d7103a207e41868d019a02358a024c049087e3bca8b4cd6f059a0c7c9c39002a2671314085806b013a4d141658d7101e645fc15c81d11ac2358c18693610e96426c89981f50472095c6bf51518b2a18543098d7523323602899d1771acd44560e58065061a3b5c86b90e90ee600441204ed78016003476b50bd85520b041618d691ae207e418682410e924d8284fc1111ac941ce3e38ee91faa3eec6ba860f20c30f9c81ec40d1afd402e0f192669ed335bc85e8d669eb312d47b44f3f80d604340794f3b812a0ad486b4f37a19e4a4278ac3fb1ae601441fc80889e2718546bf4ef1821648bc64c8ef704be00ec788420783fa081c18348359ad6359c6b6829f05020984576404987063bdc25183e10bea01241c187c90f824eec41a8d769c5b098c1308c990e0235b241ac7d10e421f3c41a8ef71e2232647168701098235b4778864a9e2303fc03e4ef18c22360430a8d69059e01bc3e8872121aa16542518069020248a47788c99021603cc0e181d521ae0abc6b84701887e35ec7ff8d732056359c0248e2d07063bdc2518069221e07440e98d631ac2024c08f83e10f921f0438093bb03ee3c266bb86531ad538b621f8d7b1ffe35cc1c18ef71b0238b4308927f1ada1f3c815883506ea192436695a2887f042c1ef84c90a963c2421f808a9e1301448014ef7880e100c1fd8c991de735ec7ff8d729de3025c6bb80951ad638b43298d809ddf0c946b74eeb8c2235cc1ba83ff24fe52a4325478b856e1e2a774c31f1add3b46217808c9d1302549fe4e8184b635fa73ec617096243543b983e3002a33a2733c10105760964203937c9ccb3594731c1d71af9396e8b88d64998f184c72d8cc69cc348bc6b24e5b8006003484f4e599ac24aac8a84e499c5a35fa722c25f1acd38c66b391771ac938b61588611080a128cb884e199aca46440968d63038e0db46b84df3823246426f7cd7f04ae40ac6b34de98a7236fe3798d7c9b53185c1c184b107d105ee9b0913302f5366e05881c09b1753e42ac95ba93cb27942a789e89b0f0c0c8358d8380b20542506ca0d1aa7198c5264d458cbe281a69fc551181534e62a78c309a3b099412f8f0c9a3750ec61f4d1998620d746034d179a2e2edc1b28bea9a2f0d7c1ae8ba8995f5b741af8cae8a5714ac29086aa9a2b587c5a6836516b93446298853720ed343e7588d0d99c205b470f4d0ba4c6342c1ae835f2b3d342e2a795989a0b05b40b78dd69a0707ac0c781e49a0309bc839936099ff33fc14282811b0d33fe6c182831c5933f65b8854f16f133ee504969a99f314f43554cf7aa0649ca67ac16519e71b2c2a14cf18b62579a66cc5b70929335eb6a8dde99ab0d0413a4cd1870649fa667c05d07b5332e07b92e68fdf13449e787ee999311948a34cc7857609748af4cc58a9e2c8a661d11509a132ee3608ca98cde5a624c8c7cb27b624ce00983e091eb21b47848f2f04aa34d2436c86d04ba095c67b486d9dda098c68346db9ba65adcb10451faaf23d62011c6fd00461b0c36d8cc3246a21b434189910a3e46542be48a983ba15fc0c645d5ac66284a2becdbf272e33ba28fc6fd00461b0c36d86f10afa24cc43686830a3e1b742ea82a30ca246ea2eac6fd00461b0c36d857d2ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x35a474091fc84df02548bb80671ac2072c032826d02ee1c1406a901d25b2203c017826f1b0233a4307866c99d3019c6b081cb22ee1e0e08c802f21d21dc6185824c84df0b3c314826e8e0b019c017870525461d7617d95e88e0b36042598d7d0cb21a9c816453d993211469148d7e84df0944185936082631d743d687890eb21dcc0fc830d04de08e416d919e80cf45dc08c812d025e04c46b1809308a237a429e8d81058a0b4416582cf1ada35c46b58d6923b20d0403387051aea14e46be8cf91aee4d8c25590ae8e0b114429e8d81059e35a438282cb1ad607e48bb801d01ba0b146b687711e2608ea3b8c2591c591c16228853d1b020b3c6b4812d1ac60b446b882cb1ad60d040fc91770f0514f622887051ada0afc1608d6b1ad214f43b88ce90c1e42fc6f78869193133a629e877108a21c146b682c11ad2019c0968d63058635c415f8d6b068207e46f4809322ee46043978dbf1aea185c6748def193201d45164dbf88a21c146b6812d058635c4097902d1b7d14f60968d6308a21c146b682c31ae20afc6b58341058235a40fc91770a791c16098812f005e38646b487051aea18ac0b1824c8e0b38646b491d91fc232648f28d6f025a358c097813122ee00bc1928705049947961328d7e9fc3114406e91e69c333a048ec8e191afa12cc8f291989c63476430b8fe11c6147966f48067025a358c049917721ae435439a909b23ca35d430b8ce9002a0fa28f2cde9198e35fc296915f884235ea663ccc71afd38668c091d9233237a4033812d1ac6024c8bb90d70a7235d470c8e7c9bd3114407880dd025a358c8bb80250052032406881c9038e35f46b28d71201e012496082cd1b0232646b68d6904b237a46ba937d1c33102c2948d7a9bd301e441f8d7e88a311448af8d708f071dc429ed0d104e911466f48451207a04b46b18e191ad204bc098922d00ce14ec35586510f0511466f4903d025a358c0499177038e38646b48067025e04c491687370fc6479485d81191afa49f46bb857126c60d046b586510d5611441c3853d1ae949f66b180670ca61e0e3c18d6aa45b48b46be84af095635d46bb8cf98c9e33e2916c5391aea48b42548d76a45b193c29d86aaa3cb37a481e812d1ac6071c70c8d6900ce024c8bb8025005201e406a849f01e647946be922d094614e46ba522d9bd204b46b181c7012645dc70c8d6900ce40f406a8029004a01e424f920d9cc203ca8f2c4a51cc140f6012802900f203d43c080f3097635e26f4c025005201e46c08de901ea1e040798d79097236fa6f4cd81025a358c0e38e191ad2019c04991772302435c86a8de91aea36a49688d7307f2582481e8c98a30304bc09684b3096235f48168d749c333bbc8c0462b8c4618ac35547058c4e3604258860f012635fc2068e190e0946a6017824aa32300bc951864f2b4d45de8bb91911cc60bec15e82b51b0235ac32895d0a32345dc1549181805e092278ac4071e2a3262313c6210c4d45de6b48079057235c415990b71ad545a632886aaa2bf42546b75139a13e03ca899c4a7096212b46bc8d751aee027c42650f384b259e27d6c2fb02623eb279fc07906d5399616290f290cf4f6c1f0429f821e022a103d09b26b501e603c8c99040e0fe44334079840e01e46bc8257883e35fa103c0791af2081c2528e64840f359403c8d790f020a7c1038d690386095c0e881d51932358c6b880930572457c434c25d1afd1e0607f9198853f466430788691aea01e46bc82071ad2019c0e180ef053e1e041fb847d071235dc04b92ad0e590a7e103829f1ad11e061038d691e7e35ec8c08d7f04ba483400187809e7f21a46ba82071ad2070c2168d7f1ae60974663803d1b024514784c095012e3c2266ac3fb239d21a643491771ac121a66b280791af2128c1038d6904ae07440ea8c991ac635c407f885e80f301e48cc486781b6022a03ccd7f00f203f46b691690cfa360211fc30d04ba18542068869002a434a03cc23f040e35a412e81c300f235d430a840d2d5e0a7e15c91e480f3081c6b4825d232235f411f81c319aa35dc04b807923020a7c6b8922d0ee6219c2968d6090cf0ae41868239002243a203cccd51aee025c1038d6904ba46446be823f03863cfc6c09133219a44e403c8d731ace001c7fa860f10ce4dfc15991a8a267081c6b4806703861c5c89992caa4cf0d34b6c520d840e35a412e91911afa108404087170e361d0c9168d7103be076c6b08d63252e5a0a66ac2071ad2097411f81c319aa0fe4218842b1ae600f46638d810f0244ce15691328f0346041038d6900ce070c84780931ac607640ed8780998f097415d8cc699ab0e441038d6904ba03bc23e90210c1e48346b9803d083201f438b90b3217e35ac2f486530c5d08fe1038d6904ba46446be84ab1aee08fc1fc841924cd08fe66a8d81019646446be84af1aea08fc38b84ab1aee020403e9181007a10c4933cd73241b120ca954cd58196034c1038d69038612cc8b68d7d03c2078c3c0ce591ae108fe85980d3040e35a43c0860f217e08fc6b58cd51ac20c348f2c29f1ae133560f08d7d0956194c6bb47818f020a7c6b88e650196034c1038d69038612ac6bb847d086239640ec8d630ca635ac0fc8cd4a3b303f48cccd650092326214fc1d51ac9081e14f8eef040d398e7748d70853f0a7c8b48d80853f) (ReplayFast.packedGroup 6 0xc2c1b5415ba33247640338d61039a05546ba917704b23c4c91b96ad07d104c609882e31b0200940148079058a40f489c82e31b02019c6b081c5012605546ba806522ee127c26084bb0e6e35dc6bc87d1070e3c541f0413180ce35840ad8d6904de0c346b8830b1ada04c479f426f9ada04c40aa8d75004a00a403c82751ada47640338d61038a024c8bb811921d104c68ec82e31b02056c6b480671ac207140aa8d7522ee046403c82d1059635c46b58341026209bc0c084af0ada43c46be42e382b635a40338d61038a024c0aa8d7522ee185c25884ad0eba35b48ec8e310e6a326418682e31ae11d7625681551aea056c6b4861700ce358415f90bd1ad512b60aa8d7502b635a430b80671ac201e4256875d059e0dae186836b1ae11d760338d6102b635a439a830d1ae212b479f473582aa35d425880671ac207148bb809300ca1cdc3e887352136056c6b486170232430443282411d0200540fa8d6d07c6359c1fc80771ff63262256c1551aea12c40ad8d690c2e019c6b081c5012645dc08c830b21d20b3e0aa8d7500ce358408c8025005201e407a878101e635e425c84b51afa41bc6bb415b805e056c16791d9269635b2167c17702b60b3c25682c7059a35ac1378d70895b056c8d442cf82aa35d4033802f09623604167875d04a109be0338d610126071408c917700ca1cbc3ab91db032607ac6b2415b82ee05546ba8067004a00a403c815b059e09bc13ac49f09464832137c06702aa05dc0ad82cf207a35840e2809300ca45dc06a901d04ea4d820add63b116618b4352813682ab182464c84ad0c1e056c18580671ac245dc012802904de35a41868d710eea03240e681c502aa35f46b28d63098648e49608d6b1ada07e412c823b21661c5c040852522be35fa3bac0671ac2056c1378d69061a35c43048c990eea12b4307830b22ee01e41b582e385860b246b68d6b23b20964744426f8c1232643ba815b0616019c6b08065005e442cb5b82491afe35b46b582cd23b209946b881cb04de4b641ad879705c51dd68cc815b0616019c6b0802f00f21eb43ba92ab22da36049518d69061a430c6b847ad893e056c1858029005e01e43d680dd1afe099412e8d6d22b235a23d6c24910d11dd63d680cb01a212b430780671ac245dc08c808102b240743ba8d690c5236046bf916d22bd20fea148d708f5b046406880671ac21c5c3a181588b9b019c6b08025005201e441f44ad80ce358408c8031198e0fdc2568d79086210cc64c92ab0b9a03440658159214233e22e6c031198e0fdc2568d79086632642158d73007a10c403392ab1afe0fe46b08119004a00a403c85cd1afa07340ac87ad203a03d407e871d01e635b403f82c104ba35a22e6c4ad1af2331c0ad80671ac2009401480790b9a35b441fd1d5022a35c48ac830d1ad117360188cc707ee12b46bc8433193235fc0338d61004a00a403c91d904ca1eb40e58d651ae248bc807883f1b0112b60188cc707ee056c18580671ac245dc01280291b7e35f4292860919324aac25680d1039635946b892c11ada402c6b58c991af61e041fc8c871afe5b44132871f0e421e5c3f996ed05be134433185cd234112b60188cc71b7e35f429280670c123264955878107ee0fe46b09177023205643d6929b203a35dc38e84ad010221a64348d689b7f1e040338d61039a12943d6c031198e0fdc0ad830b00ce358403c8dbf1ad20c343d68d71218636026dfc02f0499331e0ad830b00ce358401780f101be09446b4830d1ae243846b247ad87f218246638c9882b7056c2618d7d00ce358424f81cd096e35e43c0811922ee12f46bb809721d1056e0ad87059af20da603c90e51ac9056e018870507ee183c03391770f021eb46be85251af6182464c8dbf02b64aac20e8d6d0e9640741b4909b0e3a35a403d8007048136fe3d68d7d0a4a35ec033815b203a4aac20e871d1a011eb63c080310e0a0fdc30784f300ce35848bb8119039a129487480931dae358c6b481330c551c1603383f90e0a407438e860919321eb46b483691ada3404955842d08a311446b94d01a3b25b446bf4cf9886210ac9558d7f219a35ca256c4a7232236021b4c02f00f212b416083688f5b182464c8705203a1c743a5909b07f245dc67487ad1ada032c25647ad87f245dc43487ad00f933a612c90f30f5b001c11c470580ce358438281cd1afa35940248c9902b7019c6b081190a4a4aac0ad470580ce358408c815e895b019c6b0806522ee046401884ad058a0b0416182bf1b0235a46b88d6b0396025438290d70f0235e43d684311afe184c9ad909b08661d2c64c92ab24311eb61fb860f26aa1dc63a4935a895b00940148079227109be014807904de35b467c8d69095a427c8ac4369a2663604314824a84eb00bc801426f80ce35840e5809500ca45dc08c826f1ac60da46bb82751ad20c3438290d7094212ac6b28d791afa48d40c28ff284eb09d4256c4c3098a340213ac26f1ac604cc09a862b06d235dc04a8031005e0fdc67483f9095a09d46c0830b25450da61378d63026a04cc018802f097a33e46b4862b07ee0fe43b8827580ce35840e5917702324d543a2874b203a43443d6871d06d235940248c9904ea09cc00382db00f933e60338d61039645dc08c81f9061a1c143c282748e0b1d1c0af426f80ce0d64136817704de)) (q (ReplayFast.packedGroup 6 0x1e62ea835f06ca2882024c04d23e9004625280fb08d215c40be875f21761f8c394844d001202b2006c00d1ea60a14782400d85120a0c77e400b8dde0702001cd6500060b8c0888d6d055e35c41558d6b056236041568d6901a6182464c800b20e61c5a005c2e3022235b40058d7500060abc6b882ad1ad23bc47b4400b80060abc6b882ab1ad60ac46c082ad1ad23ba47ea4003840e0b8c07a86091932000c0068d750092002c6b2922f094a129c0088d7d1b0235a4292815b107d002e1378d6d0c12326412c8d6904de35b400186091932002c722404985c6427c001830b009235a438284a51afa00346ba80d1040e358417180f50c1232646b6825921461494955404985c63984008c00d1aea182464c84a5094e35f46c0862902b9003617184a31cc1002e0fe82e301ba182464c824b001647946b6400b85c6037403c8115226635e46c084a30c5235d2001c00305c6037403c837080070b8c41a80030c123264005825f04b208ec6b381fd1ad1002e17180f50c12326403182071ac235c40e5800b21ae1dcc3a3800d1ad20c3411c801126a9003600186091932003401d8d6703fa0b8c06e8248801b000c1038d611ae2072c3048c9900c60b8c07a800b10321c5c06e8d65245e509403e8d668017000c6b882071ac20b8c06e80d90092025404b800d1ad635dc0058d6703fe5a3c6b9823b040a1c5c8598239284a35a211cc30d047108ee17180dd0c12326412c82491ad10816171860919320fa4730400b8006081c6b08d710c12326412f800b1ad20c3446a400ba2a2000e6b882e3047635a41b483e51ae6398402480951ad6081404b8d7705c60364b478d670016000c18582071ac209bc6b6807d0e2e1d0c9aa407d8c12326412f82e301ea095c03e43e585c620d41b480951ad60b8c07a860919320f9438f87971afe099416f827f1fbd0f96304853c86d3081c6b081cb05c603d43048c9900c6206438b870504de0da42288d6c86d3081c6b081cb0c12326417180f501b2035c024826f1ada35bc18d8327063a359c01d825f04ae451218ec1fd1e6d08ee103822f0d960bcc19d420785c6427c1038d750a7235f42968d7b06d2172c6bc42079ada12b46b482ad0c12326412c82070e2e1f1c859831d1e2608ec00a83e4863b081c38b84ad1ad2182464c840b1af63c4c294849f1af9081e024807902ce182464c8d6d095a35a412c82e301ea036406b804906161b2c2e68d7d0a6614a46bd840b040e01f46b3803d063a404c79b8d728b9b0ab43048c9904b20b8c2578d65245e3bdc1648ce9001248143bc44ad809201e47778166893f12bc3e382e30c1232641f384071cc10fa601e84131e210c76024807902ce0c746b7436b80c646aa197c2fd1e6d0b8e03c81ef1ac90b3e15f93928593101c7884275a0ee092a137c079221e3592128c0512001057603c84c302ba0b0484f934c82bb14946bd841d1ada14e46888d612556340438b8743049a092c18582cd02ba072c6b84207807603d403e8d6504be04446b6415b9ac2072c72c41558bc6182a098c41913e5019e08a8e64809305546ba81311ac6012425784a91afa4e646bb4049804a00a403c815b1afa019c1038d81098e03cc7308d6502aa35d41288d691dee00a401282071b02056c6be92ed1ada09bc0248c991e26504a137c2071b0209446b4815b1afa00940148d6500924bb464c82591ad9081e6b2806702b635f401281311ac6081c6b691851af209446b4917702aa35d430b8ef729724b42103c1551aea09446b4815b1afa019c01280291aca01248b88c991cce35e2033c2511ad205546ba80671ac245dc137820704ea360430b91151ae20b0c1648d6d1ad63a0472490bf1af21de43e892d31b5235dc7f68d72840f03c41288d6902b635f40aa8d7500ce358408c80c90f0247646bc8d6d0b9a0b1415f815f1b0235ac3a58617040d09d61288d6900ce35848bb811905a20b2c6b88d6b03960c348b5426f84a235a40ad8d7d0262358c0338d6122ee04642c48d77012e09bc13a8d8105a235c40e5914c84eb04c46b1815b1afa16246bb856d04a235a40aa8d750c2e4b52137c0f102b635f40338d61023203243c091d91af235b42e6815f0e8a1f6c13742519aca012464c82750c1e019c6b0806504a20b046b691d922ee0b1c6b58095059a35c40e590d721aa05548308d7484eb09441638d6b012a45dc1608d6d23b2019c6b082cd1ae2072c3c1426f8262358c0aa8d750ada16244308d7684a309440aa8d7500ce358408c802f0c12326420391a90c1e0f9c3e6901d04920c2c9aa8e6284a3056c6be80250052396c6bc415b805e056c6b4826f059a400c0ad8d6904de0b340338d61039a05546ba81311ac604d40999177023200bcb40874d0fa209d48748095012e003c6b58d7707d2183c1288655065e1aaa13ac02f059d09be0ad8d69005e09bc13a91d91ada0b04167c2cf0c1e092a13acd710232019c6b0826f039a45dc8748f091de509be0ad8d690616019c0aa85bb0262358c09a802f196a09320adc0671ac2056c18682e31ae1056e0ad8d6d02aa35d41378d810c2e09d40338d61039a45dc08c82cf1dae43a2171c15b1ada05546ba826f1b02185c13a8079229109d60338d6102320afc1618d6b1ae20c343b8968084df056c6b680671ac207348bb811900f20b1481e8f0921d2) (q (ReplayFast.packedGroup 6 0x446273dce7b06f147a61ad91e92b01063e0c7818d289604d401880ef07ee15221a2c7a7100a0d1434d8fd2a59707740c647a586b61e92964c55b29bd4afe5db865f17614aeea8180350be24d2295ac01b2d9d4ac635b863d0da14ab61ae929a8e23190438891baa55716f485f476f81f61dba2bac5bd0ae94a8e2608460a46f203440587ab10ee48da55ec5570abe2af294dc3792533444488042298452181294bc2770cb54a4635386a524fb058c09b527ba4fa49ea93fc26d2c4149f63218647183d49eea6c8b1aa4e357e49e84229a4b208a4306526580e2111c4af457582f2167c2ba4cf781c6540c67b505986be41628b7d16f216b0d749324cf78d9642d467b526586ca2a423b7c46909421dba928c5a52279493e09b93d6a4830d7491bd615220948d62d28aa2a45f1694555522d86b65b0290cd1fd06ba5c82906cdeb240f598c71452058d4e3bc277ec4ef1df947f62d0971e9dfb3bf42c651f582ee43da8f3cc1320c230f28f2d6bd0a35476e15c82b51e1d476623b81a49dfb13bc77e879086330c641b650bf86ba1c523a4d6c1068642cc3a490be9b5336a42c951cd86ca414a801c65f200546ee2d094b4993f101464f51ab81fa5b428d4c1d703dd467e253968ca3331694920519184b24b228c2c4a92791430621890c0a30311941ba50a1883e428266ac4a319a91f8e36387e2a0af0a6c82b517783a643928b8c5b32ab945b607b96c4a2d700dcb6d515f82d65a228acc56324e145462d692509acf06c46b3514d887a312a6b4c1a71ad136360488d8c832307640c8514982125c2289cc02d256944ce17994fc8d1b1664346511580d2481a709c4c71c2544363759460a2170d4ca6950498b424122882c34d2c3943ce2cd9104a1d70be4a7150e18dfa525a861c64128d50e4e1c483930a35430625b8870898b195c32e84c5284d42f60828e1aa17310ac8da488f820a223a82ec05920b942ce0e296caa15f0a0cb6650a380ae0e2c24583d6a14300ec1318f10a13f076c94c4cd187fe334283cc6a1282133b66768f72a0ef0e2485c5073a21a1802837c55d287e41d2235c863295e202c2358572a0c357dc8888e40a097173c2b984c90896336281ec6b7208515a62b486a1248940b63d083109a4b1afc692475382761d4a811c5b5284140562a893bea017091410750038b4e52b23c0c6b10f013ff61f886c709ce14fa7f9c6ad28613f862ed95389c070f4c7014fd98d5e18dc2ed865f202a5b5a7eac3cb267d3da631f82371e853d4ea15939f2d3d3d4627494c523593cfe36385449e2b1d6c0b34f13ac5e11740798f098b8a33c214ac357015216ac7ec82949e0b198cb8a4dc38bc636ec6c2c3c10c0905fe02d817e99ff370c67f8d849dfb487c2a04ef78bc2533a779c545024a55d2778c335066e0b3413a4eef8dfa4c5a774c59724d53b0e19e91f682ab1aa427584ed1fd2055428583069d13176c64c4e858b7a41d2740c2f32bad39ee82583109ccf0d945b54e6589de3732731c82b2a71398625184d08e57010c1d5872b0159396e8c78a229cb3176434893090cb1392613786a52d4d39169308f5110b539062ae926082bb05743174e338c4a1972718c2f30d5538b62d390de9c57168ca6d4e278cf61bc270cc4e908b6390428d4dfd99e64cd40b192b08aeb41b443987a7100a15d41a24def9bde2a041a68a7e9bdf0d4c1a78a9e9bd30d5c1a88b6a9bb301c4ae043dd8d620f726d4c189031e07742c64d7d9afa36a45984dc3814233fc71582891c6536fe00f802f02a136f606e8ffc9b6300bc0199509079e0f626d4d2db1afa0e845934d818292050c9eb4d7f80b647226bed3f725b535ee08280c49af31f2438c83e1019601ea1d7c2630bea01fc9c583ae9aef12d4230446b88ca11ac811473b823a1cea6bac2c90946389a6b9c05900aa06fa095c12b28b520be692882f2a7135c6179904f2abd35be37e90789adb49643024d6b80a6520a6b4c12703a2062a6b3c1051acb014c0604d63a3761b726b0c4f709ea3fa26aed5c70d5526f62de89bc9ab3198c32f8b929a2331ac3318b9699bf00cc13e82cb26e9336e2f8826e84ab336c6888cdf04aa3a2a688c25f04a6337266dce7b19b6096473c4d01805e00741164cf9809e0222674c3511bb9333674285f51d99331e2d9926a997f32fc6668e8699835b8cb108ff9270532d633991cc9963571c1834c99874e37ea643c3cd139521a6377849c90cb0894430c149060d20fe179830324e608940b18034906b1a4c2d492648fd71b540b8875110b11f8e2f583f30c591f6e17996a48f5b2fa41a88ab28f070d541a68aa68f0316a409d92648eeb153cb7f4281813e12fc95d400d801a370c6d882811b791dce0e890ea8ee337f43b88dd902de33023b8c16d02d632c23afca4b0a9e29423aec6a10d520cd239ed5bd0cb11cd66ac8d5d0de634f21c7cdd1071e195a18ec06f06391c1617b814324f518261ab86630fd517561ab8663015216aca4645cd8cce59ea29ec73d027d12b61af869c893f1a8c350814d2dca1146183844d873a493a1f4c5b50a2e10dcb7243e5a89a36ea1b4c35329750b8e7f7902b0d110a1600e81432a1509be22d865c84af08940a7830684771694b8e42398b423b0a103c109017d08162da80b9079a126a0aec6a70d3e0cca0adc4a5039e206203ec2d1257d) (ReplayFast.packedGroup 6 0x1adc038806b10fa214482195bf088a153c2ae88a3078a227a43ec1570fee21f4471807100d6111243ec87b110e56fc47683c511d20e742ab80e701b201b403581ef2a96510243dd47310b2205c443887b10f922060a693c890fb01c403595bf0882132426b88e70aba168c2eb487b8c6a176c002947310a2207c44387f70d9a0e742fe8da31bf60844373833f2b7e239c17983bf060e23a409c85570a091b8612f82531a11115e1a68ff286d702f415342b99c020df20bfc0c900f504862a792eb2881009e32f85db2cc900160908005113e009c44a807100da158c2738e0d255e4f44af9814d0b7622347a98882800b048437088ab135e153c44a812101ce0364038806f00da01ac43d81ef111a387c7558e8d19c21ae47e1830d1cea216c25781cd0f7600141be4121912a03a4073806f00da01ac22b8f4d1a1e3a349c7854b06d6048415c817f12590ae6037806d0662595c1ac8907137504867a6806b00da04841b58d0f0a96225438a806f00da0d6419890bf06be247a090c5bb024201c4037806d20f249d2090c06b1e9a01b46878ce10b42152c1b58fb7027249742eb80ff1c3e07349c784af00de3a3407480e706e63a9c15c830d047e21f436a90e910a21fdc090436b9e9a3edc09c806d00d6343c2a5938f00de3a3422b802707f21b8444a80e901ce26fc2d08e1f19c224242dd84af039a4b141b595f3126e0dcc1868ea686d72204037806d09be41e428089370ffa0c343dd837d2cbe0ab412c836a921301b40358d0f1d6640542938811271a3f2ca15893688af039c06c81ef004e01b403585631a1d009e370889500de01b403581571342009c1ce8f4d12121dc4a16889906aa3a3470f8d0d08ae24a4186943692132264036806b0ad6343a483c6171f9d1dc60a693112dc9115e0ab806f00da0cc4b30835908ae1ba41a989072cae47dc113899b042243e44cb445782ae01c403783790f6a214caf190430d6e266a013c9af02ae01b40358027132e115c3b88d0f11311dc637089a102ae24a444a80e701b201b4035889903ce1dc40a6806d11321ae4037898f0aae24948218e3b1e56216c1868908924b0b540ab88e3124a0b6c113890688af1b844d0815712521ae444a854b2086216c3dd95f7127905fe1b9835f1d4d009e2f9897d131e25dc0ab89290dc2268444a80e901ce01c4037837306be009c70292af133616ec22b93f8804f009c0bf93a9113125de0ab892901d2039c037806d12ed25f60ab892901d2039c037806d004e006427c83d912ef3c8c71b830d06e63d7a370d3b30dc12496037806b2bc91b8637080e901ce0dcc492889492e35aec71f492580e201bc0ab892906be1bf44bb86dd0d82115c4cd4895912a25f446ec06f00e23df244ac06d112a01bc4c28359066224944b8932311b926164c28925112a26beb30806d00de41e4af94985861603a40738373112a01bc4d788dc92ef01bc0368e3c92e3261437e88952ce21b724b5c59f2d2125969ee86a51b99257e1ac806f00da0cfc17996fc912b257c038806d20be22542dd85bd12e213bc9ea489592be417c4c286b5112a49942b18e7512d522564af84d712ca168c26486b5112a25ac2a79043206a21442dd92af258a10dc65b860512fa25dc31a9002912b1ad44af8895206a16ec2b192ae912b157444a53d5a4ea0cfa932c06b24c93e9602d95149a670d3c1a88a8c993f327c6998c850c8a3172699c63f0c72316a64fcb2b168e18dc5a448b3993e355c6998fa48c631a9c35186a90c6254cc459502980ba48526a8c6570cba0b2c1054c9fa052327c6a84fb98c723ee29e4c5b50a394efe9df824ca2631a04341948f01ba03c426e9130a77f179c0fe86069deb0d6c77a53bb88d221129d3c09b286526462de8c8090cf4fac1ec400f9322003c4334d938122025c6c945858b0a12fcafd53a38d9615149e886a9270d4e7635786b118f54e6e7e0851aa70f547cb1f504f8d560c6e27b84f5006904d609a96b5065a4e1c027900101ba4b5c06b81fd00d60c1409293a6826b013c800810f00d640acb5a80d701ba4b5c9ce831b274607f49cd8135274d0e5e1cb904ea7475ad49ce831b009e400406e92d701ae07f403593a3274f553c01a53a3809e400406e92d701ae01acb5a939d06360c04ad3924f8d4a493a9ced6b5009e400406e92d701ae07f4035939d05e6189c0958304a73b013c800810f20561a129cdc6270d094e5e337862ca7170d7c1aa913ca54b00fc0ca92a4a713013c06b9000a70f0c94b5a4e4f885a11f2710c5f104f2196270ace15038a072c7274e159c2a071c71051098d5a44229bfc4f7026d48ce66a923324254df68069576a6f7076c90e5373988e318c1d28c6c8f2b03f4132879524514d9607b937ca6c73f0c7e69456a6ab4d5453d863514f14d5631c864315bd49c6938900c9dbf3b7c2e58ee2a697061c2e28790a66b01441ed532189de150a98ec4a7288522ee45d8002a62b17a42955303a60606e2989c1b9038216c4b005309a0d60db28b1c40122c54c0e9bd8190a5cf025415590d6a30b2c042a78af8a2c7473c01e970c845346148b19684844308a4110932ea5c31a8c353862e9c1712647058494a5b74b6c637866317354b6e330865f17194b66330865f08494b4e260936ca5a318dc2ed96d6841f09e42f8820ea09316f482451198d76)))) (q (q (ReplayFast.packedGroup 6 0x37060028dfc9abb00146ae4d71800a35c265ac0051969369e00290c89b33001479b432f800a0cba6bac0052d1d019e002806680fb001403e4d0d800a56ca682c00524b132960028ca499ff00148b94cdd800a5a5a65ec005218d32de00292ec995b0014ae54bf3800a37024e9c005226526fe002961a93770014a2e49af800a3a020a2c005028926b600295c693430014ada499b800a56ba4cbc0052a050f3e00283ce931f00148c1498b800a4cba4c2c005268925f6002916092f7001489c4977800a4af24afc005258124f6002915c926f0014739492d800a403a494c00523a924960028fe881e700140794035800a00d248fc0051f8124260028fc6920f0d541bf48f992f62ab41ab8b6c91e30d341a88aac8ce3198433848eda4221642474c005017a27349e9958b218e06fa473c4df0b19238e3f386931bb923762ab889e919f08dc73d48c597e62fea45ec44b2dc515e605e958b037e112c2bc48afa0ce54d4a8d48ab817a0a92451c6b92211228632186351651227e80192f491330d3c1a68b6c818f031c99480530a352256628956918b52236002831b2d2a00d2443c6ab0c4b001431243cd879a1452441c3a7183521ee13685cc90bf418c2eb4815ac5207023b5c3b90f451bfe00281492b9115f600280bd06d60b9417385b7139a06fc9d384d308aa5682221c2452add0c5e15d9364847f0e0c1d5423d844e4c6a0abd2b90d0503ae446830681d3053492586a92dc9039e0a6924b0d52145a06cd01d26d101be7908d2704ba3d9a036c6b50b564422035c639276100962d6928480331bbc3434007993636bc0b68cfe800b03a406c800505d203aa002c01901d6001c073910f00de001497f823f004a089c11e806b118a190c467813b137d01ae11e800701d6039c887806f044e01b400c806b000a220cace8157062e158c4cb4317803203ac00380e7221e01bc00292ff047e01b403588832b3a190c2b189a0847f01b40359206847b4aa4075800701ce443c0378005004a4bfc82f823c804b001c07480eb01ce443c03780052226009411f81b92d463f42002c301000901be037806b197d08fe07480eb01ce443c01295a32226002c37881b90b623f4211ec01902ae22f409d898e81d7001c07380d900de01ac0f7857c80e30cec35485448033001444c8019067e0bcc455806f00da1b2c19d835900e216ec74c854b0e2901c6002889900320cfc037806d05e61b2c19d835911564abc962854b268e228438a4019931616ecb2e4007910e227c42f86ff2b7e21ec11f854b01ce03640f780070992158c00c813900e2175c40a925d10a640f44dd40718b4223a200cc06b00e200642eb85a1137618540754019902a214c00c86d480e301c403593e319cd03aeb318dea800f039c06c81ef113e21ec038806b000e339c67780198c2a23c2003c44301ce03640f7885f0032064c0ab80eb00e205a4003876b0eda1f1c3aa871922d608f46f38ed31d96369cb4281ad1db639549b781c5023e228a11ec00502ae01c47888009007608646f283011cfd086625183e0800f217c0b4823f2b7e158c07380d903de227c0028157115e086400a800703ea35d46f383011d05086644f80e701b207bc221823f2b7e158c42f8169115e001410c88950602379c251823d062d225674184a3062e18547434317847e56fc2b186ff10f6055c86981211375086644f80e701b207bc44a8443047e56fc2b1885f02d222bc37f887b0076086410d866129d20c5c4dd85a11f4522be37f887b000a22540388de506023b6473f81f50076086410d83530cc218d492d89ba888756fc038806b073a110a44fc85f01ce0364037806b03de33740b48ddb113e3a5407380d903de01bc0358cdd00e23a4c37f800502ae3a6c1808e790076428418b8d750e3218d400a93e0913f039c06c81ef00de01ac66e80711d261bfcadf823f0a96055c26484371d363a4401e8383115e1c5c38c87c70f82237435b86352086227c1d648dd82ae503a457c0e701b207bc03795bf047e10dc7488e9b00d6337400c815722d648a46cc8e8b036e475a453c56d08c1228e2b6817c90bf01bc036885f01ce03640f78e1c90bf21ec47880e701b201c4036885f03de388a42fc0e701b218540f7806d1c511bfe47c95bf0ace08fa030c66123410066adf887b047e039c06c807100de009400c81e70ace158c0a888af00c2274c45589bf0276376c6f2823d8c2a37aa030d5bf047e22bc2d2889506aa158c43d854b02ae0184356823d0dfe1adca2c904310a2216442d8763102e1eec92190750bae0de42528101055e073c3c98f050e591bfe453813b137508f6adf823f115e169444a8355004a00642b1815101ce03640f3854b02ae01c4037806d00d6375c6568ddb1bca228c92e90750bae12bc07f885f28261bfc91894590d7208f242fc3550d6e1854821935110a2217c3b194ea914756fc11f856311d12236354851a90f7055c471887b047e159c47c487b800a1b344af806f00e24f7c333823f0a963f3a11fc87b111a21ec0ab80e701b201c4037806d00d607bc45189a11132266c2ae93df1d2e3b8c7128ceb1daa199c94e8fcf095e08fa451c87b00e201ac22384c909ae237445389d3135a1574720889f8b4650f2446c157233a417c4cd487ba94221ec47c488380da01ac43ecd05197a05ac656487b90f6) (q (ReplayFast.packedGroup 6 0x3a063ba863d0c6a15744fd4e138a2e10dc28d48a1a18622848618e99164d33d627485ad1b52049c2c94cf1ab8a487cb9142639a4e098c7834cc58cde1a024c7c2571d0125ee27486aa8fc7247c686473589aa136c079415d82ba0fc436485e9272d18be02d83068c4300844bd43cd879a263a173c14f1f81057633782e7207a05742928734865b0d546f7415d85ce0bcc27386c902ba0cb4192900f2be50cb693d82e7207a0cb4930885b0f76216440b82f327be14b4b7e835906f20df437582d524a61a120aec2e702ba139c36486210c5e1cd62f4946e8c5f188c29546218c5614fa0aec4e70d924f7c970904d1c260cdc67a816302b90b9e19686210b76599c19686210c5e0914364862d0fc60bcc36685950ad60b9c1928cf10dfe41aa317c2f30d923312316c6a50a6218b2173c2e71e7d1886196859505e618bc39a82450c52188470686cd2bde15ac2a383251fae33c60f58eb08e6b199c17986cd1f9e0d64b7e8fe91f8d18be19686cd0c5e1cd4366856b03d63ac47728ee1063e33c239ac2450fc60bcc36485950dfe15ac83595a3064a150c990900d09e6383402a8225102a1bbc2db91308c5f1f8c196927b0d921b34abb86a50bda15ac317937d0e6a07ac7728ee10de63ac41908ec08e6b007417986b50d9a165437f906b2b460c8467c8d99044a1cd4781841911323914a2c8b0505b62d7a827c6ff0381403e35286230a91384e36493df25c214b419b4cc5a01e4f7a196c5950a96331482784e705e641741968e130b5a23cc9a383cd028e376a82ec4e70d92187c29f504f998a152c81ec7e30b2a0bcc827903d028e376c2218034a07b139ca0d85188c5f1b242ca8cf30a7e058c6ed903d0c5d413e273814f04ae0f349dc86ef22610cb631486211e7e0594196934721e141369ef92e1280d40f6364832d05cf188c355415d87ea139c2ca95771bb6057407983cd0dde40d417385b322610f36b75851682bb03740ae8685206a0f348da4cc58d9a40f46268643198940f632386410aa62ce281ac6ef0d05403e2dd85392cd53fa635285352bc53f1e30f95ee852b198c14a4fc1828e00d2161c2db2239057636482c3058a05726c0c1491b02110c7114fb9848a578a7dbc5e91a193dee2d185a118c13d96157815a9dfb376c7114e8b86aa394273cc4f11bad39ce093815099e31bcc7604c57816e0f5a474c5b711d1314e1a98ff298a30d441b296490b7a05e41a2887297e323145fd8bc718b6308c5f88ac5069a1abc1b292511ea61e9432f85bd02ee312462b84ef2d4d2fc64628c2317f6316c5e38bf118a2308c5fd834d178e3e8c7bd4bf1869a1abc4d185a117e2197c3308c49170616dc37880bd1ed6315c33fc45b1f42568433c867f1c424dd41b58bf5844a00d25f8c34d06ca1af47d2883921be315c87385bb0b6239e43c84abfa8f643da2bac3510ae92a861ab94ba918b231478988d719e23edc55f8aa117e215745184bf198a60bb435c83792536413473d87b30c6a190c8308e8a95432afc2a588d70d5a2fdc5f18aa124a23d4c2de865f0b762fd45f885ad1dfa0ee49404abf91ae498438a8e7310a2213c42d87a71f4e1eecb608abf02f257dc60e4c538f4a3e8c6294cf19b1633c2745c7a70e9139ce46b946117c533c6789836d1ec926de1a794ba927f117c32b48c59f6e231449f89b719e228c42ae8e4113aa213c2de8fa7183933c6722854b20a126de49f8fb7118a16d41a68899247a053473f88f10a96141c4ea95710b7616f435182f7183a57146788e8b1ce524fe7898fb7118a16d449f8be309ce288c2ae8e41286e1c548868859113216ec2de8817029a55c45fa85d711e20bdc17a95c519e213245f994dd1ce523167db86b91e2623147dc8fc129f6275482185bb0b7a214460e87a70b6226dc3c84fc19b1639127dcc34d29f627542dd85bd1f723072462cf13118a1c542dd85bd17ea3ee62d8854189de1e44ae2856b2436151c2a083f308f93ede5d08baf20c228527d3c3651f96439c82985bb1efa5b027d2c5bd1f4d3e8e82c87a50b763df60bb93ee9ef7315c6118bc71ed716f482c4f4d82f2167c9794e3f9c7e145a741d6b72aed39fe73f80bd1d0515e62db857898a7519c6294f37869a288a789c999175e26641b28be29db71abc97b4ed3842e43e2765c5a522113a6e02e891e9d3318f462c4e9789ce375a74ac91f0a2d3a4e2d285a3157523c628d80eb09da13ac112821f0069235e46b88f117c53a2e35486a722e2321c6ae4e838b6a23cc28b84ed102908a62b882289b8b3a0c745846908ca3712745cf6b08e2371a741cdc91ef611b47b64815902a06fa73fc5b511e6145c28e84ed09d60f5c73f805710293a0610f891e9cff3e941eb4e7982ee48b2739c5b50a3646bc6ba90a303825c0c0f7489991322f8c1a98b5e9cab486c8c94e3f829a1aa49594e3b9b7e0c1a083c107018938de10b941d05b6209c3bf8fb8800b00149cd4e33800a4e9a712c0052745388e002904e8637001418d4e1d800a493a706c005270d381600292ba9c03001482e4221800a088267bc00519ed131600284c482ab00140aa4dfd800a3c4a6f3c005213d37760028e328fb700143ed4cb1800a32c26b0c0051ac135b60028d6c850300141404db1800a36c241fc005107d04ae002812a9bb700149eb4dd7800a55826c0c0051b01) (ReplayFast.packedGroup 6 0x1fdc2fc86970a0552a62a796168af34c0411981390af152362d4948ca70f48749c348838746220aa4dc5ab0b3a2acaa4ccc250466309aa4bc885127a5bd40794221844236eaa49c5a317f952362cd8ab2879f087c65843bb877624941e75255817a4952a44cc870609228e95988a2a907153c51a4e3f8b6a38faa3dc34d06b65c02814d45f205151be13696e8889b1134ad4546b8b422be2a33cd172709519667c907b2b45517e3b8923d077a26eaa2ec08b26a641eca9d545b867e51360f58eb4a6371b3419f931aa8870d549a8543fa7a62fccad05029ab5205348148770a87b0d341a98b60a8772dbc1a78be4a8671a8c97983eb13593c0678094318c0e1a9ca14542d9b7a24daa14d5191959497e1aa834d151d22761aa835314f9217692f885d209a2272952c599159135b69998d6d0c161a9c12b4ed781ee3b5a643c6a9190d13662f084d88c5b1b1c3164c9f8a9e227a450c8a1193d42be07d92a49deb1adc77a4db181ee42ba067c02b1b61033606780cc934326844245365a47a4d9292dd23d24b5110e2f6844281cf16d40735427822646a21ddc5e50775364e0498d92a73b1ab49ce504b8b32412a92ac5a124a94c763578706905f1afc417508f80c6423a1d7c03b075d18262d58608906b1a2c41a49bd8b3226f26c3c2f31b0d47be158931c9daf010c8f749d38d4a274a6fec4ef1bf936c600f8db08e7705bc39d4e198b5e3862066c0cd1dad00460e48010802f025c00b4155a38605526b6cf011ad933fe8e18cfe937726ec976541b86a60d345005419a8322dc41a78be6a8330d4c1a68b62a81f503c1aa834d13b9504e5488357169950465cf83511521503e4ef83511441268691e89a0a81b5034557835716dd50361a9835515095026a048be506a22abaa04c355069a2a8a806d563201918ce36386a70c6626b2a03c05b07b54ff636383f109ce158caba53f79a2e198468a444d889a1dc2074d23d01d24cbc92553e382d2391a319c3f30c65375e97484ef1bad4f869f085a90b362a629f0cbd10b3e2a5a8b8c6a922e2321a9edc5a117a54f5e2d28a7c990f0bd41738c8713594e362cc8c048bd70fc436384e71de649ba2bcc39d0af113d627a8aa906aa2faa27ac34d06a22ad21f6c5b527190e6e2f583ed076613d41cd53d58b42168c59653b38b7652621dfc3bf11e149761e2814d01d25b94115925ca49b0a749264ffd8ac63ff29d4d04328b2214416a876329360a9a927c5950c620fb44d6522da49e16ac91653a78a9e157450b53a3979a16ac54d539b8ac649ba9cbc3c50c194d9e0f58ea6a5c30b9cad14fc18d521a8c9b392e08a3b0f1c02c851c96d33f041a9834d16d1479e2a1842d0a913fa68f38fe8a55316846184c61a55231829c7c6a705ea0bdc4c58604a71b0534aab5231a4622c3431a8b0ea463190c31e8c1298c331845684a89951248c455a4def9bde18d43218b1ca45348a4536835314cd2a2e9c68a8b06a62ada9c6c35506ae2dda79fc55d1e7d4e1e2bb83049c7f053471f536f8b6a4ca29b2c14d0ee24d16182932f878e0ed44d653298d8e0fc42b184e71de6555a990c14d00494c462d185a117914bfe74c84ef2af653ba97ac34f14054bce354957ca5db0c0c184814913594bae37f8306a58b1bfc4d68304a583078c0ef854696974b041a9834d16954b065cf834f16992a562d28a94a57b52242d485a7155d4aee2d085a5152d4ace37594caa55f168c2d28a70a55316a42d38acaa50b3f0c42d87bb26c6524caa44e3b85ea38ea484d511121149ee2a79304952b168c54a5131a2622f242d58a96a26316a42d38a94a21b44c42d4910ca4e330a42d58ab4a07b503481e423d867e08f2932cadb0b5631b292ec223123d496e2da814d2c4a039c28b84ed1249353667a88f29a870d7c89e4cab877a0bd4173470b8e1632ac6a184111a993dceaea8d2f081a3dca92cca1b20c22ea2927cad50b3a2b2a918c35716e948b62cf8c66a4530d5c1aa8ae2a40f2bc437b51e7869a0d4c5b348c58d9a190446251d58d9a2312283c6030a0d0eee1dd860485834b8c16051a1ab2205428c1c0b5093145ce02a8059038145865368b0302f22c628aec4e70bc257ca89cc4f321411f8e1de87e2a2670f2c3025131965a16ac539510d8b4e29c2826c5e52099442e092833a8583092c16082a08fc717841e887e2a1d30b9c28d50d3a0ce43262f195a6a18f30943318b7082bb05742ca85e320b91cf6971873ca187262c6b650bf8a9e15744fb50a38782478a850c6cb2c852aee54186631575141e28386aaa13f0494183507999f2582430649c587962714b255067924a17944d7505d935e181a1e7c60d07760f3a826c5e705cd13662f29270849f0b0412744d389b2134c0794a8986a60d54544503da65258e4224500f8cce0b5481a4fe996ea0d3c5f54fc78b42168c6314fc196ee0d3c5f64ce98aba410c42d87bb10b2205c428876310a61ab42d2835520ea175ca2c8379094a04040e782af0f261cb439786630152442c3ab8ce92c9e069408e81809e7f153c52a4f09876a0512781c6b52ced3b0632f966e8f330d843cc415d82ba3b947608f030c7a479a781cb0d20c22c6a772c6350c862c3c4fe9061163937be61e863d16350cb66f7832d06a20d5c5ae4ee1806600841164c618b563182760c9fb0c7a298274cc4ef1e11))) (q (ReplayFast.packedGroup 6 0x189cade537188fa4dc432d4fc99f92512c2a1561b94f62cd40548aee9edf22547b7555386aa4942147c353051e554c34e550b9ae6542aaffc5b1030a0a12afec3cf006957ee2d185a11709493602a924cabdf1574afe55e990661e7cac04e3f9c7e2c6a424c9a128be496c42482fd0a0d1e961a687a49c7f2c5464f8b168ee30cfc3b88e3ea80f31942a88a50999f501c667830693cb15744f255e7869a0d5453555e585b65162af1c2530621576697e92812a6a23ca70ec6a71c39575e13e92b71c75575610b946caba70934a0b9668a5ff01ac97f881c918f09b44634027874e009aae8c2570606087ca6755c7981a560461b55998446430a87ecf491e1a57fc12990fd1eb94a3e947859f0b522cda97fc79d1a493a5e0a78e968a831b1c2d892ff07e21502a8bc8152b32545a6a8d5c715720d445f742f7860e16dc35486a30d4e0bdc4d68d510172116c40a547585aa51d2ad9c2d12b65573e56f85ab18e12256a468894a29f1abc8a753458ac6139c9a28518aaaf1a942f783d70a354796273955723c9378e5c88c6501522b4a6d0cda11bc5573613c94caab97154463d55c98ad6362cace55c786aa0d3455555c18cb2196c2f78460ab7f564401a42c98c6637a201dc03b05913ce61de82e685670ad41598f389bdb22ec6f655bb80a60542adaccb50cb1337e3128cdf006956ce87696310b1d24fea5a809d0c4a24fc01a55b1a5fa23cc67accf505cd25ee97e897aab5f1a44a3654fda9fa53e2103c207092956a653f85a916c5567eafa8e491f7d566602b9502aafb16845f355798cbe1bb2ab8d2bf2dd22fac32f8be4aadf19bcab4c5e92a1902ce2db845b016637f2724c26d02ee3922a3dc65f0cc24b64ab08b6128f62d42ab1c0a91911319e6ac8c66aac3197c3308b6eaabf1abcb82497b8c4a25ea00cc019092955766118bc727162b12aa7c5a513d14feeafb95f10f66199c3d393fb2cf552161a688330dda1ecc3d59484aa9716ec3338964a96f169ca5b52f38d8e158c1f892f31f3554d61da82e6aa671444367552988fa469432b54fd805e36a2036c06d2a213cd6a7e8f348abf0e942af46cf9e8e4fd22afccaf24c601e468b93f727621ad42af86ceaa3f3e9c42755159f4e2f92a88d51106ca0d7c5f2551197460d745d855058ad6362c7c75503aa062052a79cce129e63aa2a81c0c301b63f42a7ec34f06a62fbaa1eca3d069a28ba79acb6b069a2de23f3c6130c223cd227dc79b07ba1f9c41184faa87717bc66fccdf29d106de15281b70de150bea1e943aa05b1af437b902d10e931366268559285d31162ed85fc96ff0d7ca7d46718ce231143318b7ea9975c5c150548da9fa540c63d4ddba99631dc2cf8ad2935752346ed4915ab320d741af8ba4921b26ac48a890caa070e841d28c6ea9fb0e8c1d28c649aa719846a94f879f0e34f420c8f8ea9e710047554c1d98a230724d6c9ad19be53caa36c6af28d93db67b68ce0a9f3573432b445f806216b422f8da899eb117c67a54f38d4e53a44d64a5394a616a42cd89e6a9df1f8470654e988b21972a71ca650aa231f2910c45d2441371604f80991b8a2632a6fd2ed043e08949624de9a3a64f0a699cd331bd22aaa71ccf311e421bcc796430d9c723d8c1868f2887e70fcc3184e53ac6e24926ecce531bb150167ad8546a7c716f452153cb9c224f8c6ad4f9389ce4f2a6ebcdd72c01004608e80109aaf0d5c6aac0a92bb1353e1c490209a8f122c32a82a2882b355c6aa8421082a106c6a34d359a9e3e4ca028d34a78717a47044de5882e4f0a64ecc9d278610046d08de49cf317a4a6f4e099c1239e401a548988fa4dc46e846d782361b5a6f2cde3080237927cdc5e911c1355e6aa8f9b082e103c6ab4f9b9a9610747cd4c9b801a108464d4b7d96fa2e442aa8a0ea56b00c41ec4f998ab615644ff4771a47a52243b84e9ba9c60f4c95a91af029a039c74d85169aab3e646aa84110826356a6aacd5508323ec2a71c5b50b6e0f4a426d52b1099537e3378e832c4153762f3860aa9b716ac55054019ca6027c1c594ce9eeb50047ba415582aa4a32a6cd4d91a0d533e4d694ce9eff16cc24d4eeb9e5605b47174dc99dd6451407b8dc89ef33dfc30986151ef13dfe79286111e613dd67ba8f7f1a61536679284071e5152d632c865b013e18927cccf9f1f32107c6a453f580b60f627bbc9f3148e29245118f1f14293dce12e8e8c890b1214b164f71891a0f4a7b6d4b51d5d3d1e018802102a122ce01c803700051c2e38588b29ca7016c02e83089a6b3e4c9fa49098d4a1a844844d299eda34d420f84111a5134d669a84131ee134be7b98f7699db33b47a38e531a5d522628883b929115006a008d2f080634aaa00c40b2801534e83d8cf906113e0618386a90a313dde69a8f81080e3ddaa67c2e70609532e2d4859b15b13d1e7a383fb1a51438e07890e2a973026404f8496a96b104c75454af86060c1402c81f09edb3e0469784191ed952b66828997269148fe91f86d0950b2a142d5859d150d2a16542859f170d526ea4d8c270b3e2aba554cc010b562aa2947ca750b3629ca6edcab10b3e30ba686d28f1bb63432a41c55d290540ce2ac952d20663f12a09cbb10b562a42a08c5a116a5497e92f9410913b2274a09531d974a2ea464f8ba28bf31b44429931c88a311444784503903e) (q (ReplayFast.packedGroup 6 0x191c31e8ac125e62b6a036c6cd00d92a8e374842301d65054551815d0d960bcc6a983071e7e38ec9a886d506b2216c3dd837f05aa0a9c150805304ee05446f4824b2215354e0ae86e9084603ac626d415255a4612551c6e90d9a108c07594151a2e29fc1bc87b50f62214c7e592610d6a2a8c6268e810dee1a94a874aa38d9a1ed43d888531f964984836854b189a4ecc7404a7fa82a03ac21186e91a2e4a6a2bbc2c10aed278e43c9456927703aca0a92588faf13d47f94423a82a03ac3668b1b084628e40f590330aba307c2b18eb1067e0574771442381d6505427a941501d649c435a8c31156a28e469c813b261e410c42887630fee476428240eb884650243eb80eb08460bcc183814f26664d24a65832c8faf108c075815d281e23744ce4423884603ac0ae8ff3298e4ab491a44238fae03ac179842302ba440442d87bb13c6095c99994cb26911f5e56380eb02ba3fcc3eb80eb02ba2b1c211893b184a4ab45fe49e393c6558249dc15d2202216c3dd86b50cc20bcc6a9893b13c60c1c09c93a893c71984afb8b609277216440b875110a21d8c0ae830b146604ec0ba81a50fd6067cb0b803701fe02bc45bd22b26c11f5e2118aaf0b3b2a8c83089e28847168c075865f069705747f940eb8b3a50242ce925f06960d54af3916f0c8644048b2885110ae213c42c8667103e1f943eb8fcb102e327c4ce9333065a3884af3864306aa0d3445b84232c92235c07587828697167495e864324be1ae4368884f0f3a21443d392f7133a24ec1a882ed216a0dbc78f8ab727f20c4433385e90b7608bcb7c922704da0d2c0bb93ef1ff251a249dc93b0b3a497c95e92f7133a4ccc19686430d721b4442c881710ae1f5c42887e5103e108c46b8a7f17da5884337827901d6589a53fc6430d721b44428881f0fca216440b88570fae108c46b893b153e4ccc19688291fc2199c71080eb17d229fca0752f78c86327a95eca6d06a22c0a2ced2bd25ee1674321910110b61eeca438ba3abee2e8a95ed2f70b3a190c5d891012636213c95e951529354c6e97b8bb10b3a190ca0a91011fe621443d38be52ae20dbc78f826d0cce5be461552f78b46167432f86431fe54afe1368fbc8b3b167495f86350c824b56599956f16414afe2ce8af70d722c54368885b0f765a7c538459d8cbe167431a864124ca5054927910ca4cb16ac932524fa49e4994952c6ad2715499653c956f14dd493e57a956f15fd44366f7956f16251676927910d0b5616745348a750d7229aca8f86d0a49f197c7f945f98d5a17e434892f6989f0e8c62745038272140a7f0c6391fc1117e274845ea45b168c95243cf803e0f3a90fc2f3249d44e6018913885f317b417c4f01844e3c026b6c2271ad91dae2f794e889d713ac3b5488d84b65b7a2c8c59111191c462a78710875f10641d7520589ce508a127c24f067524fe0188143196103ae2d68cf5127e0f1c0755161ab5e4422211c65f25a2168c2ac8e2b099a0e8c2de847925aa108a6a9c6cd0aae1d7a6a2c3a70c012d5e5ab8f1f16cd164604d809f0b2128365068d531a8937166768dc4a1d74bf4274928121d61f8a898c6cb02c613cc8a9512382c63bc286ec6672cd942862f1865d25a659ea83ec0f120f9402e122833a9ffb1a949024fa789ce0ef485083d1077a52b20a5c5b5003a052c40a42f985f2402a7a6c10d054d39067b08f63080e349a57ec5ab08fd15de90f91230aed2afe5d082c3169d154e2a9823280db4c6c0364aa98cbe19845a84a859c82298253fc5bd20dd1d2635686ed0f561c4c41c93050d6a2c3457e8a771e9a0d94b7d8b3f21ba3e9c2dd874880db45847fe859700da191c321863d23aa3184994926480db45847fe8597065a44040368851109e216c9fc87a70f7616ec5548a7f22624af434e8a85157e56a253fc06d2202213c1b6832d067e3c1c10b8a8514fe3e9c94d941294ff2d842d58a7e955348b45548c611f4e4e8a7fed2bf0d6a0cb43568ffd1fe620e432386431f96475468b86f70cce55a4b1452bfa57e191c321962ea57f4fdc196947b2202216c3dd9185257e4404427879d10a21e9c8b293f909661ad478f82ed2dd20c4413682312c4254343c54ffd865a1ab49be8ff30dda20e432386430c7a1eec7e591d51a2e41b42dd8ffd1bde1a745cc537d865a4fdca3d937d0c8e58be31e91d52ade2e64a86c66318d94df635a86ad22024fe4428884f10b61eec8c2937d257f4afc34e8b56a6fb3f2c3d382ed1f4e5ba4633826d1cb215ba8c2cc010cc62d9a8b0d2af15e21ad419686ad2c8658bc86e886f260a1bb441c85bb0cce1eec38987ab2a1a45848c287498a96199c1768311062608bc30981530e924df42ab8b3aa2c32bc419686ad22c22bcc9288a68a2c343dc7d395f722c1543658692310c8217a4a8691d4ac5f4b64b1756438d6a440488488512c5e52ec32f8ae680db0cb468a916f2a22198c036563f84da58ce3338658ac5f2bb43318b30ac5b4424b14ce81260948d62d19234ac4f19bcb1096e32d6e3fe49ef558bacf6374413e80f126d9542e0a182f3043e1bfc6cc83972b153c6e12e8f1aaa07542c40a80552a051c3e16d870e91a702742ca809911a5589671d824aac3f280c8378a80ac3b445c22354cb8c4a0274a6548d3801a260446955bdac8e1892220c4d70881333e8678ccea897) (ReplayFast.packedGroup 6 0x4dcc1d38c4e862f338c6cf8e8f1d760c5c76342078b66081c7bf4aa993b2167c4fc4a9f8b4a48b246dc5a111b52a3e8eb849894f35c2c11f4a6984f216424d6c4f324f920fe087849c89e313c401a4397872e489a3b5c3972dc51c0636582f30606087c8358f47295e20fc842833689a3050ca1f44598e0213421dcc3a50746309214dc5b30ed60ee422c829b09351dc63548e0c8abf3c2466e41bd849a06f42db86cd0abe3f948eb8679194e4dd449d455f849a06f436695a108b2027c49d43099cf222820dec5f30d9a09340de84d723aa190419f87711cf2157a0dec309049a16dc77285e92c4219bc34293dd22820afc896903b1df206f24b1c45907663362184c6cd049a4404428881f0b6e17cc1b6833f1df60c24108891d27e658847b38caf27ee25fa49dc33f29bd24762db80b928710c26ab68309029226b22afc5f306da3d9c2af891491db1a9431281852d4d239e22c803491b7166461748a3874e51dca2045918b6255ec2c8475f88b20ecc2f79524877f16dc91e814d077d17e6277877c88a31b342ae875e85c31984aea426982f243ca126c24d1cf2190c31a86cd04d217cc6f788a112762bfc26b928523a23a02126c6cd04d217cc2fc88a3049a474c33785e92dc658849ba8e21089609dc46d91d504d24404428881f05c21ba43758559268626742d98c8705ce114246dc4d70d0a3f0446d42e185c229e435a9101109e3f2c89d8859102e15646268a8f25562a62170d101109e3f2c428880511ce0b8454f8be914d25922473cbb515222e7c0bc9268849b093435a86d1109e3f2c2fc88e724be1e0c1af9648849b1ad4368885b0f76213c7e582690bf20934473948707f21ad423186d1109e3f2c89d929b10b61eec42c881710a21d8c8b7836306ba490c48e8ba706fe47bc80448e791da2aa45a9424d8d6a1b4442d87bb109e3f2c13485f90be64754560913b0cce4dd412694870d6a1b444278fcb2276258c473836d0d6a1b4442d87bb18c20ddc30b82d52bd531863799102958323b45608b5397da2adc6288c389583213c7e58aa998c22aa488c8b191e3e2fa2554c36517d229a62de906f00f123b654895ed20de284a46dd2b92ad9228e19686b50da2216c3dd85f91146521c2fc88ed11461ad43688859102e09a453491d111b5228e35a86d110a23f6ca5d88a291db39e42fc86b50da22144427881f1f9623b4554889d06a62a2c1aa835f22322a1a554c5f915521ad43688851103e29e447646179f16185c79e424d849a4b8c104865895531ad43688851103e216440b88ed14d22b02476c6b511462d4c55448a396e616f4b0f45f984d2116cb7188a309ae2bcc13490370b5e116c1ce91d10d6a1b444278fcb1c16036c67a8acb04d247448fe88ed1b462a2c2fc48ed84d2116c2d785f311d933d6134845b0b5e17cc44e92bb11da17e2451c26911462bce57b904091cf32bc94d48a384d2116cb7186b50da2214440f88e715e6228c5a9d229283a2a2a579c8e704d21ad4368884f1f962b2c473826908b65b8c5bb8ae31e3e2d72451c45b2dc61b44428881f0cc2228c554c66115525074610931f156d2aa654a8a6c91cf09a422d96e30d6a1b4442887f7103e16bc44e8af314d22d645a793d715522d4c88191bb0b76239a534c6b50da2216c3dd8661223e2a545344af397722d34a0e8af293c7567c9ee87ab0cce278a630d16f156659245484c4da5361bcc83a4af788b616bc97484ef08a61e1c6e681dd15ee126405a8ca5196a4a5a57bc679252e134a565d4572a9650aa560ca7d169e2d542ac8e84955313a46e685bb1a2a4fe2476d3f72a6223b2551c1772d4d2a562d28ff294ff4f9486e933092c716942cc8a9891b72d4c5aa87e18a9e25523bed3dd1b9a199cad242e1a20221443d3836f2c7e5ba2134c5f30fc209a432086350c864b52134c5f301d608443f086b52a224404428884f0f4e3f2c1348fdd0d3239641369409068648d48b04269a20221443d385f30fc254448b286670dd209a4b7c826d253655c2134c6e92202215c3be80eb0be61f8446d951122ca4fe4259827f0422170494d8b1512c6259c5d88c2b046e19ac13382e104d1241e661921291b717cc3f088db0c864b6457b8a71255e4a9458a48db8be603ac10887e1281a236c8b08a952566531a46dc5f314fe1f8632f87e10c6a190432189068fc3236c55480eb043e1b34108865f21f21ad48808d2d10a2176440f8601073a1f8455181eb067e589c1b68caf1d4d2aa607582110cbe168c196916091b7197c0758211158e236a551ccf50049154e1d2855294ff5034ab08aa914f30d7cb80493b9bde0d5453c4907a21a499492748dba2c21ad43688851103e18041d3899c81d75054075806d18522b2c1aa88db179a05749568c0091b70d54a30855d14991f5e225826d0cb91d2646396208847241ca3a81a480db108c0759415127601b417987d72692532456087488faf03aca0a8c6100da05743eb474982ba2a247f9406d81d6505403694c9282a03ac27a8d1711b60b5415382a124465adc7f989810e9124ee21180eb1546139c49d82f32be629fc560c2572666532a53fc15d0dd2313249dd41501d6108c3748aa300da345c53f8ac106f21ec47e587b50f42214c3d987a70d6a24ec93086f70a96199c71095b12c4e48c487b965b02f2184c63f4ac194ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c9a585270a7614dc652844726fe03d408583011c2a3ac41748e8d1c6a0b1c4b8830d111a38f22c0c1ed021a1a1432786070c0a01741cc809f137d061e0f6810d0d0a193c30386050b1604cc351934703da043434283990d121bf43279399013e1604abd8187067e4e1a2c0c9250c0d10165b5866318050f36459807a821b505495c810d0b06389cb3d424f8d3e1a9c1279634821b178c30385e302190ba630893a70aa22f5a163c3652bde34fc16342c59cce2d6a086c22703da101433d8399198a4b7c9e392491c4e1604162860500ba027c174903b021a0f346ae938f09b658ec18083311d4e2bc465780791d6a343c7278f731945136e09283050652417c19f43cd813e249212ec9bf02cd07b604f84b50bc650548f1936d071601740f68d611ab907b612e85e323c650540f6822308561a8421b84b526da027c6ba83cd0b1e1bbc4ab873502c2151a1e6c12d0a8d09768f1941500ba0e2c25a936d0bc6027c89d825d137e509212ec25d0bc6478ca0a84b526da017404f838b137d0c5e5898f5314dd0976a0a82230bc6478ca0a84b526da24d427481ed27de04cc36186c70716408426e8115021e16b44388d75079a049c096854b04b90b1e1b28a2e84bb0cfc28f8f1d1eee27fc4f789fd13da18ec1b28617210104ce3559013026635d20f6d1e3282a017404f838b0bc616140f685271ab907b625a91e326da178c0f6893511e6478c2f181ed126a24c49f491e3013e178c32c94511e7107b66848cff096a478c9b68589282a01741c5839d0bc616142dd84c9013e0fe42158439086e21fc26d8735196a56d4163827b267652844df8d75001640f40f6825d0a76563a12ecac72d2658ec09c825d122a342c9de425d84ba0c5a684d1e312624fa473e425d9a463424132825d1e313426690825b1a1139f607694150bc6196411392b69cb32c7c1ae8b109c6301a404b84a921ad01c63658070911b128c4464e2d99f2448a702cea104b63a3a6bdd2f90a85339e1a994c089db16d44799565279213b4a8b4ce59a023d44a814cc18132027c24c4c8f9cf2139c4c5c5e90d9238c2491ccc10d92589a167c2cf0016135c48e90a327e520566418bdb046e2d0a328c4d51c09002e32893f300aa01640ff827d12460374076800a82db05b467746518ca20b3c04e81ff23c6262caee95ff1fd919460ff92b90ca21a12005c1ef00150b3e64782cf0b6e36ec9f98d0120ae017402c93411029323e64792b70ce60afc3424c8f92461bbc1678dbb27e645e48b9492383fe09f495c892287ff33941ff841919cd0b3e6bd8c8f0dfa07fc167827d0ce61a1a6bdcc8f0dfa07fc13e80f11fca1372647c0dd256d29fe2d08bd6906f1a6441b4a1f8d5e168c701914f0dda20f643986990f5620de95f8e5890631ac4716482d991e35ec64547798422568a326c6b1294d192e1a6879a8c93085c580461d8c72176c30e461587e21b1c7794611a74e287a1f1c5330a76404a120c851109e20147e58a7e81f303e497341359dde2cac75a813502ba39e209aceef16562ca40ae88a1282a505c09a91e31d1a469430a8eaa826b50548f185f31d6a3adcb3d8dd107c63aac2588611026a05741208ce10c9a103474f82b10cda1de432443e3a3c63744a0a967b03fe01742f18eb50b2a0f8c8f1967b1d6e178c2f98eb51d063eeca948ff51d1a0fe42178eaf0576184c67084a70cda09743258779905a20f2326d415080b4ae4b3d43e387163f8209aceb5026a5adc746825d04b633848158e9e826b12c475a83e319c204d4746902b1d3e471441e8e7d07f21014757810f1eb10f8e308840d0c9620c43ec861109625adc74682bb0cd9090675a8611096217cc0ae864d0c9220c43e383e304823a3409a94148c9b10141ff8eaf1fde3aa2120c5f305763ad40ae830b0c2200541c182411d521de441b864d19c219242028fef1d5d193612e840d0c9939861fd8e6092671d0c3e384af12664eda764cbcd06be30a2152c27705490a3e16d828e99cb3b242068ce4a45b3b3476a840119d53e9e83d8d34838307047d381bea43b16d44785123a0f6020c0459123060e036c08585b12b11478600e92b4a3b34d7423051bb93b216a44fb4cd999b22c6a8c2c0831e9a022a8bcd0c510e1458606d921ca27703748f05123810654ec045487d90fa5672695c06300d234aa886c6ef001606fc0e89178a2173c942578f2ca20705748b24fdda0d601641118fdd135d43ae85b90a90545412e5628b83208f0b6c14a4ffd8d3e3ff27f0c9971c193f7635285e51f831b2c4cb912300693e2e7c589549f4f07448874f8ba08e4c02630c6cb18c126b617d89ac9dff16bc22d8da88ca319443298efe9eff0e748254f478d76550a784d28121d63e9a77cc6671dcb178c9ee473d83fa1cf2763c6050c0e01747064ec1873a453a75dcb1f06aa29ea74bc1471d2d381665a86809c071abc7604df986ba16f41348179246d37a62d28a7a9b3f168459e4d538d9258847ef8ca899eb4f4cad0839d0896201a66ec5992ab1045e80188132a5902d605a811689f71abc27d4cd9962e0e9458948bb86ba2c12001c00311760a246fc4c8793ea0e9c4fb4c4f9b1615ac6274c6185f659023aec16503ae1d7493a4c4f912a380a626c3c301724d025f4c5a318e1009e35785a7004d2e7e0b18e0496a7168461a4ac18be6) (ReplayFast.packedGroup 6 0x414c88d96e8873708ec382820d2afa15f4256939f159508ee1cd88ab0f0e08ec382859724d60f9453f81bd27b50e6e3c3820d073624741ae859728d60b6c9358a7f25624444b77491d8f0e2b7a455c7870b422f523c3c8ab06ef165c974823b0e0a2d2422d820d04fe50ec2cb86f10f0e2b1c17b82cf06ee196c33c891c958f060c5a4845b02921bfc0d68ddd04f6134c7ca47878e0a116c2cb87869157421c45549e3a9665072455ccdd115608e4880885b0f76236c10682c311e122ae0ae908704711c16b0993d51dd23d3c10682db0e0a4c440ae910110b61eec88e8ac68e0b3ba47a7961327aa083416d827f04761bacaa487b510a6440495886431f8e3dec45993ea8ba74c94a0e457d8b422c221cdc5a117490dde66f81ff19b508367748705041a2b1cb09839b06ba541c7a7823b0dd644049fc916510b616ec33387bb1c420ddc2c882d5016e0894153420d8ba61684774820d17ae08e44e08b5304761c1405e86eb1f4241049318b9d0afa0bb44f1821f17c1083677485d3041a08e22e9cee90e0a174c0de839b182e083611d87050afa02f47d0859705e63bec3788be1043e22ac10693468afb0524112857c982f1bac46d92ad11e12f8611d8705006a50fc33c937493c722ac1b5826d05aa416c1a145d384763c042d085d325520e6c3758a551a324e121cdc23b13c63c041cd85d38b4231ea1cdc23b13c63d3c05e82390b2a165c1cd86f105e63e846cf863903f61b242e98225043e3bf22e9c6c905e602f42be96551b010e6e4f18a7f04763d3c780823916a616545ce835b1b3e18e432285d317e20e6c49d4b9d8b42302a4f1c23b0b2e05744f188db2c263c0405e845b2552126432084d717e1278e11d89e3173a3c047bd4b9d93c6190c9ea49e382ba08ec78081bd25664f6a382cee9173a52fcafd87052c321bac1ae8be10b76278ca088be982ba4a6a4f1cdcd0d4a278a5f0cee9173a1ad4a5f95fb0e0a58641ae86f910e61e9c5f0959f28212f860ae93f8973b16845c84b49830a13dcb534adf8b422eca563c5a1292529a60eb910e94cb0a9c15080b714d123c62d0938c8e0b16845b1423b8e0a23c4b8d824d1dd208ea4ebc6bd0dd60d9437b88730f4e5ba472490f691e31c1495d8ac7297a47f42f189e32e411c16a5e8ac70b2e49ac11d815d2202213c7e59721243247f49e6954b22051a563648e2288470d543dd8769084513462da814d11e107ee0fd8c16850f370c85091e284430844a4240b18dde02c4b818d9a83f7275c5a48221042207ec56f8287173a085ca188c84850f3104b398221042207ec56f8287190a13443578c4106ba0d3441985d397d216845328c7c89a3197c63885b711560dac2be827923ae0524268428783f62b7c110821113ae50c20fdc28703f62e72143c5d30f623f2c3d9878d03260a1cae78c7104422d24620835d069a085c16d866301523214b4882910d1609b42e6c5cd0ded174eafb8c40850f310414395f6868b13a477f42878f660a1c5ce8c4106ba0d341a28af319050a1e1108211169231041ae834d0586085c3d987b1190a1e9c7e5885d18fa39441438809068605e434a8c831df21bda110cc41069a088456f85d3173a2d2416d82c30f661e346aa8c7106ba16941a289b719062aec64245d384422b7c0fdcc4106ba0d344eb95f70b4a1ecc3d887b91f96205c1a28c8303f616ec2e185c50df6174c49e866709921a120fdcc4104fe07ec0bb834d06ba57dc3d9834519061e4496686ef17c107eeafb87b11f961ecc3d3835d220a202434a81fb2be21be42df878a868b16f40bc8344844333cc4eb8c5d0e0a088262eccf318820d746428d090cbe31c42db86f114ca31f462e813929c62bdc7c58c8298bb02f42db86f118820d741a681bf02ee0de43d9880515ee43cc6414a658b6e2d240a683bf139a31744508a6528ba33fa684cc850d5e31041ae834d1a1231f42d0913c9a1332146798b4918820d741a689d7029a48741ce8a1f18e20efc4e68c5d11423a945328cffa14e01dc6a04cf3969231041ae8b9d05861ecc3d8881f0f4e3f2c41b8cf3190a0da433085fb0b4222841f68c7c99e731045a482c30f760d344eb8dc3194631c45f48c7d0cc61ac43764be1988256dc5f0834d182d2f8667993c718fa31c42778be127222b7a5f0c6b11882494432f8c850bc657cc5f086bd27f6305a679cc41190616f460b834d06ba1bc46798adf02f257dc1a287b299e731041a68c8318e216d463e84e119e649e46424cf398fa538ca5b4ca3a4ba36ea5cfd15b19112aee2f185af08b613bca7e49718b7a511c86e915491670b3cb10488d89ce2e7c679487fa4c606f468b473d86be2bd239ac5892d4104de35286a7026d1a862d285d68007000c6f6469f8712478a308c2cf0c0d160635e83112b26414a29bc5511f15111e1b28d24872f1bf4341430d867a17a4364906b1c420e5c76180592b7d0ba620383cc858f1aa4350900a855b2aec7f941879ebe3c847b08d271eae00f4156840104b24a82086c1ed0732043423091e3282a03c406f84c121424e4c342410d83da0434342864f0c0e19bc39e81ed021a1a1432786070c0a01741cc809f030e0b1c27493ef0446357449282e70a7658ea163c581030e0e640f6810d0d0a193c2608673013e181c302805d07aa0fe434486fd0dde35846ae938f124a)) (q (ReplayFast.packedGroup 6 0x37449b81111b663c5c020800f0e4e036c06e80df126e36cc0858d07006e00ec1f28f2901ea484c9dd80af1e463c9c231936c801f03546f880db01ba037c49b8db30216341c00788f10e3645b40b4816f1c5e3cac29680f91e49035601d800f1e5a065c6b48e5f03920bfc06d80dd01be24dc6d980910216341c01b81111e2e0f94794800f1e5a12944788d1f1dda45ac6e482890e320ac415587251e623c3c9dd86531e4d00ee00781970d520f94794856d0076035472f858f0b5e04146d981951d1a37c408581111e2e04a402c805b1a3e3bb41538f23051211c45734129832e15b401d80d51cbe04146d981951be2003c9f781930d4e1a8c8d040d5832e00ec0c9916080770f94794800f1e5a129447880f5020a36cc0488e8d021604446838f1700c600dc2e580f91e563c94094852d1c5e0354b648e5f007604cc0558f211eca1c8a06ac03700c602443ac90bb0e361ca406a916b05ae02aa099c1111e2e042c683819711e24dec01d81a710aa05a46f84129801e03e47928f2d07ca3ca42e58f2b039a14b4717404184fe0a241418eed1e1e080413e403b832e1a8c35480dd0265003e1f28f29001e3c8c02088db1a0e594438b87c70e861ef466a8f250a7238bc01d90b31e42397cb838df11d1a35a42b68589278a3c9a020c8db001e3c8c1f28f291a0e04a479280df01b6037474689371b6611c402041298a4a14e4775400f87ca3ca400780d309463c9429c81290662097479088f1085e3c4a12ec1970d461aa447880df01b6037406b8d071d1a24dc4bb8db31e2e147c01b92a1026709fc141820b1e1d04a61f28f29001e128c79285390a4a3cac0948d071dd600ea007c00f214e3a32094c54b032e1a8c35480d700a204a42a28389132e422a094c1970d461aa4195812f0a7255d201dce8d11e2037c06d80dd126e36cc8b687170e8600ec71790b321da397a01dc197065604bc8f5400f832e1a9c35186a911e20f9479480df01ba035c79081051b663a3408589771a0e3c5c157800f1e5604a40e381cb1cbe38bc29c8f2504ba45b438b87c704325a141c08f270e6a04cc231803a84bb05bc90b8df08253341c01b80630122065c47880f51032451438b8d1f22da05bc17f8df0801f3c8406b80df01ba3a344bb8f17055e04146d9810b1a0e00dc0318091032e23c407a85250a523c9471781cb001e1cdc8a281690fa2347c6f89685040204a46ba8f2683e7424c7954197832e04146d9419791b6341c2938f2b03e60f94794825d1e46065c7758e070a723c920cbc25d1e46065c06b80df03e6037474689771e2e236c68385271e5623c41f28f2922da332c38b872105061ef43f98f0f21963cc432991811e4d09760cb80d701be07cc06e8e8d12ee3c5c46d8d070a4e3cac47883e51e5209748b68ccb0e420a0c3f98f0f21963cc4329872f09423c9a12ec19701ae037c0f980dd1d1a25dc46d8d070a4e3cac1f28f291dd605bc6f881250a7614e429990cf1c0200ec792419781ae037c0f980dd1d1a25dc78b88db1a0e024403185bb11e20f9479480f5192a118c234847308ea11c47938f2307165b1c39a8e5f04e63cc425382b104ba45b438b87d9103219b40e386bb21be0a2c0cb885484bb236c68385271e56035c775816f1be2016c12e81250c4909ce23181f307ca3ca42348f2708e23c8c1c587351cbe5b1c2c2893101ae037c06e8e8d12ee3c5c46d8d0711e2194c78782ab05061e241398a7f0f09097606d80d700b6049412e4789868256cc790452791b604146d983e51e521e2479284a303e6037c06e80d71a0e3a344bb8f170a4e1cba020c3e51e5203d473087f121aa335201dcf171dda00ec89380408a4f035c06f81f301ba041474689771e2e341c6d988f114fe118c0f981051b660f9479484691e4e11c4791838b0e6a397c2c280d701be03743c48f251d1a25dc78b84a300d2149c29486ab1c5e193c0e2933d1e6104160828e8c8f1314940f9c3e51e52037c06d80dd1e5a1294746810b126e04446838db31e2e07cc397c8f107ca3ca407a913f13ad07ce07c8f2501b6037406f83e51e523cb474689371b66172c795846908e23c9c79193151c9d03e606d80dd01be0f947968e8d126e36cc08881f31e4e1cbc07c86848e5f07cc79380db01ba037c1f28f291d1a24dc6d980910216341c03181111e2e23c439782831e1e194c79885c123dd1cbe06d80dd01be0f947948e8d126e36cc0858d07094a23c407a8cc3108907ce1f28f291d1a036c06e80df126e36cc252838707ca3ca423488f101ea1fba07cc1111e2e042c683809100d20f9479484a511e203d406f80db01ae118c23886530c9e3c8c787838b26da0aac07c878521a21e2438d872f26be00ec0e48e2f00ba397c096825c81f30a0c155806904e24a0c0f98eed1aea29fc07c81c9039a397c0968e2e94ff1c6c4eb4a1f8ada4db201dcd071a3e00ec77649d7a32245aa48ec41b1e5d23c61f28f291e5e107c68388db82163a32382c7051a0d22ae20c8f2e90f7332c14186531e1d1e1e9cc8e5e8e0b3c942bec40d1e5d0f960898e8c873714a4717423b869a197c1d38a1e847354fc6e1420d8e0a08ec1cd82390476083437588db11e254f41ad86bd19ba0b6c933837790f64e8211cc37704760c2c38281bd1dd208e21cdc39b08b61bac1b289d70cce259432d85bb04da) (q (ReplayFast.packedGroup 6 0x23d486c8db283630204791800b03263b5c6d980d383623a32040c03b06620fe4024800b00b610dc21c842b1a0e3c940408e2f01a63c9c09896851b661f348a4901d01b306b412e40d39a0e3c9479582291e5e0e2c25a83db03da4b041554081801e1ccc746403b80920204791805b03d23cb474681d7007604940f89197034e06cc36582f323ee0f8c8678d752032462201dc03b1c5e036406983312c3a3a32069c3311e5202047918e8d08e60fe400580d30196129c25184a10996042c7988f251e4e3c5c2178f2f0a3e341c8d5871f0f2e21ec16f908d1b6511ce0f48f2d03ae02047918f290662002c007842f09863cbc683859501fe03cc15492cf242e397a1f2c7c70e860f840098158875b3cac1bac5cb1e5107a679480d90b963caa040c0d91e563ca40558e8d222e020208cd22b216502060078e8d03ae3ca4683837503d1002679783df1a0e002c86a871b22da01ec0408db30012147c47a884b23fe3de206cce8d1e520cc41fc80490016003c1d68f2300b610ec2168d071e4a0f947fb815103e23cb408c8e2f01b24eda1f2cf2f0b2a3ca468380ff0016064c0d88db3006e45b438c8725015a4a9c2318f27071626ec9ac43ad875a445c68343ad8016003cb2887170e860dd40f481d303a2097471743758016064c0d8837486633bbc1984375a3e236ca1a0d0cd1e5d0cc619880490ad50cc679580490dc6362a16bc57d026108a6005848f090636cc1148f268157172c796404980923cac0558f29001e172c74691a91e590a2e8598e2e85073354021847114f101262b18048847f425c683404981563ca40248463050501260558f290a223c8c02484f90016003cb268d07007a594438b87190e861f0411f83ab1e4a004c292852d1e5a17040ac8e2e8093003c1fd84131e4a012468342838a223c8c238828a84e75944232838527561c62055c00b001e02ac139828305ae46d47ad8f2d22a20cc48a6932727c50cc69028e8c85af09cc1418f2707f23c8c1c284f9001650848d98db3008611b41d587bf0f8a1f1c390968522da3c942198d06850702ac00784b509ba0a0c2b18f2a850702ac00784b509ba09cc2a592811ff2152c22291171d1909ce055800f217209cc1fc8f2f05063fb425a82ab01da0b5c9f7832b9c663a3216bc1d71d190aae2ca8f25001e03cc65a82a91e623de42589710850709cc79784391a0e0fe4055800f21723c942898f2700165a143e8872123560a0a145ce8d1ace36ca144c7ff0ac109ce055800f00b654ac89d84dd1b4e12ec1c7425da166397a114c40b02631fb48b64105a59e38ba055ce8d23a216cc00580ab0a22120c7958f27284e142c2c68f2d1ad2397c2b88a430ab235bc52f40ab9896341c0058f2323ae3cbc28f813080173a3412e8d070016003c3998eea80173a340f5800b1d1a0414794825d1a0e3cbc0558419081a3c8c79290c10a5a16dc71781691be21444935856a8157002c0c98e8d020a3ca41148db304ba341c01b80f7015609cc86084630b6e02b4393871b13ae0a0e8eb8f1684e73cc4797825d020a3ca474693df1ef22ca428f90ab1e421bcca138f2c815708a46d9825d1a0e00dc07b81051e523a3433e84bb1e2e21c44eb846323d9002e1148db304ba341c01b81051e523a3400783f9086210dc797859509ae1354055867d00fa3c5c28f8f21055e4a8413f828305123c3c0058eec81573c8c7928f2f07f2064c1148db304ba341c01b80f71d1a3cc47bc84b119a21f243e787d10e4a203c39080ab13ae45ac13f8f1710da47ec1678f2123b619b212ec1051e524654746825d222e37c212ecf2b1d1a05acb5c8e2e84533a3411481b11be2097468381691c5e04148bb8f2884bb3a3411481a9036237c40da81051e524d4c21e8f2b02d6464c71742299d1a003c0f480831a0e3a340e98e2f02d2462c6f841059d1a07ac0828e8d001e06c46f882291a0e05a43998e2e8453020c082419792be1a12082c1051e460974717827301c203bc1558d071dd605a46f8805b0a22065c1c4842d27ea40841fb85210bc235720cbcdb31d1a09cc0e88e5f03ae3cb479282ab099253641148f2703aa3c840cb80e1021603ec1458f211cbe194c88a8f0e85570414791800f04a108a6234822885171bcc7984273832e443c746425d9d1a483c0cbc00f020a3c8c1288d07032e07fe20f8f2e832f065c0c98db3001e041479182511a0e00dc78b81ff1dda347c3bb91271e2107fe0cb81931b66003c0828f2304a2341c78b805d04ba3c9c04f838b13ae1c643928db103fe3c3a12ec197032636cc00781051e460944683803708d2128409441ff83fe4b120cbc1eb1d1904a607d8cc301590416007810507f2104c0458d06820b36cc238839d09923a340828197215604a20cbce8d021611c407d819704fe241a0cbce8d021611c407d81970326330c8de4197a93a3a32094cf210136027404f8e5f1e1e125c1a08944820b04146838f171b6629fc23887270fba1fc4422919f05063cc4787865306ea3c9a082cdb3020a013c0268eed1be23cbc2fa804108e2010c09481971e4a1f0c21a83b109fa3caa0cbce8d0e4e46f4099c193032a1dcc72f412988e2010c1c183ad0f7e1f1c66a410b894e12947988cb71e590416007900081f311c439540d5810636ca020c00f011500ee2ca8f2e801f3a340cb80df01b6) (ReplayFast.packedGroup 6 0xfe405584c903623c8c79784fd033238bca138f2d2d0e1f243e6909d100232cc2b08e5f02ba486a0cccf25070600546f884fd007e002c64a811b039206649bc80d10dad066627e803f0f921f0484e83ab234e168c23b8199208907268af901f2d0d02ae79580151be23ca400981951cbe02ac0e1c589097e406a09fcd0701ee013209ecf2b002a37c400784871ff223cc09e842b08663c8c79791e31a0e13f407e8f17249a3bb443685f5167104f624384bd09b901367958f2706ea16ec79580151be2341c01c800b001e12d402684dd07f201ec38b871d0f8e1d0c3ec880122be38bc09e90b91e4a442c79782ab07ce070c0ef8f790e623c8432991da827b12d400784dd07f23cac00a8df11e46478c27e96871e4a3fe44798e8d1e5e027c005800f22fe0aa43398f31096619b43078e810ac1013600a8df10072002c0078463090e120c6d98f23082e01340c981951d1a4e5472f4129882e03e627e8a40815b04f472f404987163a8c7fc40139e5203ec00a8df1007e002c0568f2b00923c8c20784fd237a03e439380130a7901260568f2b1e5200546f8803f00923c9c23484a1123a04a2024c0ad1e563ca40558e8d027e00ec1c4800f0092056e04f80151be200fc005916d009a118c7fc87350ada00f472f413f815a3cac79480fb002a37c401f80a100163c9420184a30252118c2348f27013e0e2c746813f12621cd42c296c71cbe145c2b6815b1a0e00f4174415b871646fc0869334827f3ca408cc0ab1e5502b679480151be200fc08c80ad1e4a04fc8498f22827f128c0ad40ad81f600546f8803f001610d4292852d1e5a38bc03e811b0e8a1c9484e91bd015a04fc791846309f201448d8415b88e20fec09441199e5200546f8803f0016341c8f88f230232013423480091e4d046679481ff1a0d01f600a8df1001614b4b448e2e80e7003c2458e1b013e0e2ca6f92dc80130e2c04f800b001e024403983f9085a10ec21b8f251a0e34ac7948f2f01fe45b425180090e2e1fc43e383e107ce004c7bc81ed098238bc2948f2d1d1a01f48bf4073802a37c40058073007614942968f2d1c5e073489b901d0e3a45b48498d0680e701cc79484b5090621c4746407380e60464683407381f601cc79284a3002a37c401f838b00164da403d873f21761c5c38c87210f8e1c943f983e1002607b471785291e5a3a340ad8e5f03920654659936b015a215427c856d08c609fca8483d325a6562a0adc38b1e4a01cc07d800b002a37c401f807b0e421fcc25187170f8e0f8400981ed1c5e07642948f2d00d2024404f800f03e61304079807d80fa0aa40ad8f2083e73c94251800b002a37c401f80fb00f61c5c03480911e6207cc79082bd02b507ce00580151be200fc07d807b0e3642ac78b85c1267907b60059369203a128c85993b71cbe3cb48a587348233003c046407389923c9420181f329b100ee1fc800f007607b4039403b87f2003c796803b011a046201dc3f9071612f4007821b1ff2160c01d84dd1e5100ee00784c9094a00ec71784cf03e23a346d981a91c3500ee1fc80150a5a00ec7cb805107a9086e1fc84bd001e120c2458f291b6603ec25281f11c5e023401d41f1812200546f8800b001e046c0e687cb05520caa08ccd0703da0fe400a8df10072002c72f81f108c6120c2458f29007636cc07d8e2f032a046405641f188fa17a47fc93ef126907b61fc800f0a4a3cac20e8f2909063d6a01ec0151be2065408e87170e321d54392817d002a37c40ca800f0392071c7968f21097e26144af803c83630e2c02884392701069e2b68fec82835a1ca8e91a681b315c49b540d38d123fec30340cb886a022a040cd072ca21c6484e814080e7023468340499da2341a01ecf0f1b623c5a01dcf291a0e1074a6c852d1e550056005800f06620fe401d80811e4600f400a81930092118c2438db300860134683843310823c947178073015a1c9c3918747126642cc3c38f2c80e70cc401d800b07f200540c9804908c600f42438db301023c8c021804d1a0e10cc792914d1e56003c4208e2f01964de474687cd034e407412e404da2da03dc8f64049807600f40268db3002a020479183310092002c74681a7036601cc88b8e5f07f2002c683844522da3fe438b87910a721d0c1454073a3ae45348f1851f00e501360698015807a00ec0078015090e359200ac00f047e36cc026801480e7321c4fd404d824e397c19883f9001645b438b8743024a0a2a00ac073009200546c188f4802b3cbc6d9833107f2002c8b687190eda03dc0408f23008601240a880591dda27642fa821d043602a400a93b4807b0204791833107f201240078f27009a04944208d071e5e00f40a8805300b207b46d9403d81023c8c007804d1082341c01e8f2706620fe4005819301a636cc8b680f708da47b2026ce2f1e4e0204791833107f23cbc06c8f2b0362014c02680591b66341c0f6ceed11ea17d49d640d981023c8c01d833107f2002c8a684311a0e3c9425481312d0a458c6d987cd0a3e23d480e80d921b106c67178f2700760cc41fc800b036210cc79296850f9a40748598e5f03da069c74641ed80160cc41fc803b08663c94b4287cd203a42cc72f80491ce506c67178f2701023c8c19883f90092002c683803d036207a438b8743216639cc72f41e99a0e002c03f916d0a3e)))) (q (q (ReplayFast.packedGroup 6 0x165400083891d1a003c89b90b3039a397c79684c32bf2018c7194013800206640208f2b00263ca40048f27002a37c47918047070a103c23284fd07561efc3de91808083000400780ca80270104000ce8d00123c9c00a8df100163c9425480010092064c009804b1fde3c8c8ca8f2b279213f49bc87c91e5e1b8c84e8a59234e05746f9404b9e4a341c2be80151be200e4024819300123c9c79283871d1a002c0988d791b6642740d480ac8027012c0248e8d0326004c6d981b503520fe4a6c870d0109012e0248e8d0326004c6d98f290002013407f804a809b00247938f252d0a1f4439080491d1a064c0098db3000200546f8800b2bb6012e83f8d0680933a340079005000300040048f271e4a0e1c2548049279e1d12024c0091e4e3c94717800100965a141fc83870952012400a8df1023601a404b800b001e5c4c85997070616397c790917b1dda011422787dd0e0607dc91c8f0e8097002479383870952230a024ce2f1e4a002479380151be2002c68380390e0a0134b42403baca203fc01d4001802a37c471780091e4e3c94254800b08c6000479480491e4611b46d9804b1a0e4c9c02391cf009b1f343e8901d0e4205fc89b404b802a37c408d80091e4e12a4746800b0096488c44790110326397c79581c507fa469c1f28738809338bc0008f2908c63c9400780491b66013468384391eb63cb40e68e8d009a341c7ff8f2b002a37c40048f27001644dc3a687d12d0a1024797404d80123c9c00582d6809338bc0008f2908c600247938f2509523a3400a8df1001645240d481b51cbe07140248f171fde341c01c80fd009a3cac21b8871097649ac9ef8f2f1b762282026c40b00f60f9438b4049a4064522000c463002a37c408d80091e4e3c941c380691d1a025c005800f08d211946d98f2300ae42f496e888f0326397c0e2804901fe04046838f171ffe0a6414e8f2b1e1e3bb400081f7237101260e280151be2046c7928e8d00123c9c02487450e8e1d5c718817d055215c479681d7126e131c79882b1056e3c5c14c8f0e8093071400a8df1001644da01ec11d1cbd00ee39087f31991002674680151be2002479180470076002c00780491b66013425a8487218221c479283f9087a01a46838f2f007a03b415480811e62500c7bc8cd1096211ec91280c900e5020604f8cb480e7341c00590d50fa2435c39080fd00fe3c5c926886c807b00ec02684b5009236cc243887107f2430479280091e46027c00a8df10016003c1408cbd22fe3cb48858e5f1c5e047401e404d809a3ca2031c0ed1e52341c07f8063001e01cc79081cb2c7a042c4be8f3b1e1d01ce1688196809b0024791800b00e61c5cb28804d1a0d01ce0048f2300761f1c3a18cd51e4a149403e8f2c809b0354024c03b002a37c402491950266004a024c0a100123c8c01d800b1a0e03dc02485251e5a01f480e871d0681012668380091e4600ec00a8df100163c9499383cd0e2e1f1c3a191cf01a2442c89b839a807b4edc3a687d1239d002601d8073001236ca01dc015007636cc026804b017e00f4791848b085e012201ec0c10326013401e8e5f01023cb400a8df1023a00ec6d98f2b0016469c39c874322be02ac71740c1807636cc026804b01023cb4795800f0182121c1ba40bf807636cc026804b1e5600546f8800f1e4a02fc0608463090e122c7948f2319aa5c2cb3f40bf81023cb47958f25002a37c401e8e5f023a00ec6d9800b032605040398f22809b0204796803b1b663cac2258d07009a04fc07e8f291e2e3a34243813d249a3c942059203002a37c4005914901d63c8c27e82892d0d02ae83f8e8c810300ec6d980ab010202f40078e8d1b7a0a02040c0151be23cac01d8db30156122c79184fd008e121c794840f08c600f472f811d0016003c04080bf0326469c3a087c5076217cc90a8015007636cc055848b1e46003c6f8803d1cbe047423184871e52020405f819300163cac8d38047081e13f43a087c507560e0404f92ec810300546f88f2b0016012c04040ab897e00546f8803d1cbe047401d8db31e56002c00780ab1e46056c06280c32c72064c0108d07234e1cec2308739019215b48e0415b802a37c40558f23008e00f472f811d012600ec6d98f2b0016003c13f815b009601546838eed00c6105c7468281055209dc78781f704e21e1438d87032ca201ec1c18f29027a3c920adc0ab1e4600546f8803d1cbe047401d8db31e56002c00780c10326469c39c8e8d036a064c72f809f002a003c0dd828104ee3c3c8ee8f21125a1964a5a929106d902ae01d80731b6500f601d8db301563cb42c4803d259502ae05583ac827f341c07f804c8157003c0558193272a3a32055c0ab0b060054479800f007636cc2438f2b1be204fc8a4948b1e4603ac27e926b15a504fe01d803d1b6502ae01d8db32cfa00f60d48e8c80773a34795809f002a37c400580ab1a0e03dc01d8f25081645b409f8e5f032a1cec01e8013034e3c8a09fc44b015604fc0e18f2c8077112c055813f1e5a341c7958787072203dc00a8df1032a1cec0ad803b1e4502ae05581b1008310cc02041b1815612f400a8df11e52004c0c981951cbe07448038e2f03624f6479641b181f612940f84199801e3b42055cf2501563cac00a8df10016003c04380511e4649bc4cf40ab9e4a3cac00a8df10016) (q (ReplayFast.packedGroup 6 0x4424a5d865f13d627d427595d0810b27c41a689ee8027478c1ce85e3002603fc36186fd0a96021410689f70c0e04fc27f84df1ac504fe00987fd0f7604fc4ec908713da5a7c4f8413f8fee204c00980ff0dfa463c09a854b010a04fc4fa838d249238ac2dd85bd2b0e27e209fd53f002503fea508012810b2654009c889002602147cc813501fe4562042c9ff24c2214400989ff0d5a2224a0a9279044608ac65189d913d6222478289f5287604fa009c9ff002642fc10689f5010a49e44f5408593fe198c982834f13dd004e14089ff217e498442c881710a21fdc3b1820d13ee004c6dd89d913e2175c4aa84c9010a27e2009c3c109ae004c2244281a14615aa13dc5e3226509ce0f5810587fe0412138cfdd0bc226ba094c66f0251042e0e8810a808f1af4023425d87f60a0a128c13b0a6d07560ea875c847f00a449f41d98b560762114c55b2a5908762cd91f8843717b47dc41ff80560f3a0fbc6a5201907ce2f1955683e31af49fd41ed85e650ca0f4c55d1e05077e1a68fa2831f4b2c0c741d98cc612020e5c451280d07261159598838b1574ae541c387f22df20ddc5630bd506c62a88c99074e514a09acb13117604d40d88b0520aa2c4c1a6804103320714590865f037608440e18b231afa169c3768833107a453a0e2c1b12a7e04d20ddc135036254fc02081991642197c0d881351d862bd435e8b130e7a070cb518b251f4a0d345824041826a2394a188b13044e2b941a981b1026a06ec59189f3041a010437e939122ae2c949368232838704d40d886af0d62066459181bb934206eca2f413583862bd409a8ec30361070e5898a6f03621af41af81c516461b0c2b284e703860c5cb4f95530b761ed43478d7a8387070c18b41c5962629bc2d286b1062e4e2c0e1c5bd164a04d40d886fd20822c8432f9415033104d653781b103862c8c09a833d060227cc0f5813b16261cf41b68de0838706c40dd813583d604d20ddc3012a8e1bbc4c941b586ba20da0d8c9f316562c4c8308b04834f0574880419997ee307c1ae834d0332316c5f48bf08333421c73c8c1f06ba421c5e186fd069a2c9c62c958123d21c4c16a887929da4b0a060c0c12829065e3fb8805009d04a62f486fd198a04a4341417f87f218fc03b90791a2505f6936815682b7245c6dd41578baa1f5c304414189d200949a08e19035a5a9a09fc3cb0b66247c874413d8d3a0d4ca0f87b282670dacadd82a68263291410b8a048253583ca47411da6a6022cb04883e81970d5c065407baba601ea08cc6fd0cde32ec36d8682821706a4a1641059db23b3c2008cee815702ac5ad40ff828e053cacc939680db118c03640f981f22af472b40f993d22b142aa8ad281ef02644d18c9d11a10366b03860681ab523c34040d38d764e82068c5e50c15032e2d586630e0d03266248b83158a308c05482db1916412a062ca512d8627a2061d60528f103060ab967a817f583498340b996d60d745bc40b396fe53fa056c3bb07b102ae3248bde810b16bc2d0903708b60e7424c84ff0142137c551919881031384120407f86361df203ec8ed27b901ee11b800080e72d2422d8f952b4202cc05c862519be09ec13740679fde034a031cc4d11da17e2027c4e10af1013635b923f0c35012eae98000809333e48c2404786a60b6c1af93a0808315445914015a946216a009c0150c1a181c21783c908761a9c9e88013213e3412009c0150052004a01ecedf1dcd005600a804f2712566201dd0270a8d00568f1843b085e180c1e084f3009e417c80082e301b6037c37795a72116043400a85470a7e04bc26d4015867e171c8c48185270d004e30686070792094406b8d04801f3814762400b81c2077409b8034801344c49ff80ed1941000600080091e59000601e8f2300020104215803b07590026746801508c600f47918001008210ac79480091e4e11a46d980570016004c68380ff111e397c79785950942003c0eb84c301e614e41548104802b002c0098d0700820fe400a8df10072000401e8f2308563ca407f807b0e421fcc00491471e4d00f601d8f2b00820fe400a8df10026341c01c8e8d00123c9c00584fd04e63ca401e871922da01fc0f48db32406147a01ec0151be200ec79584fd0016004c68380091e4e0e14020803907f23cbc1d78eed1d1a003c3e0909d0756118c2368db32916064c0d4803d234d00ee02083f90026341c00080091e4e002c218842d1e5200ec79140418026341c0208f231156012479680411e4600546f880131a0e00e40008e8d0016012c03e901d0e3a5944aed916d008e3ca2025c0411e4600546f8800b1e5649bc07c404980823c8c0098d07000200546f8800b0a4a14c479585190251011e07e8db31e2e480c0f440418026341c00080091e4e00546f8800f1e5e010479484b71fea011c71791b71b6603dc02484211e56149479684ab039a01f40f887451cbe1d5c06c4049802a37c408d8f2f0b2a004c68380090016003c8b687170e860564b8381cd1e423cb44969226808f00047fa84b71e5e165400a8df10026341c01c8e8d00123c9c04b800b001e074c29c917f1e5a0aa425580471e42073c71c80671e2e147c07e908e808f3cbc2ca800f233617a4abb40418002010471785390a5a0462020c00b0026341c797841f002a37c401c80ff00f61c5c3a1871b0992) (ReplayFast.packedGroup 6 0x2fc723809d1eaa0c9419082b3013656e404c8dd506160c047a48f0d21fa21ac89240bf8132375404e8f55013639dc7c1830b26c21d1486880bf1c22047c18f8f8f2b720ad489283011e19047e04d8e7726c21d2c84d809d1eaa3d24848830121f902fe185809b1cee4d843a5909b0e8a1c9408f809f1f5e02646ea809d1eaa3e0c0ca803f215e05ec7d895b9063e3d247c8935b070e0e143078fa91fea3e7a040c04f1fbe56e2027c0150d86013c1408014809f28b40408a25009e1aec00a80bf145203062d7926a817f02fc2a589bc809f020451288930cce013c1068599055628a45a493dd08b60814312404f8cce005437e86830cce02045129375002a438415e82d72402204c15880c11456046402780231f56253c6af840103e50b5e40d87bb002a199c0408a250dfa1a1c16a8fe5281e0dfc51042bd944a199c15880bf0a96173c26480150cce5242158c5bb0b7a259451441f3817e00542b28a270a96013c3fb9289046619845148af31401020651680bf0a9600542d182b10cce0af408c84cd018228ac96392d10896209404081f281831bf406042bda0be0052158c0150562133482f8118856328b435d80bf0a9600542b38119056216ec37a88cb1c550ac605f80150aca289c2b38119209228a427785a308c628b437e81f3089611f4963854914561b7484a810c83e702fc00a8565144e159c08c9049145213bc2d18a2d2b8a33c4a0785491fb228ac34f9488817f005405f86ef231902fe93580148103205c2dd8e2a80c7158c2af404f802a013c51580130c8a18e408c8a2d0dfa1b048ce96212dc633142189382809f005400986fd017e28b431f8e5a802b28bc00a8a2b009e018c0ae81370cde28b431e801280c702040318851009e289400a8a2b145e1ab46dd89dd1e0a49e4500408180c6215c41488510fee00545158a2f009e289444985a30bc6245cab791e301b2289caf78a2d073a0edc04084ff14521a5c4df8a11026e199ca9c8012826f37441b6810c80c74404517404f802a28ac51785e3009e361408c86470025013e00a8a2b0bc6013c5138a2f24f2505411194f908b644040408a28809f005413d8a2a802b28bc158910110a2207c09b81f3037a0bcc00a8f9309ce492c1ce82110bfa1764af94015802a2804513813703e616dc51782b1220221443fb86f1009e04642a98af71451013e0f98137002a28045138a2f0562440442888050fee224c0318a290b3657bc0274015945e004c1589101002a28820f9c137002628bc158910110a2207c51281f31402559c98c8119074e0fb451341f3944a197c09b8a2f056244044278fcb10a2207c44981f31422288419f807906da515ca6f844d0cce17bc5138657074e0e2c7af41f3944a0bcc15b8a27029a16d412b83ed03e64d2215bc65f103e169c1d3850320e504de51782b12202214440f889313ba09341798137144a03ac32f94db042228044bf821f044a4f0c5164137a81e277451782b12202216440b8851026e289c2d494bb140257bc5798955145104de517824d13ba0ac435a8ecb23a2139c36582f3112619845008f9b04ae4d244438af3028e058c0c78136856318d43208a2d2ade0462155c5a513b90a2e31c82db042e174a12fc21f054d04c61a695e88253278c34e4119823206640948a491462004c0988a151b7627841af83552e0218f473c8a46826304640cc85e311364172094c013146204640cc94150dfa421c1138a15140a011c33380c0823328c444d828b149204a40988a47023219bc18641319e6e004c31c85db0516292437e86f10b2e04c4a36865f147e54fc663904113c229045218df9144504a600981310516292437e8a0502520d4c3308a470bb618e49d2946c826308441458a490dfa17cc357801302621bc476180490b2e28544cc811914460db4523834d290a47a432f85f705aa097c51f82a7092634da145c28b0c86004a145ca2305130d349564283962e190c88088511c06213c7e5899d0506199ca1a916527ca0a2448a8c2f05ea087c1078209268d0a0e58b864322022144701899d1c420a0c144c96f0b7616f461785b124423a642c8893d044a2992141c20d162e190ca4180ff8d6a518a042c56b1f65004e14189f101fe27fc00989fb037a057404292ad13dd0a0e07f89ff010a004c4fd86af13ea197c2d18e0310a2069c4f68d4313e104fe019958281ff03fc4fa85a3027d03fe37e8fe501fd04fe09f828113f904fe00989fb13ea02147ec905f026903fe09f80ff0503421c08c40ff827e03fc8dd89f713b2021400989fb13fe09340ae81a71fe6214432f880513ea5b8c4f7845b04d227e209fc0ff237627dc042801313f627f409f89ff0d6e18d401390bf002627ec12681a710b61eec42c8817010a3fcc33089d913e20a042eb9075207e0dfc2df8798827f27f482f813513e2004c4fd863701fe27dc1d291bb13b202147ec955f13ea19844f58af313de37e44fc40ff81fe04d409f8281802627ec320910110b61eec4f895f713dd04fe4ca89fe81ff03fc09f89ff067a27c44f689d9002627ec357856913ea197c1af9552827f04fc042801313f609340ae8ff30cbe47444fa40ff802627ec14089ff049a057407f42818ac61b8a07fc13f0ac6004c4fd824d05e603fa09fc56313b216ac554928b13e903fe88088510d6a021400989fb1112))) (q (ReplayFast.packedGroup 6 0x864a6993f082070cfc0f5952b22763fbc0b383731e3a01e475340f59b3a11b412e8eaf2a5644ec1b9818b1d4e335c764824d1599014619f802f0052007401894ce804b002c01e808703d60cfc02b80111d56367401d84f9004a014401896bd1aee3aa412e8eae80a3002c01d803d010e00940f5833f00ae00447558d9d09ce13e4028851b1d5209747578485021e53cc5f84051a35e2fcc7f6805127e22fc2012c33f004a46bca004011807a07ac01d800b04fe14b42928011013e3fe423e8f9b1bb20092008ce1f1d6607346ef811b1b3a024475684ab002246d407a81152116043c74f8ea71e3a0abc3e540119d5a387c75981cd1bbe046c0328d9d007e004475780fb0ede11a415480af0e4e1d1c0af836721f63a9a043c03d0076002c273926f010e052c2a3815b0205052e01d926f2d7a23cc273800b00ae021c0a5816682b7438c8128389096e0f5c02e80eb24c63afa0a5c0ef2a564db4081921b03a60cfc008ccd71bbe3abc7598d9d1c9a004475641038a8e353c2a1408780ae00f4005808703c2075c0ee81e3067e335c6ef8eb11b3a39347538e1f02d642d4949408791e6139c28b926f1262171c87884c3010e4f4432b4087801600ec93796bd23d5015e01e92230076002c02b8d671aca35ac06d8087214a040c7b68bf082071444a6a8d0f07123dd408c408780160cfa02bc00b067e00f401d800b244607ac02b8bf11eda53cc08491b480af07ac91180992d7a46bc8a480571c3600d406d908b0712059c78e811900f2390201ec4e7029a00f42da81bf017a00ec82a800b067e3954ac6808702960e4ca058304807b053401e40878b6a551c01d8dba807b16d4aa3800b067e139cb72803b0de2056c0c3808700420e2c1c4838f0cf22fc4697803d22f6040c886408789ce5b9401d808707ad061e2da95470de2056c005833f00762bcc05e89cd221a482c0e890e506e64a54985887f17e23e6c23e8e40807700ec1e383c50ac6002c27383ed031e087caec81950052035c070900102ce061c06b80e103ce00a40b3833f1a1e22b412688a4832b063c005821f00760ed4173934503d20cfa0c7c03b078e0ed4442899b110a0fb401d83c7076a4744ae682e6830f1b0c8a9403b8ac6002c13f94212736408c94081bb0dde063c17f824f194e07b419f8d6d2ba657441f5803b06da061c0ca92628077468c883803a849f063c2b19281052e40ac8e8824f09aa19f4ae0424f8ac611220f6c3010dbd063e0c781e98d8649120c7c00b2736221419f8563029e07b4181418d806617c413c80b08297315cb7240f79eda53cc89d884c816b027c47340b18cb24a8c32e40878036482405b814b298a02c41528dfc807b4d4c7a6808680171b2c27382f304ae57cc7cd85f10bde02d401e818d02c626b4005939901ee0cec87790b70cb503de971944b0cb502d627395f30bde17c41798f9b04ae051c173901901ae038407188850fbe4d341808f1524e500f627395f30bde0bcc7cd82570d9600f40148163288a22342b183f726e203bc97190b7067500f627395f30bc617c41798f9b04ae1b2c443809d0b2a48f465387df119a52d405a824f0cfa14b401e40b585e6139caf982570d96063ca27944528aa158c05a88870112026c04e8ca703d652d433e8e270b66143438580f70332263446b81e90231063e27395f30bde0bcc7cd82570d960a740c68163135a5a4c2b1818f0afe2bcc8f2418d831a221a14ec5ef028e0b9c0c6c97b29e902d636585630a1e14442849445016a016418082ff29a64d2444395bd1b8a475c65340b5a88a1b2c284888505e6095c4434009801226b427981630d96479c0ee82bd0546158c8c380b508a6063205ac01d016a0af400486cb09e60bec8d68306816b058c0148009135a1b2c27991e7054607ac15e8563230e159c21b82df05f600bc96588a90b121264ad1829d01690a8e0b184f3001226b436591e703ba0a8c47991308547058c2798009135a0af400e802f00521b2cb49842b05620b7c8f382fb230e0b8c8d681eb03ba24f405ac1dd016a03cc174827706760a8ca25848b0cb50ba66f3892d2596162432d42e380520074279803102c645f40178fc1067a568a16fc42f08765a4a15ed41500620074014802f0c063f82004c2bd02c61b2c16f84f322fa0bec00483011de1002615e81630d960b7c014801d005e0ac4279917d23ce049c17d803105ce50548c396a700110b8658f955314f50b7e15e8563003a00a401884f3005e058c36582fb23ce10dc16f82e10676049ca0a918705c63edc12542e381da03c4b5385c685c3078cb1890a905a21a1216fc2bd086e1b2c279816323ce0bec018801d060233dc630927325ae189c0f190a90d090af601882bd028e4fd20b6cee302da38a216bc4f305f618ac63042bd803a13cc0b182fb00621b2c15e8cf718c23bdc13a42bd89e60bec15e928d22710af619e9142817f16542b58d8b017d0ace1598c76856b176c31c82e08567154452f42b187de5a4c27885448557247cab24205ad6e374c15041f987b2015c15341f39b4237944584195849a345a0bdc9810025047e1d3839d069e0d4408f89c718ea2e542688ad6823f0d341d38c33073a4c841a68351156d042e08581a9204902fe7c1809b013a026473b8f551baa02fc723832506423d247c781f9023e0ce4708411f9f06) (q (ReplayFast.packedGroup 6 0x1bf434184b5027e582a061c655013e1bf47a5827d0066030cac140f581ea194c07a809f01ee0e5c15f948e81ef03d432a809f0dfa024c04886871e9644b481d8d8881eb1bf46c68093012a566c725409f81ea027c04b80911b2649ac0d58da4813f03dcb51810f01e203bc26083710206115404f410f81ee5a8c07a810f2a7e027c6c6410f8d86043a081c0f701ea024c0488d950206365a087c6532a7e03dcb5191d9013e03dc07a8093012236546cb86f31b220c646c740f781ea024c04880f703ba075c6c440f7ad4603d485886c31b263f4494a8587005e1aac2e38091012e03c426384c30bd203dc23d41038de6364207bcdcf049636d207ad6a30dfa482410680bd015e1fd440880f5134e25cc4a689b5069a1ac441c865f24f2270a07ac6fd0126025c93485bd101621dc07a893912da473427088af124d03d6049809724d220343d585bd012a20244a39015112101b637e806c815f024c04a90e7015e25cc05bc809129902be4018093012e49a204fc1911ff21b0ca05854923b203bc9e040879012250a036c1af0de1016647f86bd068d014649c89212a262362022c02900625744680403f80a200dc01f81bd008a2dec5a8855916de56ac5b04045837a01142f980578d9a0042022c03f00b2011464f86430c8204d2022c03f0be6475402c83a50c82153c022820d28fe1ba40de946100ad0166022803f037a01446218bc900b22ff477a8b2c80b315640de8bc918c658844638bfc80a30164320805080b300fc2f991d480a3156436a8859102e54b2022c20d007e06f401b86cd29f601146128bb31836197c44186b9099a368c8218c3310a21f9445e8478808b06f4126804516de25a45d88c190d72190438883b920861a5c270947f10a2309c374881f0f4e16c474c92210bfa24f45f2821128de0a82022c5f3118a327a01fc03f00a20164036956f008901b632f9471074e1b34a39884f0f3a43e41088635041a06f42f98ff3069a4c741a6956d05d655fc584404580b20834028803f0cbe01141d3806c808b08340228bd5193e190c57f404588f61ad432f804500db2cec604864308ad011632f8c9f0a9e0484321926126c62144427881f0fee1e7445184ff008a1a6c27284e320625aa49bb81f50e1101661f6824c80a300fc32f824d006e014401e902326de0e746d18b7680a300dc0288b71050600fa028c03f041a197c1d38da30d6a327c2a7864324c22144427881f0fee3f2c3ce88a309fe1a6c58180512ade2ee2028c0510b7e4732028c3650dee0c4415d91cb26ed00fe36681bd049a00dc2f9803f16de2ec401d8c250a9e49844278fcb17ca54448e696490b76309c2a08c2b0c6a3c7c71f403f849a0fb401b956f049a06f401f805118c62f2431a947306be21449fc87a70b7616f462f85b10f222ff40bb95f480a306f42a7805100af498442d87bb174501462a79261109e3f2c12681bd06be4d8ca1596490cce16ec7108051069a2ffc2d88e992442164405b8225054a525a028c54f28c100fe2128b51170a44041af854f10a21c543d385bb0b7a2e1c2d88791285e47d45b04037807e1984366803700a205740d38851103e16d40a695a3042218041ce8cd280a300dc01f827f0d9a010e19f9028806f09340d38851103e198435a815d04fe0cb4884803f006e17cc012805114da2abc7ed80432631014612681a7109e3f2c01b805114d639142e493cc80a309340d3885b0f76214440f815d007e0b0c98c9719246a010e1ce8140807f00fc0218353290600fc021834f06a62c0c028803f0086057436a8851103e09fca0e956f16d1014601f815d041a1984366805118a653ea028c03f05e6057410686610daa21444db804306a6014410b94810bb21a5c9a38be310a208343309343048230ba028c13526862c5a021c15d008500fe73c803e808708343308ff2807f06f401f86b5041a19842f9962c807f19842f98353007e18d487c82171c7d00fe2f98c33185637bc64f403783260934330835702ba2a52012c025049a057432f86b50b460cb48844025804a2bb45ba9033033200dcafb8b66806f1ed442992b12ade2e62012c66308c65324544806d04221ab443186ed10661d9c3dd8851006e02a414a8025007e010c16d927b1671010e69c9304807f2a24075803f0272069201fc5ad2ab500de55a8a77095a069c54d40258d5a0a540128c3717d615d40d38d16804b0b6cafb8b0c8023004401e81ea8023002c19f801100ae00f401d800b1922009401b81991d2600fc126865f2ab900de01d94d7013e367401e827f006e12d426e810f01ee53cc12f839105cd00de01b8eae804b015c6ce8011007a00ec005827f1d5a00947578469007e00de01b8eab080648cc75895331d5100de75780371d52104475a403787125352012c057002200ec005827f004a3aac8da81152116043c74f82a71d4e3384157805920ee3aa43ca8eb4804b3ab402b8d9d002200f401d800b04fe0f7c0128043006e3aa467096e10a220142012d52b22760dcc7538c4b004901460879404804b0f7c67080250a263aa4a79846d007f06641268c48804b475c74f8eb5055e103413292a0802300f400584e7004a014400885ad1b510046005803b007a021c19f81eb1bbe015c6ce80111d5600947568051070e00fc13f84f901ea3aa40818eaf01f611a4057872721aa) (ReplayFast.packedGroup 6 0x23c51e88ad1946298c00991712496283c03f8827283a22cc0fd408f915a328c531814d0026294432f808f02320e8c32295a3042250f42d19016811f22b465180638b6a03a42b180630a3a0b3cb4e8d011dc21894058406381d24d9417e8062810f004c10b8a510d5e411c51e406384ae492c10f806280ff1eec161804e80db16fc334943480b316942e085d080af1ad42e08e7480a3014402b8851034e0162000c33f00010166036805900ae59ca036c06d0f521d9c02b887300b22484a2b866700a200fc9218951116a178c6e8967b01b20e64a28807e80db015c02c892110e6515c33387b300da027c2f18dd12cf603641cc945100fe5a7c45a407f80ae21440288fc30a961b340478145128e155c00a406d80ae214402891010c86236202bc07f0f4e1d8c02c8051011e024c048808724f2027c03688d90c86025410f8225123e015c09c814d116a0d540cd405784221e9c04f881f00a2023c02b829b037a272c7db839d188a11ea02bc05700a1025602886cd2666568c02c80510126024409c814d01d622d41a283550182068a043c0af0f1a01640488095282a084403689032a4e2362036c7a700d901fe3d3807f018501b6036805880ff01fc06388050f4e024c04b923b010e2bcc02c8093012a02da043c7a700b2024c04a8086818f20140498097015e178ca0a8211018e48ec066890b12223b9413782cb256d033610887a70f1a0164048809506a60a3416d80cc818f1e3402c8091012a243c1a9828d05b623aa057c0af0f4e1e3402c8091018e4cb4066c0590126025440488d8818f024c07b409f80b2024c04a809e80ff014402c86ad00fe03342d38103018e5054489835312e9031e049878d0422031c07bc7a700b2025407b410381261e9c02c809524f2027a066c78d1372505410880c724f2243a063c059012202541a9829280ff1f9403f87a70187016404980951012251a057c059012602543d3809f9012254203fc0970122197c943405980a2016445c808f00fe084404f8979007e0bcc18388610286069c312884f268e02ba04fc211282901fe028807f12f200fc01b890500b222e4028815d011e024c04b88970d6a069c2ae8851100a49a44b989392722027c4b380bd0cfd027e3f28051012e02442d18d2d2006197c70185db12da11fc647811e80ff016445c80510d9a023c2f18239282a49e46dd82230456184486195ff050d016646f805900a2023c0498097013e25e4a0a82230456178c6c289611f8a191c428880524d201fc4b9409f832601440498091049a0bcc0d388510ec6030c04f8211060e04e42d2819c818701440c9824d034e21443b1809301221ba437381a0813f01440c9824d034e21443d3881f11be190c04980950bf61a6449c8351069101664b38051013e241402c896d0a9e014493c88df12f2190c44f405992ce016444b409f80a2064c075821112ce1ab404a85d480b301442d580930122157402c885110b21d8c40b81a12a5a0d5c4b0803b12090166028855d1fce1b540ae892680a3024c04b809100a2027c06180cd120a0d5c02c896d020607ac2d281a10ec21da440186ed24d2324c6468c8912e6160c22d858b018d040e066805912da027c48286610cc625e413d896680b3033402c810320be2582081c0cd0186027c48283570126024444b813b0b52068c3b2874f2592237a066c09f019a030c049809524861d8487380f79012240a066c0c324861d9c3dc80f7019a2354b4f80c281ef030c1aa80930122025416d80f705221b9c0d087670f72447a07bc78f0f6e447a061c051018622e2066d08700b1030645a859f1299027e06080510126025c06688c124d220343d5809e819b03341a88355127103362d280c10126025c04880cd12e649a44068769034103360609243015e1d82060c051018222e402c86fd278e41044b6896712720d44066927912f1033604b80910cbe0e9c32687e915f903060498095019a0d542d292430ec21da487388090182250c07a927912a103d635795788183030402c40cd80a2030e45a9675013f01440498095116a202445c406d81260254404405180a201664c38093012a03d44ad405180b20cf402c80510126025c0488dc701ee39ba02cc051013e024c04b809106da0164061892106be39c40368dca8187027c028805906da024c04b809106ba39c46e581a91d7901660498097120a24e4493834f06ca43dc3d487ab101621e4934905312e616ecae24051813e024c06185bb019a01444828939124e0d3c87b911b2399014606680c30b76027c0498097012a01640288809068e1ea434986bd101615ecb51892e80b3024c04a80591205033606680c327321b1404780930122546c0a1833d05e63b0c6c7935d124a415a066c0c32732024c04a80cd02060cf473541039272024c04a836d124e0d9473640cd81864e6404f80cd1206024c04a88d905b6392c5348e68819b16ec0498095068e0d7435d86bd1cda0db40f18371059a39ac72e8321019a385a07ad6751011030e06180f52c4211ea07bc1ad2a3503d607a80f7035a0484087951b0205048607a80f7035a030c0d480952a360db474e40f781ea030c361860f0122025407b8db906da076c9e08db72132150c93a856708f903de08780f70205043e1af91348207249c1ae892081ef024404a833d1b6d030e061809f0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0xb48e4802d000e002c02e821b045900b6179815500420cf405f8603135d008617980210d92529419a87df0606091436482f3063a00b413891e0805b0bcc3f1804480430bcc93982f306060bcc84286cb066d001e010802d000e0e2436582f300be01fc3ef8d990c5e00d203fc00707120bcc365802d004201fc1fb805f06760cd4311833d11c202b419791c3135102b61c483f727da219a02fc6cb05e6017c03fc0f120fa0fd4650405f8712569c00e802905e60fdc2f091e10016031c9994021804214d4af940218a5a001c016816300420e241fb85e105e61a9431596090d96017c83485e10d4a002caaa92e12c22234a02fd06905e64fd44d495a280430e2436582f301ca008480c402d800e0e2436582f3003e00ac017802d0bda3414101847d07ee48048e491af2496037c00585b31c1500b6015801f07120bcc02f83f71f3600b202fc02b01be03bc25e84c480ab00bc00f80ad2a1100b63ed83d88043366402d88c8800f001c01982f3005a00841ca8e0c800f015402f907d0a420fdc03f8007067a0bcc30f868523e60316005856a81032fd4ad1405f8d960bcc02a852d0a420cec02f83f701e209d202ac00700fe0cf4a328414800f0bcc900800700be015412396fd0a6a262a02fc2f30a5a14ac31196fc80ab480404084b700aa474c079405580fe480404084b7000e0bcc07081652dfa091431186290c56569c47093471c1214c402f830100aa03140f280d903d5031619e829f1c6621f4002815d1b16570a02fc2f310c2340a003c07f24020cf436587df063e0c8400391f30cfa24a400581f72aed001e04087df00fe480417980c500be001c0ed80cd21d6031c01785ed268e5802066c4b70102001c6f387df00be01fc900833d05f200d409395a2800f01fc04080c50fbe480400380cd06021bfc17c90b72c5616dca9540cd935a429c989400780be01fc04080c50fbe0c84900829f05e645d40038301135a387401a852b03fe0cb407b400780be01fc3ef832124020bcc003852b1c3a3a5c07c400781021f7c03f80c5054e0cb48ba8321063e480414f833d05e603dc74b8dbf000e05ea02fc07f0102031425b87df06420c7c900829f067a0bcc00f80cd01b245d4076805f1d2e03e40bd82a7000f09541ac9039000e040c0ae8aee8207095400381c314ce2bbca218ae281f30cf42b540ed81da01fc04082f3096e031406680d922ea0a7c19e8301044a0cb407b85210a3615aa07bc32106b20cf493781f310fa03e4009800513b6277c0ae870e81db01fc04084b7018a48043ef80ed01e60b4481a40ed803e03b415390392c4103b60768225256e588206cc14910c235cc0dc85b710e1033600e801f0fbe076cb0081890b62429c82740c585e603140ed80cd003a01544308188819b03140ed93570fbe042c190831f24020a7c19e82f3236a37fc24884872b46375c01780c7017a48442928d8b2b92004c0438cea818f38242f0822c818b1f7c90082f3018a031c06680532785033619e80c5018e1f7c4d6803500aa568a063c443240103168da849127d1030e4c0887d0025020690082f30102030c0b190832df9030e06b920105e6030c01a8d0d0a6a420c16340c38102044c08480db01ae0a7c900807f067a0bcc061830120ce420cb7e852d260649bc0c481f301f23b8c7c3815d1a36191472c40c38226042406d80dd01ae0a7c900807f067a0bcc430805f1d2e4cfc26980eb0ad6362ca468ecc81030454089810901b6037406b829f240201fc19e86cb05e6091431186290c560c7c19295a71c1223849a3852b0c5a030c4308fc9054e575c0628daf1f0e02e40ae816d0101031664d81c281870c9418f81130212036c14f833d0602089443e800502ba3f440dc81f301f2020203fc0c3018a1b2c900807f0fbe0b5c17982450c4618ac01a88e11fae361a062c6cb240201fc3ef82d705e6529429a93091c020c0a061c6cb1a52022c06f83f7210601fe179927300fe0cca060d417040902d6322863716810256a788c3a81272cbc1d38b36812308dc18593bf02fd021e043825904ca3d22043cf1b1eb901fe29a862a800b00140278a3d06ba024403f80868123024c002804f147a0d74a1e8a59012227a404a8df90f76297c5798a5101ea49e453140918d62024c002804f147a0d74a1e801301223c045288a6301ea08ec32f8e030f56192cb798873106e208c1308c98810f002c1b6833f26cd001605a8a63000a29640438a3d009e370c55d89e91bf2297a05ac00514b2021c51e8013009e283c16187b306ba0da410b86610252166c05a4005810e28f4009804f141e0b0c3d9835d00fe27a40028a630d5e085c330812912d602d614781fb14be09b42f4826e800b021c2d9807f115a21741e5822b0446001410381470169021e51e8013009e283c16187bb0f660b6c1ae943d14a2198c0438a63016e296403f89e9018a16acb48813d0d160dda05bc6b1238d021e5288a3d0026013c50782c30f6617cc1b480870b4e2962057c3530569027e1ab82b4812f18e4013408794c601fc04389e8812b27a451e835506f1021e0438a0e8127553c03f820c812328f403f8091009e0d7426b95a10896296422d8a5f288e202cab78877223207ea048c07f14b208346c58fe515ee297caa6808f832e33d4409925680ff22b40a6808f22e20c1419f800b029a) (ReplayFast.packedGroup 6 0x478c1ce94150422178c03380c51b76003455c8b7918462c7c5dd863f1ed208dc64b8d1302ae101c3788c2d091a3d12062d08723c6031493c9141253e5054aee86fd021a122437840c5818a5282066c36d021a5772062c6fd0de21bf434485670aca1b0c98b91c323c612348179509065e5052061c1cd00e102fe2ac854d18ed02b63f386168123024461a80c3017e178c10680ad186650645f38b170c7a3c7c7f98bb3218e361400640c3818a084406140c5818a16f461785bb012230d44b780c995e603ac53285b11d32488449e40c5812230d4a4180c48187030c93c8c30818b02b46198091186a2c5c31e820d0d76518a048c6fd015a30cc58b80911862421c5d98237018a16f461790412d4613bc82f86c3184a0f4c0f5968b11063a42062c0ad18662c5c8438bb3046e2f9c48a82ed0b01024658b80ad1866421c5d98a350122417c60d40c3815a30cc0618639162d030e0568c33018603142ed86e90bf62074413877f0f5e00fc61a86fd0de22ecc58b82372a72403c13340c581862ecc01f8c35015a30cc2ed86fd041a51b432f8c251fca2ac48208be718a230ba061c0c3210e30d2061c0ad1866176c2f986b70c6a02fc0d38d2d10a2309440f85fd073a003426b903727a630bc55885bd20de28d205fcc3116e219840568c331da62c5a056c28112de02b461887db1cf102b661a803f013755bc006409981aa1a0a043c3bd01a1021611b860f0d461aa4b4586391e263cf2010c2170422183c2f986af169e2ebc36180210d520bac353968b13322e841a6926b0b2e021413683430f561e9c43c86ed01ea1ecc96185f7177a447433385b326ea0b5412981f91e65021635d82a105aa58cc9d04021975e085c5a782110c1e26645d0834d0dfa49ac1028211042e2d3c183907b0dc2165c10883070be62ebc49586af1fd6197c2fb8bbd041e3f9401081eb1d7101460288ce880ff0144856407180a21f2a02fc0510e590176028873680b70144381405580a21e4a022cf1d00090036003800d00aa089c112821f008a421c67c811903d6031402d88a10b2a0bcc9e1405b9d6a33bc771830102de37aa02ac045210e0034003811900b6017c0ae805500b9017e0038045210e04d44d18c23158a2e0c88f87b3001a001c2d28aa121a6066202dc045210e00341088007026a525402f80c9293a016a02fc007008a421c006815d292a23e467c811903d63a4ca268cef1b560ab4180920d1bd605bcb698ee325f6026c096856b1ca619c202dcc23158a31245c19563208d01560f5944d060249dc2b58d8b1dc50116843800d19f201148438dbb11421b2465490871b76003467c80451142354c0068cf9008a165402a81fd044a016c0a682aa80b7003467c80451142091c364815d0b2a0154003811905e626a46c5805b060a23a46278325112a35240b48e4280b71b2417989a90602542c7b7400d800e04d4179805b1d860c1c83d805f00e2492c6dd856b1b16228487e800d25c63ed4150867b036d01c602d805f05e60c1c83d8007026a01c4160800b1b7d01c60f58cbe80bf016c44280072b2e0664179830720f63b0c8fb8119026a01c40f58cbf0c420c9412282e727ea15ac6c5805e80e30bcc183907b000e04d403882450886260471381b3197d01c602d82f3060e22143b586fe80b7354c02d405f999a05b202dc2f3060e3b0c0038119026a017c1179415026a0664450805b18462e0c14581fa80bf41ec4c09141221e32fa02ec19900b7226401b8b6d16be0d749c24045800e046409a8055008a41446c540558ad61b2c273800b1f262124aaa40459ab63e0c180958527963b8c192920b218a10fc043400d85e60c0c76183070016001c08c81350ad6362c6ad90fd1a3a0c9418f8f5d02da541408881ef03ae1bcc0424007801a001c02a804519f234d2022c055001a001c0228e2d1a690116022833d00b6362c02a81eb001a001c9168ecd1daa0a7c1fd8edc80b7015400680071f4e3e0202ac045067a003400382f30ad63e4c0f58055060e41ec08240558ad633e47c98272808b0034003804519da53cc0ea90e4808b33e48fb400d808a016cb04800d000e0bcc843805500ba053436591c880bb001c0069609210e015417986cb0d9e142cb0495331086433c35594d5090635347f8944e80ab049402d8dbb22860544421850b079654ac365853f09723d6c2e380d71e11011600682f3008a505418283290446180c1798fad23863662022c00d05e641ac19490cf008a52c41834045801a41ac19482f30016139c016d555060d008686782e71afd00360168021067a001c17980550d92086c02290cf00ba0c1cb04805b10ce492c28882e7013a026406b80e12c22079c006816d1115017686795972b4635fc44282e6808b0154364802d05e601149258861219e219a022c595008a016c02a802d05e64fac36781470a16343202ac02d05e6015402e8511060d017602a80f90041015601680212c12001c42180550fbe0c8c18f93af019e151c7128929284e016c0614055800e01c4022802105e60c9c02e824b005600cc10480550a161aaa02ec021008a0c9c01682f301c6090c86782e7282a4fd2022c8c9005b1b2c17980450c061aac022802d0fbe274a016c02d008a180c179833b25ae038c4d7404585e626a402e804509ce46b2022c2f3001626a2016c05d05e6)) (q (ReplayFast.packedGroup 6 0xe2028ca9f00a203ac10880ed0d5a028c1a58ff3049a589c0788b3f14ea2bac59780f38bc605f2078c595049a18f43238c7f01960082028c0ed00a200e40768051121a032a076d27901da0934077c00117b103b693c81a710b61eec0768c0d2bee30da076c00b01da069c42d87bb02ba1b34051820d1fe6197c07895f7002a301409d80ee81e32a9c83089e681df069c42d87bb10b2205c4288763001a0fe40ae86b52bee53ac0d2894b161630141bf929b1cea52a40e380fb05b2017a076c1a710b2205c3a888510fee1d8c185827f0146002c1068ab30122153c51b86a1027619d40cf81a502e222dc90940df86c6017a065d4150422178c93c86ad0c0a07246c2839d2142248c13680cb14ea2bac0ab8b2e81971ab4065863d172a2b5c61c904718d1032e54f86ad014644047f9885b10a61eec86480df01962a1c3318ac88197032cb4f8b7281971ab406584ad184d037e54c8b550baa2f2a051c7830f5901c61618c3680cb0094a06405198ce35643308b8680030c2c126800117d60c2c58d8f1f1cf230f2000c30b00020144b4f87b510a60c2c1268a85061639e2028c24d1cf22b6a000c30b0d720934000863d00a229da000c24d06be183c35c86cd0da24fe4427885b1f961eecb4f85bd15aa2b2c0758a77282e0002028c35506be18f431d80df20b25a7c3d987b50f621d8c3d08fcb0dee184c33586691cf60c3cb2d82ef00ca0734028854f0b7a01c40ac87450eae06048cc94eb01461b5a06fc35528c1036648b800c81af00340208b1e81ab0e9c27d40cf81de037c32840a59e7e00dc504409f8aa2019a04cc34d0149023e04791d11859023e1f694d11572245c61f86af163e00ec5bc8217013e175493f81fa810b0014010800d29a601dc931836d1a4d0086006802080cf16f404740538d6216f4029402180420a04033402180422f14610835f0132066435786bd019e02141a68bf8819f00845e280670cbe311c935953f17f216bc5618c5118a9021601080671f4a554c62a96a3158501a6357866119cd008609a802100d2019c37e8fe5001a41045568baf183a2f8a034c067018a066431c802100d200340678baf06da2f8c69280850f3e306403380c503321abc37e865f10660adc46b92091835017e2df805e8167197c437405389c220ea010c13500d2183c033800d013206642ed8639019e1bf41b680210422014c11b8ba1069a51b432f8bbd1fca41048ef8a93178237e45df4053801a505c79e4021801a019c059836d0dfa1bc406781350c7222140108237010a0c1c36180530db63cf2029c2a70542014c8d98279025645a43434021801a0db409a863900ce008478540cf801a3c4a059c067018a04d40348199016602bc0068b4f046e1aec35780cf0ce204c45af40cf80ce1bf40068b4f06be3f9447c8e7b05da2d7a059c09903322db4034813511320ad204cc0c500cd01a62cb926b00cf01a4033407f855e040402f406d89c216f47bf8232800308dc000406980d200e693c800d1cf200e2034c0691706003411e8bf080d3003409a8c23178e0b6c023866717f62fc4933826d2cf5019e0068bf080bb057492a4059a96207e2020c8fb047a2bbc0208917167a1ac42f1941523c6361410881c9073a2cd40ab8a7b2bfe01363088286808308f46dd8aef14f62c04b4f8f5326561ec42de86671f962d0c5658136807300e437780c51b7600342f986b5277e013402080672086216c3dd911f001a1ad4821885b0f7603b403480012086216c3dd8859102e01fc44e8b5914fa0164036823500b901fe1af823715164a6a034cb4f2d3e2a0a033d4150456088c00691c30a96019c05995ad2a024a6434e4067ac6e0b9c74a4041818a01047cc80c51b7648a4026800d0d6a035433381370bc6195c8f184830d0a0b54a2c404da3c60e74a0a82110bc61ab40628dbb009a01045368ae3163a055c2ac8b1520e244cc42880910fee08cc55d8b18809b00340268baf18423c7c5f1404d818a191c8808851100a1fdc6dd9415001a478c2f1839d04221ab42ac8067009a2ddc55b80f102ae199c61593dd0cae44cc61c844b288e0242026c00d018a36eca0a82110c8e440442887f70ab20134033d1e3073a178c3568b4d1522055c5d89133012208cc55d8bb4809b031400693bf067e4c8a01cc0d9019e178c4ab80990cce478c033800d2a5e00e402080d7163900e635691e3073a505410885e3018a36ec0068039175e2d34548855902ae4a745d88abb2bd900e635a91e3282a08442f1952901e218f49589323046e50d48b2884f060201348908f431a2637dc0e783670f3a1a642ee85df00d212bc01c80fd062a046c03f40f19842191c1b78bec81b3033c2f189570132199c00680d501b2011c1af916501db18f43238b8081b3003435a80c51b76227406c8bc516b21564af240d9801a18f4a1a9165018a4ac442d87bb10b2205c1b081cf0c7a36ec0368abf113a17cc8b7805d8ab2169498f952d0bae447ca2c8665020223f402e40d58082035457f80d78c761564578908081ab15649b140cf8bc6255c04c866723c60e74a94800d2a5e03140fd80cf018a36ec699800d01aa37a45808a7b15de0d7ca2b887310f221dc3f287bb102e0dec16a86890992175c0ec854b2bc2271459a40d5818a34cc06a8a8d16b64224b4f40d5818a0b6c93180d2819f) (q (ReplayFast.packedGroup 6 0x1862d78006807300e4023c03f008d0176a6191ac808f011c366830900c201c4028814d1cfe1ad42a586d1109e3f2c04995ab00b9024e3668309008e01c40308051029a39fc2a58e45175101c6366830900a21b34021804680c31b340238bb70002010c0238bb7007a000202ed4570cce3884a1585bb12a616f40038591044a0322028c0010d6a2a6c5db83551a2e40fa023c05d0d9a011c51c834d0029011e02e86cd0042156419f8051069a0cfc01094d3008e01dc586405d8042156402e8a1b225650dc51c405d8d9a01745db830928cd0176010855928c200842ac86cd067e014658d94d300ee011e2b58d30800f01440628061000e01740108047099a309a023c0510dfa3f940234061800e30dc0038a371632014437e80612412011a030c05d004201dc3228007008e02441d2855508521f4c3fb90031fca526202ed05f00a1001e003828100a1001e02880c5000e0174afb8c0c80bb001c63f806117b22cfc3da87a12b8d001e003805d174e01868438050800f0144003905f0041001e02e83f9000e286402e83f9000e01441b68afb069a0d7402380770ab657dc3d98e03179616dc08e8fe51a4e1b6469e405d80a20d7c35780470dfa017493592091fca165c59780930cbe2c2c1a68833107221cc873905f106e008414080b51db5017602e830b00c2183c0608639046e0d7c1b68f3c80c3011c028835f00ba3ba437e86af050248247f28c7518d2197c60782210475017602886fd274a01441af804720be008402e80690c8a282c82a855b171e045ca9f8b8680bb2bac357806080a30144023805d00e2025413f804d17b230340588c7f1e3e2cfa058c09504fe588433785e91f390256058809500e249e460640b180a20174023809500e202c493c8bd9167e00f477a8c7318fe153c3a440b180e2011c7808c36812b01c4023804d172501c6028803f00bb01440ae805d00e22dcc1448b6480e301440d3805d008e013401b885b0f7601c202ec047007a025493c80b1181a011c02881a710a21fdc40f815d001a135c60293d300ba0e7434b94410bfa04e43bc40b1812a49e4606805102ba025417981a710a22ffc15b8c04812b49e40238051034e21443fb815d001a02fc61b8091016216dc26b80bd2b424f4c1ce805d2882137c09c80952be502fe028815d051102c60288a370122237461340a38bc61844058405180a2539c05f8b9718220d3c0518c811686014415a892303f502fe05f81fb00a2248a05fc047007a2d0c608805118d6028c640865f0c7202fc108897f10461abc06140bf9686014463580a31902197c3578047017e2074411879d088e2f6c179924b018730ecab5864a817f028c6408b430c72176c0288c6b008e5b5c744802101d231da051c0471e02011c026c5e30099014602380511b863202028cc1100a22f6c35e82ed06ca30ec1a680a3168602fc30795f720b257c473d87b3096608c43d3878b1f7d02fe0288bdb182230ec1a6836505da1af440a8e7a8147304461d805117b6028c7df826d2c4207ec71b8b4281471e9c3d984ad168501466088c3b008e16dc4e48051172e02f4179800d10ca135c1df82b327a6568463b820d073a0eccafb87b30fee1b2c27f850509be04e46ae80958382351a028c04700a208341f6800c80a319846088c3b06ba1abc6738b4280930e940104047808e417c024404780a2011c61d405b8d5e1bb43b487070ff21e843a785510276067c5c586750f0205d40b88835034a07341d4839f0d36139442287270e461d1c02d875526c208c40c083650621011e0288b43017e2e5c16d80471902198435780a329c2025205fc051008e32040248b43017e18e4ab781fa817f01440028051017e1ed4afb8c10817f012401d805116861fe43d08ad9008e32044e480490146376c63b813b056607ac28285010d3655bc0fd957f17b61c0405f8e87060237aa05fc6af042217dc21186ec80930144006804916860cfc042404b8d5e197c07a8feb1db6405c38986992bc501264ca800d0042011c05f804915aa2f6461b8a5b18e601dc2aa813b02ea54dcb4f40498092265405f8a53146e003450c835f00d2282c140836d018229740f582371d1d01264ca80bf004201dc0248ab31356012c04840498042265405f8077001a012454c93e117a2012e1d285550ea501261af8021132a02fc03b804b014641641bc85bb0f661ed43fb874f0faa012456783a50aaa109c0b983df02a608343618df509fd0126010855b132a08340108995017e01dc051835f06f21ed43a781750276012c0348b8f009207ac67740bf801a00840238a75167e2c6459b928f15f6004c1d2855502764d3cb4f404b801a008402380a30c8a2b545ec8c3714b631cc1af8555027601dca4f8378808f49e402880a3018a2e5c56c8b4329c2032c010800d17b6539461d86bd008e544c25682db096617043d987b50f721eec3bd87a1102e03b40258c77017e585c2678e7903f6205431f957f0cd60c3c13582ef00ee030a025c051018a3f5493b885d0602205402540ed8f1a1d8c5cb82db18d634440548f05016e08a46ab81a50d1e085436b8312819701440628ad9122e31dc3588b97214631ac78287b3168630441618c3a80a30144065800d2146032c0d3885b0f7603b4038803716ca57dc5b94071967e30340388b928197093407791c30196) (ReplayFast.packedGroup 6 0x505411192790d5a20cc439807281634184009407fa4f2024c1068a732452299c2a7802b0cc6178c6c28a7080af00540c9805724520d4493c8b0c80af083400a8057161a2c2404992790a9e4c14570866321462c1a02bc01500ae153c03f926110b61eecafb8b1a80ff015c2a79261109e3f2c35a8093282a49e403ac223214601ceaee810d06b240e42e64057802a1ab459c8093282a49e41088ae9214603cc596403f8b7600e67328006805749b447140198bc600e46c280cc802b006401585f30d9a004400a402b807e069c42986ad00e600ac02b865f041a267438340578056024400c81a710b61eecafb8bfc805701cc04983f9005605740d38851103e084400c80f700ae167442d87bb00fe57dc4a040578a9e168400c802b02ba069c428881f042201cc07b809307f2216440b87510fee0c2c2f98e3f155e015c519813b0d4241bc28081750fd61294272807508b2057a03fc35510b61eec42c88170a9e41d4b0b837906fe12940e7807e80e700ac1088015044a087c039815d034e214440f80f70032114405880c990b2205c4278fcb12aa001c2c885bb279a4054027408185e60202058c2f3034e2144402896901031b2c0388887028626b40bb8185016101ce04880730dd20d3400a815d034e214440f802b042225fc2fd86970bb20bcc4a4821f044a09046048695000d01ce048809307f205740d3885110b2205c00c820d1c0644bc4d28451165a292c16e82d90bae4e1406f80fe8057005400c80eb110a069c428815d05e60c1c430823f027200ac15b820d034e21443fb801908a2140426f86cb110d00ae00c80150056069c428809100e60d347019061149501ce106888502ba57bc07f85bb019100ae00a801901d60bcc430823f110a063431294ee8033024c26b802b297240dc003801527a647440de82f3034e216c3dd88510fee1b34365875f2ade006422a8095014a0b9449e807304960594048948306764c040ed8139135a0202052d1d1012a1b2c26b82f3014a0894a77864f0d090296183813305421954ac840738d960bcc16a82e5127a05941be835906764b5cb124019802a024c0de84d7005652e4ab786cb206e001c9e991d105e6069c42d87bb10a21fdc24a84970176020c00c807305aa0b9486c8299060e38ec6ee81390496058c980833b01222674a3e40738dde459a00cc09309ae47440de81a710b61eec42b882902ba152c3ba948308821ad42ed83df2bde186488e866705aa0062015c09309ae00548e881bd05e61b341ce83c32ade2bcc0038065005600a407080e30fbe329c442824b0eb650fc8ad80732bde0c044f292f106ba520a039c1a710a21fdc119809125562522032c3b30786135c8e880652b4216dc05e86f100e657f40e08d472b4d01cea6f83010dfe5954710406580120544afe405f90b2205c4aa40378b1a001a00ac0150be601cc12681a710b2216c01b88170f76024c01283f900ca24045ae8ae116c21ad48e8837f06f22d8c15782dd06c6153cb0b805f1ce90196039824d006e057400a8065255a2a02032c073012609340d3885b0f76214440287f7006e1b34afb806523a2135c0488cfd04d2001c81b839d0cea280a039c073006e03b400a80a51c062d82052c07300ca03b400a80371c0641845034073807e03b440287f701f2135c8e881a710b2205c2f980fd014a01b62db8cc100e6001c955806d012103f62db8cc1006e2d8c2a7806d00e6001a07cc00d007d03b642881a7007d019600a803f006e069c5b78e0310a1005607681a710a20bcc0ae809300ca1bac37486cd28321ad415b942f002a155c07c928916d20e7487c8211060e135c09c86d301f740dc00340f980ca506436680150aae0cb407681a710a20bcc0ae82b7285e16dc35a87f70dd603e418388610272050c3698501000e137cb228d70802b0054a0d92f481f322cc19640ed81da2d2a032c6e90be6024c8e8803f02ba069c428881f00ca03a40a6849f0b6a339207bc65f1a8903b6185803e819b0334a0a40bf8a9e174205bc3a1004102d605a8c3e80f70c2c03d81fa816b02d405b8adc806700cc0ff40b5817e001405a800713223d4c1288bdf18f600348e8801125b502fe05a80070b3e0d544c88d1b01f102d660a80bf016a2e6a05fcc1501da2b74afb87b301ee3a2c05f8c7a81ef03b456e8c151a3657dc3d987f706aa1b9c5798c6f002231ec00281c510be11bc33a40ed987e02de05b80ed1735030e1508277292d02de05b8c6f007a08349ce8c7b182a03dcafb80990f661ee440288170186001c4c884e10ae6119c80440c3807a1b2c2778a6318f6274480a85bb2af60bcc4328886816f00f460a8a632bee030c3d987b1000e1e9c7e580b681f30de489e96230f6103de5ef8c1501ee03e400385b109de41642dd858f02ee1e9207ccf6b01ef0d3460a40f18f661ec44028fcb20c903be2cc85bd1f4a20e434988031fa5039e0a6888101ce55942768e9b265e263a076c0b51829032e27085a108d5030e1068c7b04a2027c56e40bf83be002c5ef40b5987e0d745a3869d016a31bc3d88fcb0f661e9c05b80072c9244645ef809b03f502de27796a71b9a05dc2dd9240816b1ec47e587b30f4e1eec61f835d06a6198c2d180b7106631ec345868f0df244142dd8f7d132102c68798006812b087c71d4093801a00e2038c6a50ee1)))) (q (q (ReplayFast.packedGroup 6 0x46a0cbc6bb0cbe1abc7d29119069a21cc048881f1d1103a608180bf01fa16f41ae80e9223106562a88004832308dc09b416f90c6202c0b7418faa824052074c877102e03a20b9c1b1000905be2ec869112e10546687800480cf16640b9806681d3405400240e582c6059465240a782ae05fc0284045800a07ac19f8d0f0a220112037c0a70b2a063c8e88437078e0ed421584d5243e03a403795d101ca087c180891f1c26056c45396e281cb452465882a70a26475a037c0a7031e10ac2ca80e5086e0f1c90f816f04360e740a88fef067e01ba0b7c3c72a6a43d2037c11d06da098c0fe806e82a302d402384f902a2132402a80e98b2a157c074816f043624220c7c0a7001a39e2096c13502810396053915d1cf1029e4ca818f078a029c4ca80d5826e02d431c8046814f265409b84c90b2a0e7427c818f23a210dc1e280b50c72054407280558cbe168c06a86af01ee0504096933906c60d8499b8e03208a029c3d985bf00aa0dfa0c7c1371142060406b416f829a0fa2017c16d00c253e40b78037005e5afa020c0c50081063641c880312e2511c35d844b2dc604da010c3fb0041062e2008020830f104c0104185883e00820c1c41b004101de03b8020830318fc010417f8c8a00820bec411004105ee20c802082eb155401041738a9a00820b8c56d0b71001e2c7800682df164c003416d88b6001a0b5c45d000d05a60c1800682cb170c00341638b8a001a0afc4f7000d05762d8800682b716b400340e789de001a072d25b01cd033e07280ce825716940954159803a08fa095c3550349049e35d8136822f04ec0024115822a08348e881170256003409381df0b4a00fa08cc5bb1cca04620abc3a300410106020804682ab1334010402b8122554c01541538cbe02d20a8c03123a201420a5c185000d052604f800480f709440024001800201ea05ac00101690216000808481af000406b408f8002023a020c001008105160008de2808b00040224005800200120a0c00105c102ae00080aa8173000405c413f8002101209ec001058904de00081fa826b000472c41338002577a098c0012c3504b60008eba82570004917412980023542093c00129a104960008f3482430004699411f80024b6a08ec00124c5046e000957282330004aca41178002538208ac0012999044e00089b282230004468410f80022462086c0011381042e0008982821300044c4410580022fba081c00118c904060008bce81ff00045c640fd800230b207cc001136103de0008a7a81e7000456640ed80022a32075c0011775038e0008bd681bf000447d40d5800223da066c001172103260008b788187000448d40bf8002300a058c00116d5028e0008bac81270004605407f8002257203ec00112b101d60008b5a80db000455c405f80022aaa02bc001162101460008b34809b0004577404780022c7a01fc001153900c60008b3c8057000456940198b46154406a40158c6e0082000c01924f2011c37780010032005477d80311e7e0144003803f00ae00540188f3f24c22144402804d0002011c3778efb003200ac112821f01922fac61e8f1f01022eda028c05f24c1013600a8c070122418452a4047808e000490480570056005436692b12d664982023c0012722001c2de9209002a213c42c8fcb102e41b43f08d18807f16c49108e99004b24f40614019809a006401f802b002a011c5d4802510b61eec1618bb6808f013401f8019008e000402b80150d9a01444e78c13069e0d941f696b3041a27549828fcf0b7a198c333800718da313403e4051809a0064015801525623c7c42d87bb095a2faa026c019007e015c015801516ae2e6200cc019007f0004366803f2386178c303804d1b86184432e8659021a16c46b095b2807f069c42d87bb0056005401f8b67223e2faa01fc031002a000479f803f0126135c0d38859102e214440287f700d900fe00a8fe90062069c42886ad041a20cc506803f0cc62dd48308b66807f00546009061185100c600083ed0125009602b802b002a4ac45ee4001804a000493c8031034e216440b800b002a001c79f89548063005401f802524f25324075821f00020bcc01881a710b2205c429815d01261ab427a870700a20c040f5800b1e7e17442eb85bb117e0c6c3658dc1199e221c0b19445086a3b3c906846f14990146012800105e6014422f92fd2ba1014600082f300ae0144a578ffc80a300041799346804b00fc00081a710b61eec015801500a200945c4911f1851014601f80eb0002069c4278fcb04461ad4039403f8002005404991d121463cfc0d38859102e05740288a5515a241bc742803e80a3005404991d121463cfc10681a710b2205c05f8955007d0006049802b0d6a0004a0a927900a24ac44278fcb00e901460009415044649e402b86b50126428c48b877524c23f34039400180560054000863d00a1000600a805700022f72031c5e92d6e092433b865880af55bc049403190ca0894075402b806200ac48b8092806300ac00a86cd01264744598803100220092018c09323a200544778062805700540158b0d002a02c458d402b80ae083493c807f00622c24570854f014600ac3318239160d028e018927915c20d4c581403180ae01fc93c8031069a0d3c5714031a82a49e4049820d0472033448681c9006257fc05140cd8d6a) (q (ReplayFast.packedGroup 6 0x10407e835d0075010632f803fa4f202d201dc5bd01fa00148319014801300fc004803b06120db408e833f1ecd00ee004800c807316dc0338fe5017a05b401d8a8f093619e49ba80588057135c2db8efb12c624ea004c04100120db408e956f026e1aec26b80c10056018401c8163198201140b2893d0ce609dc169402b8dd200ac0828f6b014500ae09b802b05da03d4075402b807e02d42ed806f0056014c071406f80a600c2022c16d0072460c0724041801200fc05a956f026e1aec2ed8661016204f403a804d00570bb437286e9046e34942c0879f0b7615bc01c4009807e02d4330802b017200fc05a86610186135c365875f05e6010407380fb0d5655541e185f10c4a4bac0044041807e02d4330956f026e1b9c67d85bd1e8d00ae01f80b52ade135c365802b0de2330403293d301f61254434800503d6025404180a501760b94889807104ea112465f854b0062015c70780f6807f370c851800d047a0114020803f020a01b462880ea807f047402e869d0f6601bc40280e3007e09a4051406f8b7a544a02ec0cd016237e40764055832239ea022c5e3005d010e0b68dd10bc6197416592b70c1500f62dd85bd007100be073802e8077018424c40358d1a0242016c4e102de211a010c0a1025500462f191c31d8d002e4ca800b002200f40f5833f06da04747534011802216cc4ca803b004200b402288a10d8e02d400584e7067e0db408e805d1e0e17d47af806f006a06148498d268023002c4ca802d004201140088085016a05fc021813300a201540234085814e02d201dc02d132a008405a804502fe00ec0288157010a0134357905101ee04cc99c403b932a00b400584e727721e8c0a6803a810b2654010802d0016139c01e801100761e8a022c995008a00f4005945a808b2654005833f2052516a01ac99500160cfc0554021a3c600b44ca800b00420f446dd80890089008601a80850042002c2978167025e141c1834035810a0f44b1b802d132a002c27380e1010e14bc0b08d05006a181c10086aa810f036c0468dbb008902160168995001636ec01dc33f010d008601689950016139c01d80851b7600842888301010f07ac75a8eb100de060c0674021ac6e36ec28a933f067e07ac0108ea91d6a48040be80ce810b0534042802d132a002c043907b0089021e04394dd23860b9a010c33f03d63aa475580210316033c8a68ce0819f0cfc0f58eae81570db408e8f62810b002c4ca833f0606021400592e519550216923800b25ca00ec2738515209a148a01dc00b0a26021401d860b01a2179c97282e6807700b44ca803a810b2654016850f09b2144c305850f0b6a0c04a6981eb02a100ee180808501ad00b648b80ab005a02ac00583f10c6200ec1838d0127f902ae4ca803b0ac6414409089950ac6414408a80b5026e176c35791d10076047c00580d9042202ac376870710c61da4410882b102e03a476d806b0b2a158c828803b23a22654077932f019e0c1a077c56320a200ec8e8899524de033e09c80ce81d326542b19051022a1aec01d91d109ce13e41ce851524de056c09c80cf042e08dc076861d201209740d240cf822a033c07b40d9932a158c8288115016a04dc2ed91d10076047c76089950ac6414408a80b5026e176c35791d10076047c93781390dda51b43b4863926aa033e09881a4805b158c00584e70c29002e06c86cb0016139c016814f019e02d4005800d07da139c365802d029e033c090800d07da139c00586cb005a053c0678115028e0bccaf98f9b0c4a04dc06f82b50185033e8d68ec2805b1b2c00584e705e60034016939a8197023c2db815d0dde033c32f80cb0169033e2db80bf01fa0d742da810301de057437780cb016a00acb719621089609b410e880d10161eac43b96151f79032e7808dbb282a478c0678a1f2bb9023e0ae85b70b6a03a40778127019603c41ae808f0d621a2c01880cd0df24e7c16140cb8122032c07e412781de03a40ae85b50b6e02fc04980cb8d62065406540f186ba03c2047c59721be023c09340f18b2e03a42da8f01273a44f2047c59710723f2c86f8693011d03be2de815c81d305742de81250b6a16dc0ae80e9017e024c78080af816a0e9c05740e9824a03a478080b481d316dc1a680fd0b6a02440ae802b074e00142a888bd100d02be0028551031d023e2cb8fe30df6199cb78402b826e00ac0ae85b70b6a05cc0748031026a015c02385bd0cbe1aec1a68830805704dc057802b011e02bc01586ef01de477c07e80f30b7a57dc1ae817901e103be09b802b015e03bc036835d01eb53dc88c40ef805602bc0bc807b0122046c2de80f12bed023e09486af0cbe023c09a80f702f203ba047c6390cbe118c094859702e2557c0ab808f0cbe1abc35d835d1f4900ae05781290d5e056c03080970206046c32f802a812f018409b80f501fa025c02340f580c2056c09b859701ea03e402880f3056a1aec1ae95f12bee19ac3d987b10f721d8c3fb8fcb102e1be42e08117034a00140e586752c061a8207ac1370d5e165c32f80f510721eec7e5835d2586403c1bd40af825204dc02b8639015e056c0308093004e02fa057c13700be02bc2d9807b012502be02b8597020a02bc0588639025217cc05f80270022024a0b9c6390bb605742db85b501d2065c0b98092832f03a42ed819702e6) (ReplayFast.packedGroup 6 0x6e7f28bc88033002454b4017a0be0002007c01106d90026004800f000a0004048905f00222f4c1af8a5503d601dc001836d19c500468438000801f0024006c001018a2ce2004c00101221abc1aa908703d6417c001836d122a338caa983790cbe1ed43d0800915f201dc50b4009800202441aa9059050200f46318b2d088e2ff2001c00126a600341b68cf91c5a41ec044808b1d4a253c00586c3003e007406e80db0492062418386a9054e082c00192ef1b5a003c533400380f224548b78d150276000a003cd170c722bc2002c0c50003002c003800924f202d49ce80110126041403e8001022a04a402f88331072218c40988030ece00141ce8049074e0ea405f811709ae09fc00b95530256511c1b083630ede402200bc06100421272002c0070f36208c41987b300ae01ac09b969f0136028a000c0090022024c93c80b5000e083400b8019017e0e9c000805700fe02d41798865000a154407395f30bb2006c40e882510061fec28281390066020200dc2f310ca01ac2ff813704220564686401980fe000400684d700ca4f4a000c05700fe028c19f800129be0fccaa84017802e052405f40178b7a49e40574011802e0014008800924f24e7405a820d000e02640488551013e255407e95451025005e0049279273a001c08a812910661ecc00b95f700d9005e0049279273a00440948007022a20cc3d980172bee024200bc839100609a2008c00924f24e7405a8007041a004404c809080230044358820d000e17cc00b811d003220cc439913d01fa03ac08c91cc80330024094834d01fa00ac01c401780220024003800d003204a41a68017011e3bec03280fc8033003400886b10012083400388332ce603f4084806504fe03f4085804709ae4f4c036805b0009005e094834d295603f2008c009007e00242d386b1000e0e9c008834d0c9a208c3f48017026e5b8c22584792ade055200bc5db00d617fc06f8135042200940a040118be600240848011001a55bc09b80d5004e04a402980248023011c1d3800701d6047497f8e79026d002610680190012049400880cd0062005c345868f273a428c0068e7901c604dc1af88ce802f00c40039522802308340048125000e1ac4008820d000e002409286b11072200c00c81370d76006c087804d002e02d46e185e312e200ba00bc6bb0d621e6c4118839100617cc2ed863900d600a4a36839d09ae084c07d802d288e3e948798123002e0d7c1ae82f0803704dc35d820d000e002409286b110661ecc00c801b016a0ad401484d7006a0e7407d81351f4900d61068009024a0ad42ed8007229e08440ca80df0d620f7409c82f7025900a605a8049001a0c24aaf401ba146447c06b40198012049400380910d62006c05a820d10c6202c00c933f026e1aec2f189710085006635881251072439c419879f008e0f04006801901d5006e04886b1008e03240048125000e083415a813700235b8c2f4818d02d9002600881210012001c01480cd0122051416d801b105a041c8a08b9e805300440048007005203f4064806d015201b408a81210d62218c3b38117034900a608a81210d6220cc3d9801b2bee02c200dc1152a410046003808f024a0044185811d0052470c6dd938f28520724142801b02ee43fc01a4029801202d4014939d016a001c008830b023a1af40928009041a20cc376879f0f661eac00c869d1fd603fc05883a72cb6096c02540198616047409281051a4a5ba493f813680230044358939d021a00da008c1250012006405a8029041a0042014c0cd0122046c10680688033470c01b4011800e002441987b3002202c488f81048023001c41988130f66004404c80c88023001c0478009058603f408480eb001a0bcc0028011016a54642a88955005232b2008c2170031002600380470062014435885a70132015a003c009000e047c48680110cc600dc05885e3019201740f880e72be601d201bc5e31b76181c01b81c90196006a008c009000e047c0818011006e01ec07940378bc6184430395dd0c0a59ec2608a1e8053072400dc14b050900460048051000e047c2f1890d003650549c7860507920724111815f0d561acc0638011027e01cc09b81012b26111a00dc00d020203f40f880be800f002400d80070089006e08991c302a5001e00d8193007600243748029006e505405a865f02060d74a0a80b500a20de43d987b50f621e9c3d08fcb01ce010409b80972b021aec96181010df2199c36582f30b7638841838577000d01062f496212be609b4b748100806f00a400d803b0dd2089c05a835d043e08941bc87b30f621e9c7e580e7036a00dc2f496210cde262c70496b70c6500de37480090cbe0d741bc87b11f961ecc3b1881f0206014407c821104fe1b9c09b86390d764b0c2fe86f90cd6045c1d485c1039606949f3885e80530024014401b8076002400d80370053010407e401b813a006c0148111194e52d40ae8e26806f00ec0048037282a02d432f802501e500de01b800900aa0104079405580760024020810100a71b2c07382f3044a221c0a1814b24f900de01d800906160104028811301e61af4012821f044a00dc3378063059100de176835b0dd20152012c0e7006e05940b18024806f057401b800702d605a4012403b801200ec022c041017d00ee01d80090082040a01dc0090dd2))) (q (ReplayFast.packedGroup 5 0x5d40138007000a00745368b1d00a619d435d80232619001e0028003002232bc578800700f200ac03b8d4b008600948b7804d027632e2000c027002200340048caf000a009400c801d15fe2c3c000800a80330014008800100310076007800300ee07ac671401980222874027800b8d7a57c2004c0090022002c57886bb0046481c01288792bce44a2005c181000a003c0018011005e002c68b80331435002e0088049001601e403b817500aa1d4c012916e8017176c0c0802f00461aec00886f7004a21cc43a925f103e20ac06994490bf900260088045000a009400c800b003a002400dc02300410036008801f005a001400d800d0062011c01f85db002a1afc0118dfb21b6481a00dc1810022011435d80230dee00bc4398037007a006c40f8157276100b600f800300220014021802d15e2001c03c802b00ee352a016c0050086003c0168181006a01247c44035830200bc021800f0006004450d8bcd00ee02dc69b402d800a010c00780030022004c35d802302ea481c43b802d00aa205c929401f802232bc00f803515fe2c3c59980050d62000435e834d0b4e02cc5a2401f802232bc0078003003e00ec00280770072010c0288d36803f0044657800f00061ac40028043003e34dc03b8a61143a293c00086bd0cbe169c027834d10dd007e05b804a8017002c00f402b801600aa014c00b0051006e005801a8033002c00c400d8016003200ec00b00390156005820c80a7002c66c405180162b02026c00b0d9d012e0059372808f002c6be404580162452021c00b07a501060058090807f002c596403d80162f22004c00b001100ee0058a568073002c63c403780162f4a01ac00b167500c60058af8805f008c11b835f28ae40b443a86991cc5008631c85db105d00063338023005e009c0008b45187a0d7c0058c7914c2008435e820d0aa2550c00b85bd06da000c03b8ce300721bc2000c36d195e005c005820d00421bc400086830d02152c16a84c91ee200dc58e8031006900e60ae81ea805f008c3338e79005d00de15c85d6806b05fc7c4402f97562ee401086830d020b54264911d0f72205c017854b0016585c5ea402f80420002004c0091549008e008801706da199c01780210c1e008ca978034805f183c00b8021005e1a0201ac0ad0de63d02019c0771a8100c6005801700920242017c4b708fa0fdc1ca8656805b00b4017817d030e3502017cd3b02f63e32016cf851a6e06147c4402b922a012468b40298122012405b8c2880034634000402785020002011c02300010096a9f800080431bf4000401b8002006437e80c517a6197c00d401f80122b4200ec00914e5) (q (ReplayFast.packedGroup 1 0x40208011000a009c0038003002628e451d804f0036284a001c00f000601040138007000a00240128043005234dc03b8b1b163a00547c440098082) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37794 : (runProg 6 (evenMask 217) (s37794,get4 s37794 0) p37794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h107 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R (R Z4770 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5536 u93 93),Z1822,Z1822⟩,⟨Z2586,Z7145,Z2586,Z2586⟩⟩,⟨⟨Z166,Z3967,Z166,Z166⟩,⟨Z1077,(R Z4924 u96 96),Z1077,Z1077⟩,⟨Z1950,Z5826,Z1950,Z1950⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7405 u16 16),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4197 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1328 90),(R Z5100 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2159,Z6805,Z2159,Z2159⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4452 u96 96),Z625,Z625⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨Z2326,Z6900,Z2326,Z2326⟩,⟨Z3517,(R (R Z7761 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R (R Z4813 u76 76) u93 93) u96 96),Z897,Z897⟩,⟨Z1838,(R Z5593 u96 96),Z1838,Z1838⟩,⟨Z2652,(R Z7193 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z247,(R Z4018 u76 76),Z247,Z247⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4967 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),Z6717,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7435 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4315 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,(R Z5127 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2217 107),Z6830,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z676 u16 16),Z4506,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1723,(R Z5419 u93 93),Z1723,Z1723⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6938 u16 16),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3575,Z7814,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z4839 u76 76),Z943,Z943⟩,⟨Z1866,(R Z5645 u96 96),Z1866,Z1866⟩,⟨Z2680,Z7262,Z2680,Z2680⟩⟩,⟨⟨Z295,Z4091,Z295,Z295⟩,⟨(R u71 Z1161 71),Z4996,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z6754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7457 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4377 u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1461,(R Z5167 u84 84),Z1461,Z1461⟩,⟨(R u107 Z2237 107),(R Z6854 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3420,Z7615,Z3420,Z3420⟩⟩,⟨⟨(R Z704 u94 94),Z4584,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1750,Z5446,Z1750,Z1750⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6988,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z983,(R Z4889 u76 76),Z983,Z983⟩,⟨Z1919,Z5711,Z1919,Z1919⟩,⟨(R u62 Z2790 62),Z7323,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4140 u84 84) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R (R Z5059 u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),(R (R Z6783 u16 16) u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7483 u16 16),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4423 u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u63 Z1562 63),(R Z5224 u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2266 u43 43),Z6884,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3451,(R Z7734 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),(R Z4739 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u43 43),Z5501,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2535 121),(R Z7073 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4774 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5546 u93 93),Z1826,Z1826⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7156 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3980 u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,Z4931,Z1088,Z1088⟩,⟨Z1955,(R Z6041 u16 16),Z1955,Z1955⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7410 u16 16),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4210,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5105 u84 84) u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2166,Z6809,Z2166,Z2166⟩,⟨Z3325,(R (R Z7529 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z646 u93 93),(R Z4464 u96 96),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),Z5262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2336,(R Z6917 u16 16),Z2336,Z2336⟩,⟨Z3524,(R Z7774 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R (R Z4818 u76 76) u93 93),Z909,Z909⟩,⟨Z1844,(R Z5602 u96 96),Z1844,Z1844⟩,⟨Z2658,(R (R Z7200 u16 16) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z267,(R Z4031 u76 76),Z267,Z267⟩,⟨Z1129,(R Z4973 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R (R Z7445 u16 16) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5133 u84 84),Z1377,Z1377⟩,⟨(R u107 Z2222 107),(R Z6840 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z680,Z4530,Z680,Z680⟩,⟨Z1732,(R Z5425 u93 93),Z1732,Z1732⟩,⟨(R u62 Z2367 62),(R Z6942 u16 16),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3595,(R Z7828 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z4847 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1870 u116 116),Z5661,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2687 u56 56),(R Z7294 u16 16),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4102,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5004,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z6762 u116 116),Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z7461 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4384 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1472 u61 61),(R Z5185 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2241 107),Z6859,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3427,(R Z7628 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z5454,Z1754,Z1754⟩,⟨(R u48 Z2455 48),(R Z6996 u28 28),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z994 u28 28),(R Z4906 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1928,Z5727,Z1928,Z1928⟩,⟨(R u63 Z2842 63),Z7332,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4150 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5063 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),(R Z6788 u16 16),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3192 62),(R (R Z7488 u16 16) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z548,(R Z4428 u96 96),Z548,Z548⟩,⟨Z1574,(R Z5230 u93 93),Z1574,Z1574⟩,⟨Z2282,Z6888,Z2282,Z2282⟩,⟨Z3458,(R Z7741 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4749 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1791 u43 43),(R (R Z5513 u93 93) u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7078 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4799 u76 76) u93 93),Z864,Z864⟩,⟨Z1830,(R Z5564 u93 93),Z1830,Z1830⟩,⟨Z2619,(R Z7168 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3995 u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,(R Z4953 u96 96),Z1100,Z1100⟩,⟨Z1965,(R (R Z6309 u16 16) u28 28),Z1965,Z1965⟩,⟨(R u57 Z2939 57),(R Z7415 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4223,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R (R Z5113 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,Z6815,Z2177,Z2177⟩,⟨Z3337,Z7569,Z3337,Z3337⟩⟩,⟨⟨(R Z651 u93 93),Z4476,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2345 u125 125),Z6923,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3533,Z7798,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R (R Z4826 u76 76) u96 96),Z919,Z919⟩,⟨Z1849,(R Z5611 u96 96),Z1849,Z1849⟩,⟨(R Z2663 u116 116),Z7218,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z287,(R Z4052 u84 84),Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z4981 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z6738 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7449 u16 16) u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4340,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5142 u84 84),Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R Z6844 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z689,Z4545,Z689,Z689⟩,⟨Z1738,(R Z5432 u96 96),Z1738,Z1738⟩,⟨(R u126 Z2384 126),(R Z6957 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3614,(R Z7844 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4857 u76 76),Z969,Z969⟩,⟨(R Z1897 u53 53),Z5670,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2758 117),(R Z7299 u16 16),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5015,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),Z6768,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7467 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4399 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1510 62),Z5211,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u48 Z2255 48),(R Z6867 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3437,Z7639,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z733 71),Z4688,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z5465,Z1758,Z1758⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z7023,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4910 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7364,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4170 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1256 u26 26),(R (R Z5088 u84 84) u93 93),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6793,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z7493,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4438 u96 96),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5237 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,⟨Z3500,(R (R Z7746 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z4755 u76 76) u84 84) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u107 Z1799 107),(R Z5521 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7097 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u26 26),(R Z4805 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1834,(R Z5587 u96 96),Z1834,Z1834⟩,⟨Z2634,Z7179,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4002 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z4958,Z1105,Z1105⟩,⟨(R Z1974 u118 118),Z6713,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2946 57),(R Z7420 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4245,Z387,Z387⟩,⟨Z1368,(R (R Z5119 u84 84) u96 96),Z1368,Z1368⟩,⟨(R Z2186 u122 122),Z6823,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3352,Z7579,Z3352,Z3352⟩⟩,⟨⟨Z669,Z4492,Z669,Z669⟩,⟨(R u65 Z1704 65),Z5298,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6933 u16 16),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3551,Z7808,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R (R Z4832 u76 76) u96 96),Z938,Z938⟩,⟨Z1857,(R Z5627 u96 96),Z1857,Z1857⟩,⟨Z2670,(R Z7252 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z291,(R Z4071 u96 96),Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z4989 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z6746 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z7453 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R (R Z4371 u93 93) u96 96),Z440,Z440⟩,⟨Z1392,(R Z5151 u84 84),Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z6850,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3412,Z7601,Z3412,Z3412⟩⟩,⟨⟨(R Z699 u94 94),Z4567,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,(R Z5438 u96 96),Z1743,Z1743⟩,⟨(R Z2396 u112 112),Z6973,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R Z4866 u76 76),Z976,Z976⟩,⟨(R u117 Z1903 117),Z5693,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7304 u16 16),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4135 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1187,Z5034,Z1187,Z1187⟩,⟨(R u120 Z2072 120),Z6774,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3116,(R (R Z7472 u16 16) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R Z515 u43 43),(R Z4413 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨(R u48 Z2259 48),Z6878,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3445,(R (R Z7695 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4733 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,Z5482,Z1762,Z1762⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨Z162,Z3886,Z162,Z162⟩,⟨(R u117 Z1056 117),(R Z4916 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z5774,Z1945,Z1945⟩,⟨(R u120 Z2912 120),(R Z7398 u16 16),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4182 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7503,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,(R Z4447 u96 96),Z609,Z609⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5245 u96 96),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2320 u61 61),Z6896,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3506,(R Z7753 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4760 u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5527 u93 93),Z1818,Z1818⟩,⟨Z2581,Z7107,Z2581,Z2581⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z4771 u76 76) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5540 u93 93),Z1823,Z1823⟩,⟨Z2596,Z7148,Z2596,Z2596⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3974 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z4925,Z1079,Z1079⟩,⟨Z1951,Z5830,Z1951,Z1951⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7406 u16 16),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4199 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5102 u84 84) u93 93) u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2161,Z6806,Z2161,Z2161⟩,⟨Z3321,Z7518,Z3321,Z3321⟩⟩,⟨⟨Z629,(R Z4461 u96 96),Z629,Z629⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2330,Z6903,Z2330,Z2330⟩,⟨Z3519,(R (R Z7764 u28 28) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z899 90),(R (R Z4814 u76 76) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1839,(R Z5596 u96 96),Z1839,Z1839⟩,⟨Z2655,(R Z7195 u16 16),Z2655,Z2655⟩⟩,⟨⟨Z258,(R Z4026 u76 76),Z258,Z258⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4968 u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z6719,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7437 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4316 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1374,(R Z5128 u84 84),Z1374,Z1374⟩,⟨(R u107 Z2219 107),Z6836,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z677,Z4508,Z677,Z677⟩,⟨Z1724,(R Z5420 u93 93),Z1724,Z1724⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6939 u16 16),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3579,Z7823,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,(R Z4841 u76 76),Z954,Z954⟩,⟨(R Z1867 u116 116),Z5653,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2681,Z7268,Z2681,Z2681⟩⟩,⟨⟨Z296,Z4092,Z296,Z296⟩,⟨(R u71 Z1163 71),Z4997,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6758,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7458 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4379 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1469 u61 61),(R Z5170 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u107 Z2238 107),Z6856,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3422,(R Z7616 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4627,Z705,Z705⟩,⟨Z1751,Z5448,Z1751,Z1751⟩,⟨(R u107 Z2438 107),(R Z6990 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z4892 u76 76),Z986,Z986⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z7325,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4142 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),(R (R Z5060 u84 84) u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2091 57),(R Z6784 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7484 u16 16) u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4425 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u63 Z1563 63),(R Z5225 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u107 Z2270 107),Z6885,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3452,(R Z7736 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R Z4740 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R (R Z5509 u93 93) u96 96),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7074 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4776 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5549 u93 93),Z1827,Z1827⟩,⟨(R (R Z2611 u118 118) u122 122),Z7157,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3984 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1090,Z4932,Z1090,Z1090⟩,⟨Z1957,Z6057,Z1957,Z1957⟩,⟨(R u57 Z2933 57),(R Z7412 u16 16),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4211,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R (R Z5107 u84 84) u93 93),Z1341,Z1341⟩,⟨Z2171,Z6811,Z2171,Z2171⟩,⟨Z3326,(R Z7537 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z647,Z4470,Z647,Z647⟩,⟨(R u65 Z1692 65),Z5263,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2339,Z6919,Z2339,Z2339⟩,⟨Z3525,(R Z7780 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),(R (R Z4820 u76 76) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1845,(R Z5603 u96 96),Z1845,Z1845⟩,⟨Z2659,Z7203,Z2659,Z2659⟩⟩,⟨⟨Z268,(R Z4042 u76 76),Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z4977 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7446 u16 16) u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4324,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5136 u84 84),Z1379,Z1379⟩,⟨(R u107 Z2223 107),(R Z6841 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3380,(R Z7593 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z682,Z4532,Z682,Z682⟩,⟨Z1734,(R Z5426 u93 93),Z1734,Z1734⟩,⟨(R u62 Z2368 62),(R (R Z6944 u16 16) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3596,(R Z7830 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z4849 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5664,Z1871,Z1871⟩,⟨(R Z2689 u56 56),(R Z7295 u16 16),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5006,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2032 48),(R Z6764 u16 16),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7463 u16 16),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z484,(R Z4389 u93 93),Z484,Z484⟩,⟨(R Z1473 u61 61),(R Z5208 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2242,(R Z6861 u116 116),Z2242,Z2242⟩,⟨Z3428,(R Z7630 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),Z4674,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z5456,Z1755,Z1755⟩,⟨(R u48 Z2459 48),Z7003,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z995 u28 28),(R (R Z4907 u84 84) u93 93),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1930,Z5730,Z1930,Z1930⟩,⟨(R u63 Z2843 63),(R Z7333 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4151 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z5065 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z6789 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3193 62),Z7490,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z550,(R Z4430 u96 96),Z550,Z550⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5233 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6889,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3488,(R Z7742 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z4751 u76 76) u84 84),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u107 Z1793 107),(R (R Z5515 u93 93) u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2547 121),(R (R Z7080 u16 16) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,(R (R Z4800 u76 76) u96 96),Z868,Z868⟩,⟨Z1831,(R Z5572 u93 93),Z1831,Z1831⟩,⟨Z2620,(R Z7172 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3996 u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,Z4954,Z1101,Z1101⟩,⟨Z1968,(R Z6325 u16 16),Z1968,Z1968⟩,⟨(R u57 Z2940 57),(R Z7416 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4231,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R (R Z5115 u84 84) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,(R Z6816 u116 116),Z2180,Z2180⟩,⟨Z3339,Z7572,Z3339,Z3339⟩⟩,⟨⟨Z652,Z4482,Z652,Z652⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2346 u125 125),Z6926,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3545,Z7799,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R (R Z4827 u76 76) u96 96),Z922,Z922⟩,⟨Z1851,(R Z5612 u96 96),Z1851,Z1851⟩,⟨Z2665,Z7227,Z2665,Z2665⟩⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,⟨(R u7 Z1141 7),(R Z4983 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R (R Z7450 u16 16) u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4348,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5143 u84 84),Z1389,Z1389⟩,⟨(R u107 Z2228 107),(R Z6845 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3386,Z7597,Z3386,Z3386⟩⟩,⟨⟨Z691,Z4548,Z691,Z691⟩,⟨Z1739,(R Z5433 u96 96),Z1739,Z1739⟩,⟨(R u126 Z2391 126),(R Z6961 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,(R Z7849 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z4860 u76 76),Z971,Z971⟩,⟨Z1899,Z5681,Z1899,Z1899⟩,⟨(R u117 Z2761 117),(R Z7300 u16 16),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4124 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,Z5019,Z1177,Z1177⟩,⟨(R u120 Z2059 120),(R Z6769 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7469 u16 16),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R Z4400 u93 93),Z493,Z493⟩,⟨(R u62 Z1515 62),Z5212,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2256,Z6869,Z2256,Z2256⟩,⟨Z3439,(R Z7641 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,Z5467,Z1759,Z1759⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),Z7026,(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R Z1047 u53 53),(R Z4911 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1939,Z5762,Z1939,Z1939⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7367,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4171 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5089 u84 84) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6794,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u63 Z3231 63),Z7494,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4439 u96 96),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5239 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2316 u61 61),Z6893,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3501,(R Z7749 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R Z4756 u76 76) u84 84),Z811,Z811⟩,⟨(R u107 Z1805 107),(R Z5522 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,Z7098,Z2560,Z2560⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R Z4807 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1835,(R Z5588 u96 96),Z1835,Z1835⟩,⟨Z2635,Z7185,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4004 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z4960,Z1108,Z1108⟩,⟨(R Z1975 u118 118),Z6714,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2947 57),(R (R Z7421 u16 16) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R (R Z5121 u84 84) u96 96),Z1369,Z1369⟩,⟨(R Z2187 u122 122),Z6824,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3353,Z7584,Z3353,Z3353⟩⟩,⟨⟨(R Z673 u16 16),Z4494,(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1706,Z5301,Z1706,Z1706⟩,⟨(R u62 Z2354 62),(R Z6934 u16 16),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3559,(R Z7810 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R (R Z4833 u76 76) u96 96),Z940,Z940⟩,⟨Z1859,(R Z5630 u96 96),Z1859,Z1859⟩,⟨Z2674,(R Z7253 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z292,(R Z4072 u96 96),Z292,Z292⟩,⟨(R u7 Z1148 7),Z4991,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6748,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7454 u16 16),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z453,(R (R Z4372 u93 93) u96 96),Z453,Z453⟩,⟨Z1393,(R Z5152 u84 84),Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z6851,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3413,Z7602,Z3413,Z3413⟩⟩,⟨⟨(R Z701 u94 94),Z4570,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1744,(R Z5441 u96 96),Z1744,Z1744⟩,⟨Z2401,Z6978,Z2401,Z2401⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R Z4877 u76 76),Z977,Z977⟩,⟨(R u117 Z1905 117),Z5696,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7305 u16 16) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4136 u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨(R u120 Z2075 120),(R Z6779 u16 16),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7474 u16 16),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4415 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1554,Z5220,Z1554,Z1554⟩,⟨(R u48 Z2260 48),(R Z6879 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3446,(R Z7703 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R Z4734 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z5486,Z1763,Z1763⟩,⟨(R u57 Z2509 57),(R Z7069 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨Z163,(R Z3895 u76 76),Z163,Z163⟩,⟨(R u117 Z1062 117),(R Z4919 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1946,Z5777,Z1946,Z1946⟩,⟨(R u120 Z2913 120),(R Z7400 u16 16),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4184 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5094 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z6798,Z2145,Z2145⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7508,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,(R Z4448 u96 96),Z620,Z620⟩,⟨(R (R Z1630 u16 16) u64 64),Z5247,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2321 u61 61),Z6897,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3510,(R Z7754 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4762 u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,(R Z5530 u93 93),Z1819,Z1819⟩,⟨Z2582,(R Z7130 u28 28),Z2582,Z2582⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4772 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R Z5543 u93 93),Z1824,Z1824⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7150 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3976 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1082,Z4926,Z1082,Z1082⟩,⟨Z1952,Z5855,Z1952,Z1952⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7407 u16 16),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4203 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5103 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2162,Z6807,Z2162,Z2162⟩,⟨Z3322,(R Z7520 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z4462 u96 96),Z632,Z632⟩,⟨(R u1 Z1666 1),Z5258,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2332,Z6905,Z2332,Z2332⟩,⟨Z3521,Z7771,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z907 90),(R (R Z4815 u76 76) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1840,(R Z5598 u96 96),Z1840,Z1840⟩,⟨Z2656,(R Z7198 u16 16),Z2656,Z2656⟩⟩,⟨⟨Z261,(R Z4028 u76 76),Z261,Z261⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4969 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),Z6720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R (R Z7442 u16 16) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4318 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5130 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2220 107),(R Z6837 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z678 u16 16),Z4513,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1726,(R Z5421 u93 93),Z1726,Z1726⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6940 u16 16),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3589,(R Z7825 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z4843 u76 76),Z958,Z958⟩,⟨(R Z1868 u116 116),Z5657,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2682,(R Z7276 u116 116),Z2682,Z2682⟩⟩,⟨⟨Z297,Z4098,Z297,Z297⟩,⟨(R u71 Z1165 71),Z5000,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6759,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R (R Z7459 u16 16) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R Z4380 u93 93),Z473,Z473⟩,⟨(R Z1470 u61 61),(R Z5178 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u107 Z2239 107),Z6857,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3424,(R Z7625 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),Z4631,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5449,Z1752,Z1752⟩,⟨(R u107 Z2440 107),(R Z6993 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,(R Z4896 u76 76),Z989,Z989⟩,⟨Z1925,Z5715,Z1925,Z1925⟩,⟨(R (R Z2795 u53 53) u56 56),Z7326,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4144 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z5061 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2093 57),(R Z6785 u16 16),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3188 62),(R Z7485 u16 16),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4426 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u63 Z1566 63),(R Z5227 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u107 Z2271 107),(R Z6886 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3454,(R Z7737 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z754,(R Z4741 u76 76),Z754,Z754⟩,⟨(R Z1789 u43 43),(R (R Z5510 u93 93) u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2541 121),(R Z7075 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4778 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5560 u93 93),Z1828,Z1828⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7161 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3990 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1097,Z4935,Z1097,Z1097⟩,⟨Z1961,(R Z6233 u16 16),Z1961,Z1961⟩,⟨(R u57 Z2936 57),(R (R Z7413 u16 16) u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4212,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z5109 u84 84) u93 93),Z1358,Z1358⟩,⟨Z2173,Z6812,Z2173,Z2173⟩,⟨Z3328,(R Z7562 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z649 u93 93),Z4472,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2342 u125 125),Z6920,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3528,(R Z7789 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R Z4821 u76 76) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R Z5606 u96 96),Z1846,Z1846⟩,⟨(R Z2660 u116 116),Z7204,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,(R Z4044 u76 76),Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z4979 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z6733 u16 16),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7447 u16 16) u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5138 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2224 107),(R Z6842 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z683,Z4534,Z683,Z683⟩,⟨Z1735,(R Z5429 u93 93),Z1735,Z1735⟩,⟨(R u126 Z2380 126),Z6950,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,Z7831,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z4853 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5666,Z1893,Z1893⟩,⟨Z2690,(R (R Z7297 u16 16) u28 28),Z2690,Z2690⟩⟩,⟨⟨(R u7 Z308 7),Z4104,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5010,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2041 48),Z6766,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3071,(R Z7464 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z485 90),(R Z4391 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1504 62),(R Z5209 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u48 Z2253 48),Z6864,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3430,Z7631,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z4675,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z5458,Z1756,Z1756⟩,⟨(R u48 Z2465 48),Z7012,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z4908 u84 84) u96 96),Z1023,Z1023⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨(R (R Z2848 u53 53) u56 56),Z7334,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4166 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5067 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z6790 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7491 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z555,(R Z4431 u96 96),Z555,Z555⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5235 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2295,Z6890,Z2295,Z2295⟩,⟨Z3489,(R Z7743 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z4753 u76 76) u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1794,(R (R Z5516 u93 93) u96 96),Z1794,Z1794⟩,⟨(R u121 Z2548 121),Z7083,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,(R Z4801 u76 76),Z876,Z876⟩,⟨Z1832,(R Z5575 u93 93),Z1832,Z1832⟩,⟨Z2623,(R Z7173 u16 16),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3998 u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,Z4955,Z1102,Z1102⟩,⟨(R Z1971 u118 118),(R Z6409 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2941 57),(R Z7418 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R (R Z5116 u84 84) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u122 122),Z6817,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3341,Z7575,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4484,Z657,Z657⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2347 u125 125),Z6929,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,(R Z7801 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (R Z4828 u76 76) u96 96),Z924,Z924⟩,⟨Z1853,(R Z5615 u96 96),Z1853,Z1853⟩,⟨Z2668,(R Z7238 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z289,(R Z4067 u93 93),Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z4985 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6742,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R Z5146 u84 84),Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3388,Z7598,Z3388,Z3388⟩⟩,⟨⟨Z693,Z4559,Z693,Z693⟩,⟨Z1740,(R Z5435 u96 96),Z1740,Z1740⟩,⟨(R u126 Z2393 126),Z6965,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3616,(R Z7851 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R Z4862 u76 76),Z973,Z973⟩,⟨(R u117 Z1900 117),Z5682,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),(R Z7302 u16 16),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4131 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5030,Z1182,Z1182⟩,⟨(R u120 Z2062 120),Z6770,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7470 u16 16),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z499,(R Z4403 u93 93),Z499,Z499⟩,⟨(R u62 Z1516 62),Z5214,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2257,Z6874,Z2257,Z2257⟩,⟨Z3441,(R Z7683 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z7032 u116 116),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,⟨(R Z1049 u53 53),(R Z4913 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1940,Z5763,Z1940,Z1940⟩,⟨(R u120 Z2858 120),Z7373,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,(R Z4172 u84 84),Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5090 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7499 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4440 u96 96),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5241 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2318 u61 61),Z6894,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3503,(R Z7750 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4757 u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R Z5524 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2576,Z7100,Z2576,Z2576⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z890 u26 26),(R Z4808 u76 76),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1836,(R Z5590 u96 96),Z1836,Z1836⟩,⟨Z2637,(R Z7189 u16 16),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z4964,Z1114,Z1114⟩,⟨(R Z1976 u118 118),Z6715,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7425 u16 16),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4313 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5122 u84 84) u96 96),Z1370,Z1370⟩,⟨(R Z2188 u122 122),Z6826,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3355,Z7585,Z3355,Z3355⟩⟩,⟨⟨(R Z674 u16 16),Z4495,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u62 Z2356 62),(R (R Z6936 u16 16) u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3572,Z7812,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R Z4836 u76 76) u96 96),Z941,Z941⟩,⟨Z1862,(R Z5638 u96 96),Z1862,Z1862⟩,⟨Z2675,(R (R Z7255 u28 28) u116 116),Z2675,Z2675⟩⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,⟨(R u7 Z1149 7),Z4992,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z6749 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7455 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4374 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5155 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2235 107),Z6852,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3415,(R Z7603 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z702 u94 94),Z4571,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,Z5443,Z1746,Z1746⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6980 u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R Z4878 u76 76),Z980,Z980⟩,⟨(R u117 Z1911 117),Z5700,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7320,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4138 u84 84) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1199,Z5045,Z1199,Z1199⟩,⟨(R Z2078 u112 112),(R Z6780 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7479 u16 16),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4416 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u63 Z1557 63),(R (R Z5222 u93 93) u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u48 Z2261 48),Z6880,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3447,(R Z7728 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4737 u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,Z5494,Z1764,Z1764⟩,⟨(R u57 Z2521 57),(R Z7070 u16 16),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3665⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,⟨(R Z1070 u93 93),Z4922,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1948,Z5781,Z1948,Z1948⟩,⟨(R u120 Z2914 120),(R Z7403 u16 16),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4193,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),(R Z5096 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7510 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z621,(R Z4450 u96 96),Z621,Z621⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5248,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2323,Z6898,Z2323,Z2323⟩,⟨Z3512,(R (R Z7757 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4763 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5532 u93 93),Z1820,Z1820⟩,⟨Z2584,(R Z7133 u28 28),Z2584,Z2584⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4773 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z5545 u93 93),Z1825,Z1825⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7153,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3978 u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1083,Z4929,Z1083,Z1083⟩,⟨Z1954,Z6029,Z1954,Z1954⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z7409 u16 16) u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4206,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5104 u84 84) u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2164,(R Z6808 u28 28),Z2164,Z2164⟩,⟨Z3323,(R Z7522 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z638,(R Z4463 u96 96),Z638,Z638⟩,⟨(R u1 Z1672 1),Z5260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,Z6906,Z2334,Z2334⟩,⟨Z3522,Z7772,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z908 90),(R (R Z4816 u76 76) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1842,(R Z5600 u96 96),Z1842,Z1842⟩,⟨Z2657,(R Z7199 u16 16),Z2657,Z2657⟩⟩,⟨⟨Z262,(R Z4030 u76 76),Z262,Z262⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4971 u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z6722,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R (R Z7444 u16 16) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4319 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5132 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2221 107),(R Z6839 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z679,Z4523,Z679,Z679⟩,⟨Z1729,(R Z5423 u93 93),Z1729,Z1729⟩,⟨(R u62 Z2365 62),(R Z6941 u16 16),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3591,Z7827,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R Z4844 u76 76),Z961,Z961⟩,⟨(R Z1869 u116 116),Z5658,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2686,(R Z7288 u116 116),Z2686,Z2686⟩⟩,⟨⟨Z298,Z4100,Z298,Z298⟩,⟨(R u71 Z1167 71),Z5002,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7460 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4383 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1471 u61 61),(R Z5181 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u107 Z2240 107),Z6858,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z4632,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,Z5452,Z1753,Z1753⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6995 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z992 u28 28),(R Z4904 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1927,Z5726,Z1927,Z1927⟩,⟨Z2825,Z7329,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4146 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R Z5062 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6786 u16 16),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3191 62),(R (R Z7486 u16 16) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4427 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1571 63),(R Z5229 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2276 107),Z6887,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3456,(R (R Z7739 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4743 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1790 u43 43),(R (R Z5511 u93 93) u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2542 121),(R Z7077 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z4782 u76 76),Z859,Z859⟩,⟨Z1829,(R Z5561 u93 93),Z1829,Z1829⟩,⟨Z2613,(R Z7165 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z194,(R (R Z3994 u76 76) u93 93),Z194,Z194⟩,⟨Z1098,(R Z4952 u93 93),Z1098,Z1098⟩,⟨Z1963,(R Z6305 u16 16),Z1963,Z1963⟩,⟨(R u57 Z2937 57),(R Z7414 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),(R (R Z5110 u84 84) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2175,Z6813,Z2175,Z2175⟩,⟨Z3333,(R Z7568 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z650 u93 93),Z4474,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1695 65),Z5269,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2344 u125 125),(R Z6922 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3531,(R Z7792 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z4824 u76 76) u93 93),Z917,Z917⟩,⟨Z1848,(R Z5609 u96 96),Z1848,Z1848⟩,⟨(R Z2661 u116 116),(R Z7217 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,(R Z4050 u84 84),Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z4980 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6735,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7448 u16 16) u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4339,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R Z5140 u84 84),Z1385,Z1385⟩,⟨(R u107 Z2225 107),(R Z6843 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3384,(R (R Z7595 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z687,Z4535,Z687,Z687⟩,⟨Z1736,(R Z5431 u96 96),Z1736,Z1736⟩,⟨(R u126 Z2382 126),Z6955,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,(R Z7838 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z4854 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1894 u53 53),Z5667,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2757 117),(R Z7298 u16 16),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4114,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5013,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2048 48),Z6767,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3092 u64 64),(R (R Z7466 u16 16) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4392 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1509 62),Z5210,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u48 Z2254 48),Z6865,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3434,Z7634,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z725 7),Z4676,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z5462,Z1757,Z1757⟩,⟨(R (R u48 Z2475 48) u64 64),Z7016,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4909 u84 84),Z1044,Z1044⟩,⟨Z1936,Z5741,Z1936,Z1936⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7356 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4168 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),(R Z5071 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6791 u16 16) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),Z7492,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z561,(R Z4432 u96 96),Z561,Z561⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5236 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2308,(R Z6891 u28 28),Z2308,Z2308⟩,⟨Z3498,(R Z7744 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u107 Z1796 107),(R (R Z5519 u93 93) u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7084,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z4803 u76 76),Z877,Z877⟩,⟨Z1833,(R Z5579 u93 93),Z1833,Z1833⟩,⟨Z2632,Z7176,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3999 u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4956,Z1103,Z1103⟩,⟨(R Z1973 u118 118),(R Z6441 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2945 57),(R Z7419 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z386,Z4235,Z386,Z386⟩,⟨(R Z1366 u28 28),(R (R Z5117 u84 84) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2185 u122 122),Z6818,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3351,(R Z7578 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z660,Z4490,Z660,Z660⟩,⟨(R u65 Z1703 65),Z5290,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2348,Z6931,Z2348,Z2348⟩,⟨Z3550,Z7804,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R Z4830 u76 76) u96 96),Z926,Z926⟩,⟨Z1855,(R Z5626 u96 96),Z1855,Z1855⟩,⟨Z2669,(R Z7249 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z290,(R Z4068 u93 93),Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z4986 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z6743,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),(R (R Z7452 u16 16) u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨Z1391,(R Z5149 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z6848,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3390,Z7599,Z3390,Z3390⟩⟩,⟨⟨Z696,Z4566,Z696,Z696⟩,⟨Z1741,(R Z5437 u96 96),Z1741,Z1741⟩,⟨(R u126 Z2394 126),(R Z6972 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3617,(R Z7852 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,(R Z4863 u76 76),Z974,Z974⟩,⟨Z1902,Z5685,Z1902,Z1902⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7303 u16 16),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4132 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1183,Z5031,Z1183,Z1183⟩,⟨(R u120 Z2068 120),Z6773,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3107,(R Z7471 u16 16),Z3107,Z3107⟩⟩,⟨⟨Z514,(R Z4404 u93 93),Z514,Z514⟩,⟨(R u62 Z1520 62),Z5216,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2258,(R Z6876 u116 116),Z2258,Z2258⟩,⟨Z3443,(R Z7688 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,Z5471,Z1761,Z1761⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z7038 u16 16),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨(R u117 Z1053 117),(R Z4915 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1943,Z5766,Z1943,Z1943⟩,⟨(R u117 Z2864 117),(R Z7393 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4181 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5091 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7500,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4446 u96 96),Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5242 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),Z6895,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3505,(R (R Z7752 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4758 u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5526 u93 93),Z1814,Z1814⟩,⟨Z2579,(R Z7105 u116 116),Z2579,Z2579⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z895 90),(R Z4811 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1837,(R Z5592 u96 96),Z1837,Z1837⟩,⟨Z2651,(R (R Z7192 u16 16) u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4966 u93 93) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,(R Z6716 u16 16),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z7434 u16 16) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R (R Z5125 u84 84) u96 96),Z1372,Z1372⟩,⟨(R u107 Z2216 107),(R Z6829 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3357,(R Z7586 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z675 u16 16),Z4496,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1720,(R (R Z5418 u93 93) u96 96),Z1720,Z1720⟩,⟨(R u62 Z2358 62),(R Z6937 u16 16),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3574,(R Z7813 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R Z4838 u76 76),Z942,Z942⟩,⟨(R Z1865 u116 116),(R Z5641 u96 96),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2676,Z7258,Z2676,Z2676⟩⟩,⟨⟨Z294,Z4076,Z294,Z294⟩,⟨(R u71 Z1158 71),Z4994,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6752,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7456 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,(R Z4376 u93 93),Z462,Z462⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5166 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u107 Z2236 107),Z6853,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3417,Z7611,Z3417,Z3417⟩⟩,⟨⟨(R Z703 u94 94),Z4582,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1749,Z5444,Z1749,Z1749⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6983,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3632⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z982,(R Z4881 u76 76),Z982,Z982⟩,⟨(R u117 Z1914 117),Z5709,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2789 62),(R Z7322 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4139 u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),Z5049,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,(R Z6782 u16 16),Z2083,Z2083⟩,⟨(R Z3120 u122 122),(R (R Z7481 u16 16) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4422 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 Z1560 63),(R Z5223 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2262,(R Z6881 u116 116),Z2262,Z2262⟩,⟨Z3449,(R Z7733 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4738 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u57 Z2522 57),(R (R Z7072 u16 16) u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3666⟩⟩,⟨⟨⟨Z165,Z3955,Z165,Z165⟩,⟨Z1076,(R Z4923 u93 93),Z1076,Z1076⟩,⟨Z1949,Z5823,Z1949,Z1949⟩,⟨(R u120 Z2924 120),(R Z7404 u16 16),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4195,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1322 90),(R Z5097 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2157,(R Z6804 u116 116),Z2157,Z2157⟩,⟨Z3318,(R Z7512 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z623,(R Z4451 u96 96),Z623,Z623⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5252,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2325,(R Z6899 u116 116),Z2325,Z2325⟩,⟨Z3515,(R Z7759 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4766 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5534 u93 93),Z1821,Z1821⟩,⟨Z2585,(R (R Z7135 u28 28) u116 116),Z2585,Z2585⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37794 ok37794)
