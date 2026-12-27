import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s35447 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008892087498440732) (lf 122060287705182) (lf 90117)) (node (lf 8338730055520019054755) (lf 8855464061865049227292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 5534653800828964536328) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15369535652) (lf 972885281584218132) (lf 15369535652) (lf 15369535652))) (node (node (lf 106507) (lf 1008916276754251848) (lf 106507) (lf 106507)) (node (lf 26391299260428) (lf 8043681236124437119030) (lf 26391299260428) (lf 26391299260428)) (node (lf 112713499443340) (lf 8191120055436793167880) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129789599792) (lf 909809595080851478) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14026940553) (lf 102258876825624) (lf 14026940553) (lf 14026940553)) (node (lf 30239992635415) (lf 9372062984415078187066) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916739) (lf 6051207673089068548108) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 7822194192156302082076) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866543) (lf 8634085142770878251080) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066907) (lf 1071933684510949388) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162439) (lf 792726999885283370) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 909831585313407038) (lf 1597575)) (node (lf 3691372583) (lf 900814488306450476) (lf 3691372583) (lf 3691372583)) (node (lf 110514274869385) (lf 7453151213295266594824) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 118757188763668) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552868493) (lf 1144034160575987723) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 8855392018564662329398) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 7305766411889671651336) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 7231889373497756303386) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 128649974513688) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 981901273039798336) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761551708356) (lf 693631315408535564) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293455) (lf 7674737337554715590692) (lf 3293455) (lf 3293455))) (node (node (lf 10537361549) (lf 7379535384781250838556) (lf 10537361549) (lf 10537361549)) (node (lf 5570617411) (lf 9150566957436944203852) (lf 5570617411) (lf 5570617411)) (node (lf 15101321435) (lf 7453178241490100633620) (lf 15101321435) (lf 15101321435)) (node (lf 3342697) (lf 909820590197129258) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 900822189115768890) (lf 118760409989188) (lf 2483200005)) (node (lf 96768164659336) (lf 8265096202707324796972) (lf 96768164659336) (lf 96768164659336)) (node (lf 99739700883462732043010058) (lf 6272586614173472079880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7453232285785140805654) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 837755296490422296) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 9150639002936354357302) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 972886380290555912) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089207) (lf 7305766421785276301338) (lf 2089207) (lf 2089207))) (node (node (lf 85771907383428) (lf 1080976068271767576) (lf 85771907383428) (lf 85771907383428)) (node (lf 34088820228122) (lf 1117015860944044096) (lf 34088820228122) (lf 34088820228122)) (node (lf 14161600663) (lf 8781415867995595816972) (lf 14161600663) (lf 14161600663)) (node (lf 3178785) (lf 7453277330577507614758) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 7822320292945868685340) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 9150611997831264501844) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918371161129118) (lf 7674593213570546450452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 102258473893899) (lf 7674755358550294872112) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 319495) (lf 125351036977163) (lf 8781650087062056714310) (lf 319495)) (node (lf 102816082649251) (lf 7822257256844736544822) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 828753600028393480) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 7305766419586253045782) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600842271574581133446) (lf 954857684640038936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 417827) (lf 8633977048683239768122) (lf 417827) (lf 417827)) (node (lf 132506252353737) (lf 5534689831825006821388) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826907979838) (lf 8781559990880253329434) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 13745439023113) (lf 1053965465221333016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 8633995070778330677320) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 882782499758440460) (lf 16711885001) (lf 16711885001)) (node (lf 3309867) (lf 8191246172719034187814) (lf 3309867) (lf 3309867))) (node (node (lf 10625756948515482959888) (lf 8412670146501176623132) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 125908377247941) (lf 8634103170363527299168) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 855785094202769428) (lf 15369789635) (lf 15369789635)) (node (lf 131950455947288) (lf 936856486981271620) (lf 131950455947288) (lf 131950455947288))))) (node (node (node (node (lf 155659) (lf 1116978478555529244) (lf 7305793463174249873470) (lf 155659)) (node (lf 6778363941) (lf 9371999917527620468764) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 6272523563778688778248) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449894951) (lf 972886381095862292) (lf 7449894951) (lf 7449894951))) (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 11879686309) (lf 8855337975369133785142) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 7453277314084833198088) (lf 5436465223) (lf 5436465223)) (node (lf 16175186096) (lf 999881587628425238) (lf 16175186096) (lf 16175186096))) (node (node (lf 1543675923) (lf 981886979388424216) (lf 1543675923) (lf 1543675923)) (node (lf 531458844581576726) (lf 1008916274136809536) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1728659) (lf 7305586270103599759372) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 882806693040783396) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 8633850931400998748188) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 8855464086054305038408) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122060489244826) (lf 828744804740546580) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162443) (lf 936849888971980842) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 837769595577647158) (lf 999917877283504190) (lf 1335443)) (node (lf 819750800901554310) (lf 1026915279751872556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013061) (lf 5682272789415183171592) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076604459) (lf 6272586621870053474326) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 1144037459110920203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 8412697182392592056374) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 8191210127429340741640) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 972870988335497242) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 918844280247222296) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1080980466318344256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761551593620) (lf 7453223273088327909388) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162391) (lf 7674755351953225105444) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 9150422815860589019164) (lf 253979) (lf 253979)) (node (lf 15235326147) (lf 9150639015030982262860) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 8781343814799604269076) (lf 15101321423) (lf 15101321423)) (node (lf 3309935) (lf 909828291610361904) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 1116994970222805003) (lf 972888583474593862) (lf 10000343173)) (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 7674539163777948139528) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751535) (lf 765694407004733462) (lf 8523751535) (lf 8523751535))) (node (node (lf 1302673) (lf 954848888546885656) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 954865381221597242) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487312) (lf 7674755336560062316552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121139304) (lf 7453367395972985421850) (lf 8121139304) (lf 8121139304))) (node (node (lf 954848892909928580) (lf 1026937269984591896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325083) (lf 1117018059967332416) (lf 12819325083) (lf 12819325083)) (node (lf 16577519767) (lf 8191147079233580695564) (lf 16577519767) (lf 16577519767)) (node (lf 3195173) (lf 118759605190694) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 8633977032190565351452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55530505150469) (lf 9150666041026793046100) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025179345) (lf 7305676346494193844244) (lf 123710025179345) (lf 123710025179345)) (node (lf 109960223064088) (lf 8781560002974881234992) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1368199) (lf 136348502523968) (lf 936859780147445834) (lf 1368199)) (node (lf 8633859947400709554314) (lf 9150422830154240180278) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 7453232278088559411208) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374734) (lf 7305793441184017317910) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3288473613) (lf 1144008871808172056) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 9150503897146556252218) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906966728) (lf 6272559594774731063308) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773386943) (lf 118757591416858) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 32437673631771) (lf 1080989262411497496) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356211759) (lf 8265096218100487585864) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930377) (lf 8781541968785162420236) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 972888581327110182) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 9371900838335818137628) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 9371999954911015813216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1053967672365564066) (lf 118759605043220) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 139646432641031) (lf 936857586492899398) (lf 139646432641031) (lf 139646432641031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749699509993516) (lf 7674737351848366751806) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 7379517379178834346028) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 7453115184498247565320) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 972888580119150612) (lf 7584161893) (lf 7584161893))) (node (node (lf 1155085) (lf 1117004867103031372) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 8412634131997808754742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 855785093397463048) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 972867689800564762) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 1080966172666970136) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 1117002666804314176) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704925252) (lf 6272586616372495335436) (lf 5704925252) (lf 5704925252)) (node (lf 3195149) (lf 118759605174308) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 7527091322972686172188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019320927797406) (lf 9150639012831959007304) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 7674521155976508391444) (lf 1826911) (lf 1826911)) (node (lf 3244369) (lf 7453367404769078444074) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 900819985864507403) (lf 7674737355146901635140) (lf 1089541)) (node (lf 12416589991) (lf 7822320301741961707564) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 7231799291609604079624) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962059) (lf 7453178242589612261398) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 1117021359777448042) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 8634085132875273601078) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 7453367386077380771848) (lf 53331750412365) (lf 53331750412365)) (node (lf 991351) (lf 7674638252865355120666) (lf 991351) (lf 991351))) (node (node (lf 1946361877) (lf 1026930672914726936) (lf 1946361877) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 1026940568519524416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967054535) (lf 747674510937079820) (lf 14967054535) (lf 14967054535)) (node (lf 3293463) (lf 8781559996377811468324) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 981870486714056732) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 8855419056655101018196) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862815) (lf 7231862348601457147924) (lf 140202833862815) (lf 140202833862815)) (node (lf 3219847) (lf 7453367408067613327408) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 109955995140103) (lf 972891882009526342) (lf 11074117765)) (node (lf 58827831877675) (lf 9150593961442522431532) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 6272631650169745866760) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324303) (lf 8781442895090918227990) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 1053928081825431576) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 1080966172667019322) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 8781559980984648679432) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905775325369) (lf 7674737332057157451802) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256524826167014998022) (lf 1144030862041055256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1144042956669141056) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004269683425430) (lf 118759604977676) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3211559) (lf 972881984257245222) (lf 3211559) (lf 3211559))) (node (node (lf 4362313753) (lf 8265060165114212745244) (lf 4362313753) (lf 4362313753)) (node (lf 117111747289283) (lf 8855446081551400173658) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958062288) (lf 765693307493105684) (lf 123709958062288) (lf 123709958062288)) (node (lf 116557561364504) (lf 1071975470382039088) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 79791760533807327459983364) (lf 139646432968715) (lf 8781650089261079969866) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 981884780365217846) (lf 1417261) (lf 1417261)) (node (lf 43985633050636) (lf 747672311913824264) (lf 43985633050636) (lf 43985633050636)) (node (lf 1144045712696787118) (lf 7674737329858134196246) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5435957257) (lf 918834384642424856) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 9150566947541339553850) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8855446076609906933904) (lf 7231790286609372577804) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203706269886) (lf 7305658340891777351716) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738707987) (lf 1117021358502264856) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 9150539933640156676168) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909905947) (lf 909804097522712588) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211583) (lf 936839988938145830) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 9150566931048665137180) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 9150639028225121796196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57181383442468) (lf 7453340371076686266388) (lf 57181383442468) (lf 57181383442468)) (node (lf 774704900767711243) (lf 118760813297738) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1335429) (lf 94567328645164) (lf 8781541996272953114686) (lf 1335429)) (node (lf 1026915284114751620) (lf 8855256905078282829868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 468414498119122952) (lf 5682263782215928414216) (lf 468414498119122952) (lf 468414498119122952)) (node (lf 7584161865) (lf 972891878654083092) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000834017446539126980612) (lf 1117009265149542484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 8043735279319965663286) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 936849886690279432) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7453232287984164061210) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 116553870213144) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1008918473160097856) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 7453178237092054122508) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162383) (lf 7453367401470543560740) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 8633895967397272535068) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 9372062992111659581512) (lf 1597507) (lf 1597507)) (node (lf 69825364451407) (lf 6272586620770541846548) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277151) (lf 8781541985277836836906) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 1116992772475125814) (lf 7674755369545411149892) (lf 4630585349)) (node (lf 11879620745) (lf 8855337969871575646252) (lf 11879620745) (lf 11879620745)) (node (lf 58829174317131) (lf 972859992011096072) (lf 58829174317131) (lf 58829174317131)) (node (lf 130857656139978) (lf 828752501456273430) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 385035) (lf 1144050653854679160) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 882780300735184904) (lf 62128917192783) (lf 62128917192783)) (node (lf 974903) (lf 891813891624452122) (lf 974903) (lf 974903))) (node (node (lf 5704425477) (lf 1144024264971190296) (lf 5704425477) (lf 5704425477)) (node (lf 34638576050203) (lf 1144034160575987776) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564253847) (lf 7305676342096147333132) (lf 14564253847) (lf 14564253847)) (node (lf 3244315) (lf 7231889380094826070054) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 1080949679992602652) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 8855446078252865290324) (lf 42336097181763) (lf 42336097181763)) (node (lf 140202699612367) (lf 972867689397911572) (lf 140202699612367) (lf 140202699612367)) (node (lf 85771235328024) (lf 7674737344151785357360) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 13221798021) (lf 116553870213131) (lf 999917877820375110) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9371999926323713490988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 7453223270889304653832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110621361578709332567638062) (lf 936849887629803542) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695879) (lf 819749693805658136) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 7822320309438543102010) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579145) (lf 118756383457288) (lf 132505178579145) (lf 132505178579145)) (node (lf 2089087) (lf 7674755346455666966554) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 1080983764853276696) (lf 12282159251) (lf 12282159251)) (node (lf 1532077) (lf 7822338331533634011208) (lf 1532077) (lf 1532077)) (node (lf 14564368585) (lf 8191210129628363997196) (lf 14564368585) (lf 14564368585)) (node (lf 3162411) (lf 882796793409601574) (lf 3162411) (lf 3162411))) (node (node (lf 6509764625) (lf 9150503880653881835548) (lf 6509764625) (lf 6509764625)) (node (lf 125907840344261) (lf 9371972930014716657754) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 7453277320681902964756) (lf 7181475939) (lf 7181475939)) (node (lf 123154631229464) (lf 118760007991358) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 9731907717) (lf 954873081225707592) (lf 1071971067906293840) (lf 9731907717)) (node (lf 26941055082509) (lf 1080963973643763766) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 7010528434717234380808) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 8781541974282720559126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 1026920777309929496) (lf 9731940489) (lf 9731940489)) (node (lf 3355738132) (lf 9150611983537613340730) (lf 3355738132) (lf 3355738132)) (node (lf 5704933443) (lf 972858892767887372) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 7010528450110397169700) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 1144050653250650136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 8634058121173113978952) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 51683154083866) (lf 118756651892748) (lf 51683154083866) (lf 51683154083866)) (node (lf 3350935) (lf 8781650069469870669862) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 8855446047466539712540) (lf 12013854883) (lf 12013854883)) (node (lf 5302198343) (lf 9150666053121420951658) (lf 5302198343) (lf 5302198343)) (node (lf 15369781444) (lf 855765300040679444) (lf 15369781444) (lf 15369781444)) (node (lf 85766202163211) (lf 118761215950928) (lf 85766202163211) (lf 85766202163211)))))) (node (node (node (node (node (lf 155653) (lf 1008892087766876188) (lf 14497022056) (lf 155653)) (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 5682227753418909384712) (lf 1646665) (lf 1646665)) (node (lf 7449944135) (lf 882786897804951572) (lf 7449944135) (lf 7449944135))) (node (node (lf 221195) (lf 1026930675532202056) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 8265042165009354391606) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968211596) (lf 765686710423339016) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129386946608) (lf 8781559988681230073878) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14027202705) (lf 900822184887795736) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 918844280247222336) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 6272568601973985820684) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 7453277329477995986980) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 8043555121041219354652) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866527) (lf 9150593976835685220424) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245001371) (lf 5682272796012252938260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227975) (lf 8781442906086034505770) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 8781560010671462629438) (lf 1204363)) (node (lf 10846928735012479320070) (lf 954857684640202796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119311039013063) (lf 7674512142180183867400) (lf 119311039013063) (lf 119311039013063)) (node (lf 66528037642313) (lf 1071975468502990868) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093893) (lf 1080987063388209163) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 9150539923744552026166) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7453340364479616499720) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7305676349792728727578) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 131948912050200) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1008922871206674496) (lf 135802505322663) (lf 135802505322663)) (node (lf 118761551708308) (lf 8781343810401557757964) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326223) (lf 972886382169604132) (lf 3326223) (lf 3326223))) (node (node (lf 10537312397) (lf 7822257242551085383708) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 8634085144969901506636) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 7674539170375017906196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162479) (lf 8781559999676346351658) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 1008908580441292858) (lf 999906876395864132) (lf 4630683653)) (node (lf 101166211170440) (lf 8634031084182186917932) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291179273090748661770) (lf 7231817306008113594376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 6494019608349008805910) (lf 7584211051) (lf 7584211051))) (node (node (lf 81605370723245044590002182) (lf 85766202163224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 9150666024534118629430) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750363153) (lf 8191246156226359771144) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783927) (lf 7453340374375221149722) (lf 17114783927) (lf 17114783927))) (node (node (lf 954848892909928580) (lf 1117004865827602456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32438948806682) (lf 1144037459110920256) (lf 32438948806682) (lf 32438948806682)) (node (lf 16577716423) (lf 7010555458514021908492) (lf 16577716423) (lf 16577716423)) (node (lf 3211553) (lf 8781442903887011250214) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 8043681221830785957916) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 9371972926716181774420) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 972868788909555732) (lf 1843297) (lf 1843297)) (node (lf 102263909990424) (lf 972888581998198832) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 581639) (lf 128652189450304) (lf 1071965570348154950) (lf 581639)) (node (lf 129205167055019) (lf 8264979114614571089974) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 7010510420318724866056) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 7453340372176197894166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 981879282806915096) (lf 1187857) (lf 1187857)) (node (lf 417811) (lf 8855337977568157040698) (lf 417811) (lf 417811)) (node (lf 123709085524113) (lf 5682263784414951669772) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826371108926) (lf 8191291202118238208026) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1677910025) (lf 1080987063388209176) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244535) (lf 8855355999663247949896) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622493385) (lf 7453376395475658784780) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326251) (lf 891803992664358950) (lf 3326251) (lf 3326251))) (node (node (lf 10625756967207314882576) (lf 8634031075386093895708) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 117111747289221) (lf 9150612004428334268512) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 891813891221798932) (lf 15369789603) (lf 15369789603)) (node (lf 136348502523928) (lf 118760410644548) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 286731) (lf 1116978477548142603) (lf 7453367415764194721854) (lf 286731)) (node (lf 6778298373) (lf 9150666010240467468316) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874311) (lf 6493884492663606050824) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449665575) (lf 8191246162823429537812) (lf 7449665575) (lf 7449665575))) (node (node (lf 1269899) (lf 1117002668079775816) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9150485880549023481910) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 972874285662470152) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 6272631660065350516762) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 1008908577555300376) (lf 1812111379) (lf 1812111379)) (node (lf 531454995955236886) (lf 1026930672914726976) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14698569923) (lf 7453160222693544607756) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 891813892295540772) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 9150359765465805717532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019321196298414) (lf 9150611991234194735176) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 122060489179290) (lf 7010438369321756573716) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195211) (lf 118759605223466) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 100059853537291) (lf 118760007335998) (lf 1597587)) (node (lf 11879637157) (lf 1080958476085624876) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 6124994647185017716744) (lf 114912455598217) (lf 114912455598217)) (node (lf 60480320979018) (lf 828747003898052630) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7527046286980976582794) (lf 1080989264223535204) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 8855419040162426601526) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 855758702970912776) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 8191120065332397817882) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 15944596496403) (lf 954873077803057176) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 1117009263874179136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967054547) (lf 738667311682322444) (lf 14967054547) (lf 14967054547)) (node (lf 3211543) (lf 972888581192892452) (lf 3211543) (lf 3211543))) (node (node (lf 253975) (lf 9371783744745506291740) (lf 253975) (lf 253975)) (node (lf 13624729795) (lf 9150666036628746534988) (lf 13624729795) (lf 13624729795)) (node (lf 17114603743) (lf 6272631656766815633428) (lf 17114603743) (lf 17114603743)) (node (lf 3342703) (lf 1071957878195994672) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074084997) (lf 1116994971498381370) (lf 8191264204709729747014) (lf 11074084997)) (node (lf 32438747504683) (lf 8634058105779951190060) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509478091) (lf 972862191034384392) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 7305703369191469744150) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433745) (lf 981870486713761816) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 1008908577555349562) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298454544) (lf 972888579313844232) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121139304) (lf 7674728324857902694426) (lf 8121139304) (lf 8121139304))) (node (node (lf 116558702747780) (lf 1053958868151468056) (lf 116558702747780) (lf 116558702747780)) (node (lf 12550824107) (lf 1144039658134208576) (lf 12550824107) (lf 12550824107)) (node (lf 1108007568621060294) (lf 792710507210866700) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3227941) (lf 101166210678822) (lf 3227941) (lf 3227941))) (node (node (lf 2080612377) (lf 8855337961075482624028) (lf 2080612377) (lf 2080612377)) (node (lf 97926681079912863791333380) (lf 9372062998708729348180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958062288) (lf 7453250299084138692628) (lf 123709958062288) (lf 123709958062288)) (node (lf 109960491499544) (lf 972891880533131312) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1630343) (lf 136347495432203) (lf 999917878088810570) (lf 1630343)) (node (lf 8633913991695816810634) (lf 900819985864589366) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 43985633099844) (lf 7674593206973476683784) (lf 43985633099844) (lf 43985633099844)) (node (lf 1144046262788374702) (lf 7453367393773962166294) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5435957261) (lf 837769590141796376) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 8265096210403906191418) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 6493920523659648335884) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140204243271902) (lf 1071975468905644058) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 32437539397651) (lf 1117018059967332376) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956087) (lf 8412670170690432434248) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867454554312) (lf 7674755338759085572108) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260721) (lf 8191264187117543702566) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 8265123215508996046876) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 9150666047623862812768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 101165002719252) (lf 1876069) (lf 1876069)) (node (lf 139647037456408) (lf 118760544862278) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 1106053) (lf 837764092583575563) (lf 972886383914434622) (lf 1106053)) (node (lf 15369347237) (lf 8264961094718503436332) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 972854494452875272) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 8191264177221939052564) (lf 8121032805) (lf 8121032805))) (node (node (lf 42334217805837) (lf 981901276059746388) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 8633995060882726027318) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 882806691161735176) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 6272640667264605274138) (lf 974931) (lf 974931))) (node (node (lf 5570256915) (lf 1116994970222805016) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091751) (lf 1144024264971190336) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704925204) (lf 7010456379322219577356) (lf 5704925204) (lf 5704925204)) (node (lf 3244301) (lf 7231979450987862016036) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 7822239228152575868956) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 9371999941716876279880) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690034767) (lf 972859992816402452) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342673) (lf 7453376411968333201450) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 900819990360948790) (lf 8191246189211708604484) (lf 872488965)) (node (lf 11879637129) (lf 8043681230626878980140) (lf 11879637129) (lf 11879637129)) (node (lf 972888033719779464) (lf 7305586267904576503816) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411962027) (lf 972862191973908502) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385041) (lf 1117024658043895920) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 9150593966940080570422) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434573) (lf 7674728314962298044424) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147447) (lf 972874286870429722) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 1053952271081603096) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 1053962166686400576) (lf 16711622839) (lf 16711622839)) (node (lf 16577716441) (lf 8781397853597086302220) (lf 16577716441) (lf 16577716441)) (node (lf 3326231) (lf 936838889426518052) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 1008892084880932892) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 9150566961834990714964) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 7305649324896429572116) (lf 14967070927) (lf 14967070927)) (node (lf 9059893259) (lf 7674728336952530599984) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 13221601413) (lf 109960223064128) (lf 8191291226307494019142) (lf 13221601413)) (node (lf 58827831894059) (lf 9371954890327439704108) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 6493992579054663139336) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324271) (lf 855785094336987158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695883) (lf 1080949679992307736) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 1116994970222854202) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595529) (lf 972891877848776712) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712122584) (lf 972886381498515482) (lf 16712122584) (lf 16712122584))) (node (node (lf 10256632915856673923078) (lf 1008926169741606936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911211163) (lf 1117024657037197376) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568620961942) (lf 7305766414088694906892) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3227943) (lf 855775195645329446) (lf 3227943) (lf 3227943))) (node (node (lf 6509797401) (lf 8412634117704157593628) (lf 6509797401) (lf 6509797401)) (node (lf 125907840311491) (lf 9150593986731289870426) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101264080) (lf 828759098391920660) (lf 15101264080) (lf 15101264080)) (node (lf 119855827861528) (lf 1071953475720249392) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 9740205138888510980100) (lf 139647305891904) (lf 118761215295568) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1008906378532094006) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 8781397851398063046664) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 972886381230080022) (lf 1974385) (lf 1974385))) (node (node (lf 401425) (lf 954863182198259736) (lf 401425) (lf 401425)) (node (lf 3422855189) (lf 8412724206189379584058) (lf 3422855189) (lf 3422855189)) (node (lf 8855446076609772716176) (lf 7305577262904345001996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1148553160883421374) (lf 7453232293481722200100) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85231410240267290920763402) (lf 1144042956669141016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 9371900862525073948744) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 8781559983183671934988) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 8781587019075087368230) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 9371927859933582409756) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 9371999957110039068772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 55531914428452) (lf 7674701299961603538964) (lf 55531914428452) (lf 55531914428452)) (node (lf 774704907143184412) (lf 999910180299456586) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1597573) (lf 1008900883591462956) (lf 7674755366246876266558) (lf 1597573)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 468418346611146760) (lf 6124985639985762959368) (lf 468418346611146760) (lf 468418346611146760)) (node (lf 8121032777) (lf 8191291198819703324692) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136398098442) (lf 1026940571136852058) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 8265096208204882935862) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 118759604944904) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 972868789312208922) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 119852807749656) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1026932871938015296) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530389) (lf 7674539165976971395084) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211535) (lf 7674728330355460833316) (lf 3211535) (lf 3211535))) (node (node (lf 1946329101) (lf 8855256896282189807644) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 8634031101774372962380) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 7010456383720266088468) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3318163) (lf 7674755355251759988778) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 1144014369366392843) (lf 909834883848290372) (lf 1409392645)) (node (lf 12416491657) (lf 9150485875051465343020) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 675614717875765256) (lf 50032947060803) (lf 50032947060803)) (node (lf 130857656139946) (lf 7305649325995941199894) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 647179) (lf 1144050654123114616) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 8781532959386884407304) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 909828290133966874) (lf 17114800375) (lf 17114800375))) (node (node (lf 83418980732527781374738436) (lf 954875276826345496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 1026943867054456896) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577667223) (lf 7453250294686092181516) (lf 16577667223) (lf 16577667223)) (node (lf 3277083) (lf 7305676356389798494246) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1116978477548437532) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 9150593983432754987092) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699612319) (lf 738671709728833556) (lf 140202699612319) (lf 140202699612319)) (node (lf 94567060045848) (lf 972886382974910512) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1105927) (lf 116557561364544) (lf 118760544206918) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 9150666019036560490540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478226456714) (lf 972867688592605192) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735787) (lf 118759605059606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433759) (lf 837764092583575576) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8043681238323460374586) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1071975467697684488) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438225983) (lf 972888580521803802) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282224791) (lf 1117012562409111576) (lf 12282224791) (lf 12282224791)) (node (lf 1532061) (lf 8043699260418551283784) (lf 1532061) (lf 1532061)) (node (lf 16711885013) (lf 7305793435686459179020) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 7453376409769309945894) (lf 3195179) (lf 3195179))) (node (node (lf 6510092313) (lf 9371864809538799108124) (lf 6510092313) (lf 6510092313)) (node (lf 112713432342661) (lf 9150639022727563657306) (lf 112713432342661) (lf 112713432342661)) (node (lf 876643) (lf 7674638249566820237332) (lf 876643) (lf 876643)) (node (lf 125353386082328) (lf 104465953521726) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 13490069641) (lf 954873077803057163) (lf 122060287049822) (lf 13490069641)) (node (lf 26391299309604) (lf 1116992771199598646) (lf 26391299309604) (lf 26391299309604)) (node (lf 114362968260804) (lf 7305676339897124077576) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129454063665) (lf 7674755344256643710998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 1080963973643681816) (lf 11879456909) (lf 11879456909)) (node (lf 294932) (lf 9371972912422530613306) (lf 294932) (lf 294932)) (node (lf 6107586627) (lf 8191020978444014092300) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 7305676355290286866468) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 774704902110019612) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 8855419050058031251528) (lf 105015911309487) (lf 105015911309487)) (node (lf 51683154018330) (lf 1071975467966119948) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178821) (lf 828759099868315690) (lf 3178821) (lf 3178821))) (node (node (lf 15235080355) (lf 9150593952646429409308) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 9372063010803357253738) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369781412) (lf 7305793440084505690132) (lf 15369781412) (lf 15369781412)) (node (lf 85771235622940) (lf 999913478834339920) (lf 85771235622940) (lf 85771235622940)))))) (node (node (node (node (node (lf 286725) (lf 1026906483658555403) (lf 130856380727406) (lf 286725)) (node (lf 3020202019) (lf 9371972895929856196636) (lf 3020202019) (lf 3020202019)) (node (lf 44535120453701) (lf 6051162634893771505672) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944103) (lf 7453376399873705295892) (lf 7449944103) (lf 7449944103))) (node (node (lf 352267) (lf 1053952273028038728) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8412616117599299239990) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 8781415865796572561416) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 936831192845123606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845489248239752) (lf 918836583665713176) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65425170161703) (lf 954873077803057216) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794259) (lf 6493929530858903093260) (lf 1794259) (lf 1794259)) (node (lf 3211529) (lf 792723701350400036) (lf 3211529) (lf 3211529))) (node (node (lf 120407194820755) (lf 8264916049926136627228) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551833775) (lf 9371954905720602493000) (lf 140200551833775) (lf 140200551833775)) (node (lf 120410684874907) (lf 6124994653782087483412) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260743) (lf 891813892698193962) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 1144008871808172043) (lf 972891881472655422) (lf 1335435)) (node (lf 12282290339) (lf 981879282807078956) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614601) (lf 972858892499451912) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860028488) (lf 999880488116797460) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 6346382602072256233604) (lf 1117015861950873696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 9371900852629469298742) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 7674701293364533772296) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7453250302382673575962) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 136347495432216) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1026937269984591936) (lf 135802505322647) (lf 135802505322647)) (node (lf 972894631594852500) (lf 828752500785184780) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195157) (lf 8191246171619522560036) (lf 3195157) (lf 3195157))) (node (node (lf 86321998758028) (lf 8043618171436002656284) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 972862191839690772) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244399) (lf 8191291210914331230250) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630814725) (lf 1080966172666970123) (lf 1071964470836527172) (lf 4630814725)) (node (lf 101166882275464) (lf 9150539918246993887276) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385788735498) (lf 7305604282303086018568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 7305676347593705472022) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187979) (lf 900805692213133336) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 9372062982216054931510) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553310987325458780586000) (lf 891787499989942280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 972881983451938842) (lf 2023607) (lf 2023607))) (node (node (lf 116558702747794) (lf 981901273039798296) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819325107) (lf 1053967664244621376) (lf 12819325107) (lf 12819325107)) (node (lf 14966907031) (lf 7453277316283856453644) (lf 14966907031) (lf 14966907031)) (node (lf 3244321) (lf 855785095410728998) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 8265042150715703230492) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 9150639019429028773972) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338129) (lf 747678908983590932) (lf 6510338129) (lf 6510338129)) (node (lf 9060220952) (lf 8191264192615101841456) (lf 9060220952) (lf 9060220952)))) (node (node (node (lf 1122439) (lf 131950455947328) (lf 972891882277961802) (lf 1122439)) (node (lf 129205167022243) (lf 8412553067204515938358) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921869) (lf 7231871349203642138632) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485263) (lf 972881983183503382) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 1008900880973791256) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 9150485882748046737466) (lf 3959873587) (lf 3959873587)) (node (lf 132505178546321) (lf 6051198665889813790732) (lf 132505178546321) (lf 132505178546321)) (node (lf 140204310388959) (lf 936833391868379162) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1677893641) (lf 1117015860944044056) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244511) (lf 9150503904843137646664) (lf 35738356244511) (lf 35738356244511)) (node (lf 136904298930389) (lf 7674737324360576057356) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 8781541983078813581350) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207314849808) (lf 8855392004271011168284) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125907840311429) (lf 9371972933313251541088) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 909828289731313684) (lf 15772442819) (lf 15772442819)) (node (lf 136347495104523) (lf 107764488405060) (lf 136347495104523) (lf 136347495104523))))) (node (node (node (node (lf 548875) (lf 1116978478823964700) (lf 882809987549134910) (lf 548875)) (node (lf 10773348923200854310916) (lf 9372062967922403770396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 828739306377019400) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986536487) (lf 891794097059708948) (lf 7986536487) (lf 7986536487))) (node (node (lf 1400971) (lf 1144024265575612488) (lf 1400971) (lf 1400971)) (node (lf 11879686285) (lf 9371846809433940754486) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 792708308187611144) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 7305649328194964455450) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5570207763) (lf 1026922976333217816) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091763) (lf 1053952271081603136) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 675616916899020812) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 909828290805055524) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 6863008536317934354460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019321196298398) (lf 9371972920119112007752) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 120410617757850) (lf 7305586274501646270484) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342667) (lf 7453340383171314171946) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 900819985864507399) (lf 1071961172301643838) (lf 1597603)) (node (lf 12416508069) (lf 1116987273641459756) (lf 12416508069) (lf 12416508069)) (node (lf 119310502109321) (lf 6272568599774962565128) (lf 119310502109321) (lf 119310502109321)) (node (lf 60480320978986) (lf 7010456384819777716246) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7527046286980775231620) (lf 1117018060974129252) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 9150566945342316298294) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 8781505937789120135176) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 765696606027989018) (lf 2023543) (lf 2023543))) (node (node (lf 1946329107) (lf 981894675969933336) (lf 1946329107) (lf 1946329107)) (node (lf 9076626847213796245654) (lf 1144030862041055296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564352199) (lf 7305658327697637818380) (lf 14564352199) (lf 14564352199)) (node (lf 3227927) (lf 8191264186018032074788) (lf 3227927) (lf 3227927))) (node (node (lf 516127) (lf 900805692213428252) (lf 516127) (lf 516127)) (node (lf 14161600707) (lf 9372062994310682837068) (lf 14161600707) (lf 14161600707)) (node (lf 15101321375) (lf 6493992585651732906004) (lf 15101321375) (lf 15101321375)) (node (lf 3252619) (lf 7453340386469849055280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 1144016568389681163) (lf 909835983359918150) (lf 13221568645)) (node (lf 58827026571307) (lf 9150566939844758159404) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 693629116385280008) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574799) (lf 7453277321781414592534) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695889) (lf 1008892084880637976) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1026922976333267002) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573325) (lf 8191264170624869285896) (lf 123709085573325) (lf 123709085573325)) (node (lf 991350) (lf 882790196339834906) (lf 991350) (lf 991350))) (node (node (lf 1237015) (lf 1080980466318344216) (lf 1237015) (lf 1237015)) (node (lf 12550824091) (lf 1080992560946430016) (lf 12550824091) (lf 12550824091)) (node (lf 999917878626533526) (lf 8781442889593360089100) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3309861) (lf 7305766428382346068006) (lf 3309861) (lf 3309861))) (node (node (lf 4362330141) (lf 9150485866255372320796) (lf 4362330141) (lf 4362330141)) (node (lf 97926681115943860034904068) (lf 8412724223781565628506) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101313240) (lf 7674611227969055965204) (lf 15101313240) (lf 15101313240)) (node (lf 112159246352408) (lf 936845486496284720) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1122313) (lf 136348770959424) (lf 118760812642378) (lf 1122313)) (node (lf 8633913990596238000266) (lf 918834384642506806) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43985633099788) (lf 972868788104249352) (lf 43985633099788) (lf 43985633099788)) (node (lf 1080995317913600174) (lf 882787997316579350) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 139273) (lf 100059853537304) (lf 139273) (lf 139273)) (node (lf 12550824099) (lf 9150539925943575281722) (lf 12550824099) (lf 12550824099)) (node (lf 8855378520966094717072) (lf 828743704692031500) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204243271870) (lf 8781650062872800903194) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 50031738724379) (lf 1144039658134208536) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956063) (lf 8634031099575349706824) (lf 69823350956063) (lf 69823350956063)) (node (lf 1794139) (lf 972888579582279692) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 909818391173873702) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 8412697168098940895260) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 9372026976508780085344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1071957876316946452) (lf 57731139018789) (lf 57731139018789)) (node (lf 139646432641035) (lf 108864000032838) (lf 139646432641035) (lf 139646432641035))))) (node (node (node (node (lf 1138821) (lf 837764098019508268) (lf 8191246185913173721150) (lf 1138821)) (node (lf 15369281669) (lf 8412535047308448284716) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 630578721601978376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 909808495569223700) (lf 7047258185) (lf 7047258185))) (node (node (lf 80999653353768227677749252) (lf 1008922873824018516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8855355989767643299894) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 891813890416492552) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7010510430214329516058) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1144016568389681176) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 954875276826345536) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734747664404) (lf 7231817308207136849932) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260685) (lf 7453340379872779288612) (lf 3260685) (lf 3260685))) (node (node (lf 1946378261) (lf 8264961085922410414108) (lf 1946378261) (lf 1946378261)) (node (lf 4362592305) (lf 9150666034429723279432) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 8191029990041315360788) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211615) (lf 7674737340853250474026) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1409359877) (lf 1026920779927552054) (lf 891820485338775620) (lf 1409359877)) (node (lf 12416508041) (lf 8265042159511796252716) (lf 12416508041) (lf 12416508041)) (node (lf 972891882211819656) (lf 7453160220494521352200) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411765419) (lf 6272631657866327261206) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 1117024658312331376) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 9371954895824997842998) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 972885280778911752) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040503) (lf 8191147086930162090010) (lf 1040503) (lf 1040503))) (node (node (lf 5704458261) (lf 1080973869248479256) (lf 5704458261) (lf 5704458261)) (node (lf 16644513974) (lf 1080983764853276736) (lf 16644513974) (lf 16644513974)) (node (lf 14967054487) (lf 828755799320117260) (lf 14967054487) (lf 14967054487)) (node (lf 3162395) (lf 118758262505508) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1026906483658850332) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 7453223277486374420500) (lf 17114587355) (lf 17114587355)) (node (lf 123154362793995) (lf 882802290967740464) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 11074183301) (lf 109960491499584) (lf 936857581124190278) (lf 11074183301)) (node (lf 58827831861283) (lf 9150611975841031946284) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 828752500516749320) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523735119) (lf 891813891356016662) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302663) (lf 1116978477548142616) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 1144016568389730362) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353743) (lf 8191291192222633558024) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712122552) (lf 8191246166121964421146) (lf 16712122552) (lf 16712122552))) (node (node (lf 10256632915856606773254) (lf 1026940568519524376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 1144046255204073536) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108007568218308758) (lf 7453340366678639755276) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260711) (lf 7305793449980110340134) (lf 3260711) (lf 3260711))) (node (node (lf 6510092317) (lf 8633995046589074866204) (lf 6510092317) (lf 6510092317)) (node (lf 125908377182403) (lf 9371954915616207143002) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 7231916391796985692180) (lf 1859683) (lf 1859683)) (node (lf 123154362794008) (lf 891817192172601406) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 9740205143286557491204) (lf 918844284475113544) (lf 1071975472529522768) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 1026920777310011446) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 6494019600652427411464) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 8191246163922941165590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 663569) (lf 981884780365135896) (lf 663569) (lf 663569)) (node (lf 409636) (lf 9150593969139103825978) (lf 409636) (lf 409636)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 747687705076613156) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1117024657037197336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 8265123239698251857992) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 50033349713947) (lf 8191291194421656813580) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277119) (lf 118758396723238) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9150666049822886068324) (lf 1630279) (lf 1630279)) (node (lf 57181383196708) (lf 972881983049285652) (lf 57181383196708) (lf 57181383196708)) (node (lf 819740897712504843) (lf 111063023288394) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 1204359) (lf 1008900880973791243) (lf 972888582937722942) (lf 1204359)) (node (lf 30239724199971) (lf 8264979109117012951084) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614661) (lf 828743704423596040) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 936830093333495828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112709673787525) (lf 1117012563415990362) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 8412670160794827784246) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 101164197412872) (lf 14027448519) (lf 14027448519)) (node (lf 64877763379250) (lf 6494019610548032061466) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10403111059) (lf 123151745286168) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 1080976068271767616) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 972862191302819852) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 882795693897973796) (lf 3244303) (lf 3244303))) (node (node (lf 15944663597068) (lf 9150404801462079504412) (lf 15944663597068) (lf 15944663597068)) (node (lf 5033730115) (lf 9150539935839179931724) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932668928030) (lf 7231817312605183361044) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342687) (lf 972888581595545642) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 102258876825611) (lf 8191291225207982391364) (lf 2483134469)) (node (lf 12416589961) (lf 9371846803936382615596) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 6051225685288554807304) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 7453223278585886048278) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385055) (lf 774704900767711256) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 9371972910223507357750) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 7453376393276635529224) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040055) (lf 936849887898239002) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670547) (lf 1008918473160097816) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293674) (lf 1053965465221333056) (lf 34088820293674) (lf 34088820293674)) (node (lf 14967005383) (lf 8191120057635816423436) (lf 14967005383) (lf 14967005383)) (node (lf 3293467) (lf 7453250308979743342630) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 1144000075715313692) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 9371954912317672259668) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587343) (lf 7305658332095684329492) (lf 17114587343) (lf 17114587343)) (node (lf 100064618266648) (lf 891809490222497840) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 73735) (lf 119855827861568) (lf 1071975471858434118) (lf 73735)) (node (lf 90068884532267569981440010) (lf 9372062976718496792620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058123378647646346) (lf 6272640657369000624136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090831) (lf 999900282413105174) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695903) (lf 94562295316504) (lf 1695903) (lf 1695903)) (node (lf 450611) (lf 8265042167208377647162) (lf 450611) (lf 450611)) (node (lf 123709085556881) (lf 999873891047030792) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826908110942) (lf 8191264180520473935898) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 819742003734659206) (lf 1144034160575987736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1417373) (lf 8265060189303468556360) (lf 1417373) (lf 1417373)) (node (lf 15101272265) (lf 7453367388276404027404) (lf 15101272265) (lf 15101272265)) (node (lf 3244331) (lf 7674737338654227218470) (lf 3244331) (lf 3244331))) (node (node (lf 6510092305) (lf 8043735265026314502172) (lf 6510092305) (lf 6510092305)) (node (lf 125908377215173) (lf 9150666044325327929434) (lf 125908377215173) (lf 125908377215173)) (node (lf 811075) (lf 972874286467776532) (lf 811075) (lf 811075)) (node (lf 125351036649483) (lf 891820490707484740) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 900799099506311300) (lf 954873081494143048) (lf 130856380121192) (lf 900799099506311300)) (node (lf 26391299309580) (lf 7527172402059630149686) (lf 26391299309580) (lf 26391299309580)) (node (lf 936861435992506508) (lf 7453250292487068925960) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129789796432) (lf 972888580253368342) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14026940557) (lf 1116992771199516696) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 9150639005135377612858) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 666609717644263436) (lf 1745107) (lf 1745107)) (node (lf 3260675) (lf 7453250307880231714852) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 7379472334386467536924) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 9150566955237920948296) (lf 105015911309471) (lf 105015911309471)) (node (lf 50033282596890) (lf 999876090070286348) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195205) (lf 7010555475006696325162) (lf 3195205) (lf 3195205))) (node (node (lf 12013887651) (lf 9371954881531346681884) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 9372063014101892137072) (lf 13490512067) (lf 13490512067)) (node (lf 125909249589412) (lf 7453367392674450538516) (lf 125909249589412) (lf 125909249589412)) (node (lf 954848891969896476) (lf 114361558171728) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 548869) (lf 1053928081825431563) (lf 130854232637544) (lf 548869)) (node (lf 3020201989) (lf 9150638988642703196188) (lf 3020201989) (lf 3020201989)) (node (lf 57729259987013) (lf 6124949611188743929864) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047012391) (lf 7674737328758622568468) (lf 7047012391) (lf 7047012391))) (node (node (lf 614411) (lf 1080973871060746312) (lf 614411) (lf 614411)) (node (lf 11611234445) (lf 8633977046484216512566) (lf 11611234445) (lf 11611234445)) (node (lf 5436465227) (lf 7305703361494888349704) (lf 5436465227) (lf 5436465227)) (node (lf 16175186128) (lf 118757322981398) (lf 16175186128) (lf 16175186128))) (node (node (lf 1204243) (lf 954865381221548056) (lf 1204243) (lf 1204243)) (node (lf 531458844581576742) (lf 981894675969933376) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1728707) (lf 828744804203675660) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 8781442902787499622436) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 8412490002516081475612) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 8634103157169387765832) (lf 140200551833759) (lf 140200551833759)) (node (lf 122060489244874) (lf 6272568606372032331796) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342663) (lf 909828291207708714) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 837769590141796363) (lf 936853183077679166) (lf 1597579)) (node (lf 12282355879) (lf 1008900880973955116) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125705) (lf 666607518621007880) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 1071938082557460500) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 1117015862219309152) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 8265123229802647207990) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 972881982243979272) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7674611231267590848538) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 139646432968728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1053958868151468096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112082825364) (lf 7010501415318493364236) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227925) (lf 891802893152731172) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 8264979100320919928860) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 693635713455046676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3285391) (lf 118758665158698) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 1116994971229945914) (lf 7674755370644922777670) (lf 9463472261)) (node (lf 101166882259080) (lf 9371900847131911159852) (lf 101166882259080) (lf 101166882259080)) (node (lf 113813212455107) (lf 7453178234893030866952) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929871) (lf 7453250300183650320406) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187975) (lf 918820090991050776) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 900822184887844922) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901283135817486237712) (lf 8781541966586139164680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039929) (lf 7305793443383040573466) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 1008922871206674456) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325099) (lf 1080989262411497536) (lf 12819325099) (lf 12819325099)) (node (lf 16577716375) (lf 7674638245168773726220) (lf 16577716375) (lf 16577716375)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 8412616103305648078876) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 9371999948313946046548) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510329936) (lf 6494019607249497178132) (lf 6510329936) (lf 6510329936)) (node (lf 9328656408) (lf 909823888732012592) (lf 9328656408) (lf 9328656408)))) (node (node (node (lf 1237127) (lf 131948912050187) (lf 8191291228506517274698) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8855274924974350483510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 7305658325498614562824) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 855766399552307222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139277) (lf 1116987273641295896) (lf 139277) (lf 139277)) (node (lf 12550856883) (lf 9371846811632964010042) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353681) (lf 6124985642184786214924) (lf 132506252353681) (lf 132506252353681)) (node (lf 140204310388927) (lf 8781587012478017601562) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 1144037459110920216) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8043735289215570313288) (lf 69823350956091) (lf 69823350956091)) (node (lf 136903762026697) (lf 891789699013197836) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211569) (lf 7674755353052736733222) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 9150639026026098540640) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 936849887495585812) (lf 15772442787) (lf 15772442787)) (node (lf 136348770959384) (lf 909835988728627270) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 286739) (lf 1144000076588236828) (lf 7453376422963449479230) (lf 286739)) (node (lf 15369281699) (lf 819749694476828716) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 7305541231908302716936) (lf 57729259986953) (lf 57729259986953)) (node (lf 531485235746488358) (lf 7674755343157132083220) (lf 531485235746488358) (lf 531485235746488358))) (node (node (lf 1663115) (lf 1026932874555457612) (lf 1663115) (lf 1663115)) (node (lf 11611185293) (lf 8265060179407863906358) (lf 11611185293) (lf 11611185293)) (node (lf 5302214727) (lf 8781442887394336833544) (lf 5302214727) (lf 5302214727)) (node (lf 16174940336) (lf 7453223280784909303834) (lf 16174940336) (lf 16174940336))) (node (node (lf 1812127763) (lf 1053944574500093976) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 1080973869248479296) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 6125012663782550487052) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 936849888569327652) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 7379517370382741323804) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1144019321196232862) (lf 8855491107652069310536) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 999919527894007962) (lf 7453160227091591118868) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178833) (lf 7305793452179133595690) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7453376426261984362564) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 7527172396562072010796) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013001) (lf 828744803935240200) (lf 119311039013001) (lf 119311039013001)) (node (lf 58830449360938) (lf 7305604289999667413014) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 139275) (lf 1117018061242564708) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 7305793433487435923464) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 7453277323980437848090) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704425491) (lf 1008916274136809496) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 1008926169741606976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352151) (lf 7453232280287582666764) (lf 14564352151) (lf 14564352151)) (node (lf 3277079) (lf 909817291662245924) (lf 3277079) (lf 3277079))) (node (node (lf 778271) (lf 954848888547180572) (lf 778271) (lf 778271)) (node (lf 15235342531) (lf 8265123246295321624660) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862863) (lf 828752501322055700) (lf 140202833862863) (lf 140202833862863)) (node (lf 3187075) (lf 7305793455477668479024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 1144016569262653498) (lf 8781560015069509140550) (lf 10000375941)) (node (lf 58826892337187) (lf 8634085127377715462188) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 6125057697579801018376) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523735147) (lf 972874286601994262) (lf 8523735147) (lf 8523735147))) (node (node (lf 1302667) (lf 1026906483658555416) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 1053944574500143162) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 909801898499457032) (lf 132505178595533) (lf 132505178595533)) (node (lf 991336) (lf 7453376403172240179226) (lf 991336) (lf 991336))) (node (node (lf 84022336846697872777953286) (lf 1117009263874179096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550758555) (lf 1117021358502264896) (lf 12550758555) (lf 12550758555)) (node (lf 1108007568621060246) (lf 909828289194442764) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162407) (lf 7453340380972290916390) (lf 3162407) (lf 3162407))) (node (node (lf 6510092319) (lf 9371846795140289593372) (lf 6510092319) (lf 6510092319)) (node (lf 125907571876035) (lf 8634085152666482901082) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101313232) (lf 972870987932844052) (lf 15101313232) (lf 15101313232)) (node (lf 116557292929048) (lf 118759067811888) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 9739988966106397196292) (lf 139647037456448) (lf 1071975472126869578) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 954863182198341686) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336164282380) (lf 8191102041038283653128) (lf 42336164282380) (lf 42336164282380)) (node (lf 1144046262788145326) (lf 7453376400973216923670) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 3288473609) (lf 900819985864507416) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 9371900854828492554298) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966672) (lf 7010429357724455305228) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140204243140798) (lf 828753601907441700) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738740763) (lf 1080992560946429976) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 8855392028460266979400) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909905995) (lf 8191264172823892541452) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162431) (lf 8781559997477323096102) (lf 3162431) (lf 3162431))) (node (node (lf 11208532131) (lf 8634058096983858167836) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 9372063005305799114848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57181383442500) (lf 7305766418486741418004) (lf 57181383442500) (lf 57181383442500)) (node (lf 139647305891864) (lf 936859785516154954) (lf 139647305891864) (lf 139647305891864))))) (node (node (node (node (lf 1204357) (lf 94562295316491) (lf 891817186803892286) (lf 1204357)) (node (lf 125905692565637) (lf 8633895976193365557292) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 5534689829625983565832) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121098345) (lf 8781559987581718446100) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000833945388945089052676) (lf 1117009264881107028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 9150503894947532996662) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 909828288926007304) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7305658335394219212826) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 109955995140120) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 981896874993221696) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704810516) (lf 7305604284502109274124) (lf 5704810516) (lf 5704810516)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453))) (node (node (lf 1946378253) (lf 8412535038512355262492) (lf 1946378253) (lf 1946378253)) (node (lf 4362584112) (lf 9372026963314640552008) (lf 4362584112) (lf 4362584112)) (node (lf 69825498701903) (lf 675621314945531924) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244383) (lf 891806191687614506) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483101701) (lf 1116992772206690358) (lf 8781541999571487998020) (lf 2483101701)) (node (lf 12416589989) (lf 8412616112101741101100) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 7674521149379438624776) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 6493992586751244533782) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253963) (lf 1144046255204073483) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 8634103147273783115830) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434569) (lf 8191237149027105013768) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 8781442897289941483546) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704491029) (lf 1117002666804314136) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 1117012562409111616) (lf 1531963) (lf 1531963)) (node (lf 16577667271) (lf 7010528436916257636364) (lf 16577667271) (lf 16577667271)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1053928081825726492) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8634085149367948017748) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 7674584206371291693076) (lf 14967070879) (lf 14967070879)) (node (lf 85770966892568) (lf 7453376415266868084784) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 13221666949) (lf 116557292929088) (lf 8781587036667273412678) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 9150638997438796218412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 7305649318299359805448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735087) (lf 909828289865531414) (lf 8523735087) (lf 8523735087))) (node (node (lf 1433735) (lf 1144000075715018776) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 7527172404258653405242) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 936823496263729160) (lf 123709085556937) (lf 123709085556937)) (node (lf 16711876792) (lf 891797395594592282) (lf 16711876792) (lf 16711876792))) (node (node (lf 10671546515) (lf 1053962166686400536) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 1144050653250650176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 7674701295563557027852) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 7453367402570055188518) (lf 3309863) (lf 3309863))) (node (node (lf 4362280977) (lf 8855355975473992138780) (lf 4362280977) (lf 4362280977)) (node (lf 117111747322053) (lf 9150612001129799385178) (lf 117111747322053) (lf 117111747322053)) (node (lf 827491) (lf 7305703368091958116372) (lf 827491) (lf 827491)) (node (lf 123151744958475) (lf 909831590682116158) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 9740205143287027277830) (lf 954873077803057159) (lf 999913473465630800) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 1053942375476887606) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 828755799051681800) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 891795196571336726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219409) (lf 1008906378532012056) (lf 5436219409) (lf 5436219409)) (node (lf 409620) (lf 9371954898024021098554) (lf 409620) (lf 409620)) (node (lf 6107603027) (lf 7674512144379207122956) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 828755800930730020) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 1144046255204073496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608588390430) (lf 8412697192288196706376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 51683154083914) (lf 936825695286984716) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309887) (lf 999890383721447462) (lf 3309887) (lf 3309887))) (node (node (lf 11476983971) (lf 8634085118581622439964) (lf 11476983971) (lf 11476983971)) (node (lf 43435608825923) (lf 9372063007504822370404) (lf 43435608825923) (lf 43435608825923)) (node (lf 125909316706469) (lf 8191210134026410508308) (lf 125909316706469) (lf 125909316706469)) (node (lf 819740903416971292) (lf 1071967774337515594) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335431) (lf 1053936880133685292) (lf 8191264200311683235902) (lf 1335431)) (node (lf 3691307043) (lf 9150422824656682041388) (lf 3691307043) (lf 3691307043)) (node (lf 119310502125765) (lf 7305577260705321746440) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 8781587009179482718228) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112710479126669) (lf 1117012563684425818) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 8634031089679745056822) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 7231979435594699227144) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 828755800259641370) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 125351036977176) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1117004865827602496) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 8191048000041778364428) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 7453376408669798318116) (lf 3260687) (lf 3260687))) (node (node (lf 10537361557) (lf 837755296893321244) (lf 10537361557) (lf 10537361557)) (node (lf 5033746499) (lf 9371900864724097204300) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357382577569822) (lf 7305604288900155785236) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211625) (lf 8191264189316566958122) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630618117) (lf 102263910039610) (lf 936856481612562500) (lf 4630618117)) (node (lf 101166882275492) (lf 9150503889449974857772) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979639883) (lf 6125012661583527231496) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207784521898) (lf 7305658333195195957270) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647199) (lf 819740897712504856) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 8855491097756464660534) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192781) (lf 7674737322161552801800) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 118759605092378) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 1026932871938015256) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820293658) (lf 1080987063388209216) (lf 34088820293658) (lf 34088820293658)) (node (lf 14967005335) (lf 765688909446594572) (lf 14967005335) (lf 14967005335)) (node (lf 3326235) (lf 8781415882289246978086) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 7527172387765978988572) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 8634103163766457532500) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 7453232284685629177876) (lf 17114587295) (lf 17114587295)) (node (lf 100064886702104) (lf 8781541988576371720240) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 188423) (lf 123151745286155) (lf 999907975907491910) (lf 188423)) (node (lf 129205167038635) (lf 7379535399074901999670) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 6494001586253917896712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090799) (lf 101165136936982) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 900814488306286616) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 8412616119798322495546) (lf 483379) (lf 483379)) (node (lf 132505178579089) (lf 1071931485487693832) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826908110910) (lf 909811794104107034) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1677910037) (lf 1026943867054456856) (lf 1677910037) (lf 1677910037)) (node (lf 12483657884) (lf 8412634141893413404744) (lf 12483657884) (lf 12483657884)) (node (lf 16711950553) (lf 7674728317161321299980) (lf 16711950553) (lf 16711950553)) (node (lf 3260715) (lf 972886382303821862) (lf 3260715) (lf 3260715))) (node (node (lf 10625612833327407104016) (lf 8265096193911231774748) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 125907571875973) (lf 9372063002007264231514) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 792714905257377812) (lf 15772459235) (lf 15772459235)) (node (lf 128651921014808) (lf 909834889216999492) (lf 128651921014808) (lf 128651921014808)))) (node (node (node (lf 1138699) (lf 981894678989979720) (lf 1071978764487688286) (lf 1138699)) (node (lf 24741830492172) (lf 7822320307239519846454) (lf 24741830492172) (lf 24741830492172)) (node (lf 114362968260748) (lf 7674611221371986198536) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129789796400) (lf 8191264178321450680342) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879456905) (lf 1144014369366392856) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 9150666026733141884986) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698586323) (lf 8781316788803793485836) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 765702103586127908) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 7527046286976412385308) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866551) (lf 8412724213885960978504) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245066955) (lf 8781650055176219508748) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342661) (lf 7453277332776530870314) (lf 3342661) (lf 3342661))) (node (node (lf 15235113123) (lf 8634103132980131954716) (lf 15235113123) (lf 15235113123)) (node (lf 13893181639) (lf 5460866824533992112136) (lf 13893181639) (lf 13893181639)) (node (lf 125909249589412) (lf 7674728321559367811092) (lf 125909249589412) (lf 125909249589412)) (node (lf 954848892238331932) (lf 1071971072872398928) (lf 954848892238331932) (lf 954848892238331932)))))))
set_option maxRecDepth 524288 in
private def p35447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c37c87070e361d9c38b801100e6030c164809907720fdc90dc4b72016403c84e901aa2e33a647578d191d4a0184151808104ea45c290cd17f04b9485e2e092158a0a1632909c65b0de145fe8bf873aa423020c03082a30606393461a8e471a1603bc19c81ed006609d412e875d0eb61d843d687b10f361c1c3b3871700de0b1c0e88094a41f44c43bbc79b0eed48367a3920b8606395a3c6c7790f1948263d78734a16f43ec12890b6a40f1eb43d8874b0ece481610686110591480e084815f029d457e8af825ca12b023484a442b809a10aa87ac0c30cf243d2900c5750d3947fe13c80e921f147f62e180f9008e01940f18193014e135c03e51fb81ee122c061471f8e3e030a8fcc19302e5468e03091a2a3ef040c24e80e0a3eb040c8f9c49f01c144f689e8098a3e307a411151ef85a203828f6c4e10d1d47ae18190faa3d30e7c88a51e78f021c0a8f2c271058d478e002806ea3c30a7487d51df820647723c5c7b10f15477604682a901c1116e047845a85ab0b54070400781861c6438e87af0f5a1c0c3c1800707f5117e047845ea3b701a415580e0a3b3136c34751d58366020c8ea4007800e01ca8ebc3032209475608783032299474e12e800f02e547460198098a39f454c3ae51cd8f1e131a391c7230185472e3ae87ad0e5b1cb48e351c981861c643d7870300e5471e02e816302a146c606480cf236147161b181dea38709cc16351c186761a728dfc2fd229946060b19180a37b1c6406150f5a1ea0b2a3abc7570f361cc40aa51bb88f246e61d1851f07d546de02a8140a35b01748d65109a2121d728dad1530ed146ce38187af0e5205428d8c479014d46be02e8076a35b00dc03751ab82c603b414b9104a353017401c841500e1469e1ca82ca89971714265510580ba44c43cd87570446003c0029104a263017438587312261469602e816302a51dd63d38774a347043c0d8808506720c0c0b991892343449c39c510f8022030c88786f6a33f1e6c3b0519d855e19c28cdc0df09e1465e0d98083232d466608a91628f0f1de43c3519786e605cc8cac7770f361cf289ed13d0185464e38d80c2a2230ce4061911102e546461578686a31f45540ef518d80ba039404a80712317454c3895189821e053a12bc33904ad461e0428256a30b0d9c1cb51838186164c0f1518180ba03b40d581df029e449c3a2517f8f4e1d7a8bec7610f361c5a8bdc08901f60a2c8a2494b929604c409a89e29297252c09b88d0a2f313dc2895177a24e1d72390c721018545d60af82f6a2e70b7c17b50b58eb242d4163517183da450e8a190faa2df136c346516d8c261b2a8b5c2e506e20cfa8b4c4a101c1459e25685c0a2cb03e489c50f18192033c878516380ce070c18a815ca2c30b7c17a515f8186443c3ad515d8f5e1d628adc5c90aa145660b1806ea247030c89190faa2af1eb43a951558e8a454e3d68706a29301848a451518b86078a8a7c16303bd453602f80c30e3a1bee37d872d02a9452e3ad912b0591452601a806e8e231ec438850f7a1ee0b228a3c0fd228b0144052514384b21d448a0c7b10eb5448e8918752a27f06a40cb80c3012e44f638c87af0e1d44ee0748279059144e60448047014944de38e80c2a26b1eb43c151338b82152a898c06f0006053a897c095058e44b6388912b8f621d9a894c08f09360382892d12501851db63b680c2a24f1eb439651258e5a448e3d6871c8edb1c7c859814e8e031c043b651218f5e1ca2886c05f2219447e02f803701da058c879c06f018643cc381511d8f4e1cea85bd0b7058d446e0d8814ea2331ebc3a751178f621cda3c0c7af0f014456061871d0df61e0c1fd51138186444639b910f8f621c6a0c7c08b031d4436087910b81861c74884c6fb0e5a0542883c11502b91cbe39787a70ea944160a7806f22071ca43d787028e4b1ec439250fd811a43f2856c08f215944063808756a1ff176431550fd856609aa0c8c08b032143ee0f68222832304740c850f9858e43de06190f58eca43ce3d78718a1e3013c05250ef8a3e051a876c6b50dbd43ae257847aa1d3022c0c8438d8d5e1b2a1c5c38d01b60e2a0fdc3d70a4107e60fc81fb0d55439e2b386d2a1cb027c24150e385ae1a22870c6b10c361b2286fc6af0dc1437635f86d2a1b742bc01750d989ee15e286bc6b70dc143562578686a1a71aec37650d1824a048c35550cf8d564336014802b0bd1432e0ff82b504d143261598266a18f0ac413444f387c211ea274c4e9019a13ca862c6b706d60c1a861c01700560faa860c5450a7a049a85fc119028142f604784a30756117a85dc115028142e6669840b198142de3a790b58f5e1d923b7c7af0edd100603584008f0b1e14859c7a70e5d42c606980d9005d42be0f981f50d5515362a6806b09461002856c4a508bd42ae35e86d2a1531a1c34782af214f12b407050a58d3e1a942a750a3945a0d6456950a1855e19ba2a9c5530d42153284fd09d0a99426604783a52131427624e806b083a0e8c200509b80ca1274212840088570194080842b00f94266239849b08ad425e21e8576a12b0ad4135509383ee099a271c43d0af9134626884e301c14246092818ca11f1acc366508d8a02140c017508b8d9a1a5417a508985821a0a843c2e506c60cf2842c1f7056208a2841c2c104f5420625e84c11749) (ReplayFast.packedGroup 6 0x3240e28f6b24521ec439b875b04ba451400791f8a453017438d80c3092a3d6c29c8f68a3ff05940ca918903bd47960779148a387041c00b8339010a0a64044825d23961d6c0c987b1014a1d9c8f2513980ee44e47578f411efe0a8c0f691c31a8a039c0cb920d04ee3c0c11d8fa8a3873dfc151808303da0ce412e875b0f621c6c0d9804701f20184033807d1f8e181c7db84251f8203d4061848b0a8a3f1289cc0770532470c89c8ea5010606cc0798395245234ec0cb922d23fe3e1a916c03100963bf413c912ea3ff34ec752808300c2019c916811502ba03240e2807d04763e7c77e922723fd48b669d8dcb00763a940cb80f3010644bc13c922b84763bf2914c04701f2019c03e8fa10c0e3e4c2138f9ca44f122c24a8f9b084a3e4a912c0470281481e2b090aaa3c71d74903875aa2730a6404281ed2272478c68c82752305478e0f6829923c6353c911c0e904ea065c9065221820e04548e5921f832e065467a51e383da478c90dc27504e6486611d8d28a3c70a64042833923c60972906c085067209743b0879b0e2e472c0018094a27344e48f8cebb03da021414c823b1d1e09cc8c1d1e304b144e60f6808500c20a640d9833904ba1d6c3b087b10f361c6c3a1873d2272472c0bb810723060a6403380f3072a078c0ae80c3038a164c7f951838eb61ec43a1871b010a018414c806723c60574139823b038a3cb40798395230544e607c8193227209c48f151eb832a37928f1c75b0f621d9c1fbc0f305320fda8e9c27504e634a28e5c08503660ce490c8172a3873cf474c912b872a03cc19c829922563d1a8d9c5c51ed5462604287470e861e9c3d8875f0e6e474a895c08504763bcc0f58273216a09723a9d12b0eb501de03b87531e9e3eb47618f8d052e020c0f680f322e2355413a819704b21d843cd8717012a00f48055171808e03e4032807d203a109c3c1c7832041450e139823b1e29402e78a823b1fad1e0e303900e8ea71d4c7578f411efe39343abc08303660ce40878061054607b418192208ea70a6415f87570ea60a6404281ed0f0638c4685833904ba1d743ad87ad0f621d2c3b38e5704ea03a40f6823b1c7a00f4164820d0c223a023c1c30303da021403082990f06346413a91428f070c0c0f6808500c20a6419c921e8eaf0a6479e8e991c8234bc04281b30672043c13a825b0ec21e6c39e819702e51cee7b384251eb50afe14c82bf0e761d4e7528e4703660c0c7c3810f00c21d5c030823b23e23bf239dc2990e7638c418181ed010a018487d87530f5a1d7412c82731d1e08ec75d473b83da02140308299067209743ae875b0f5a1ec43a987670e7603dc8f5804701f2019473d807d1d0210943038e6e8e77018414c90fb241a0c0c11d8e3d072a470a326c1b300c20c0c8c442bf808e03e40328f3d1d32390402f864d016a03dc7b382bf0eba1eb43c1807d0856100c2128f571eb60e6c1fd42bf9c82043c19c808501f20a6412e825b228a07ac15f81931de6465c11d920c8e5b017c884464d9c82043c0d98f3d0672021414c864d032605cc39d87a70ebe09740f5871d9de608ec7a3464d81f20a6489c914504e21d6c3d8876707ef0e54163407787ee19347a78fad1d863e346518e6302c6043c0d880ef03da020c14b80610e3a1cb46f8804f036203bc0f68083052e01840c9872900ee402c07e901b082e4082394c10f03621c0c3d78729238d402e07780770806402c12c875b0f621c6c3a187670186078416484850b8612d433984f12035402e077806f0072402c03b808904e202a42308479203613242069171203d1cb608781b101de01848d991488e3b1c7412c875d0eb61eb43d887070e361d9c037807701860b2401c83f924351c760b180ef052e0184044827104e63c5402880a5015a03f4230901b0992407c39687ad0e3a030c2449171a01e14c480e5159805a00ac10c84f3029113268fd848b0b8a1c643d787410f1e079416084c88c9b0fdc3268f411e7a31a474c8e41010a0ce40d9810f22b205cc0c98163239603bc02e8085053209748a2800501fa3d9c0378f6d0e0e19ec3d68769234d4516042808904ba096c0f58271228a3bca8acc0ef00ba0ce404282990e721cec3d687a70e0e1d7c12e800522b145460b181b301de017419c829923121ca43d7870300ba0214898879b0ec2478c12e464d87ee022403082a322e20c0c7188e4d186a391c04181b301de0ce40f6825d0eba1d6c3b087ad0f621e6c383871b0e861d9c3b8873d01861214911856d244a39fc1ca91a706ea0b1c339864d0db209c41398e831c7a19bc02880cb01b602942e0819322a1489607780c323f6125473d8e6f213a39ac01c8073082a3a02911c08302f205dc083810b0326363c90ec04f028145c690e8c471d5e38c40db91aa8df71a7c31f43f787ee1bec8b88f411e7a31a474c8d2f05320214908c33901de00cc13a825b0ec21e6c38b8197012945c618192111c611bee1fb917107ee020c0d9921d1e823cf46348e411a5e0a6419c805d021e09d437d825aa43b06cc0418061054648747bf8e4d067207b4087922184ba1bee37d875ca43b0a8c0308083243a0ce40f6921f84ba1d743d6875321f548760d98e47235631f21fbcf4f1f5a3b0c7c68ca31cc635540308297010607b407781b1021e00cc13a82590eba1d6c3b087ad0f62)) (q (ReplayFast.packedGroup 6 0x88c3aa910122321d1c3ba87210eca0ddc242922721921b647cf867b038a3e6c89e9216a287450c8f88ec2a2a3042c865514383da0a5c84887512282097412c833922850afe12d82bf22e145167d68eaf1efe44fe14f833903da1dc612e832f8eba455c1114327864e1a8c197425b80ee0bf474c8f4f1e7a3d0419c829f0ee234bc13a825b0ebe1dd41ca90b4a257043c0aa47719d323d3c0d98f3d053e0ce47a0807705fa02248958c6901de45447208067072a0dcc8ac87711b7e4504027811504ba096c0f3800f03d609c401791971de6064c8a280ad01fa44fa895ce991e9e3cf48958f40899303dc2645159835247fa884c1b9221142de03090b6a29306d488643b5852a0ed289fc01b22b144be040912ea27b02248fe5139810244f288fc0e7227d446e0d5911ea1970a7c8e54257810a095a265c48b0995432614c91a6a18f0a8c8ea50c1810246323d8c1ab24051ebe03591f68f5b06ac8e347ab835646aa3d4c08123a101ce02e807280df0174037407580ba01d2038c05d00e105ce04181728447018411140998102026212cc08504b105d6041817482f3020c0bc409581020252221c08708850fee03183fa82ef020c0bb415580be05520a8c05f02a1054e02f8152829f017c0a74441810e110204bc081012d026e040809a8f4f12fc235425d810a0972222c0870889096e042825a8df31eb437c474b8f5a1d2a393c7ad0e4d1e8e3d791bc8deb1ebc37a47a18f5e1e8a3c4c7af0f111de63bc87aa8f3b1de43d0479b8ef21e723c9c7790f251dfe3bc877e8f331e6c3d4474d8f361d323bec7a70f311d1e3d387468def1ec437b47498f621df237fc7b10e91004637f80108dfb1bf400846f98df2004237bc6f700211bd637a8010a17f03b402e918ea16b0ce40d9829f06e5424e02e81a901de059401a8195231d424603091e0a10b043c02f911a8e3306a438c500b811a432a7e1c08d218d1d8604690c88eb7015485f4457811e115a056c089015902a604480a888b3023c22c445d811e1172114c069045109be046826e84cf02341334269811a09a2135c08d04d51d3e046909284db0234136415d80ce057203ec06500f9029e04480a6814b022405240ab811202aa39dc08b21210636045818c8317022c0c5471b80d242121bac2bb22d1030e032848501c20aec7b7848d092e1cea03bc07706ea3d3c7d68ec31f1a0a5c04181ed01e6030c6aa8275032e09643b0879b0e2e0254019803d2016328a061cfad1d8606a47c680832182328c39a80c31be10ed685a825881870454079806702ba071480f80c304e209cc78a83b52039030e0f6829700c209643ad87b10e36030c24a91828e6b03cc0d481ed01060a5c030810b02ca065401a91490e061ebc37a87350e9e00447e18718a183011c07c8fad01e63b0c0d48f8d03da020c14b806100ce01f48d891c3008e019c07c807d02ba047c7c68fad22863b0c07981a903da020c14b806104b21d6c3d8871b2272407c8608782a387011c03380f900fa3eb40798ec303523e340f68083052e018408a815d2363071480f91390e361ec43ad82592287450c7eb5183a03a14e48075139818647ec24a901b084a403a87dc4f90d393f0e0ba90fb0bba13ec19d87378d721a721bac07722720dd439b8eaf19123d047bf8d45010606cc151833903da039412e87610f361cf40cb8719241a376413882771e060ed47e1473785321cdc74c8d191d4a020413a81ed23051cde14c8083036646c48e18c7d1a7603bc0198395032e1cdc8978dcb04e209e477e8f9d076b015408a806702ba033c29c852f0a76051c857851f043200bc2f083b4a31f463c03751c380c206cc041829900ce0ce40f6922104ba05743ad81c50f621c6c8fc80ef0186488c8e19210a447065c908cd6f092a35b429c8d62a3f30a649118c10a38709d490651b181060a6479e8c69242234ba883c067220d0dd689c807706ea3abc6448f411efe020c0d9833900ba0a8c0f6825d0eb61d843d8879b0e361cf407680c30e32376408a806702ba07147e284951f6e14e47e147198106042c0ca817286eb01dc1ba8718a28f1794017475988f213b239bc0ef02ca06548c791488e333cf4383cf9d0a72192e7c986071f410dd689c807700ce1cdc03081ed06ea311c2a08da1022a05740e28edd01ba032408a804f072a06b407780850532022490e81930c961ec43ad825904e202a40a3870701861c643d787410eca078c8d385c30b8a19cc76d8ed90ab213c2383c4fd0916125476c8ecf08f214e4290464b8e36030c24a8ecf0a723b6a2a0c395035a03bc0f68061010a0a64044816522921c0c38387af0f5a1c643ac87450ed2030c12c81e503be469c13882730972064c74791471db10dd60f68061010a0a6403381b3067209743ad87610f621e6c38d87670ee21cf48e1864b022a05740e2854101de030c1ca80dd01b606cc14c8375058e0b2c36c865504e219cc878866f032641c42cc81768a83071408a804f03660a6466680f3072a47ec0618375199212542cc8cbd02ee14e42a08193028646c429051c3853207b408581952395192e14c808503da0ce412e875b0f621dc43b3871b036601840338c2101de0e5406191a706ea1214339864b0db2385c33780cb01b6470c0ae4737810a0a640338c691d3203bc0d98339072a47fc6df811502ba) (q (ReplayFast.packedGroup 6 0xbce0f6829505e61d8c12c825d04e60cdc87d8c2102be30d46658315038614d429d838b22e348841c450fb808e01f411d8db502be38f479583150ac20cd23b1c08901e606a40308295010a0d848a0919f23261d8c87d8c2102be30d46658067038614d49018ccd0932334287dc04700fa08ec21791711e551d8e14a806101e602140d4914123261d8c6108cc902be122c61a8ccb0a6a33323b1c7630f2603cc1b0804700fa08ec201917121f636d4794815f099638f479585351e5945c614a875d22ae07b411186b90ebe44740798273229645c40af871924870cec18442f383da0a54179825904ba09cc19d82f4a38f0ef449082c1238d0ef631f85df0bce0862179c0f3035207b40308295010a1d743af914122ae44743a3919304460bf41de82f318420654085871903c205d419b8593071633343748cd10c0a333a179c04700fa08ec21282f31e5e181c78f42f381e607b4139914b22e2065408582f2877b07b414a875d22ae088c17e806101e602140d4914123261d7c88e83bd1842332438c848b091a0cdc666924319a10ef60f682950eba455c11182fd0ebe447407981a900c20214023807d04760ef48a5827104e602a46da8f2f1e52118438c860509920cdc7988f2d24871ba41c543bd852a01840798085035245048c9875f0e8e45c40ca81e109720ef2920c1ed223245743acc22304ba0bf43ac51b181de07b414a825922961d7430c91b0a47f1d6412e51c3a202470a91ec1a3247545fe0b9917f04b948ee1478766a47342bc10c5237a2a601ca91ac4ab24670e8c200523188f2383a917c0ef23ca01bc01c8dfca45b03bc14a8273230548a60f68295245209cc6da91e524571c0c8ae916104b948a607781ed052a460c12c8db50eba454c8f243bd9c1e3ca408583bca44b47dc03e52239ad64564794522185761baa908d06d0c0e4122906cff50c0e3f9a901c2bb01c212142568721036a33328ffc65919a147f636086eaa3f7070c88351f98362043c0a851f783da474c8a5829504b243ec8ac8d7123c619ec0228d6b085635728f8c2bb23c312ac07051d5834645928e8c1a301f2013c053807d244a052c08d83d703f610bc23d51cf89b21a3a8a5c295229609621dec1ed052a09cc1de8258a39706c40a847278dd20aec1c843bd83da0a543ae874b0e4e467c03080850082478c1de51c78d1e25ba8e1c4950e4146f6848872f2109177615d80e0877b0104008820d027617741de85eea1f73cbc33d86071e52109478f42f383da0a543ae915704461ae4393919f00c2021402080110276177417990faa2e3385433d86071c1e10947024759866e0e22061c0f300ee030c63487591a5e09d40cb8033012a1c4c7a3915322e201bc6df8163233239023acc7591e8d46c68a991ae9eaf454c0374759a2e236fc8cc8e4102c6013c079875904e21ca403791af00723d5c7b68f67235703f423c80a89edb105c7b651a787460fba3b3c04f0296050405280ad005203f427982188eb3058c02e80f303520a5404291a7000a00e412c8f570eba45048a98767232646bc1648485080612dc3398f6701fa1d628d3c0f3232f058c087918f80de463638191210f59460e0f5803704b2473c037517180ba03cc0d48295010a06540b2810b006a01bc38187050e1248243d187250e8e05d409d81e109ee1c762c98576818703cc14a8077018634bc13a81970e3a456601e81eb228b02548be82588e5b1cb412c41e3a24e0542061c04701f203cc0d4807d03c636fc0618f46876b021413981eb0769030e07c8089052a021411d91991de63db4720827303d6017c12c91410ece464c16480c30cf6071c7b38f6b084a12547ad41e381e63d1c14a823b1de63db413981eb008209643ae91410e961d9c10682c90bda19ec0f15143a20601ba897c3a9074e1aaa849c06f220642127d6c6c10b561baa431c06f0ee31c0c197d12102a1096e3a5875c83c73d5c2158f6680ef01dc12d81e31d5e3dfc7d681ed053e0ce417e8770863706648a841e383c6096c03b832f1f1a3e1c69d83951d4a065c8a18efd01d20a5c17e914518fa00cc3d59093225e391c6e5827100ce0c6c188811500aa3e740a3851b215e1aac4318218a28b34ec1ca8ea5032e48ac8a1c29701d200f413c912e90c717842ef8863005d44f689381548eab04548db432f84b607b414b81e300ee0bf41978d1904ea09642a0c75d22ae4242197c1ed052e0cbc12e8259067209d46aa41e384b601dc17e81e322890afe0b1908483c70afc12d80770a823a947c68c7d010606cc1ca90931b960bf43d58e47009e3e340778297011201847ce8f870a6a3e7c0f1822303d23bf489e864a83c70e543aa910122321d1c3ba87210eca0ddc24583f70b2e3e6c13881e301fa064c052454184b60a5c15f806100ee0bf404281ed0a82328c76180ef0f5606a439a90911cc637c43a8910122821c8412c82731e2a013c044901d0a6a407c24a900f1fae44f608a806706360c440a3851b0d5642bc1d7802e8a8307b4042829700c20bf484887510eaa44048a087470eea097412c833904e6311c74780ef0a820e543d581ad1b420ddc7188721227a064c0f185971db614d476e513d822a01440a042bf84b601dc17e914504b601dc17e82bf22863e347c380f9008e01f4752808301e606a41ca829700c208ec77e8fa103d2) (ReplayFast.packedGroup 6 0x1f49128425032e358c3038d709bb30a5c90f8dd9243200ec11d8db49f63043c0d4808301e6304413a819704b245fc19b82f29c9b07b407982970476474c8a58e4d032e4564911867b1e5d39366b58d2904e6452c33d8d708973487c6ec84b90076486225cd21f0352020c0798cf51c1e09d412c914b0ebe45043a384b9232537661399159008233d2431c1ed01e60a5c2108c11243207b414b827304b2478c6b8442181e6065c197c2752289030e74c80c31e79001e03b8421000e3d047578f7f19121dc41978fc10ee203b40d48083053a07b41b08dd900de1c0c88c915d2122097417286b90612043c4314dd981fa0a740f68061006200e47d88479015209c412c875d2282454c8c9909d235e0fe47db477182ca058c6ec91991c990cbe07681a901120cbc72681c32332376401a80ed0352020c14e806f0e061dc40659240865f043c1978703235e105c7e34f9182a239ae85986fc8ee303c414e806100de1c0c92087a301ae493a003c42100ee001c79e8ea518fa018414b80ef1cd6372c8cc8e470362043c0b18fc51f363e848cc8e4701de1dc402791af2352100c2078f911f3a46ec7c951b18ee246b27e2d1991c8e3a940d880831f8a12242458f931f3e14c47ce4fc582c61e8c38191af082e3e82735cea506c205948f287032412177638c83bd85be0cf2179c75d2492449c17e9084800f001c07e8fc503da0a54210807706c203cc1798c472456368402791991c62058c3d581ab06023cc413880a908f23b2401c806f0e06457419f825c85e7001c0798fc500ee0bcc1de91990bba058c7409199009e03f492a81ed052a09648a5875d0c0e18648a98e6f00e6427401c8e6a9e6303cc07e81ed00c20a54042825922961d748a0867322a6449c8c9806f235e12140018039080613b423c87ad1cd517768cc804f01fa49542ee4767807201ba2eec1ed052a09648d8875d24ce3a021dec0fd01120ef40b281631c22363c03381c30a72381430583751c2d0ef6914805101fa07b414a8089238e46c413880a5015211e4917835b0e060ef488c822305fa0e2c14a870301e6018404281a90f4612143ef923b0d12198c07087290e6a070c6c740078bba3f142108077000e311c76c87671b424664718816324d63b7a3b3c1ed052a0d840b291e50e0644648ae822304ba0b9419f40078bba3f1403b82f30352038c0f68061000e46643b381631cf6498471e8f3104e248f2798c1ed229619ec7404767800e466402780e3245a192c936926b0ece027c740925f0e5201bc8d780390806103481d91b920991d9e1389199009e06a407180c90196018414a8085015a118426487671c7a3cb43d582fd07221b6437492451e6149b68cc864b04e248b4794923d83461d9a003c1a901c6018414a8085247a49b40b281631c22363c29c8e0509121034003526da38e49ae07180c901960a5420b91af24d34904381525f81e6419492f841720d9192e0d480f303da018414a82590c961d7473d9267a24e499608787aca47b1cd470745dd9f8a108403b85dd188e48ac6d091991c62058c916923d1d1d48ae0f6829502ca4794916922a8bbb3f1403b82f30bba005c027805122c648a4931c16502c6363a930c295010a09cc01b825922961d748a09153232612dc039464b852a021412c914b0eba45048a99193096e46ba2eec64b233217747408163245a48f479745dda33206a407981ed00c20a54042808924c2058c73d84170cf6452c13880a908c247342428489091a122c7378e830bba39fa930d2552361497e39491ae8c97192c8e3c7351c29192e325816502c638446c785390c0e3812325d1b104e2471c91444218842192c7a0804701f201f42128fc70c0e3eda325c421008e03e492f8f3d00fa1094325525f8842011c07c8fc524be01f421292279dbe181c7674fc581863a62210c07708423d047e0808900ca03e49278eaf01063dfc14e8061008e01f42018fc7035203d49308271015211843d192270f1e071c26285c51f89493e245924f038e3f12930c29d03da018412c9141244e464c0e3848b1f89493e242848d01c20aec7e452278c0a181c7e491f11f6d108603b924f1e7a3e6c07b8ea501060a5c030804701f20194044807d0476100c7d08efd0cf6108413880a908c206a48e6922724c2071c7cf51cd8f464732930c485091a038415d8fa2884307a414b82c90ed21d2c3038f9308423e4402285ed0419493e92f8e991db207b407b823b1dbe3a3c33d924ea4bf01b4179525d857619ba92dc0290431495e023807d24ae49662178ff0a4af011c03e80f30352030c0f68061052a021492b8721233e096413880a908f610849065257808e01f47f78ff10912109c7f3523b92420b044b744b9897207828e8d25124ad0bce03b80c305e6068c03b80c305e6474491d8240a4af1c848cf825924ab09c4929c1a301494946242848b091212346668cbd19a217760e3806b0bb9493e139914aa49b164c925c151234205d2924c1a90eba1d7c8a09127223a1d1c8c9817503c2164c666838b0dd2334424b8151197a491e2a28c34a48b123433c87210f321962901c4851c1e122c2468e131c2e071c2ee42f3835207b414a82f30196032407c8c21032a042c8bf83372406057c61a9221862a0e22901c0c901961d8c1c450fb891633443748ccc8ec70bf418a91bd1869)))) (q (q (ReplayFast.packedGroup 6 0xb62884c0e1090a1d62860c10f22113ea61ad838e8eb30a740f6808500c244dc3909157233e1d62125c0c3053a07b40428061000e092c07f80fb0206311c6518c110352332419c8197231245fc12e8fa903c2000c8a0870f232612c404b424b800e092c7efc593188d3f1e03087b10e3b1cc488090908b2708f475d424b81860a740f6808500c2001c12581a9032e164c65183392196462412e811303c21d7c8a0911d23261c740bb4593853a35bc11c823d1e19092e061829d03da02140308007049606a47e38ca318220ce48d180892312097461a81e10ebe4504033911d232605dc2428593199a07142a280e1197a0abc24b8cd09f8f001c85f80c3000e06a47ef8047053a07b404280610672468c12e91412326430411e807d241a10942a28fc6a18308f472b4f7fa2ae17726b5cfd703da432c0858de48497001c061824b1ad63dfc85fc23d1a9d3dfe0d48193053a07b4042806122ca09c412c914123263dfc7efc23d1fad3dfe0328089090a03840f6829d0326459413882590eba455c02380a722f63dfc23c829d047a3c347fa8fdf0bda011412d4f7f9efe07147e3c23d1fe6122c7f74f7fa12208f49054d73836606c4731424b8186001c1258d6b982234be1468f6c849706a4157829d03da0214030824b1a5e35546b9921f0672012412e91412326125c6b1842500f9092e157829d03da0184697824b1ad534be0c98d2e9edb064c8b280a5009e3d9e0ca8c209a5f0b348b2424b810a35546b98339036612348af40c3800e3a6479e807718d2030c697803301ca3dfc156819703523f1c8a281031ece3db403890c10e061c2412592090e8e05cc0bb81e1022642fa8a2c2a11ede06a4072803300de1c0c382870924121c443a3809503c209c412582d902e605dc34281131ece42fe2e285769f8f001c79e8077018634bc74c8fc718d1429e2eb85f2a0df00cc0374fc7832e03946b78ef3046e3d1a7bfc07718d2030c69780e51e7a3a647a78f7f1f613f1606f84ea9eff3a6406181971a5d030e00380fb011201dc6348e991e7a03b47bf8fb11e9e0ab40618037006a3bcc6df81a322f5030e07681a900ba020c03787030e12454c890874703c2030c9328e409f83071c1c440c380ce070c0708485226e0a847b78375018646cc7b34fb780ba1c743d14fb19f521c0c0378003000a432a7d4c339053e48248ae8f31001e09727bfc0fb032606546df804f1e830a340524f31867206cc0b9407780ee3d1a781c2ad038e47d2726c1c70185096e0f5825904b608326a2c55909fa07ea3b3c39b07f51cd632e80e080ef08f4003c00700ee3ea21bac1c300ce0dd22eec2fd212113260f080970e221d0a03bc00700ee3e1a25cd12f07dd12ce0198197217d108625684b8865f0c9418f86aa81870aec853409b8bbe18fa03bc0071d76030c0f6829700ee09d412c919f0e2e03a40428061000e06a40cb84210e42177404d803f192e3f7c2158fef0966452a03bc0071d76001c6a781a901e60214061829700c2001c03b832f192e13240b281631fe2379472b81c3022a057429a82fd0a723fcc325d09123863f9a264c735099203cc72b81c30ece032c07e8fef0c963fc48d7840d0a723f9a3b3d22d1e1a013c14792528e5345540f044c9899203f47f7926b1fe9192e14b92688993053439a804f035203cc7f884c91e6209c405484790e521d9c7ef44c9829a06a40798085052e01847f7864b04e202a42308729099246bc7f9840d0a623f9a39ac7351bc93226837849920d51dc67f88427241912e6374925c865f03e492b800780ee001c1978f411efe35147268c890ee212e2726cd451e820a74757819701ce35bc11d8f029adf09dc8ac45dd806603948a244b9806603940f6829d00de1c0c8ae825904ba09dc8b0432f800e01dc061829701e612e47528d1903da09d412c875d22a60cbc6d091991c621774623803302c601ba2eec0f31d4a07b414b8d1904ea096411d8e8f007a478c76f432f81e6066c01d832e897312e46b78d3b0bba05940b18dcb2332391a2eec033032e06a40798361217e01bc38192090bba372c8cc8e47021e1eac84381729adf0a5c0f68d6f006610826b7c73519ea46640798d0b021e35bc01c8d5d02c635c439491af0806105c2078d6b1ac6376624e92329adf058c8c744b981e612e469d8c7d032e08ec6b7803d1df935be14b823b1f423bf40f48279012a1c4c38b874b0e02481225cc1a9010603cc14b806103da12e46b78031000639346ec8fb09c9b35bc01881ed0352020c079829700c2057c7268c111842332c13a8197007e09646589141233e147c8c98717028e026c011802b08c20fac214810524a23322726c003006207b40d4808301e60a5c0308dd99bb209d40cb803f04b245048c980f304ea07b414b8259233e1c5c04d914b096611aa6b7c1ed0352020c079829700c210846088e4d1a1635b429a85391ade358c24a8721233e486c12c4e4d852e07b4210815f19ea01240878dd9a43207b40d480f3052e080c13983b504b207443ae917f244a455c19b80cb01924244431c2fd071112e60f680f3052e0184726886300623ec425c81011bb24664685807d032e08ec8fb4fb1982230d401d9199184112e607984b92332342c13a819722b208ec71e44b981e612e2726c1ed01e60a5c030886300623ec472681010476) (ReplayFast.packedGroup 6 0xa7411e8771243e358a3b8c0470ee201f26b1cd4f1ade3c326aec5ab0b9501de05980071d3201dc634805d01da05940b18f471b7e3da472091990a6a3d3c7b58d5d092a14e47ad43ad875e0eb43554d5d8352092c00781eb19963bcc0c9917b1ae5332e042829f2221092e042829f0672457a059c24b0166332c0768c7c8e5f0c0c326872f0445332e00382f30167092c07680b28f4b0c0c08490910e5e053a1fed12f07d50dbe24e84008167001c0598fde81870c0c7e340b38496030c003836f01660ff2180c4fd0a4102ce0598763192e04a48cc8c35237a0c0417b4763851a4752059c0b307fb332c11e81e381ce353a059c3fd18423d9c64b80b3016203d4664810b03da45fc19b82ad0ec630d47e382fd07161b640f180b50166038c3ae87a504b209c416c86730d0a47fa383c0f51fdd0ff607180b3047a022415681ed07fa070c1e680f51fde0dd43d78d5d04e209643ae875f22ae447484882fd07120cdc38c87069abb011c15680a9099e0b62383ce170c1638121fec0af016a02c405980e301ea3fbc11c8f0d23d6395c15681ed021e46f48bf8de505fa0cdc02083fd0eba1e9412c827107160b6436c86730d0a19647fb43fd83da018437c8399213648321b7c24b0186001c1b7870707fa332e0738c1087fb01241fe470786de030c12580b3000e35743838ccf0c0e32f429c8cca9abb013c1fec23d01c601f407a920d07fa426c7f7436f8186001c1b78d6b018607b4003836f047a1d26651915118411c1e0f68ca3186a0ce4326917704b90dbe8f5823d1ecd092e003824b06de1c1c3a48f869a5f198437547499d4a1d246e591991c8e043c0d8823723623bf23a4c03500de1c0c9048ea50e92391c86083370e311d2601a806f0e06448408591ca8e0f092c061836f1d4a3e340d982a323ae1c1c72344b38d3e1b521b7c24b000e31f4179c23d1f0d092e061800704960bcc1b784b31a3200cc14e81ed00de1c0c8ae874889670dbc75d80fb055a0a7411b8e8f235a12cc38181a7248112ce156829d010a01848c191ad04e21c0c16c87a3248234bc0e38edc86df06a41b78d5d06c20af46a78397096535760f6829d1aba097419b82ad218208dc0f6829d1aba096476f808500c23b2438187090f4649043a381c71ac638f46da8f2c9dbf00dc13b91971a153b268d6806f006634a21e6c067038603821b7c36f0e06446484882fd053a07b48ae825904e2097419b8061010a1e8c07d8089055a0b641c480d51d923ec41e64ec9834643c26dac1e1021e49321e6ce15240618143428e1686df46b403791af006200e401a836f01f63c348bd828b0152068c70a8dfd082e48c21b7c403046e0dbc78c8db51e5e0e8c20b8f2b1e52147c23c83ea86df08dc78f840f1e5d0bce12580c3000e0bcc76183cd1d923b7c1b787029dbf41bc68c4ec984960bcc00380c3079a346414e81ed1aba1d2612c82771d1e08dc75d43cd9d8606b41e6436f853a07b488c915d21220dbc12e43cd9d863aec14e81ed079a1d243818709223245743a39091238a09723a4d1ad046e3a3a1e6c0fb053a064c8bd8e8f230646b41388705015602943a48461009e014c6d08ec91dbe00dc2f68415026e0f3278ac6c10b561bba179c24b0186001c17980fb204235540cb829d1ade3c5411b8fd6a04306a414e81ed0672357412e4d73a43e35cc0cb8d0a9ae7064c3aa8d63832e34a2258c1c502b90bce0d480070186092c14e81ed010a01841798d5d04ba0ce46aa803300de1c0c38287090f461c443a38485032e025c0f084610b8612c480d84ef0d0a408c30290209abb0a7404280610eba45048a9919300de46bc24280390066100c1fc8d5d2466358a179c0070186092c1798d731fae35cc0a690bf053a07b48d68703223245747dbd09104ba1ae49214fb1853a07b40428061021600d40ca806f0e061c2490486f50e8e05d40f084fb1f6d35ce14e81ed010a018419c8fb104ba064c3ae914122f6454c8c991ad00de46bc242803908060fe478c92331e3d0bce14e81ed1ae6398c19c8fb104ba064c3ae9153235a01bc71e803305e535ce14e8d73220a0c0c7eb810f236242fe11b8f1485e745ec685424b8186001c12582f31fbd421633286ea9a5f12642458ee10d0a3b62179c29d03da0bcc06480ff01f6040c6088cc9032e06a46978f6d986a325c8cc90c118420cdc085917e9a5f06a4156829d03da0214030810f22fe0cdc1c4838f05fa4214859871f091a43ea179c29d03da34bc1798c35192e1d8e8cc90c118420cdc12e875f223a1c62179cc97053a0bcc396cc11032e35bc11b8c5885e7043c0d882ad053a07b404280610e5a45fc19b82f304b209c416c87630712071c66691490932122c668868519911cb608781b1053a07b47b682710e5934be697829d047a065c85f51598bbe17e285fcd6f04723c32697d0bf1a5d43060e182ad244142fe86090bea213196c31e50c1835201940e182ad01124422697d0bf047a02240d48065055a0a740f6808500c234bc8609109038e39fc8ac91370e421c7c8ab919f0f321d1c848825d04b2078417e833704e217141c582d91fde1b6433986850cb23a0a8acc1c71cfe0ab424c848b1d063fbc8aac685051a0b62860c23d011206a403282ad053a07b404280612212071c7f991492182126424582591fee3fbc13891458d0a)) (q (ReplayFast.packedGroup 6 0xd9c1a04e6387c2149a723c6c50aa93906362832a8a4b13f42924e3d85ba0dac1844e318d4a17ec2fc8059074e0faa70bc20f005d384e27e85229be30f842ff4de58bbe18e26e5c4510b0d36fe2f085f89b6b0f742fc4d738bc600ba6b7c5950af535ae34d83429ac71abc3664d0b85660e3a666c13f0a4d328e2f185e1005d322627f858698b3060c16ac5050b110b3e16782d49823198c33080e109ce173a3d4c66301c11e0e2ab85cc8ee304dc0ce47638d821bba3aec25f0c751d262ef85fa8e5b16d437747178cb61a1a383c2df0685192e0f882688c1b12fc23645dd893e139c070459d810e124c3d1459980a6029a2c9c33906f115c622d845f074a120a1b9c299072a0dca276c03901de105403943a185320e54390877706e50c7e2d982f38a0a161a12dc1bd023a062a0f1c6c10dd9072635590af005e178410c4177836e0c0c0a741138a0a16842c340b38316063c092858680ef09cc0f5914a800f001c05980771e7a0bcc63e816502c63e1c6e58f9d1c8e14d47cf91991f1a0a8c0768ea50352020c03085391f2612543d1870302ee01cc01b811282ef103c7d04113846e3bf203bc11301da01da0a6c35b014901de0038fdf022601dc0598007029a05dc0e48c970226078c3b180068393038c11e80e71822013c0d18f4082ef0a740f68749047a4964071807d008e078a0a6c113000e1c1c11e80f51991044e03b80b3000e164c089816502c63aec6d08edb1c62466429a8ec3035a05dc76c814d0a723b3c29d85710c163b820a6c5351dba0a7403080850a723b3c24a8721220205320bbcebb02ca36840b18e3123323b0c0d68edb0a6a3b7414e81ed00c2021424585c50e421c7c880919f0efa097484883710b39053608a85dd02b9044e2c98077053a018404280b3000e1dc408981c9029a05dc08a9199038605747f98ff105fa14e40d7864a82ef05dc06e81631cfa3a0430386051d0639bc21181030d0a13b4666909d090105de0d482ad02060a740b18e7d1cfe49043ac870f090a126424a8e831cde1a143d7842305b213b4044827108c21ea4685414d82ee071c15681a902c639f43ac814d0dd23a0c24b8ca28393001c05980770b26044c3b8831f0742072412d901d0a721e0a12dc1130ee20e8406d81c9035207b403083390496096c29c853b0ae2166424c8495209d1666825849720e115c634286ef01ba428212dc1ed053a09743ae915302063fc4644868505b209c483682371e5600dc12d861500e50e860d4829d00c202141d0811502ba0bf489184850ae2407480f8539092a403a2b8c29d03da0ce412e875f0eea42d41bc81d10db2166434290a0874306a4081829d03da01846b7833904960974242919f0e2e058c73e8e7f093212547418e6f055e1a143d78423011213b468584610066065c04b431f816601dc18f8592864b179c8a3431f863e14d42a29210863f058c73e85311cde181c740414d8b92127c90b4113853a07b4030808502260ab40a680c9034e070c0e381631cf61cb473f87210f46467c3c7825904e20b643398e81082e132a0a6c1130ee20a740f68061010a05342b88115233205747f98fef1fe20c7c192852f035e122c29c86ab0e4244dc7f385d5233e44d4206860d07f609741d091c08ae30ab40d481630e5a1d620a6c1130ee205340bbd1990a6a3fc20a6c113035205dc62c41138ee20a740f68061010a06a40898571029a07146b1901b203e122c3909101233e3eda6b1c1ed00c2092c6b185391ad6122c24a90469ad7419c244904a9ac74194245906a8ae31dc408981a903da01846b781c9049605de0b18d62822706a414e81ed00c20214089811502ba0bf43628177227e406c80f848b0b8a3f5c80e87210e3e0c442978539233e1df4355900f04ba166c2ea860d067615c434e4177835214d42a28177049640720bbd06509124122089c1a903da01846b7824b0226058c396411383da0a746b7833904ba1d7c88e81a90b2235ac0e890cb02ee044c2bb4d6f82c6398a6b5c29d03da018419c824b04ba1d7c3ba90b50606358e73d84891cfa328e2988e6e8ee3498c0338d6b0ee2040c65182ad03860c548b1839100461b0478183750dd5328e0f6806102ca498c70885350a72328a3b8c06103da0a746b59263010a358c15681c3062a43041c883370d8209748a083350da614d40d481650ee2464a6b1c1a91ac6092c0b292630ee214d47084d6b82ca37923b8c7711c1d358e0b28df08b330a740f68061067206cc125825d0ebe44743ba817706f2166432a907099a317a43554ca39be2384c70281b3092a092a62cc2ad0eb11dc62458e128e5b39ec2458e7e8b2701dc14e81ed0166001c2c98c470e92325c6238771053a3164651872d199e18146688ccd855a040c8aa4c598ee20a740d481ed00c20ce41258d6304ba30d43af87750e5a0a7408a8c5900ce1214081808901c20714666849922aa334262cc0db055e057466882fd0caa0de23b8cc97199235ac651829d0ee203ec3964771853a1dc40d4872d053a07b40308085011247423b8c04f00aa30443b88c589ad706a40f680610496122c2448ccd197a491c6b1c1ed053a0ce412e875f0eea043c18190cb03a242d23a4c1a918423d9c0af8f6d0e91164e003823d1d76001c03b8593047a08e43b1829d1a9e3c343b8c1971add164e2c9823901fe) (q (ReplayFast.packedGroup 6 0x30cc25d8cc5082232bc95d8c1f02be1f8c3e6862107c21f6a261c4c10986102c3ef86cf1165130e25a84bb09861f7c95180650816103466c84051972100c95292bb184e04240348c71095e036406a86870356057c44a92b9054617043748caaa573102c20680650fbe100c66c840519724aec61392a525724a8a95dc51f0ad54ae60d5856d0212492c0a88c4d0e56160c3c58ccf256f0e7c220510d83624432944c0d5003a4a240c652b581ae03541c852b39042082445652b1a55e2ffc0cb8c18a55f066c0ca8c02a53b08242fa48958f663db23efd0ab112a1f7c2b0855b251e0074009929d254a057c0a392aaa55b01ac0328c9508163272955c06b00ca309c2058c1ea5530ccc78f52a580d6019c0328c3b081630ca94ec06b00ce105c206926782c639da3efd267215648b444a92a5254612bc94e86870cb61f7c2ad85b50f9e1f4c27b83330f7a4a9e16e923ca4cf499c91652a5a40e1f22946c06700ca4a323c0c7030f020fea951c06b00ca4a8482f841719854a86206840b19b94a7e0358067081a058c739529d8faa13043f0529b80d6019421a52978d7a4a5a44ac6bd112a1b4a94ac0d901aa01ac03392950b814a661b08330a52f01ac03384fd0aa14a562828550a51b362460e806700ca41fe0af8c2e9b13058c0b28d88a0c330dc0af8c229ef3007400981469eef41847bb8f610c063de2830d07f20be1814830507f8c0e182c83f52678fd60ccc3e287bd1b2b0dac86b4895a51a36540348065003a004c2ad8147112a499c0358065003a004c0a38895026a4a4e60f92918c0e309a6cacd95240e4a3a6c2c06b00d2019c0b181651b0a36343038d96a51f22043e481db10a5365600e80130ab6051c0338d95251b171c3ea4d9582c605946cb840f1b294a2e0d2928986b643a2943c16302ca3642942c40f1d09499e09a8c1aa4cb4994933528380d2019c1bf82e7066122563e7889503b6215a940c6bb0da90dce0d68372a46f1a9435482008f2309bc1ac8268898b131491b8790a4ff011c07c807ca4fb42c4200527b8956100280ec6e90ce11cf623b8715874a115a2c0c6c30dd9095e2c090e8812b0ce413a809502e6000c007901c812b1cf488e919f0e2a095c0028094a4f315cc0bc501d852a4072895c1b1225549de28383b30d5549d60db8154a4e7112418f524b8362043c0ca815f249549c61f380550bfd052e0cf814aa4d70744935526f894e18c41d98458a4db155c8c4526b86ba266a934d269119e04d44f05269826204dc4a452678f6e04dc3e75265826204d43fe457982da15e2931c6bb0da5498627e85678d8a1aaa0fdc56703f5497e1e185150d2e17ca92ec3c30bb217ba92cc6930a25495e282858707e61552287c6970a1e17ca92ac4510901494630a924f8bae17ba76ec5fb0bf2016476e4471812611c2926c6c50a9549262ca8576a48f190c922c5db0c55490e1e783df005d490602980ac8df7023c04686faa47b1ae42ed869ca4770d84376523185ca0dc48aa522f84f234d2916c6bd0da948ae35c85d70d3948a63528554a44b158436b5223811e022c2c55221873e443a90fc4c10cf9486e25f85c689af135c2e95219878a17ba908c3611e2948362b18520a417084c148520585ba0bda780c5571c25350e13b82731a85349e69382751e01480e047808909b611fa8ffc5d90be147de047808b0b4a162a8e5d1cb032e472c044808d032a33a28f5c43d0c55474e047808b23a51ffe3ff8131026e1f423ffc7b9026a1ffa8f1c4f723ab04d428951d389fe16328e8c0cf004605721a1c2510685472e044808d011634440cd8d98a38f094431651c5811e022c8e1c5050b6a163a8dec08f011a44228ddc0890116344e8bf8d12a3730b7c19f51b387c208628d8c4f108fd468e047808b242946661b390dea32f190431e518f811e022423f51898b5617328c1c1971aa1344e6cd819b1a2545fe0ca819719dd15d62ba85d50d3945f6881814ea2ef014c054515f8c9e43b28aac251067945460fe81ff0d55452e04282950e41451e770835d014d1bd603081e90de944fe16a845ea24b021c24887a2a2470a8c0dd9136a22306fc1a9818a85070aa4141910b83e2099a87dc04b00f9432e30a85f4a17f185c30d86131711428630d907d1eea182c82d506580ce4192838c5d90be541be232846319e141ae16083969fbf1af47ef50678bae176c55b506580d6154a825c4ab0dd539e673b8e790c0a38fa824c3af08013fde35e8ff6a08f18a403b502188ca025a80ec2752039407e02a8146a03b02548be91869fef157c2d5854e9fe706c408781729fbf157c3694fd79eae1c4a7e3c6290cb13ede04682b301c13ec6091835121d216d41c54f9f8212043c6714f8d824643a27b6c05f22153dae02c802e9ed307ac13b91868ea70a541638753230d096614a81eb04e609627b3c099225a0b221f9c4a307e536566c98d950a6236327a7c1ab224a054a7a3c1bf06a60acc1c44f4186a61d82797c5570aba0faa796c0fb01513ca62eb85f09e3f1afc36a414b822e062a0a2c14b002e051278cc6450dbd3c361ec85f89dfb13fc2904ef381fa13ba1f9c3ab08010fa61f4801b07e53b8607e80a89dbf014c23b8edd874a0faa764c6d30d3e17ea741c2dd05e93a0635385fe9cff13fc2914e7d878a11ba73dc6970a2139be27f85268683) (ReplayFast.packedGroup 6 0x1940358c1f00ce36340b180ed0372170c2c880d508c211cc23c84db1c0a33cc043849100663f9c6cf8dd70166064c2644dd780ca01ac60f80ed00ce36340348dbd01ae031c02d833706b20d2416c8def1bae0c0c1d04fe782c6417275cc403112641640a5859101b2031c275847323663ae428c858700d6019c6c68065183e16442aa81630d821f4c3ea85950fd53ae6032806b01b2031c27591b3183e11e40338d8d0ad61b4492b928902c64282449c403076e052c03580210026499c94a83eb08e64ad46f192c100d63f9c2c88eb90b1615cc28b8892a56b4ad40328c9d00ca4b4295ad05923664b1a94ac06520b201ac28f92c91839499e0329267252a4b2c64c5295a4ce1034956526780ca01ac64a92bf1fd1462e35486a30aa941760769294a0b3052c809c59120c93eee07782971c071e8c7b68703000601ba66fd18b2359316e204840f20811bfe9708e7325c5052e62d8e0324ce4b6437f840d081e337c839840f00d6052c9624f5f803a004c967414b81ae0354063806900ce08dc79a8f751d0e00dc0768163035601bc384874703c2052c16c86851ebd052e1ac828d029635e40cb8ee899bf337c93392d90dfe1734207806900ce3dd47438fcf01da058c0d587ab052e475c17e902b256a1ba47afc60b20f93c8e10482fa9ce7103c20690728dff499c96c806b1c16499c96c905901aa01ac03480671fd639cc7af80ed02c606ac82d86ff1f760a5c3d591d705fa404c393905c8dff01ac11b8f23006e01ac0348f5f01ae031c03787050dfe4ba416c868520bb181482e52e983d209c430a820ca5cf4ae47b152e591660b04434505980d64162971c06b1c154b8603580652172336296cd26725b14b7e62292dd86b2062a969c06925a54b660328cd900d20194636806b0c0e3302929c0c70026494a967c35d02814a0e3619282a597103c7fe52679c06414466f51b38a3e3de2828c5571ef1337e7018c5b0fbe499c66f8409114a186c20187d500ce058c9654cdf98b6499c3ef88a50c364b3c701840301b2031c034806520a2327466e8c71197214ac305840519be335c8d984f0992732742038c92a5ab32d42038cd8a59f4b3c933806900ca31b43038cd8a59f316c3ef88a524ce103c367526798b61f7c452861b259e316c3ea806b00ce499a967cc5b0fbe229403580650c363312828c4032575382e828841720b5380e03580651c06307c7058e07259b105c7064e0b9c06316c70550a180d6367c0d290a119e5407627e85269c1701ac7058e0d1c1217243ef861b1149380e62d840301b2031c0348067203a1034204840f1c4238747018dc51b2e38942e487b509e213ac23984791c2a33f42478d85806603943058d851c4d4a560cb929ea52746348d650a1832e1eda62dc5c3252a316c80ec06500d2306c035929298b7170c3ef9295098601ac0328c5b203a325238ec06900d6019463380671866035c00e8013003e050419a835b06ba067c17e8267188a31ec38e912aa03b019403580d90b86031c2018cbf09e233042b5851b257601a4035806518ce331480e8605198d316e850929509864b5462d86030c164b6262dc4030fbe0364063806518b613c49678cd298b7100c3ef806518b64aec2b5851b197646cc96652db880e32ca8d9c7df203932ee66f84071975407606c80d700d601a40338065003a004c00f868502820d7419a86c50482155410c85f90d4e177c80e833098b7100c06c80c700ca0074009801f19a6316c66c84eb203e101c0a08cb506ba46ca96cc06900ca31c296ad29500ca3274032929525a301a43038c60a56743843f150a184064a5420180d9018e01a403292d109e242843428240a143100c96880d9018e13ac27892d500d2118410184030fbe019402d801d0026428495d860102820b4c0cf81a32566186c6388cdf189a305424b82a5010600f488f50a180d201ac16990a1040601ac03392b30bf64b5e352869f0aa14b56034820325a7019412052d1898601ac03292d12172335a968c0650986100c3ef92cfa5764b36659840719ad4ae615191d6a52b4ae494a92cd082a100c3ef806b00ce4b4495d92cf1cd14b463ef806b00ce39cc967c1630c361f8a966c06b00ce39dc3ef816325794a5695c84030fbe01a4033805b0812103c96592951eb2410c07681630fc61ecc30583f91e9e4114806838d0dd21faa94ac7df08064ae495d840f01b2031c261907309d611e46bc80e508e641b4247808700d23dd483d806708124b2c02d81630c163d3c83e902b0dd24a5436292b4a5973a1c95d8e6ca573130c20180d9018e01a495c8409081e38746e28e0309e213ac23984791c2a33f4043848f00660394965860b1c4d4b2e0338d9700d237146c2c6851bbe0a5c02d8d85035643ca95cc4c308061f7c06c80c700d6381c70684eb082a38246fd84030c2a186c95c88aca593378c963c40f1bd54b167f5840f20054b0e961841508123fb2961cfdd081e3f92960c01d0026067c0a452bf882e3fb294fc0331fae025a44ac19b032a345a261c8950826130c20187df00d6019c95f92c1253e4aec0b18e68a5834afc44a8417098601ac03392c102c239da960c4c3112a105c0358e0ca57f225420b87df257b1b3c3f14e6389fa398a95cc3e10ad54a8e22886389e9f0c0c1518f4e912b100c3ef806b09860194660856b00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1c640c5834f06923e54808829d23ad1c66034806b1eba06ac0b280ed01ae035400f835b06ba099c7ca829d23ae441443190108dfb06ac0768eb8896f00fc03580671caa39c468484b5096d130e06a80c7003a004c0d092dd014912de06b806b00ce007c0cd880106b60d74133881b1c8a09d413b8e4b046e38ea142c0d701aa01ac0348067050a06ac0d481ad035e38bc7308e7506920e3c3748e7887733f5c0bb42858772100c06c80c7050a13ac230814b007e0594076803500d6019c03787030e0a44843888177098634221dcc0d9018e100c14284f109d6052c01f816501da00d403580d700ce004c00f847908ea01bc381870522420ee4147814d04ce12dc73484c382121eb225bc03500d601a4033805b082a3d8c73b904d1f2e042438c43b981da01ac06b80c700b6004c00f92d305a61a140a68267077212dc261859d205e105482644c3a06e105483144b7854a0a747cc43b980d601a40338e3f1eb63cec7788f65010e0a84249911a850b052c01f816501da00d41428f570e890a162e1814b007e059407680d500d601a4033801d03c2064c0cd82851a5a2254684818b06920d3c6a987a51a710a160c980c70026029c23c8475018e064c00980a5032a0594076803501aa01ac034806700b60074143828f06b2062c7678e8d1d463b1c74b8e2f073a46b4084851b0e09052e0358065007e035c0638013050a0ee465f814b01ce03cc6078c87051a451c26d82d88297170c032806b00ce30cc0af814a8773170c032806b00ce30cc0af80f502950a16032806b00ce30cc01f81ab0212057c0a891270e8a1cc438090b30e56100c1dc8cbf01ea12d40f0819303360a1460744b58b8a130a142c0f500ca01ac0338c33035604240af81510e621c04859806918ce031c02d8013014a09c425a8c7b0dfa0a1426084b7190e1ed414b871e896b03d4032806b00ce30cc0d5810902be054489387450e5645040348c6701aa0074042829d03da3db48c384b5066e07840c5819518890ee6032806b01b2031c27584f10ce60ee438e803b0086303c23c8cae8e3b1184388806500d6019c619810900d2319c02d8177181e11e465784750dfa32f463d8719873a146a37ec0c700260294138806900d601946338285190e0a5c07982c882ef066c0bb43b988c21c44032806b00ce30cc084806918ce035c02d8013003e064c1ae83b9181e11e423a8caf197a010c1ce851b010e1bf463d81e904d2315c8ac82188a3702140f686f6877300ec0bbc0e7012d052e032806b00ce30cc0d5810900d2319c06b80d500b6052c0f087450e86449c88b87b102ee0bf46508389066e0d2438c8c44829701ac032819b181e0354063806b00ca00740098193032a4b7c05240b38d4a149a01fc06b00ca052c82c80b30a360ee46c28c17007e307c7bc855b0e3900fe0348065007e31943038cb8807f100c24a80d9018e13ac23084f100d2019402d801d0026101c6138c7119761a1464682970ea2050460a819f010200fc88f8c4c997701943058cba982f146c059806b00ca305a6c2c0b30a3601ac0328f7f1b0a32ba7bfcfe71972101466b4d85997e104466243b98a3602cc03580650772305e6498c948773305c28d80b320b201ac0328d85195e307c03580650772303c3a8cf5f24a50ee6032806b00ce30cc06b805b003e0204073803f1ef23d7c7bf856503260d6c0cf833504ce311417e8c7b021e0a740f682230ea21c4437b83b9012d361682c851b1b0a305a7f3c40b25b53eee2028cb89eab101c61d4d858c0e01948288c26982f146c059806b00d201946338c65080e31c228dcd850072105460b814b0a3606bc7aa4f7f803a004c0a04f5581da170c0358067003a004c7068e770282064c75c451b8806361420a8c17016641640a5806b258601ac70685910a36156c7bc451b80d6019c2b5851b0aaa1b1419a4f4f86061eaa75cc1630e531ca40374dc984f202626ded031082e40d26c2c06b0166305c7ee8dfb00ce39a40b1806b206a01a47aa80671cd2035c06a801d0026186c3f1833302821ef4181900906b60e2260bcc17081e1024059806702c639b260bc14b01661024206840f099206e424a8c17207e1ecc034805b1eb23eec7da86850c16411260bc0b30812103420780d9018e100c82c8c1709e240fa60bc55f2579166e2cd88938f361cca264c0671cd902ce82c840301b2031c0108013099202cc1f5851f182e103420788931c39305e03284030042004c1f5851f01b2031c9558c2311273cbc27540b3a0b246cc230814b099212542c880d701aa031c034805b1126361460b81b91b7a103c70e8dc508e611e426d8e1519fa021c07281631fce3eec7a78da71bbe37e41a482d906ba02ca60bc06500ce305c2078d969b0b224c0a584c9080636f42078dbd092a0364063806900ce38746e28d9708e611e42788e1519fa021c6c24dbd80ca01a49488c1a91271324032840d0816309a264c06b00ca13244498d8d9c0e4b3460f4893a36641623e6c06b00ce1a9434f85548f770dac87644c9912641640a584031d7246cc03580650b8603540638067004200740098c1f1b1a06e40b184c9228e0fac679856521421f346de87b70316024c1ac87ba9b7b01940358c1f00ce36340b180ed00d236f406b801f03260d6c1ae81e104ce0cd43a28f7f1b91375e1ad818c8993) (ReplayFast.packedGroup 6 0x361635d86ee9aa70b4c3474d43893244e2693c5131a1b1a6c17b4d098bb218ba262c0f10989025614c8094999706cc665424b8366092a02dc61300b5341e6a18d2699b70f049284cd380c2448a65dc1c71f61164e14f85928e5f0a8c39747eb8d4e1faa3d9c4af0f6532d601e8dc88a37018428d4c93881e3f9a62dc1b524f1132e07a84ca986b03cc86444c9838213220bbc03b02ed30c63088f28985f0ae41144c29838e1c9a60bc0fd228d095e0e08256982b156c94b4c138c66402a3a7c2b10e9d30361d285269803156418048638bb618ba40dc1830e2520062d0855d0b951fae1ab835920151f860b192b88fb703f405547d584e60fda3e9c4a7056a18d433647cf895a071c37485c08f7b16d416a47b780aa05223dac3c520e11ece206864c8f6319243218b928e9b1d3485c47a58e9a33623c4cb6b026e271a3a6ce731c151d2e85f8b8a84af049412b472992fe261c1e289808e2713fc2c446c983ee3f0a335c1250b0a43a2334c045082217b41e544c9894a160c2e044b5823a458a221c5e5089e18e21dcc1c307210e360f78228850b19a406f866a843b374c60e82391b5d07868d0817882e7014c052414b8106043c0d8910e80b71ac4364403f85ba1a7200fc0670296078400f803f081e3a1a01fc06700ca30e200fc1e10296019c032801f08123d5200fc21d00ce01940f0814b007e100c06c80d7018e01a402d801f071a30ac1428c31077230dc275874d08c211cc6008c350076066c247839f02ee1c3c90487890882110c2b68627251230a408581a9223e05cc14e833704de30b21dcc1e125490e36033840d081e3a1420784c90806019c3a680d9018e13ac230840f006a03b40b283b91a1908760f0814b007e08741c6840f0b92019c25a81af1d1112d6207840900ce12d473680670e9a343225ac16501da00d42e1819b0e510e36033806503c230ec03281e100ce01a461586070295087603381e100ca08749528c36841b1c4c3a5820c850b035c0338065003e02140408083185a30046148287069e099a10ec14b03c2019c206928483c3052c3d28409081a103c1c6903f007e1e940b087b30296103c204838d043a0424094840301b2031c03481e109e240742b587df1eb206e424a80ed050a3db47da82a50d0a41120f0c03f0f4a05840a5840f081200d41c6821d0212170c2e480ed096a07823d2c03f02be0e3410e803f08061e943da856b0fbe1ec42c887cc8f6b04a480e47b180ca156c3e785f90fb60f0c30a8cb88f4b0874870855f0fc50e3601f815f25661e942e1803f02be0edc10e838d00d6019c36887df0b22156c2aa87cf09ea14423d2c03f02be08743ea855f007e057c3f186b1007e057c36687e28e8706ac3d8471d81e6323237fd187233e452a1fcc52b0d5507860d5810907f2449c3a281e10336358225ac0ed0e9a450c1fcc7432085087610e803f07f205840a584090252404c25a8f010b421f3c3e986fd89ee1442311c19b032a347225ac14b081e41ea10ec40301b2031c37f84eb08c2052c1fc803f02c2103c094806900b6316c7ba86fd0e9a41b410e8d7887f3052c1fc87a500ca00fc094806918da0e340a5862305fa0c0c65384b519b2101c65a874d1826066c3db871d034912d60328cd3096a174c3ea47b181e63db2311c7b303560194084805b0f7a188c3b680f501ce334c3d88c128c4701a40328c6d052e0a946458cdb0dfe1a1466c87e10666188c3f147b18e9a4b523d2c15f007d0e3601f8129251a01941c687a5255a32623d2c065071a052c649803f00ca019c1c68c2f00d231840a5805b0e9a30343d2846108e6325c10ec48f073e00ec0408109035605dc07387130e1e449c37c87a3043a053a3d2c03f0252100c06c80c70042004c2758f0107d51d36063801308f2451a1c6c0ed0719130e3a6820c871b00fc01a806f00d64b0c38191210e0a00fc01a814b0252100c034806700b61ecc3d2838d1cb63d2437e87b1035604247f8848f073e130a3d2c03f00ce1c0c890814b081a39643a8c1ab0e3304240a844c38e321bda1c6c03f00ce100c3828711006a036406384c309d6118423c838d02ee341a261c7090e8e00fc03385c30b920e3472e81af03c2066c0ca8d07098638aa3a1c1b902a10e361c6803e8e3308743d146fd8042004c23990991cfe0faa326cdbd0826105482a44b7846e17ea142c109050912d62e184b4871b04248c64285a31a47920a5c285029600fc03580c700d2019c00984b70b9e0e3437e8193032a1c64209864d112a3a5c76380a7014a11dc143828f1d9e3a8c7468087090e38bc14e911a8e3301ac6b284c31da11bf60a5803f02ca12dc14285cf0b8603b401a806b00ce193403787090e8e07840d581a91c5d19362d09288871b0a1425b85cf0ba6052c01f81650252100c06a8021003a004c048819b0f6e0d6c0d290e90b4a160c23f864d0826105c37e83eb0aca1f8c1c687ea8dfb066c0b280ed00d640bc232929e8c9b01ac03387191ce112de14284b7029600fc0b280ed006a035c06a806b00d2019c02d806f0e06448490486fd1eba39c476887b1032a3fcc32682fd066e0e2480846fd829600fc0b286fc896f052c03584c3096e359420b8d668e3b035c06a834907111bf625a87d4896f00fc0cd84c3096e06ac0a5816501da00d406a806b00d2007437e84b51eba)) (q (ReplayFast.packedGroup 6 0x21e45da81930d1e45ec70b8482976b18042fd83e51ae527263948e7d069a0d6421b89c9176a2c9c5928a23041243fc3208689057a4646140819b05f52ed68c88bb504123a0c0ea92a915352ed60ea8bb4a323075452049c986b21ca41a689c92322288c5958437164e2c9410491ff0c422c1426c8b25041243fc8388641076e4b0434551919ac607545dd49c9977a07545964651a3221a3a1a6c65113920d324edd19d0d1d27263948359011e4a943179252869b0d6c1a687cd1ac610dc9688a068f9b261c506462f86b627221a6c7291cfa1ca432892890c5e276c21b92c3026e4a94226808f0a0a1af416a834d0d56178c3e6802f07ca392c30052c3a5a22d3a4edcb4303a6249a317c13706b21ca4944808f254a19440c989c9086e075496189db240a0b541a6862f25522ac24edd20513b62aca961c1d111c9494e95486bd05aa061c0ae92569cbb04dc28985170d360edc96182f893b715ac4ed49c987b2136424185f922ca1a9c72e806b1391385e1f28e1693b714141f9924c93930f6424185f90c021a9434f8051039119463948e7d25a61ca41ac865113b6494c1ad89c8a4a70d6c4ed843712f6082487f864113aa494c83849db86b626d2328d2d30e520d64328899718b227264c4820913b60edc1e189c909b2473c960c483057a0244140499786b627fa328d2c125a61ca41ac865106b610dc329c653041241c494b83c309b20bec4bec1351189194e87f864112fa0f0c28b81351179194662c89f51406281440292a9132e0b7435b836b0f760c2417b839703b6194c32892cf82121d0a4bec9d512f94b1616b80e0a5834b4c96052978bb22e6c34351ef81f61a2a8b6c2091c7d39c609b89d5240a39c45084e7d89b6173a73dd2a913aa28ec738c3c30a2d18be09b82fb05ee1a64317824904ee09cc3b8839702ce0d841ab4a978d520d5a549c2d723dd275626c868692ff136c343472986b21ca494a835b257a25fc4ea898113264b6c4f04a158d761baa4eac3590e524af44bf929513aa290c54f92db177d275621b89d5164a288c7388b1493ab4a5421b89d5142a43fc32086eb0d762a8c96d8a44942b10dc94b8bc093ab275487f86410de20d84962839693ab423c54e49d38d7245b24bfc3590e520d6c50a897f13aa262473d89fe93230824853497f886e4a541ad89d315264b3c4c8897e95274a5c50149d395264b3c4e9897e9527423c4cb4a158e524a541ac8a15026e10dc54b8a93240a285c0498e7c952748145494a97a40a2ada50ac3590e524a5421b928914292a463208686942b04dc50a92cf21fe190437586bb240a2a5a50ac13715222854049846f077e4b849028a74a5c307549028abb150a2abc96fc6bb25bb15a43694a15a40a2852548d20515214a5e2ed8b9f8d761bac5cdc6410c551ca61ad8729173627a496c89e297374af41ac8729173e290c5cd8093086e2efc1048281252e11b25cfd2bd0e520d6421b8b9f25b310dc96850d58c8243525cfcb9f148e2f0c738c093041243fc23682810c8239c286ac2bd0d151ca61ad835925a61ca44ea89891cf64af44ff4e7b84120f144edce7b0be51ca695e8728930f1ac4366472986b20d6c9698729086e261c96c92d11409261e21b92d113b51ca621b897f130e1ca486a52c186b64b024e9c9d31323264496dc2091d054b661e28d0908de09dc3da52d582ce1622969c1371a4d4af682292bca5a3176c327862aa59f0f1486ad0ff0c82435423552cd84621a22965c4e10d0d39c615e8e70a52f0af494b4dc99b9209a213fc09304fd4b26049846ea58f1904962c2bd0d114b0e10186008a2b0bdc34d8514a5831b3434986af0d9e422c28885ed14094afe1d985e8a57b116495ac49b2567129c34352ad9cf21162955d04508b139e624d8e78a54b14340c48588a53f126c22c5297895e1a3a94ac37f25231b0c3775289826e4a1692c86cca4f30eac2518458a4cf129c3385253936a0f0c4d6525188e6126c290850109fe117a924c6c10d55257e0ea81d112bd4796047908d0a42148c1d291d7827a00ba8e6c45f0936120a606c08f005e05046064e2b9c5626d2468c1d511a13336015845e87c70f8c666518d87ae463408b8526a367007c4444853803e214a442c01f110946361eb81410a4d451e0b68706a28700a4015826f01be117a82ec0db01ba417289cc2b3224706fc1c7511f8056006c0a3511b8042036422f50c98766117a85fc2cf0d1942e635e854aa14304dc8b9507b88be41161d990449b930aa46e4506383fe07c42fd505d84de00b422f46178c2e1b3a82cc1bd023a0632828ca0706fe423c4cc5045874a17e281bc61d0d9d404e253900ba4ee117a7f3c6b30d953f5e2848fc3822a15527d8c5d70c2217ba7bfc6b50c921b727b2c4f70bae1cde16e87369ec73d545bc4f598d7a1aaa7abc137026a235a7aac4f724913b4601782ef1d7314243554ea38d7634ba3d2c56b0a951d363a687a49d2f14240ac8e469d1b04dc09a88c29d1303dc8e64e79894e1a3273ac36715f139ce3248b8e9ce312bc3464e6d81ae00ba734c3db0905398609b92049cbb13641ec84309cab19248764e4b84060bea466c135026e2332722c5d50c5d38fe09b82fa9c77084c3004e2f842617ea715c1d3123d382e15a868a9ba704dc28b4879803e21e26e4c2b50d1136f60fb82b104dd) (q (ReplayFast.packedGroup 6 0x238a970c2c1257a0e5c320836121a54b0e2839248a1d710dc875445b894a116a960c5070d554af61608680a56b16441b08d84973f10f4271857b0d2e16445cf529784063a0a33fc2c10cfd494610182f4a48b04d417b521d894a11628f7c6410dd5473627b83bf0a2146c600c802d07d546760268240962f2c1c1df8b16a31b0854300511b8b6a3162865c01b01460f9452c50bd8112023c06280d3236142e600f87c8a0a3116c814c4a5094e2852812c5db0c8618b27b2c55b24c5303627e924897c340942e2902897470bb4177802e96a34b944104b458982422252cd1cd0901282624080fd09e127fe1d2845893330bb42f186aa931304a4725481b8c8219fa3fec361072d11be1d2845c87af13f452c4345809e02920fdc15d0aa900861a287fd068a07ec27f92a5103639f401041fb868a0f5c1ac8b45103607ec21b92bd09fe16240b3846f141227fc4c482091d064aa44cc4b4587ae0d1427f858906923614224855b24a22722504c1d503a624821ebc345103607ec1eb92bd1412293e5038b4f148707545f34a099486282402d89fe941307545044a4380b62f82237cba313ee11bc52749db89364aaa1ebc34509fe16241eb86c113b5282602d8b44910b0f842fc43d7910a07ec1a284ff103616241eb844914862d446068359076e28246b18bf114ae2e4473dc209219530361a2881b254a13fc4428527243a120a5a8ce7b17d1290e27f83e106b2149c241804f014a032c07d86710d1528265a881d5141122161a284ff08e607ec40d8589011e11349528c0d09fe11cc29383d7110a023c224818709be03840a08019132e012495f8a43066a0b441234e7b9ac62f9a606c4ff181a149a70bc5e30bf1303627f858910360f5c44292a50282265c5da41fb83f60d143fed11b06b64ad422f802d0056006c1d88c0c83f70d1427f87fd03f649e452c41fb868a1ff427f81fb07e629662ad90b88ffb1ff452c835b0ffa385c1a2845d005a0ec400d802b2236303270bc35b068a1ff470b8359086e43fc3208e7b0a024a5c22f4e7b886e43fc3208e7b08e61a1a73dc5271cf6126c7aa845e9cf739ec2414e17930e1ff470b8be3169207545014f6380fa091a7aac02b0036050273dc04f23de0292521c2e724c127be09492048ffb290c95e8345130e206c21b87fd13de176c968862b1cf628323fec5db1eaa2e6c3fe4f55a5a22d5a4f7ce7d086e07542ed862b13de39ee32087fc978f178c10785fa977f1b3434a82f6948f178c10885fa94870d1440d8359130e291c5df8e7d1cf639f45e38e7d03aa294410484ff14852efe1a2881b09fe4a944c38021177e39ee4fd89bb1ae7076c46a4bbf868a13fc40d92a50042261c5df8bc796822f0e0e98924977f0d1427f881b254a00844c381d5153f07444b24a47868a206c27f92a5130e2a7c73e8b491036291c5014a9f9692280c0108a4783aa2f8a521d07114860bea237c09308dd0f5e1eb918d09b2149c02784828043291c22c802d0042006c6064a478936173a237c46f033a290e1db81290a4d27be9688bee932f13fc329c059069b01542934345869a385c3298345069a2efc52383591486082495a845f07620ecc4f78996948f194c1a28bc51ac62f1c94a8d72932f3a0c54f472986d60e5a1a2c34d1c2e0d6439489970ca60d3495a845f07620ecc4f78437148e19045e186bb068a36125e1d0ff17862c9454e8b7386d6457a523d2b51cf6275421b92d11786291c5b98209149718548ff49ef85ce1afc3554997932e0d344f78a4a932f0d3470b8653132e10dc02d92d1179539c61738356932f194c5e18d631781194e1a68e170ca60d344cb86bb1b0a3a8c22f83b107660d161a286aa932f0d3432992951ce2265c7aa8ac11eca2f6a7aac6531ce20d6c36086ef250a04dc828499797e24a244cb4e71869a194c73889ef93de10dc73d8641248939ee22f83a52236023c37883810706038426f868d01f6120a738c653069a292e22d89ef8d8234ba329c34d14b20d343298a4b086e39c41ad89f71eaa27ba738c35b141136ce1e283c316c128161e2851093db0f0c288465394960d341ac8e1714b210dc8ce835b0ca627d45028f5513d936c602c83ee97e7193c5ecc6b50db92e0609a928494970d3470b8a4a94b34ad42e784db08b5292e0c98bd9086e0d341ac813714b24ad422f845b005a00ac00d83a5043205246d984db09b22fcc52582091b620f0c7b18b809b6704dc21b85cf17e6292c10482f90d36144a5f9cb4503aa2f82525ca4b1eaa293a52ccbf31e4629625ecc34d1c2e4b64944872906b204dc1a68bd9026e064c85e843721fe1904960845f005a00ac00d814904324b0c73882090c0636ca738c1371cf639c2961d1ff24ba08244ea8a3ca58310dc87f8641252f133c3435267841247fa5ecd17917b1494e3289266a33b4ad422d4e17a08a4ad422f4d73953e423c5e249e1830e0e0c2c486a10ddd0d364f0834c93c70edc28b49e18d821ef44edc3490ddd1ff637886eb0d420d242c4462f85ae1a3a1a6c729254a0d641a6862f13b60d6c3fe8449089a023c5da8e171391276e317834d0e5210dc4ed835b13c6278494b84d9254a494a4edc34d0c5e31644f48d6313cd27264ed86868c5f27241a6808f06b21ca4952862f10f211345da8d731c2f11cc2fc86a50d4e1a7c10a81c89ae7) (ReplayFast.packedGroup 6 0x2eb29b1c67127754cee16882d7039218042fd83e70bc608a4991c33500fa090a7cec2d703920d6c2ef85f90bf60f541f391770406083c7ce9373065215c600f916110810ca68e9933f064f4e4c28f8181034907261ad8e3127320c9c70b918d0c0217e4353869f0bc20ca42b893230d121a3c26a867126fa034406b8227066205640e4532386b64e6419493a08ae3080c2b886890d1e4d5c26a86711ef70ae4795c33526450ca619385f90d3e1a9c300835b05a208ac11b8329064e17e41ad8e312732385c8c68601040617842b882d7015208dc115823905a21a7c5d68147022a3cac2e9836f276d3cae79586870b9e16a43384f2b86de17242aa4705a22e1c125d6c1a527364e1a2b8d3b326d62eb49da86b11e550c9e8619391064e0d6c9cc8f7b0d1e135434486712356036c861857103494cbe9b1933aa24716442e64571a1d216849d7432786b63dec16b9177272a0b44861939122460c9c2b881a501164cba2b8c35b272a430c9c88f7b05ae45dc71881a521d207043628571213a173a891d0c327220d6c7bd82d722ee4e541688237046217ec353869f07fa00540099123265f4cbc0d25123834a448c874815b06614e5616b90c306b64e6471893b9042a17dc1078239045608dc1f582f107461aac8bb93b7218614ec9c89387834a30740b393951ac624544b9938f11d14d461b388eaa65f05f407084d50b46173a5d6d08b17593dee1ad939927423dec1ad82d7274a45dc16882d71c624cbc10a938726a14ede8018feb0c0e3d22997c2d105ae430c71885fb0d4e1a7c1fe8057276e19c493793870b0e4cba9dbd3bb276e4cba9ddc4eb0d0d3dee9dd835b277a17dc76e8f7b27414ef62fd85df27414eee8618e3106b60b5c16893b9040608542fb820f07d63b741788027225e1ab49d993b50b0e163418f81c101c14ed69da86cd1e554ee616885fb0d4e1a7c2f183fd0452013419a8242a76f4e1c3438587093613aa9dac6cd17594ece8d9801f211e20ba9d8c6a70d3e0ca2997c0dd265d4e4602b8146a6d7468c9b5802ea70f4d3434384ad0ce14dde9bb8b56a70b031c06c84eaa5831b14960538187e613242a9507f84a209ea6c4c5a105a930766c4907f18394cf61398396a6570f542808526a45f09cc1de4f9da6e64e2c9c481f127213dee9b987489e574cac99e9381270a0d9c9c34d6d9ada3cac13b8f9c9def3dec9178ef69efb4d5c3454d079a0e3df469b82791df14e4e0479392a75f38c42c38e7925554eb61b3833ea7574d3c2b3532783024c9a9d4c2a904d5159e2828566a49b15ac92653a785520abc31d53a586b64e669cc8748a7470aa413352e981924ba29d0d343273f4d5c344533d95da4cf437e8af0a73b07c4136539b837a04740ae53998bbe3b749b95397837e43a29cac91312e2239c9c7c2510e0d1f269c787c8a7270e940174bad975a2f2a9c8c0df04cd4e3e61c8c2502c6364a9c6c5c51be54e2e2ef863b0c7e19749c4d04508ad30e60af816518712eb65cc8bad239a2f7a9c3c5950d6a1b829c2d16115e94e0e1d88456a7034584578537f89b63b829bec2bb0ce146560858f31232a164a9bdc4a90801336666c8fcf1d0e1eac7ba5363a6c629729bcc6b71c794dde580836315891e9634f86a50f494dd60e385c101be0e3a9b9c5df1bca18fc0f8935aa267036c06f840122654dc61b7927b0d154dbe2848126a6db400436d9004a6d714340c0936b243a16329b5c5870b1211640c090b0a6a705f42c452cf810e124c96753438d1e4d4c3445335a66a4d0a9b4c36714bd4d9e80290030c063faa9b2c2df22a94d8e5fd825116014d8682f92a120ed4d7e205841719294d762958533215d3ae63628eb8a6b718fc32f8266a6934d2425681c1030217029a7c2e9269d0c9e03480d7064d46ae02991aa86230c4435553598a7614bc35553578196033433853558b5a173a9a9c4a109d54d4636283eb07461e929a7c2eb005d4d3624f84eaa6973e9c81583391dd14d26256921701b619c2349c6930a214d0e569837114f50ca6194934306594d1e0c0858ca68b0d9c370534383860e3a53bc64f14ed4d06362850905d61aaa99fd08d005e04f4291533d95da2ba41df8ae4a6771c1c580533986c6245299bcac906e229ba99ac36b06ce29a2999c36706794cc608c811b0d554cbe87481a4a65b177c717532b963e2cdc59591cd16214ca60f6824a864f019c06a838f064d4c9e28685888ae316b40ad8554888f11fc2b884472159152e2a884b10a954c9606580c907214c8e12290fb047d4c861568390a63f0dfc78a5317878a4c5a26bc55d09ad4c662d59318a63b082452d531b8d6e0dac78c53198abe173272ac36b1ca94c5e1e18b6498230f1460853158702198c3764c1187862d6a26ecc110dd5133626e84cd01c14c4e16d82f687a30f44293531189fa4c3e10492f8a3df16448f752f985f60bd4094869925f2149a986c5912617190437946ff852a1bfa984d06b17914c1e17b930582524c02981c20918614c062ad8e12a4b7015492d52ff8d7a156c36952fd826a349a97dc13505f54be61db85f290370b0483583611036434a97bc5d90c59478603591e0a5eb082417a52f38c2a3ca2978c43d08d5497e09a820924bd4bbe09a9204a5db153c2a884a90b814bae09a8516a5d3037427552e58c82164450a52e383b6)))) (q (q (ReplayFast.packedGroup 6 0x9e41068bac9c9f326c0b18e5a9917393c0b18c8aa72700a40a053878bbe4e9c8fa5385a2a2099a9c0ccc30ae632f29bfc56d03194dd68a88760a36b46d4163536d9896058c7195367835a38b24ffc49b13fd360e04988e69833360c0b18c189a2302140418d10a6c717dc99150f5853643d23a9c1eb04e61d4a1dacceb19ca0ed46745355805a00ac178912ea693057c67650f9810a0a5413990f8a56f01240a349bda56e2d0c49381d313794ade95b89fd03a2259a95bc1db03aa235a185c05f00c20c2a735c30b256e017c735533ba24e1c62997c4510b19131e24384c6a647016410c44b3896617ea976c6a50b1216341d9921ca56f0c1c18581b702a14ace124863ca3e71b0437585b52393129422b51a38bf24d6c23993989cf339e432e8638a29314242a8513380b24e4a779c4751de5435e2da82f2a16f01748e4410b806a042c0ca80ed02ea1c140385001820201940e391f29fe3023415880e09fc7123c1cf83fa9f17042c0d481749ec709ac13381ff0c713d260dc81549e5710bc08085c92699029e07e849b08ea029c00d84569dbf177c31d4ebf8cb61a2275cc65b0c7520de077807290131c2403846ad8d5a3ae440487df0d8a1b0441b8d951171202635685910d7a41948d9855910113ae635e88689cdb0d8c8dc4c5984060902356c6ad0d99042608881090a252276204903e912f04dc17b48099102225c3f181351cda478c44e8c5903a62022736d173108d37a6360806b00ce229628285b50aa922064408987114922063ef8591003e22042b09064996b196c6f245938366164a3a8c15f0ea12eb60748cb48edb017c3b643a1835a0e82129c253216d210604191488837058c20d47c98266144a3d4c6bb0dd60aec6c247a5809201f23bfc5b10b9d198633087a88d5f16942e7439b8b2a435a0e4c05300ae06920abc35d0392055c1ad84db0d0e19041cd88532366007c44688410d5e112e1b386de873707240ab84db0d1e0b5c3289203073616a42e7439ba6aa03820abc1c90ae22f1c1ad815707c20c9c30085f90d4a1a9c34f8527027a05ec017806701aa035c1c78329276505ee044808f0901055e0e485710ad6055c00e806500ce051c00f87c882af07241ad857108c22f1c0c985eb02f617e42f085df04da112c1cd81568797022c047858c873715ac8d192d7005e04540ac811d020e0cd41c58fe320063e2c7f58ebf1bd23f641cd84071e62010c1e54157839205ec2fc85e10bbe15c452c809f02ad0f2e1e5877f0e7d055e5e385f90bc2177c52c8089005e112c34f86a50c0215ac89987a51aa24b5c856838d1e56055c8fa847a88970fcc1b7847a82f715ac0e48571178e0f4c959817b0bee112c5d6932726f635460ac92d6975b1a7c35292b30ad62eb2225c3350896032c1688f62975b44cc225854d82b215449bd854e88970cd4114932305ae08fa0bdcbc7039215c41ad83d3256605ec28681810b1a114413681c9178e15c41e992b30a1a06042c684731dbe4c9c0c9810700464dec9d5856b066a0e2c7fc8ebf1f1635447f58fd90912020c0d98f31053e03ac0319112865b05641964329865608b4198417b86b62f1c194826d02f607242b883d32566041c2b58461032614242258159023e39b419a838b1fe23afc7c58fd90d563cc42a385490e7e40047f5878d092215cc95b444b8bf6041c0118757178e09b419a838b1d7e3e2c72d8fd91e621ce4893927506063d24115822926e20ae49b3432982f617ec5e381c906b6189c9b9847308960ca4133854c8eaf4d3c75c454d839211cc5e3857107a64acc2b580230a1215340ab862f01c115361f985510a9a1b149ba833504523afc7c58fd91cb61d5c7a4417b86b62f1c99781c90ae20f4c9598125023a05ec0b3856b25da1ab4362833507164e047ec8bad26764dec9a49366a677154c93d936ca65f2f1c0e4857106b60f4c959811d0bf615ac9c09372a56700bc9c891e5811602240d2518d8116023c067921724453e7611e874c9cdb11cc959845e9adb1a843518126975b1b34997457187ca4632194c2d10cbe1a2a0e4c35d039102a607c80a8864f17841ea85f8812b03a404a42258c0217ec2f083ea839307241748225178e0c9c344868f09aa0ca42fc86a50bc2177c2938671027a03447364329864e089434784d50d1207241748bc707aa15c4194867101a2035c99f4571864e155c0e4432983920f541748327044a1a3c9bf84d50d120d6c5e385df26b617ec9c48329040615c2193c1c905d208941ad8bc727421a2434785df26b6305c9c285f921320c9c8f242e987ce4632112c35b1f3a4ea45d68d6d0403178c107822505d208026b6c2d706b60b445d6936322ee07241f383d51f3a4ea499d813d0a3e1474858927d2556067c2c68d6d005e019c36285509adb261c4258d6d26d7080c8b04d6d9046224444f88b1087a35b299dc35b05a22eb49b1933b1e0207229b1c6010bf208ac11b93b0a6772eb41ad8f9d27520b4416b81c926c60f9c1ea82d101a6036406e934f071e4cec06c83d507ce034c9a790b10d8a0564720823106614cee2f1820f044a08025d6c1c926762eb42fc86a50aae148299dd33b041e08547ce82d105ae07245d685f90d4a1784293813d21624d8a5d6d33b046e08ac11c820f042a0d6c7ce82d703920f545d6813d0a3e49f49db4bad8152) (ReplayFast.packedGroup 6 0x12c23283f908821afe046808b18f61afc62243f9a1a6361493186bb066e4f7c06980d1018a008c01282f1180619b434785c907f217dc0bd920709d5300e0688025106b08a4120446588ca20d2216c0c5002a10b2449c23b0bf510b611d807d1d9210b4300483581a20094114883910da02340459297106a0d8c42583570d4e17ea43ec089011a482a17ccf430c0e3efa025c0d1002a009417c804b08ca20e4114887d180621b441a83631126212a41ac089011a3d1411d8834980703440678389002a0094449d3bb06b2086243ec465115e184445a80d1004a08a411c82d3047a083478586071ddd213e06880cf071120d61488d0710451ed632087ba88cb0054062920700f9012e95488af0096184445a404b85f222bc02586270c2a222c1f6808f01120234045920323da1384448823904660b4c11e8007041a34942328f0e87db21b441a87e680970be41f688bb011a022c458886d0f6a39c4425836701160234738884b109e08e4025868e909f0224046884f05a60a42427c08d104608341288ef88f6b22bc06880cf011e022400a8025071e3ea440683591046083410c87b5112211fc215817a8f6b023c04480931a521ed421e93e71131158e1178ef687db4aa419d88af109621b430a8611111622d48de87e711620fb42b1825110460b4c8f688348ac722bc30888b50c2a222c2b1889109b24f1434345638e7e4fa42b1473f811e02347c986071e79158e23088af004e0054046889907e20f147c786071e710fb6044808d046a08cc11782911046094477b433b811a022c19d42f9811a022c1f6873f05f20cee1bf8e7085f31cfc1f68563011a181c30192a9115e212c30a8611111622d48de88b110fa213c17c889318b90be6044808d01160cec128882305a60a44101835d101a4abc17c48938db20bf4047808d18fa31e4642848f06421ba46168c81021e06c42b9859f11263d2243ec08f011202340458c411806311c12893eb1046310c9ec84671121213e19c92f68f2f02340458c5d067230fa39fc73f07da158c30192a91176212c436879586ce43b239fc3ed01a2033c046808b1ce23ea41ac8015004a08641f6808901164aa4406820d187a065c60243ed8ac60fb4220c60701a2009411480d3019e02340458c5d187e11043388c510d4e0e446318357067220fc414836b109d11060688025045211021f6c0d1004a08a41f686070883180c63943ed8c0e03440128229019e008c1f6815d18550fb6068802504521b642208c6f0dd2023462e808b187e318c19c829f0362043c0478c69091e0224603806300fe0fb439f84031fc644d407391368e7f009c00a873f0c2a101c4578c6d18ca1e2e2ad83ee8e7f222c931855b0f96478c43e43ed811e31a41cf848f011630fc013801502f21ce439f91350f1a0fb2220c08b187e06c40478c69073e123c01380150ae6167c3cb8795226a1e2c1f6c3fb0882100c203846107da3192628c08f011a18fa604cc5d0c5231ca455c4fd0aae154244dc0d3019e3f7c2e0488f811a31da41ac1db114d1cbe04480e701e6302a37dcc0918a209e463a46bf867232822b1c0d1019e008c01286fb0d7e223c45588350c2a0ccc0ae82291866319c3028cc70ac6008c00a815f183e43bc6604563811a31ec0f6829d019e008c0ae8c33011631140478cbd0f961cbc3e3856319421f646148cc303ba124442048358d7e022c62280d1019e023c01180250666057411488351866319c18186051942331c1c891c518524e0444d48ab91564fb49038882a7db184490388869157185430c88aa911f023c0448c0f197a32bc233817b111e185490388748df70224607808f197a22bc30a8611111622d42b186fb237a22c49f58caf0862119c26c8890a7d7023c04493eb09b211fa9f5c027002a22441f893e9887a4f9e8e9889e8ac7009c00a84e1240610d42b184308df7034c067808f0116485c0458c45011e162c9c0889e8d7f4a0436a80d301a2009437d86bf0ce208a49f2ccc70c0a319a8bdc4d907b2120c300917b239d4f8e1f9836f08fd4f86016802b05e102ce1f080b31be1168e22485a30b0d4f7e046808f013508462f182111be14f762da91fc85c70b8c09682f69abb15746ae53db91e604dc45f53d985a6473a8f3cb69026e271203ad1e700e9166623c8598a7af04dc4e653d58042161a9e9c5bd1a5d4f46104896aa79f04d44f353cd8cc61a2287ac4e50d1d03de07b90f4a79715542a7855924f54f2632d93c78d0e02a43444f4b9e96397c1818fdaa78b190497b53c386c60e5a1d8c3b10afe117a9e0d15104d148ee320923aa77f0f8429047578eae00ba9dec6c10b7e1bba9ddc335047d158e1f8856307d946d602e91b485c30b8417b51b580be018c6194acfa36a46b2054ca151e06434a023c0470151092e0288ee083af0ce4249862904962b3c0eb890ea77313f4709852100ae42ea9dbc5d924314ed678085572767015c29053b188ea013c7704fd5822e046c2c44f459faa181c7a2404b8202012c03e8425085e08ec11793b69d5b02140418eaca75f18d413453a581ca01ca9d0c2850cda12b4377504f856a09ba7b7c5650da53d6e8278f5b0c063dba827c6070c0a413a68ac195033634529cad39519e54e6667c81971b4936760cb8d9ca72b065c6cf4e5b99fa065c6d3420d915e0824411403d807a)) (q (ReplayFast.packedGroup 6 0x34445a8611115e4f7c458866d0c863eb445d86b501ca052441140e58bb6039421f884a81cb023c04682df04a20d0c9008fa28097012c1eb886d00960f5c044808d01ca08cc1ac82d30f8e212a119c04b07ae208c07286730ac602343af85eb27be093422088b1057a10fc4258251046609f4342824f081e105c7ca475f80960f5c0728563011e00540468025011622bc10682190ebe22c48de88bb0c7a19043ca884b1ce20d84876475f80960f5c4118563011a10fc42582511df6180c97b443f811a022c21f444180960f5c41185630bd64f7c458824d057a08c422080e50ce6012c046827d049e103c7c2424f806618949d2879d0e19093602583d727be22c42ed80e50ac61d7c42582510d12190431640e58ac6012c1eb805d01a60344062808f0112023404588b50fb2208c16c82c10c2222bc9ef88b10cda190c7e48fbf1f063adc6a682f9091e0e7c128824d049e0394019814b109639441908e708fb3012c1eb835910960b7c3f3816505ed05260a4887c8f8f4dac148473f84a2421a2b1c04b07ae01b43f38563002a008c0a080cf02ba0cd460e456380960f5c41c87e7019e008c0ae80d110da0cd41ad884b07120d8c1fcc1631ca50f5e2b192a90e7e0f5c1ad80cf004605740688089002a022c0a083f907221aec3e387b90e5e103c3e592dd03aa1f623e3c06d02ca30621fcc01500460504067815d07f21ffc7b287c702ca1fbc1b587be8f8f022c3fb43d78e7e033c01192a902ba158c068801501160e241eb814107f21ffc7b287c70fe61fde71691bb02c21ee23e3c7ef03a2203a1fcc08f011201fc04583f919c636846cd8d9f01ca00cc14f81ad081e123c85b43d78046022400a808b07ad1cfe0678023255205742b1806d0112005404587c7034a1cfc0a347c78f8e008c00a808b02821fec0988c188fe70d9c1b588288f2f3b043038e948ac7022401180150116158c1ebc1a5028e474c7b283d68e7f3d9443991d30db20f5e44d83d68d7f103c3264563802a008c0a080cf0ac61ffc35f815d0df7156c86e46bf8ab601b461c86fa8ac70054011814101a2033c35f92630e7e203c3fd90dd02ba1fdc1c8836b0ac51cfe044808b27311bee93180d1019e022404587b90fde43743df83910f8e0dac68946bf802a008c0a0808901161afc397840f0df615843e546fb881e07442b088548d7f4aa490287f687f302348e583f91b0d158e044917f1b160fe60b187b882d7123c910416982d205ac887404b87f24aa4025442da17a0f640bd42338d7e18143018f3a8097012c119887d27be0234458882310da158c37d884b04a21fcc39f868f085a08ec21586008df7012c9ef88b104660fe4069808d011639c419d937d1176193c3af82f9058222d22b1c86d009608cc43e882327be22c406980d1011202342b1866d116a190c1608f831a9a323c13b822f1e0d158e025823310fa208c9ef88b107f21d7c42582510ac61bec116888e8ac7022404682350ac51d7e069808d011639c419d937d0d111cfe02593df1162034c068808d0cda22d432186bf9f32181c79f42338466012c1fc92a902920b4c41193df1162034c047808d011608ac11c87f304a2212c738833b26fa22ec7ad864f1812181c663423380960fe4954814905a6208c9ef88b10bf6180435283cb113e1afc448843d04661106128884b06b6110235fc3b707c21bf444c4233811e023463e82330e7d1106046808b06be10fe738833b06c2457c45d4149a5524f7c45880d301a203140118015011619b416c88b51c5e0d6410986190c86212c300888b06ba0f641ee92ed101a052444c889f026e05b46d4442d9e6e181c7c243f987f2012c0688089011a0094114842d087e1d7c4278441046e1e5c3f9880304ee204440a86bf1031200e62b8607189d1fce63d860718b91d7e02580d1087e0fe41ad842d004a08a40118015088208dc0a08089011a022c3cb87f30c0e31ec62b875f183d1fce044808d011631746278c1b0ebf09dc95787f28883012c1fc842d01a200941148c610c0e325221fc04b07f210b49ef80d301a2033c71782d30d3e19b41ac83890dda1102216c239047a0af42fd86a70d3e10b436a80d1019e0e240128229107221b442583631e8910b606880cf011a022c1ab836107224a041cb886c87f3012c1fc843f01a2033c1c8875f085a4a023afc0d1004a08a441c929727751cbe44a9394887f012c43e83f9109e0cdc068802504524f7c067802302ba1cbc044875f087e1e5e6078607180d1d7e643860718bd10fe8da80d301a2023c03f808d011610fc301860718ba31a461f8c2b18e609d414a848f036219b433990f6887f46d4047808d011632f463d8c4518ce30cc14e81ed04ea06c4087881f230e1bfc3af843f223a05e237dc089011a119637d8465180a09cc605446584ea09dc62943f9809611941fc804b10da20e4068808d004a022c11486bf10960d5c35392970bf51afe35f83630c0e318a1fcc04b08ca034401283f90452110493190d3100620fc35f86070f2e318a401d3df0112022c1ad87eb0ff617e495783b70a2e156c42d43f9809611941fc8c031b0a164493190d327be034c068866d0d1e12bc2e48c2d0b8e200c1ad8842985b1724044808b255e0754046808b10864c4c1ab4c0380961194220c0d100964f7c0698671004a08a422093e487f3) (q (ReplayFast.packedGroup 6 0x213e29a8cf890871ba41c8483f83524e6c67148298c1633ca40fc53919f1206689591a11fe5205607086611a5e127c34645d18aba13842e8481189fa4f2a407ce751691200e55e8b4b06c62bea3fdc7fb14ea0dc456647fb86d60d9c53247f78a6e14b435547f3833e4ce449347ef871a091a0cfc19f11fd1f7e99a93768fb329cc1b88aca8f3b03b48a7475f8ebe09dc1398d048ebf340413a8e368dc72cac09b89ba8ca33d5c4a8464d8a921aaa0adc15b0d8a153a2d7c5af026204d44c045af91c204dc45e4469a0de37fa233c4691c1e119c67b446988d2118c67a44c78b5e34ba20dc463098d0fb60df812686970e941f742a185423f1a0cfd35111d904ce97f814d0b220f5c35e86d30b92067c9548535069604cc1f6864d083625240ed8b248c9b2c8c6ca8a9a8837106c48c864d0c2a2c12326c1d3135e0d6c1c593371bf2057c733441b83b619421f6cb2d12a2076c5de413386961af4369814d0b9214d40cf84af0b220f5c099841a86971af4369814d25fe1b5429583ed27be1d242ef9159042a2f1c10982370d561a248d18ed106960e9431f441b8c9a106c2e3813512cd106e2e38967170a18541e1841b1b2d19362e38be482671af4369814d0b921b540cf84af0b220f5c326842b1e5608f493f823b22b21a2492a8481086e132431a81a5052204cc3af86e3179a076c4aa475f8dc606943af82090f391d7e4c181d111c51b8e27b85768c9b1af4369814d0b921b5495484af0b220f5c371823705a61d24326875f0b8e289c48e925f16751d7e6ca85c714262abc1e18e7a8dc71af4369814d0b924aa43af84af0b221a24120864104061b8c1ad879d8b8e233417d41338b8e24744d98b090266145c1db83c322b22cea371c203095e1e742e386e30f8f0d9c1b58a628f3b171c8b08aca8f17170410680e08ebf1af436a92cd0da6197c29581f9255208a23a6c1230315067e954814d0d7a1cf497f814506b6067c02b939126aa4cc42ef83ee8e7b04043d2419fa2b21af436992ff028a067c1ad835d029a1724295849f07ae1d3400c801700aa0bc439e86aa8e9b456435e86d325fe05140cf835b06ba05342e4852b093e0f5c0a380292662086439ec73d0b82485c997863121c613aa39ec4af0b22036c1148241057a19342e3873d07162cec5918b4314e6289c56583c304120dc4789473d8e7a2f9455a92db14a51cf66ca918514c519466ca88f28c9b171c5c28b091b2a2a0a307c36b26d1150e5528aef06c62cb2220d3a70753197c344419796d2150c495414d9fbe1a1c0a686410b220f5c0cb84410dba0ea22a1c1db1609110635a83a9970a076c589419797b224e20a6c68f0a86053407f8177809a01f20a6c6510d1e05dc0a681970a86183c1d4840f0816156c220860718d5183e3268177029a183c207840b186d183e3268177029a183c2068c3a8c9b1a3c0bb8535032d0ea61f686870d1e05dc0a681970a860ea4307840d0c9a32ac16b8e4c8c9b05dc0a6860f081a32741f6868f02ee05340cb85430752183c20680f509120b5c11890a918e207048638c4c8c1f0fb4343868f02ee065c2a183a919ae03b47fe862f215239340e281c1204e3a1477281630c1e08dc79980372125183e347830304623dc22a1c177029a150c6498563207e102466b4563881a3eea2a1c68f02ee053411e85431ffa10147f24543880e102c7f041979f3a1b5a0bbc5310a861b4a0a6c14d07da1a1c32e86510d1e05dc3a68cc50c9a0ea40cb92c48753005401393df0f15065e0a6905502ee3314078868f034e07140e38e77202e058c7f6823125cd05de0a6868f047a3fb20a6c68f029a03fc03e823d009a3f742088fe8829b1a1c32e86510d1e001c1eb874d029a32fc2088caf07523f7c07a85c10f9e07140e0855b194230cc6228441021e319c0bb8303090e44ac65e872b0c6a1cf488b8c7b181e065c79843a98d1e1a1c1f683a903820b5c85443a9a42a1144937855b05133b741f441778b821f3c0e281c1194230cc8638c44829b105c326855b0d0e1a3c2b183e908c20a24790817707de0ea41d2847f005a18fc143814c82ef03b402b80531c0e35940b28cdf02ed05361f483ef07520e9423f935b01f60532144c05905120fbc01693228ac71a3c3a482371fd111061158749255208a421fc019005a0fba1faccd5081e414a1f6cfdf07ae1af43ef8591110201ac033801f111a16542aa850510fd0f5e93191bd0cb64f2450a86870b2217243ef43438bb647aa13ecc510d4a0f2a119c4d90465093e3119398800f261c003404b87c205ea003c04b000e0fb2126c3dd180108ce047808907b211f2106c0d32319012e025802700460054012920724f9052613b82751b59001e7ef800681cb0b4c344400781a6034400380e5116a184445793df116219b43218fad1176052441c40e5800e20e40258027002a0094011927d011e023407291bd0c7a22ec32081498f7621b2072d2031122138441c808b1b12227c06980d1019e023c458843d10da357445d83910ce20dac3279022800f022c0258027002a0094011927d07ea023c04680e5240613844488d531046052431393df237a314431e88af041a22ec2ea91ed0c821ad415e860f050217cc10d8467000d05262708d531046022c6c4889f24062244458843d087e212c128886281cb022c0698d89113e) (ReplayFast.packedGroup 6 0x31a463782cb223a0bfc24284ab095a129c3918cf319f633d43c6857318b60e7c19c8c6b08890bfe011801d034e0384165911d18d231bc08e8ce30366317c6738121023e041c01580290cde152417f8cf518e21e448568ce90ada30aa17fc02b18d21524637811d19c606cc62f8ce7023e0484011801d034e038433782cb0eea447408380290a8e1e443388ce90db21b9419c85930d5605e418282ff0ae9151e03086270a8e1aac319876a8a9331a4637811d19c6020c1a381b318be339c030802b023e0484011801d034e038433787230f1a0b2c88e8107005233ec63b8cf50ae6316c19c8ce90f2218cc31386ab088a0e7c2a48cf298ef338c6388c738b12117a638c0610c4e18d43b5d32919d119be3378cfb092a12446798cf50c9b19a4326466f8a8a33cc2448cf70cde123c67a466f8cde137c93785470d550b2e6348c6f023a338c0d98c5f19ce0184041834700561c7c6398cfb059612242a28cf2859700ac08f812118d2047467181b301060d1c62f8ce700c231bc38f8023003a069c2428c7319f61dac67b91f519d60e54165867318e233cc2478cf50cdf19b4337863118eb1b943554c73891612546798c71980e49ea637c01d0046069c07180f501c2128467b4c6d99ee12744144c6b8c4e1e446744c6999fe317c6738c63903e20a262fc91d005208a21a3c02905260d1c1148347187e33ac14c8c6298a700a461786312681314662d8cf48f0b05543c28fe2989f0b5c3364acd86b21b241ab434799ce0a8c14e8cef19d20d1c67381a705260a8c677829d19d20a9467f802904de18cc9a08388907f0a9467f81a709422b323bdc6e70c661aaa3b9c6eb0d3e18e2334c4a70c6244fa1bbc1bb107e0c5467742a7891a125c2498cf719e633d404787ae80db1b640d582fd01c6031467581a700da058c0828ced062633bc153839506ee1dcc8a9822d189d109e14b80f3095606ac030842708020fcc2988399074633d467d8cf1224a41bc3bd866919f910961579168834f31445ff81a70806109467b80c900fa0134678841119f931460d3842519ee300e20b8cfc834f109467b81a7091633ec62f8221980633ca0d3c42519ee03d462f8cf3034e2ffc11083f7884e33e2110cc5f19e603740648401003601f20d3cc5f19e6069c06e822118da10041f983a319ea33c40438c6a84430fdc67382a3044233bc6348c5318a131b667c8c5f19e60fdc67381a701ba036c20f8cfd19e2181401c8cff216e0214043808319d233d46718635037e4ef43384c6b807242da62fc3f70fc327fc673442599fa1f845ff83f719ce317c2128c6098bf1f845ff8cfd019201f400d8c5f213633ca3f0ccfd01da0fdc67387e118c3181c6794c53a20646ba3f0c3f719ce1f8467d8c53034e30f467a808718c233e46348cef19a6455c635853919c131ae15183030446003c8a64c698386319e0b18ce098c3301461e8cf507ee339c3f08cfb18a6181467f8c612352319684e8cf098c3021c1fb8ce700c2069c06e80c90e061c248a99121241244943a38cd3053a0a5c6778ceb038606fc628868519c2338c2788f9f0ae6170c0bc908703c9314e05a87e119f612542488cf319ea314c20183f298a702d43f08cfb092a33cc6298703092233d41d5807319f200c401c842319e211cc79792e88fc30fdc67381a7038a071c67087e119dd317e1fb860719cd314e89080b507ee339c0d38c5f19de314c67d81c50fc2338262fc1c3037e33847cf87ac98a7124467a8c3d980a0fca3eac41718c10fde62b83f7034e058c67c80ed19c233b40e181bd038a08b41188cef19c633ec67e8ce519d60a6404180370a7233cc2078495216d0fde62980f318ca069c06d8ced046a08b45ff8cfd19ca017461e8c5f0e1633ec3808c6719de0a648928cf5072a1f541fb8c3919d209c467f81f7275d319e6329121034e070c0df8ce11f3e0542632c703187a315a61cc29b187130f66298c3d01b603bc8d6838d19c930f64398ce518a630dc5ff803705fa03bc0378703224231446768317187a33f2628c1c3037e31446704c63917633ba630c48b216d317e0e281c7187b30f46704c5d892e1264679853119f5315e61b8bfe98a730fc6754c3d987e30f2628c2bf19c530f66288cff17fe03b467781a701ba036c6758299072a2b3c17e8c3d22621b6438082cb0ce619ba567cbff19de0e5414c80ed10e6339456782730e3633a2628cbff01da33bc61f8ceb0cee30d43b4887322a6313e8d68ce4987f08c46764c3d81da0e549078376987319dc1654c2d80d6001c07082b7185a339a078c0f1216d0a9e14c82a719d633fc08184a123b50da625f81e506d20e5a61bc23519d930b600386070c0a33cc8f88cfe98570ce40bc4c1b8cf23a2260ccc0319f50c86670832119dd303e0b18c0b82ba3382604c029056e22ec1144c0799ee30162118cf8980714c467c4bd98c0a33f207fc06501fe03825c2c5c919f12bee19b819303152bbe042829f226d2b3614b829d19d6477c6744abda25e3daa539cced062e3382532c40b19f927fe3038cfc911f12544478cfa930703c4039498199d608f467642c984e60b2248ec31719d90ec625283b091770c4c676489b99d23d1c671489988e627fa44ac00719f9223e247848919ea33dc047900090ff08ec676487d99c2151467d4873845a33b242ac60319f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe545ff800d017e12140d385c103621b142b685051f3e338c8d281f90e561cc488b877702f242d419b8ce904de18cc2b3830f19d905565ff8163159d01865ff812519ce0034374815500c206c62648cf5091e0882030c1a70dd200347cf8ce300c20cdc45d839282ab069c2ee8420824b00340d387ab1e9e0bf44218cee80c302fc3e7856d03c21eb2006c2b90576339c7a78cee800b00ac0028cf30362338c0918125001a121424b8495091e122467f8cfb19ea33dc2c1845f0c621aac3728b8509910036006822f19cd003600682b119d202141a382ab19d603cc0308ce100be0adc67781b7226e449c0838f6d0f5a4d2411a8bfe801b003467d806119c20d1c083802902aa0fdc67f81b504520bf48a681b7181233ba1fbc005064721546794155803a008c0d380e301ea038424f8cf6801b00340aa82fd005208bc67382a7856e08a20aac22f19ce003415b806119c206e40d88ce3024a048c1a38107005205548a68085010e33a467a83531b7a08a431b83230d5505560028cf318de0fda006c00519e6007401181a7084a33bc006810700c233840aa8f49224e08bc67381b90362338c091805f00522bbc67482b11c8208a2006c155000a33cc083806119c23d243998787045e339c0dc834704620a9c67583fb01e600348a64155845e339c0308ce10372001467982fd187e33ac67680f3046a08b41538bff19ca00dc0aa42a7846a33f42078bfe836b06c4671802b005202140438ce9036a33d2117c00513fe33ca0dac4a70c6a09bc0c4845e836306d42228cff00c23384041800519e60d1c00e8023034e0abc63781b101c203fc0818bff19ee058c244910c8363111467f806119c206c4041800519e6017c1a38485094e12843918cf519ee1e1c11741b5888a33fc0308ce10362020c0028cf300be0d1c67580f3090e1c8c3c381b5094e128467a8cf7045f0e7c53283fa836b33ac079806119c206c41a3808300be121c391879b232645041538ce7045e0c0c67782fd036a111467f81a70e4e33ec2a48ce907220a9c67381ed00c233840d883470056069c36c859f0ada15cc67a845f0c4e48fa2a4c06119c2069c2228cff19d606d411782fd054e339c1818cef0e4e33ec011801d01c203cc0d883470106017c24387230f36464c88b81070056152436c859f0ada15cc67a863508bd15260d39357072618d419b8c50890f018467082a719ce08bc1818cef05fa33ac0da844519fe001467981a7092a210c67d422f99d606d41538ce7000a33cc0308ce1090e33bc117888f0f562ffa117cceb01e608ba243c1b501e60a9c673806119c2431c0028cf300c2338400e8023034e121424480e119ee04047a78bfe836b03cc2228cff054e339c03081671ada33840d8800519e60d1c083802b034e037c15d82b519de33a41818339036a08bc0bc8495091e12242b68cfb19ea33dc22f866722ce14248ad4445854e339c0028828854f0014679801d0046069c153842581c603d40798cf719d610941fb42a7800a33cc15383f790aa33fa153c08300c233840d8834702ce0a9c0838029057246fc11442a7800a33cc0308029092e33fc15c822905d64dba117c06119c2020c0d88107068e45320a8cc3719cd001601580050802301c60c80f500560014200806119c206e4245815107ee2ffa0a8c02b000a1004201806119c20d1c083822f02a23db48598001101108be0308c6682ab0d1c38d8ce9010a42da002c00505fa00a406f84ab0452111467f400580c233841a38107000a121425484a3093a33ec67a8cf70372021c07a914c800b00ac200815521661c241fb8bff000a339c1538ceb19f2107c1178cf0854f008c0d385490556476c3d782a7090e33da002c3f717fe055485987090e62440420183470aea001467580b50a9100162018347000a01ca2bac837000b0014111415580c233840aa81b9183105560308ce1020e05522a4c06119c2017c1a381070056152415682a919de33a40db8085227a44dc07a8cf7180a10022a4c06119c20d1c083801d0046069c07087af01fe038c67b8bff02c606ac0a7876d216600043848c0300e1151e61f8ce6890f121c67f8cf518a6313a165c4a9094633ec2b98cf4845f13b467e41b58e72455c0f681218606088a030c347020e00ac08e811f0242338c04182cb036a08bc67f82af05760ad415c8ceb19de33a467380f3067201842a38cf30a8a33ec3268cf518b612448894547859608bc67f82b90fc108be165822f19d60aac222422f845e0c1640f8cf2845f318c673822f17fe017408e8ce305960adc67780f3036a020c1a384970e421c041ca80f3187233f2117c11d19c60b2c6318ce7056e33bc1588ce9067233bc1ca80f30ea608bc67241b5823a338c0da830485970b2c634444597b2339a165c1a7059633bc222815907211116011801d034e111407080e3059633bc62f8ce700c2047467180830242047c1a3802b0db21b9c37486ab19f606d42a38cf5092215cc38f877d0b3d151e3188c72888b317c673844519e612ac5ec8cfe888b151c67b8c5f19ce11142428061023a338c04183470c1633fc25684a719f633d40da8a6523d1151e06682cb19de317c6738023093a0dd4679860b19fd111662f8c6f19fe339c07a8c6c860b213c67d42ff883e33e2165cc5f19ce018408e8ce301060d1c08380290366) (ReplayFast.packedGroup 6 0x44441ae8f4080170034670815117fe058c000800d19c2000c071815117fe06ac88282fd00120214041889a8013003467080030356038c0a88bff00ba380a000c00301c605445ff805d001a338467781b7000244dc8ab91270012339c1818121001e49d2004c06d02a22ffc004803719ca07bc00180cb04510026036800d19c233bc0db815117fe017400180e3000200140d38c0f21e500060368cef001a3384000800b001233940388703223204844398ce680e3000c071815117fe00140d38c0f00dd00260a88bff00120034670800301c6058c949406d801a338467781b70006038c063815117fe001417e806d19ce01dc0428087001233a467a81f700e233c48998ce502c6053c88191ac80e301dc004800105fa003467081b70006038c0a88bff01ea33ac0818cf70826058c8be807081eb01dc0418ce300120bf40068ce1036e05445ff8005034e058c1ca814f23021cc40c9877702a501de17e800d19c206dc00180e302a22ffc02e87a3226e1c0c3a0912701ea01dc12c8cf081eb003467081b70006038c0a88bff00ba00140d38cf7020633ac15f83950742338c57d879c80ef003467081b702a22ffc00180e3018e03140028ced061e0c6403b8ce5006e300c85b407783de2af2036c00d19c233bc0db800301c605445ff92b902a22ffc633800d860a1f8400281a7123a0572001c06d19e6000c00684a901ea33ea006c00d19de01b467981a700ed0036001806d036233ca001c1b519ee00340368cf300d608840018ce7052e05445ff80f3000a069c07b8ce902f233c401c841304b242dc38180870016446467a822309460bf47db822f19dd05e607b8ce9011a00340368cf300d608840018ce7052e05445ff80f300ba069c1d18179226e021c67a84a301c20ad40f0417980da33cc158840122ae05445ff805d044203cc006800319ce0a5c0368cf3094633d40439193222e037c07b8ce9034e097467782c70db20e4468582fd066e0d4c1118ce3001e0b2c0bc42c78442000c673829701e605445ff805d001a01b467984a319ea021c3918779036a33dc2558cff0cf243dc13880df01ee33a432c8cf90c4e14b429b93c084bb08840018ce7052e03cc0a88bff00ba01b467984a319ea12a467d91250eca06d467b84ab19fe19e461a40f7836a33dc006806d19e608840018ce7052e05445ff80f300ba069c04281ed229644dc8cf879922a6096467883a305620fcc93d840119ea33fc06f86290cf203dc12e865906ce1d6467742b182a22ffc0da8cf722a60964678806d05fe33ca12cc0390826260a0dac00d00da33cc03582210006339c14b815117fe03cc02e81a7093a078467e800701c20ad46748085036a44dc8a984ed18c906d60f0806d19e601ac24e81a719fa001c07082bb0369078667e8cff0006181467341b599de06c60db81bb10f9055661e8cf280ef30b467e400d99f201dc670806d19e601ac110815117fe069c62e8cff02aa33ec245849119ee33d4006912882ab01b40da407780da0c12030c06119f501b63f0800380060ae467f83230362000c15c8cff044201dc67b82b719de0ac4674829301e605445ff8cfd082e055467283f300d906c600182b919fe088403b8cf70cf212341588ce9010a0adc677829301a201a4079815117fe100c0aa8ce503de21546798cfd183205445ff805d000a06ec3ea87a300621e3c0f04155810a017401b827303d601cc381870b22ba1c0412c918705920b1c1b286470f4501de00182b119d20ae467f822101e605445ff8cfd0cee21cc67280770592189c314876919ea454c44c84ed19e101b60f7822102a22ffc00182b919fe0a4c06f80d100d2001467a806d09da33c402c802f0746180c6794003800605546794003800633dc03481a7093a22540704155800633dc0348cfd034e001c07084a10c0633fa07ac31119d9000e0348221057a05445ff81a719fa001c20b80e102aa33cc3018cff01ea12b4253822919f633d417e81b114e61e147f180030f0e1c3415042c9852a0b22188c37703723382110c22119d50a8620689828443088467e425380d6038401384008443151c00381a70c0a181c67f8cf3055e47820f0c02f07460eac6788cf50822106a0a8c98103c233fc5ec815083c333f4003806503c233dc08081a70442127407080f3057a001415c82b50576339c6748cef072a21fc67283b50ea6094c17e822f8606302a0a9c153031508860f08cf719e6040467e800700ca069c303860319ce33fc15c916883c3054467e81e119c2181c18241e199fa318467e8cf919da181411d8cff084e33920dac53119e503d667f84a719ea12b467d8a65073e021c03180f5090a07dc6748295035e44520aacceb0cf603cc25584a319fe33d40aa81ef03ee33948238ce882ab128c67a84a919f612ac67f80f3000a08a40d88c57082e05520d8c1b903760c820aac05d010e0a6c2428c1b216e41bc01883a32161054e19b8372824b0bf40a940bf8bbe17fa05ac15d0a5e14ec188406d834e01a47f88ce90e161c0438187a100ba001c07091db05720adc6758cff19de03cc33b84930b3a30e41b682a080c32ffc0b180b5017e0304030806919ce01b46778c2905fa4412036c0b5017e01a495c8ce680c322540d38061055e47d2030cbff19d6003424281a701c20494673806119de05540368b8505fa)) (q (ReplayFast.packedGroup 6 0x1b848bc89e684b70c1412d855f0aae05541ae835903a21c0409b866f0a8e05b44a247018e0245cc4834701a50a1c2a182c25b0aae157c0aa8359060a1c0409b928503a21c2e8bc895a8e031c041b08f1503a22542380c1d1128a241c0b691b88c3713342e743058abe0d742ae855702aa0d64182854b930e279a182c30511961c044d24305a2f21b84942813521c2231212dc5570abe05541ae835904b626bc4dd8b811185096e2ab825b25122464564813122e5096e2ab855f166e2cac370917882ab0d741ac8271060a0554349825b0a96267c46182df05fe0bda2a5c6930316152c6b1870c8a972cb4384892684b705541ac86931b12059c1ae818b04b6152c09886510a8e19ba2a5c54b0cde04d42a389e884b72efc12d454b91ae151c460425b86ba0c141ac81550d26152c2ae8d8904b616840c5871f0c361b1492b46e18dc204c49e7461b828a0e2c19a93351bc2186c370c94f026e235230dc25b0c35152e2a581548d27155c2a54633826219420aac6930e160c141ae8d630e4214142c48591060a0d641ae82710c660d9c37086950e4e27ec0aa89648e4f07546b9472196822f0c4dd470d8e42428a385c70d06ba0d64182818b0dce0d641ae8167060a09c4385472386ce1b8434a93ac8e1718cc16f870a8c6718cc57a47218dc645ca38fca0d160242845e5470d86ba0d640c58d6313791c2e38589bb0a8e26a2385c2f7026224942a389128dcf28345f781d516ad1a4e1ae8359031626f20a7c14f12e9026607380988c67428c0ea89a8831716d43de86c103150c161ae83590d7a0c142da87bd03171bbc0c58632860b1af41ae835925fe1b547ef86930dce0b7c44b82f7026a3d5c46688c3060a0ccc45f46e7a2e61b9c4d789df03b62322373c1310dce2462349c70b120e1a4c564470b8cde349a384c1311a1a1f22380c2df24891b9e0ea89468dcb3a747498e290f5631022c9c3c31ba5062e36285050b6a4f743de86ef0b260e141c38587094e096c1d9926f0c62062c7238029209217a48bd866c8d9b04dc461469383b607444d3466f8cde268c09a88c08cdf04dc09889068cd314142da87bd0d82096c2a7464d8dde18ce0df82988c3737840af8e528c271af49dc85508843108459e89f703a225822dcc96312460754469459f803e4a3a2cec9ad03b627122cdd26f0b0d16661db8dd28b2714142da87bd0d821bbc92481bf0e9915d692b853504b60b522b1c7fb1005109e7ea84268a9716842e645498cb64f722a3c367237114ee5a48be303b625aa276c5bd2095042e0d4810a85470ecc334412185460482265c40b0ac502560d980948013040c00444c583ea4d8a25cc49b1de512a60ca8f8a894710bc39e44978d824f4a246c0811a2106f627e93b4832306f40c8448b81fa1662244c4952219052e02f814a890f06cc8ca44778b762782237c59b0e3111163f782448887015486d44278282051402b8efc884b160c85644218842074c0ed89b688432344490441b87163f6a1fdc6bd0b6a1ef46c284b524ad0fe61f083270bf21a942f1852707c6475a1fbc4c10cfa47bc2e343b58c9219f21d6c5b91a5d0eae2b2852281430284223414d829a27221d0c6490c9e2fe21c9cbfd0c862fea1bbc3f919210dce2db935286db024c1404369823e0bc21b2c29106b2413a1a9c5df1e1a055a07bc64901ed0afe28f82be812302443af8d02868f4f841d643398aa204542a5432380ae147c8618146864308ac344431986c21bca188c5b50a0a372a187d207120501de03b86a5265d0c1635b836b05ba1b8417b85951c7a492c9d64303864a18fa085c16502150bfe0988135135d0b2e1ec8600858f37d46ee8d93184a3d3c6e142bf80ae447c1f7409181221d7c71a82791c850ac6014802d23622ed41f742a580a612e2150c6930d990a668b886ee84eb0d8c1b88b1284bf03cc1ca83390ea5097624d845681e30a8c0784259854212243c0416b810e05aa117c2512049088e2fc91590bc22962110c117031907de32d81e28007000c30d86190c2a2fd20f7c5a726a50786016826704da0ad422141b78bce01da0dac35304ad06c63a4805922b1069e32d86ec833f0b449e641798cbe1cd20aac13105ed054e09a813113c9054609a813113b900360068d4b1a5609cc69f414f8262282a092ce591bce058464c4105838243a207bc6110cf903d627e93be81c71a7c6da40c185ba49443a440bd84be18fa03bc4510c7d01c623d848100db03f4052406188ee11ba007c19f0fe60dac1b88900801b00347c082771e09003613c82751dfd002e0df81a480130abc8a2400588ea3b8400d929e80071d2c3098611172900060008ce7187e0014675400199da000414e8ce9054633bc1528cff0006031c41f8cf7052e0034670815117fe058c06080bd01c600246728037235a1c2438687470f2633f420b800b18523d1c67d8ce30b8a132c84983690989002e000800d19c205445ff81630006038c0048ce5235a1c0c89080bd024900260008297046e33aa002c001053233bc14a8ce9052e339c45d871a800300040a8800b000604140028cf500120552002c00d19c2054424984910009002e0008003020633dc0048cf309163062004c00d19c205442448497092a33dc002c06119fd00060068ce102a22ffc0b180010016339c0048005010a020c6748ce303ee) (q (ReplayFast.packedGroup 6 0x393a009c727003a004c0a3801f251e42e403380650aae393a393c06700ca307485c40d59e3e489406b80d525020e4404c928100d601a400f882f111a0dac7a287268e7b094439ac5db0c591c9e03480671e95026604c87270d5a1b4c4c3886881331c9c429873510ca019427080988e4f214c2ac87c510ae1c9c4378de923c6217239ac853240e1cd239cc6430cf91cd630b88688e674a8c3528dca8e4f214c9038d6310d10d5635583552709132e2658cd7113a4152391cb8722aa28da38fc6390c7e0ad49c244cb8f66132c662470d8d82093c2a8470b870e4ef2382c5d50bf519ee33a867b1fa11c0604080871a3115fe2bf84a527051bfe84685268def0dc456846cda5821d5a244c083091119be355850b8a1a142c0174651807606648104633897e1a043208a150b22486a254c0bd094e1d7201ac4a90e0a00d20d4c1ab03524d9a311cdd706ad184e0df83510e99174e06480dd09e11666231862a8b270084644412b825642922a2c20922c1124e282854e891f054c09b88d282930524000448ba0ea19dc7e54035806a03b40b2806e8073102401c43a1810a0a5489b4393820613c203ac3a1072500e63b3803900e910ee04280811a71100e26d838f8d1e11fc07d83048187030c5239242860b11fc0b9847a8557129c38a425b8d86169437741558b22425a053d3bf0d4a37c2022c35d008a261c053815504b60aaa17fc65b0dd50aae6b989fa84b701144c38155014e0aac54f4155814e096c0ea8154858f4aa4475415582aa096c1ae92ff014e481c0ed88c9118a13dc37e89ed076e38ec467425fa39a231a0aac0a704b605541ae825f04b60aae0ea80a684b70554022835d06b24bfc053825b13d62ebc9038b750b260aac5e6425ba5fe096c4d381d11215096e12d89df119a45e212dd0a103a2251a053c987008a0d741ac80a7159626cc5a092ff21422c8a053c15506ba261c12d8b3713624bfc59082c71662164c05342c784b605541ae8987166e4bfc59089b10557166471d41bd85a6084c3a481bd0d11096e4c382c705560d745e1825a85570d744c382c70556096e12d89ba858f0d748f186cd22f10ade1e1924e837b0d741098e3b0d1e291c0de42ab83a64bfc48c428f925a076c5ba428d928a076c5d74287936227ac12fc1db1195096e97f89ae849f1b041d184ed080107965d6912d2275075e3078ae6839b066c0ca8d2083970bfc48c40e981d23d9a0dec48b06c9056e2d6815a831f0aec1c740c3818617e20b4cf570ca204c44f44151825245ca096c159024d04ae9bd92d68187328c10b8600814f481c583409980d610d442940458b8605541ae835904e2096c15b8045037a3c0418081410252041c08a8117014e38cc02f85d30e1a4264215848b0b223b6c6258d1d010e058c07680330f5a06ac39591270e221d1404c81e50e46242421d82e10ded029e1ae825b0556011418085d3213a0c042e9848b1e0206f40a0811509fa184c45586c5066a460a022c2ab04b605541ae835904e2051439985ad0b52063c06180670a8a04ac6d28e090106018c2e9824f014e0a1c147828d091606a47088dcf1b723774700848f073e0a540f5804501e605a437f412b86b20d740c7866f02a205b4769806306b20d74337815102da1ffc0c781450ba6093c0538287051e0a3407e80e105263b6c7598ea91d2203cc02081eb025a072c095816a825b018c09b812d123207340b5415182a204dc4a240c386b205541ae87330b5a063c0a282b70db20aac12d80c307160e3c15682fd05260aec2e9824f014e097c6d28d931bba388c70880830352043c07984932299030e39985ad0b520aac12d85d306b205541ae818f028a093c04480a7050e0a3c14680fd058e038414980c3057218f412f8da51bea364c7118db91c22373c02f81eb03ad097e0ca8e331db63acc775815f259d030e12f81951c663b1475480c31d35097e6d28df51b72373c12f8ddc858f0514032806924ca0b1a15bc25b0b9a0aac12d815506ba0d642d685ab031e174c15b82df060a25740b68403060205143198da48807122c31182f6860b07440988b3902da36940a284fd0a4206f42158141022a4db215bc3590b560aac56a81d1122901ce20180728557096c0aa835d06b21c2c36c87330b220aac1b0838b056e437c86e89a8856f096c399835d06b2055438586d905560e2c2c8830523320adc78090dd0e010ade12d87330b5a0d741ac81550e161b6415585d3071e0adc15d82ad01ae03441c586c505fa342c0a28f5509fa14840de934f0856122c0a086ab052204546a885f7083a43743448cd9139a280c30f8a0a860b096c39985ad06ba0d640aa870b0db20aac2e9838f05760ab41c58d0b060a1c9c27e8521037a3c041db90990916050431e8291268226dc10185f720e226d2155c35902aa0d7439985ad04b61c2c18285d30e3e13f429081bd1e0210ac0948f5f0282008c08a811922e6267c1558ca702c63992155c39506d6322c4c691f50d8a0aac198471f9ac61c7a399c25b0b991c9e4d889af05fe45e238fcfdf0e011c2e38f870b231226aa38fd18913e51c2e16f85cd0b561c2c4f48f0102520bda386c4fd213e1482385cf5722f10c1646083052312235a182c8c3060a17342c88d9521ba22fa182c8c311aa448c8cc425b82aa0d742af8557060a096c6b1870193e2) (ReplayFast.packedGroup 6 0x13dc0b889ad05be05b419f92b50af105c627b8171059e05b473681d515050b3e3b9898e82e31e249028a8482ab268409b92050ecd028621984e30d7605540b884c706be39f4009920309b616c4167868d0cb60284330443389c605c41ae876b0e4610cc2a284f70ee61dd69548a108ee70b7c915472396161c8c3b6d2a915091c8e16f836307ae1c8a3b5cadf15b613dc2eb87370ecf4aa452f475d960e2dd40ea89c289c7138c022875900b6151451d4759930e2e2a137c26f209e0acc3764753939a1d2e0ea8b828bbb261c5be44e395ca016c56f44338a8a28ca195c535065505c60b8843316ce2b645b58b0509c62704289c35d14620824741846289c705b47368463a55229fa219c1710866138c940874b08c60ccc54092ef1259118e37e85ed22c110ce0b884e308c6144c5bb8b7b160e28cc104867f24ce19042198b788a27144c5c486b11471144e27b85130bba2884358c2091e51177640d84f723aa237a289cb0b146e1de433f82df086e190486983610e464acc1de446386ba118c85089c288c713dc289816d09ee118c2bc451386ba475446244e395b613dc2898135120505c60b884e316d510ce84185f10492175431d43c9808a28ea0b8c75f02e22dec81b8b7c82e3000c0b842e5961e187458841718ebe3ca402d817122f105be104816e82e30824219816f86ba28ea0aac17102de05545ad8ad716b20f245b084f705ca4aa453e42e585ca48f21e4cb0310ea1aec32d81a7142a071c06c82b305420f245ae81db12510f2600984c70bba42fa150c2b31ec61d749ba415582e205bc0aa8b6716d60f5c5b68b05087a24ac15085ab03b62da2150c3c9142905560b8816f02aa0f5c1508775140a13d49548b790bb21ac42df875321a60e2415686888ea72de4320862d04a2011451946b1960e1aec6c2829903863fdc14742a18eea2b6a0aacb7709ee0f5c5c385db0542055450a42a1887a2e6a06cd10901b23ae20b8c1710541191e0228a2e85432d9402d8b5e84ab3afc12a868682e305c45bb8b6716fa3044150417182e21dd4271c05b16e10f2632090fe876710f487f42c58026196c3438ebf237a1dcc31c8f030d3e069a0b8c17102de2dac5c58b0b09ee0b145c3843d09c61ac42ed91c110c50b1632d88831d7e1a1c15e825527862a1212ac0130d86160478186ea82e32b7c56d877515b105be0b78b5b16b213dc8ea892882df1d640b78b671822145c09a892c82df1d641d987530ece1dac3ba8b6f160a1dd443b887b087a43fc68486410c8e09545cf8a1502de05c42c8857709f63eb45b487a70c660f2416286f907411dae3ac83b316da36cc37e475987661d623b3cae115be2b6456d8ae3087a0f143b393b68ea71db41d9875316ce2db421e876a86330c6419f476ba48e2dba3a9c3b30ea51d9e87f867508d51d4e3ac875300b62e523accb77170e2e243abc43d248d118e2c88d8506c246e21d9c3b30eba1a942318b5b15ae2c0c5af8b630c2218e431f8641049219fc517835d228e26fa231c757076613d43ac8b6716de2dac0228a31160a18447d892e108c61de23acc74b0ea61d2c3ba8b7a8eaf000c3b380030eb21d5a3aec6a1270615fc8424759876613d4502875e8e971dac5bb43b38e9610dc3ae86bb2052115c1d986ab05b61d645ad8b6316b22d7c27b86110eee28bc58187798cfe4b942bb477796be175c5ad8b5909ee0d744df869d026e49623acd02908ae0ecc3bb875916de2dac3088045146218ec320867f16091d663bc875916ed1de63ba876a8eef40a422b802d0c6a434c02287608ebb1d743b6cb6516c640dc5af475d8eba000c3ab87750ebd1d2e3a580450eda2d8c5178b030eee2d7a3b6c0450eba1db43ba8b6f14622c143bbc611232e19fa3bac3c50df91db65b5876b89ee4754498474b8e961d9435d90d322a2199c02282668ecb000c3b287678d9e2d923b2c0030ebe1d5c1e2924e8ebf000c3678b8a8ebb2ddc5b3875996f630447d847578d9e2dc23a9c3c51f611d36821903b0ae63b323a5c2b3008a099c7b181fd0ef51d1e00985df08a218fc13287470a160f948ac474788a2177c31f834f265d027604e847e815b02b49208051017d1d069d380fb05b11ab65b893171715167e0ea892e864b004c1924433a7ae2dc216ac5a50dd503de1e28b0481b317948e440d78d82031e16a939b24ad02662da8d8480d716942e640678d764d4c14c401f9ede159435085228027261c009401d8ada115a009c01d0026007c2ab859e803f007c033888921722e0443c40698b42495a033d0b9003e4aa460a882f25de21e2032d1750611007600980990ac215743a087e2802742ac06c8987003e026406b80c700ce019444487e3115a004c0ed8881003a0b645a88c8a802701940358013003e222421a84af00d210cc1208203066a03dc459801d0e9503de07b916111724a0c4234433857a0b4c45986110d0503664c3809901b2031c035806700ca1d1c219843507b212bc35684ef0e9a1d4c83292d70b5638bc45c88210c924af23a9c7470d5a0194035843508660f6406380d91fbe13ba3a6cfdf11651ab63a38987003a1ab43a5c8810132076c3f146ad8d5a1b4a3a3c987215646ca3a0c1db11011c9e1b1933d210d035660b81a4803b138494d4013802603544c387e28027004c7bc928c8027004c03380650ab2)))) (q (q (ReplayFast.packedGroup 6 0x147440144ed8d8213b23d9c00317191c062f087b28a03020c38043d18a020f42078c03701e105ae031816a84b3103412c42b180320ac21fcc04b07f119a69ef866890eb410c82f840919b921ce80b8cab08124032437c3c3078224ea434c4f108f919ee1609184891719ec245428b85163cb2432c55d231114962ac852490bb0f7430041c5838a070c37748578b7e47f201ac573006921560c3858c883f153c20f855490a748a42fc4851a77a19840f1437386e616d414c484f87064ef2423c4f7212d169e2d3875c83f70dcc282932703f51a2e269868a88870f84221459b8d3e166a421c19f045120fe2d687828d7f1afc6498caf082232fa41bd35f1932103c7f4482fa64e20221f5d35507d51f8e2fb87e28b371a942d2859b05a91e8e3d180e090531ebc347453f8a7e0cc2410c2470626090240fc2d721e9206e2da9256902b14242a64581870a198c2c044439cc6180409e84428a07483430085010a0620265e38215005d200e08d93908ff7032c06f84ee8fab1f54221c327000e17e4352869f08850aa62ef934084d309a41548e0a8fe71b2c2fc47ef8cba1c522a6c6c50a991f8e28c86aa831f06fc0c747e1a43a00823eac0070c0217ec3e7c3e70d951f2600387c5805e1b2c3d9c3d30bf115e630083d30af104ae2f0812a8f5f137c26780e08f5b066424347aba19a4cc237fc6c3070e1bfa3d1c75d0f191e864bf84db24a6100a3cec6410b01095632d82548f371c2c24b85c18eba038426f868e89cb17048b3849f0d0d0dce282837289a7134c27280e08f270e14070437b86f60df407042a588f60a9423f4447a3b203ec223478fa766148a3c6c4e70d1d110e22185268f1701648ce4789886e32223c0c4ff0f011e1e21e92d08f0b056494c4781932e48e23bec9b513ea076c467439b876e407213ac9ef1e01062e1b8839a82df09d4588818b04ea2a2c5c5816f1d050c062ab830084eb423c0018d631519075e0eb8a6b03ae09d456341d783ae0d8c3078a8c8ef74544136470985ce07140e08acd0661036632d80d9034d0a8635d819f0e121a3a001c00325fe0a823bcc4ff261d1cb68b08ae485430a8439689368e13137c3844777876e04a4292472d8542016c498459f8b3e245a195c1d116210a86150832b0e5a074c584472d83a20a822cec6c10e590a86195859d00060a841ae84fd0eee4c3c510477786ba4c3c0ed8a348ee71bac271868685432c2c0ed8b7e81b30a8406c476ba7421bb23b3c4630a451d962de80e08ebf006413346ff8b621bba379d397277a43a22a4d09521fa1bca1dec29900161bba1c0c1c30aa90cae9368002847f08fc07f824282e304dc4be400380060caa050c0fb0155000e0508003255229ac977891680070ef40b88003070216d42a4850527a90e06001835b0dfe07541c046ff96ea479c8bc401380261bfa337c0130cdd142e009850a8d9b004c36644438026110a061c01301850fe600983f88ebb004c549430380260c0a158c013056105e600981788ea7004c8944723802644ca384c01310291b2e0098ca28d67004c3c5469b80263b42054c01301511a4600993c68cd3004c9c3466180261982323c013275518ce009933e899b004c266461d80264d3a30dc013174515e60098bb48aeb004c921451380264772287c0131f6d13d60098e4c89c7004c78144dd802642a2070c01301c1134600984d0805f004c017446380264232219c35b138d0ef698c80a0867f16ac73e40a181420cfc49b928911890cfe0508b810e1227320b8c17106572c14050892b03a227020b8c171067e2c2405089ad03a6245a0b8c0a102e21aec001838103a204dc90288ef05ce0dfc94a90dd06660caa1c0d2fd11890cfe7ef817085cb179496142cf878a24a20b8c2cf02e22c3c81b8b1082e302840b882e50ea50c660ea89cc85cb0284172928913950b9681b82cf961602844e3817103aa2dfa0b8c0030b564a540b88b0b16220b947f38a6a82e3004c0b880031e2a0e0c1c085ab1f5a0b3c445861a859f004c3208003252a0b3c18c88870c350c6630e867f1fce0d6450842cf8026220c30d41718142000c2d59295059e2c2c58882e502e10b3e4c3818b939a074449b415583a224c2050c35b0005019e8358a3a8007055400180a10a0a16d495480668007028418880a10006062c28286c10b6a435c9a983f3059d0c462da86c10aea19a2167d24d053107be18c938e835f004c36186ef070e13720c5c01323ee169428286c103de13720aac18b0141000e0018155014216d4188927327ba065e3d4866c82ab05545b792fd1269055605085b500064c640cb815500060b3c98c8d8506c20cfc581885116120f14319921b0a22145c3d380f3035e1a6c287849121f20cf219fc0a102aa000c1678d8506c241ac3238d8506c20f1428884f50d364b5419f42cf80062c2c98c8b7f03b624c2001c15501421d7c3b28003162216d42198a8b0d861bac377864106c20ef48dc824902ce01dc2c582cf172110ce736831982ce1ef2001c0a10b6a055421980a10eca1d7c4e98a890d86000c34a850506221ef42c38b8f02ce10dc87f86410631000e00186ca886740dc3af42cf886e43fa0b8c6cb0d221acc90c8a7c82db261c5ca415595b24bf448140a189c602845b585131382118c90281311255028627192a909c610cc05081550eba) (ReplayFast.packedGroup 6 0xa0c1d4939c96a307c410c4b41840617ca59ec8e704a2244a587c0cb01920e224dbc1c3136d050e00a802302852c2620b840b194102a634280a8915b005c4564b0381963f12580c2ad21a52bee9e888e695ef00a400b8218925324a445849f991624d9441149c585761a220cbc197142926fe4e289bf13f10cb6362832c825b0bac0964aef8aae03d23d1c6c30dfe131c2c087a2899b462426686ae95c72ba451f938f17512b861db8adb840602fa56bc64f0db91e7616f825122aa18b41b0879c95ab45643a482a9079e2022455cbc70bbe2b5445547cf8a0a1f3a3e2cbc70ae21f12455cbc70e920aa49b9872322b11f3e2ef88aa8aef13dc37e85c70aee0edc87543f587ea4d821dac4c1076904fe3e7813e876b18641da4ad585ce2b462fc85fb00b21b321a6c21926460d3248ec91d11cd2b3e0bc86869597281c09b8bc49593291409b898a923b24744894ac784124bea0a4c001029209e46e3432f8a5e0cba55ec98b0262239a55ac61114b50cb6175832c87a33d541e84a9f8bae18542f84a9380a201b2455c4510e3d21e64558beb10f22e52542c055043104b6284812c94e7141c01744cd8dfe1b0c2664a6581b603743384a61814639a20a5c39d0295296666690e8947301f408090e4946f34c43058d66946b405c3058f529467082413d44278aae109a517c437049218fa213c5a1084d289e022835e941b0e1c3ae493f812610f46b845f1841217c2437c93f12920efc49842cf90de0b3a3a3d3df0e8d2056015881481c7038c873481b8d82206a213c4271cfd12a605e84a908ad28169f092769003138440049ff8b021c2c07040b3a7be02fc2ef83e701651fbe2ef863f0fde3b7a095c12b0bf527de00a875c827f1a9409f85268a9b13f41ea854d13eb0f9c1ea82108f1f13f4709878f1eaa15340a040b387aa02ca4f9c65b1dbd27be0e080e0807b07a401e446f837211ba4f6cedf1bca099c06f871493d7132c218800293d31b2c33749e7804a009c2f449e58d86036c1c3876a93c30e1c3c944cd8b9213341c286ee93bb256c21e894293a72c7c5a7843d166d199e8578cd08ccb199c33280e093a309444e5d155247618b2145c0510515220e8a8826e8027220c00949c7820613aa15bc61f056d270e2829248911f1b040cf888e83f307e4153462f8c5e0902497c0c500f91ab649786ac901f203c5fb488f8cb6223c0d349bf898212f44e849bd8c7e18e4333910a9373185400649b78a6a0a62443d28720c10a9e11482a7110d26d61b18a1e935b12c44d649b3a12a43f437649af87121daa2f2c63b0c7a179422b49ada2c61bba4d5c1c10ddd23f6489836311f9269e2dd9352911f3f0437548899112223a027ca59009e01b4052847b019a43224d2c5910db90a7614f829d1ea111560a48daa864b05e431d417b804e023c062817b060a13641f741e1864a07840174303805e1154181495f83b6257a4d1c6490cfd036632d80d90dd5268632d91bd092e215c3ae8ebe933f196c7d640d790ca035a4afc1d11309233e4c387218e42233a48ec25112e11f6696386de8f8f257c3e387d88e43247439081db13f526365c88b65087a2df216cc10305b126064f38b2b03a2253a232c1631ccd05861f992350c710246048816108c9225650181d116910cae19589cc899f133c44a8c2690e74ea4344434b930221ca026c04d069611fa3efc9870fbd260e87d82390f1926064c08c9f081e40224c0c415080e3282167c92b059e24c2317c04d085618bc03e42d9a74e0b624bfd39b0a6a1c4a4bec1d112d50be617c8fd292c7141c7ac4961a05a40642078cac911b2f144468aec889f18143018f4c83c30784227495f95ee2d0c1b18ab487eb0fd420b92a1198524f66559027081a405a497c92f127a2f022a1c54312834cdc1b3836b14c124f61df83c3174d24be1e083c3173924a64118251109522ae84088aa923b074c0e88b4091a317b432848cf930e23544b281d51249114e06d80c905b1113e227863e863f114c18f48c79efe2fda434cc9d02c6397a12cc089011e03140698868806700cc12c47b1a0da1ec47d348bb8ae6333a267c16502c6365a1f6c68f0d12137c26782bb06ea0fb407048b98e5e4ac420488b39a2a3674000446987e649ec6f2446788ce11a46fe48ad80560fba455cb9516ca12fc5c1489582be30ea447c935125212fc4974889911e258c25e893c8d7f1afc444488f897613044a042b5856a099a3d8c62920f91afe3d8888e89971afc2654837906e225244ecfff1fde18a47c4489b87c213a2245c48b20fa3f3c33c9072912b32747fe840d1fd9223e3278b96911b0944522487989762eaa34bc07510f117be28886970bdd22267398b928a071d7434744f387ba140a108c6cb0167187493040138166012c1f0932b14b201440098211014a033407e845f09e5151e2a3819522e50dce88d8372910f0ae4376421781660f84108821700250dce360837281ef0f0407b488387c239ba223c44709b922060e98a2690ff0744384487da15a00820e5ce8d0395123e0598df1027f04fc09e86ca82a7123c0a9894c90f7288c594822f159121e6142900490ef16ac2e847658b7e1d92401c4d30d1d1e463c883568efb0f8430047099372076c4fc46518efa257c7158b3a89db13b4824437d86fa1c22075c0eb0ca10ac601282b08a3b)) (q (ReplayFast.packedGroup 6 0x177c0198f0d09b64f7c73e807705a617e42b8868705ae0f4c38b8133159e13d41a981c1071e0d7c31a836880ef476401940599286360c46a40338bbe4f7c03b835b013a0af40748de5017a197434280ad0e9217e4101823900b21d7425b883f0b5a172c0a2855d1e5e05841cc883702e2000410e8de70066378a074c09d00ee4f7c0748d89030e0c7c3ae40e9a71213545ae409d80ee177c73c809d0f1a4e242ef93df1b12061c1a78324813b027403b8fdf0bbe18fc131868f0bf210ac5af409d80ee177c9ef82e72582159c25488aa80ef177c2fc85df0bf601dc4cf85df013a168434985050b4502762ef87ef1c5e0ea203bc5df0e9247b42fc880105061fba028c5531dbd00861ad80e906b2008422880770e8e2d441ed8947132e09f2010c021036e0ec4074835902f2251c2128449086e05ec15d8a9b0b6e1e0491c805100b2120c26f8303013a0d5c16d816905ed0c0e1bd8e70857707c46e441b780420d640bc817b01d2251c1018403071e06dc27f899700e21e041a683b7098a191c9ae86bd130e384c0948a4f20e2481455d427d836e36c423d402181d20d640bc89470042164c1c781b789b236c4549848082f305e491192a50f8905e61ac80e9041e3724282870101d208541e5861b0f8a06242c683570892071c3ae89c50b8103a61ac80e90e8e17ec30085710d4a1a9c34f85e31b920f2c4f48189254a16341ab84491132071c28140e9951201dc074409d9852138c344407788a209f403b81b70c7a0c0c0c3865f02f21ebc04e40e986b203a41ad82bb033e11dc1c787af02f700548e9817a857703a41ac835b0806083415d82d705a20c143d7818724290aee1ac8a8906b603a4201820d239e1a2434782bb089a1ebc15c824122ca18bc240444d830e2a5c42a42bb89be13d415d858b030e1eba0a4c0fb1ef903a6544808f0892113401085830b6e03a400c814906d116de010808f0d460d5c0a4c1c70eba24d434440e9a57e00841d8844d0892023c54483590ce611841ad86ab0c3600c454d89c90f42136423a84730dce16dc97f85c10eba051414980e902e249a44dc85ae81d300040a480e911a105a60b492d1129523466ef8dad11a2375254dc5bb033e1702373c583086e16843de89870dce4b445274a8986b22a242288dc904c207fc0fe808d00420ec454d85bb0f5e31d43434a9b9512114422489c906b22a2422880211b92098404685b70f5d2a261a792148b47161c2fc8edd08e6168c6e589c88f4b49fc3d281a4927b24f45849011081e3292520c37f05ce188a4efc75d0541266e35285f70a4d251e016801b04311f66324899a88cb1194655473d8e7a0114520473d96462a245708a9b128e2bac1b18397128e2bac15e82c117721a2432087d907ae1cf45db47d9977a2b8454d836b0d6e1f643944947928e0d6c0e889de95c34aa4544c98717750c861c682b906410b562d282d505761bba509ce3902c631524f6c08d000e22c444891c5113e0cec022843d12523e824e0cf7120f2182c82a49959ee6181c82b41e783ce00ba49ac4ad0dd24df2497c6352129117e2b6845e85570aac4f6459f8b3e2312464c68702664a0425689c8823705140a0811b0a4121ce2ab8144894f045425347158ada1c52417c94703aa23223cec6bb142a3f043764709a12a21ca285c50b268e00ba0b8c171125604c44e045b98e1216e2391d2370a151bc628a8ae11c7d19be1a9938a8cd3484483545a78bf617543ce430383120c0a299c62d0d320bda286c99d026e2a8a264c6a50d4e049a253c51f2721115628c83ee812302440a4c14908a9124e00c939288bb45645a843a596b217ea0b6c16d245a0ccc49a8a8925de48149828b6e85130054497418597322c441b38ae4823b023c08e9045030a117422b80cd01ba2b3a0c2c11d0d1e0e9414481850cd21324822808f105e0b4c1af83a50512061433484c9208a023c9528808874b04742fd926f0d0d0a2624985fb208a023c14483a48927411435285df243a1622049c9950126284a1d2c5890a1a2022144c5b705110da630d835685131294047875c830b0474047868f0d0e129c93785f90bf61c5402c81850b06173a0c2c5a70b12083c285411d811e126c4ed85df22b21d242998715074a047427084e7051211043898753030a202208ec9db22b21d2402c83a509361c542ef808f0c8e023c24d89db22b21c541d2811d092645643a480590bbe19bc30d83688cdf083c337436983e60da2249c6f113b64564214811d0a66126c24987148aa70a0c344411d8de2276c8ac87490a66083c20e86a10852126c38a87230b1204742a946f193b6177c8ac874909361c5402c83a5011e191c4ed85df22b21d2424d8715051213fc29987130de21af4275810302022c0c5afc33508891bc635590af02461c8a299d1590e92016404783a50bbe19a4378813302ae2d7c299935d0d3638bc1af4b5f8936456438a85df0de20a2473f89890e911bc637885df011e110426946f1893645642db87148cd31bc4909865b094a456434386890e2a16ec33446f1a08a116490e84a70de121fe43f85f90bc2177c94f843090ff456493c47098e12074c43f8b3e936f1aec29a89b71b0909ae1ad826a87b707c426c8b5f16a20f6c028848296bf136478685df04d12d7632e868696b749ec1b7868696b30d6c1d4c1f104ce) (q (ReplayFast.packedGroup 6 0xa460388619061d0a0e13f890f120e01c495488eb05ba225c460830f078641c4104835d11b509fe13f890d00e21854187427f80e24aa406088ea84df125c4ff4071930e244a027c02107a2004c1f08113009e49c4038411b823614a2127c27f0506093c03292db008a237a127c24f018224ca127c27f0f960aa415d8939049e05b40198691037a190446f85db238e240c1ad859e849f190c13f92a911de4a5c13f82a9057624e495486bb049e09bc46f8a47054d09be13782a8849f0aa412788df04df1c1415491c7120609bc1ad86010efa23141db8dd3125509be13f89171fbe19cc44492bc849f09bc48b867304fe0aec49c86bb0552189c71d8a47049e0a4416687fd0ed50a46120927f06ca0be2137c27f05520aec49c86bb122e189c15e82c10482237c93f8a4705220d6413742bb855217ac36c806716e6245a154c003127209fc48b82a902da4c6c14142a9800624e448b82a904fe4aa407287b511dd0aa6032827f11be08247418283a55223ba13fc987126d044e08987e084fb0e9c22a422ba7be2b5210bc04b042d087601183ec84270f742a6406782aa019403392a9043a084c13e83b704560f844c389cd1ba62dc213ec35b00cd08ae1ad83b7130e0d645cc8a3b139a2d945c892c9086e26346e98b71191216445f9421380ca05542fc92a90bc6084c0ab860104060bec094899b02e1084e300821d050a1afc2f0869f2552019c1738213042a09f413f90071f56001c115832d005d09fe11b822d1fa6001c4c3802f17321ad43c286de84fb05b44c3826396220b0451d421d80ce0aa49ef85df05ce4b0440485fa80cf4aa40334185a6d61d22033c21d02da019c4c38b911732191457286b508962c42033c987043a05b45888185265a019a10ed2a902ae06f41af415580ca05540b6821d131e00cc54181d514d508761ad8a5f043a2a1c1ae827f142108763a4820306b6458452f415580ca0554131821d04fa0d741ad8a11150e297c13fc2df03ae455213ec8330e92085410783270ab618ca10ec06502aa29fc10e82f7026a23ba10ec2df06b6297a0aaca8d106220b44c7815514fa0b8c13e8749150e191410e8a7f026e225c6e9853305c21a6434a83b7078e0eec2cc862b1e321b7471d86f90d0210e40dd8a1105860e8210eca8d04c609f43a48a870c8a055453e87871502087434a9306843b1d245438a8d0bb6087213ec98f04060bec09888ee84c7261c5454155931e397453f8e6313121df2032c06515be10cc0aa8b0a80cb1d643b687b312620dc435b82df00c90146028874881ab040406a425b84fe28bc964421d8dba16443c4862a836f08241609190835f4f841724187830e261c9038af4832b10041278dbe830f061c0ca873d25f6242a0c3c187040618041db81950e7a4bac4854195a5fe261c57a418795ba2bcc0c38af50c421b3a0c3caf32552298c96d8a1d06ba289a0bdcbfd06ce2d4a0bccc43080e311206bc6150c322802035ca1b136a28b2034c0d70d5e1bfc8fb86c305aa1344266859b04b601ac197806882d328dc6c040d78b4a035a0b1c13113f5044e010887c81d303a41ad92a711d503a695388be8143177c4424033814200cc08940d5885643ec3004033a08a00ca052c6010bf217844044033814a00cc90e929f0b9d034607680f3190d02f69548320815b057c61940a19fbe0282055c40f082a40ba050c0d1130e02f405680a1014a00cc4ed80ab000e03a41ad815706ba06bc2e6870902f205a47c3891d192e03540b183231cae18042fc811500aa1b2a0b4c35d0292035419186010bf20154352869f0bc21b2c5ad8fc281ab30749cd80d5034a0724125860082c3103c6fd40e9930e03a401980a5030e0522074c0a50066276c4c380bd014203a43c181450dc23082074c033014a02840568987095e02ac4ed80e902ca058c195840f0f0605147088e050a72363a074c93712e2250c4ad841525e102ae0b080a50066276c07480bd199e05a42738987037a02ac6b8805902ca3854439906c82d3261c056815702d20cd40b187e70f4503a60b080bd130e02b401981b701d20d6c1ae81570e120cd464189290f4503a605e80a1036e00cc0528987029205ec0ca80e9184d06560948195099e416462641b7806602944c3814902c2058c0b4818782f607444e9417b940e27c421e89d882f31e8c19a4169930e02b4050803306b60d740ab8709066a4a443d18315125239220b0c0bd014a00cc4ed8987015a028464e8ff5029221a40b290031bd60c8c07481150c02055c936901e829327744b840e98f060512068c0a10b9d02f605680a11306180421585ce815b1744050c03301424b2c8f684ad055e16ac33840a1817a2f1c0198fdf0b5a16a42d58157037a3724050868f09ce02b40688815031a0c0c51340d19fbe0284344868f09ce16a42d680ad1ef60382056c5ab0066028403b8688814300cc0528fdf0b56055c0de85a90b5a116c3ae80a1015902f6052803308b61724343868f095a0b4c05e85ad0b561d740ab8089015902f62e48687095a1a3c05280330aca232411b89c9044a16c44fb40a589b60294357877f1cfa480c0198446814b3f7c05284d702ad029626d8033017a05240228571014902f626d8e7d006611fc25289c8815b261c0038823101a22c4448893f113d02762f085fe80ef034406986708067) (ReplayFast.packedGroup 6 0x20c040808503fe160c0e08257032204147c68a592492340c08b86270c6200048698d4106c21d440af8731224e1e643a2865903be41ac383881283ff02040428d850f5206fc1c481f1866634d20d3c35d058e06840438083010a3a941ae81a70ec207fc0fe874f1d323b6c04180870fee489a0d3c35d058e1aec0418087010a434c1668ea51d8626cc15a8c13034e07c43a08e8f1d5e0e5440b820920c62182166c35d03420b1e35d80870102021469d850113660b1c6c290d304ae304c38f42c78102021c0428d3b0a020b1c7a3422b84562282163c3331a9d0aee43388b706ce2112130c6771dc908ce041808510ce22dc1a088448457020c04380851ade15f46b5884c844f41748a190e88443343c69186051a41084e04086050c0e35a431a843a840308041ad88488403020c042870682b719f498685c6825b1d2c588410b92fe206a01acfa51b9a3a9c63f80351f35034e2b9810a814b03b438e407b8282012e0ac86c500f64524052804b028a008c2798fdf0a12056c20f85ab083a005c01482bb0b2204a41db8045130e140c0698bf5263a0bea069cfb1118d029603d898721ba1c82048c35915f501ee02585590289012e0a2851f0f1d00ee03d86c3092e1c2c01d875d032a1a2475f804b0bf2180405286a702b2034c194404b807609bc24b870b0eba1a3c07e81010d12190475f8bc72552012c0228dc9025a0b9c1bf929506b62b443f585b50baa17dc1109059130e0804048822b147d08061198942825b00ec24b870b0eba3afc5e3826f0d1e03f40228dc90096276c08086890c8201ec95486c321ae080411389f504260bac9a083230fc61754096898702ce2b8c1158091046725c48f5895a8457295c8f58a4c844f080403d849700761c2c3ae8ebf00961a3c4ed90d704de03f402292a91c62430c1af870d25764a2a100c49700761c2c3ae8ebf00961a3c4ed90d704de03f4022815913ea0d7c9c8928a81a724d4429404b807616043cd403b81a6012c03d92a9000e15ac01d40d3a552080203dd20700f60cec069836127be261c425804513f1034e03d8227085a481c03d8227238a0cec06980c5011e023404586d905fa13bc1158987114e227c42588b511220b7c21e84bf05ee3e6c76c860d0f5a406a115d3df130e22c2113c07b046601ec9038201a7be023c4c389ec80f7080403d86008403080403d8c008403481c101820106b6261c37082fa8403422c061c0c322c24bec48940c3a2c22bb203dc2cd07be0f3c03d82010bc6191c061420187be0f3c30e86c30aea05642848331083e089c3b240c38052098406186c307be0f3c30e85e30d5601ec11582011b7a14fc2a4426180520f7c1e7861d00f60b1c115826113ca188a130c6c304c21daa166c07b058e08ac36180cb0ed50b1e40f885080f70f7c1e7861d06fe01ec9a086cd0402030c11590fc80f70e141b0920707ba0f7c1ec86c30d4a1b2c2ef85f702b2261c20f85910b6a1d9403d8821057a0e5c5958b37169e211c58f42c38e922bea15dc3ff229229cc2a842af8196466a154d173014d0a769ed8131026a264a148c5050e7509fe308861502d907ee6238ed9081a3b3a0f6c66101c21bb4156868c83330abc580411b89fa0ce2087c10f117a23740ea88e4821f257c440897a81d720bc48c4095a2c2061a03bc1a3068900ee80182fd01160234044808f1dd23e9c6bc803b1d0e0c5c18a8f75205607b404a8e2103320c6c24386270f621b6403b4095a00600ec743808d1f4e0c5c18a829d01164d2c81580891af23ba417e80eb0eaa064c04a82371f9d03ae7ba8f350a823da201dc0891af202347d3808b1dd2008c80182fd2256043c3959141222e00ec71080eb062640ac9a58f31053e3da40c991b71e6903ae0458ee922561cc4880808d1f4e42447ba403b85fa022c774912b0e561c44087808f20da02246bc808d1f4e400c0cc803b01d62064839934b06263dd428d839f073a416c84e9040814f01c435e805180a223041548291030d014605380e9122a1ad4154818700a224242ca86dc80a3014448280e9122a1ad40fd835d11b61ac448685050f9e243c56b859125b2161a053c051120a190407489150c9e243c05382a9030e171c257811b15222442053c2a9030e03a448a85910b2a1ccc4844051823624440748915014e1904327890f04fe093c0288cdb1219029e07489150d6a269405380710ab6241c2b0824f239a242428284610236244415d83f319b6155448686d5023a411476e90c10bbe4ab215dc0a700e2156c4838561049e473417989088237029c154818701d224540388561076a093a053d0ab00e1004e1f08013014e015408d42a99fbe01c2074c0e9030e4c6403840e981d22304148c1d5120103a603880e9121e0f5c488827f049e130402288db03f64224480427fa40e01c2074c2911212189c0c980710f8609fc903824f0552244434892ff120e13dc8e689050e02432c93d86fd0aee03a41db85911d2e1fca154c071240e093c0fd84c10e7109fe13f890c852301c435d920705070fec36a427f86ba236c0fd9266840b40a422c41fb83f64bfc03841fb80e20b1c03886bd0506243413f890f120e1f0417e82dd0522244490381bd11b60bdc44b8139025e23047418203040a17ec30085e1076e03a45ad86fd0d7213e44848e6b06e607ec30289a51229))))) (q (q (q (ReplayFast.packedGroup 6 0x2661ad8071010a013c0a48971167a218a027c07112e2239c04c896b009e0d6c05382df22c245541b3820311fa169c4bc404f80e2020c4ba809912d6235472e894f009e398c09482a8813301c44b888e70bb2082404c835b11aa45b417d85f3129e04a41cd409991ce1514053408380e225c4041896b008a239c57d82c1036e41fc05d88d48107020c04c809f05520d64041409f86ba04a410b86e0813301c44b880850292491a041c07112e2020c59e90248107239c16080831286026417d82810336028204cc07112e2080c165824f0c86024630c867e810701c44b880850eae256a038c0991286020c038809f12ea02443a4820306b2239c160836d014102464ba896b012230c2050c35b11a9027e041807106b2021404c809f11ce250c4b58afb19b6264417d8937076e0f140948525129d027e47389430bbe1d242fc8203076e1fbc12d8b5911a9020e0c2808322c102660228099014e027c04c8185014d02661ad8099129e0d6447380a1262225aa04cc8d5013225ac8b680b6813304dc3784085813225e4034808500e2446c3904085810a25ac04c8979015e054405c40af815e45ca05cc06912ca39bc1db83dd07c2093c4a190d7097610dc23540af8dc202bc4b880b906ba239a061c36124360e542c8930b0d0102e604c81ef12f102be042818512d5021604284ff261e011447340858bd602bc1ad8085018502be4a788d50dc245b405b82a88133026403880af12ea02e44b580df11aa06dc05b40df813202ee1ad807081730264038835b11aa1c842138e5d129d02be04c8071015e00cc1ad8720815f026403880af016f0d6447340af92d60264038820905f60d6c10486e109fe4be204cc0450131027e57d91608133239c1b382df22aa25c48b082030585021e0198720810b0d7457d4083808a2bea02ac1450a3e01540a083dd102a0cd2040c033007501fe8228112800b261c00280830101001603f800503aa07443eb407f9fbe01fa002c005010a1fd4954807e810b001402287f11d06021c0428203041220143a485fb1c8a201a041d2ff00fd0206002808301021fe43b8885880ff21ac002880b03a21f92002c2011fbe0012023c1350e7900161ad8047000a0ccc04180870102353c0d08eba808f001403f8083010e02041c5804701322134413836b013d026603f8005008e0e2c04180870102026441d8363013f3b0c0d08d54813301fc0238083010a0d02023c083107a026443840058106011c9548005107a02668b5882a800b00142c880470132061c0ed87c081331ad49a2404780fe22a443881db0fd900160408085000a011c04c81a11a79026600281a1000a011c04c86bd00fe0204042809f1a6e0e2c0df866b1a6a12d42a78e470ac20fca04fc0b7013e02ba05bc36b06e220f2057c82b06ce209a04fc081010a07c204cc07f010202140d0809f015e34dc0f88098815f020404281f10715027e4268871010202146a0818f1a6e0d8c0f8883a808f00141ae8047044e161435e877a81331b6c438884d06c620ea023c07f000a44e41ae892f0e9e18dc023809f0d0e02640578741016e15845f0848b057502de1f98f76815f0d7403f892f008e027c3438005227202046ac8d7f1aea0aec33a8d7c813f011c31b835d125e0014040809f1afe02e40408d7f00fe44e46ac835d05760b646a486771af9011e1ae8005008e02bc05b80bb01be01fc04c817d0466192411540df8cd618dc49780df25463e347ac40df8cd618dc3fd86bd06a902ee1ae892f010202e6344849b125e1d3c9d18103005a144c0be825d09b24f8c0b486050c0634b205bc35d125e1a1c05780470c6e0d7400280b72746114c0fe866b1eb102de1ae807f013244e42e280811a8e355c36d82bb10e20b0441240af83420012023c005034202041ae807f0132011c49780811af6158404083f304263602023c92f0e9e34cc04f85c51ee500161ae8005125e0d74002804704d609b406f802d227d011e002807f06ba020c0408637008e347c776809f1dc61a1c3a08eb50cf208ca04fc637097202bc220875e808f00141ae874f01060204023809f2746006411080af88ea3b8204fc09f0d1212e204fc08301020882023c0050c6e01fc1ae80830102011c68d8ee70d0e08cc3a082611d61011e03f809e800b020c0428eab091a01fc1ae8083010a001404c85c51d4e11d4770824b23564ec402381b11d163a846cc8ead188217b40b287dc800b12340418085000a3a9c04fc5c50133020c042885f11520d040c3407f86ba020c04286bb034e40a405780991b0a28543d482a3013e3aac03f8a05227e123404180850cb612e43a08ea71d3a171442f881d0582228a03fc38700fd027e31a89b280ff01fc07082fd010602142468e9f01f203ec18a83130dc9026605c90d3015e0d740d380b7091a40a435d807f01324ef405d809f20264f84856409f8cca06bc04f84568177021404183331d3d02e6057835d034e02dc24690290d7601fc0e380b90b6a414480590ad013e1e4c9f040b9834e0d7405786e9016e1234814807f010602142da863b0bca179c05181e10346132429a8ea8816f40a435d808301021d3c4d9863521a6071c9ba850f0afe027c6878d230a7a182c68b40af834e1aec1ae80af136618d450a90d3036a4dd2057c1a7034240a436c835d032602bc05d80b70172) (ReplayFast.packedGroup 6 0x22e903808b00b71a2434790ab255202f42fc86a5037a180410180330da2156c2aa939b0b12024c26f80b506b647444db8375018e0d2c12792fb00b5031e00792fb0a8502d65498222812717e48ac86a5255202f485586d10aaa4e6c2c480330ab61a2434781bd0c02128458192e9049619c414c910706b602d402d81e1006606f40ed803b119a2a3c049800080b7021402d40b5849e22e4075825f1195022e855868f08522f1c0de8033017a022c9ef85df0e9206c49b986d10d3600ac380896325d202d48c5408ba1562f1c05e86d10d1e10a41db92a90d1212840de808b052608a441a86710f1617dc6c28077013e462c2aa83fd0a3a07c40fb91e50f72374c3e840bd848a02f4123408ba1561a3c21492a9178e1a2425081bd0066022c5818229106a19c4222878b0bee1aec6c2807707fa027c8c5408ba1561a3c21492a90d12128435e80c70116033c0f88a64811742ac34786bd037a46ac95486890116441c9cd815d0a5e069408f821d0d561fac513408b8d1e0f8435e857107a606f48d58bc70aaa1a94284851d0bf620243e4928b01161ffc05284cf1c1a369c71284891b2d07fe4ca86050c063d72041c083038213720fec6890ee61bb20d3c59d13860d448e1410b8b764a4207bc44f1469030e06192a900f303dc5958079160a016c594861902161aec7ef83f70e79042e02d8b29165a192407b8b2b00f22c1430c8fdf034d03de02d8a6f00f22c1459486191fcd01e64c392071655016e02d89871656481c03c405b80b6030e4c38b2a80b72cb435a805b0186039432086dc8187016c9548a6f1d06080c59686b51446082456b8b250e922c9a02dd2a9165a016c39e85910b2a2c8490386bd018d016e019805b1fbe2caa02dc05b164901e69548a6f07ae246459380c3164a06f401981f700f1030e1eb8b27160a18549338045144501e64c3873d00f206bc39e808511c24b6c4a4803b0d76076c4a6893b11c212fc16080c3072d01e603c920503960d6c43d4079930e2cac58a8a2300f22c941049071240e03da03cc9871656246442d86910c821aec9e98627240e01e2062c35b014d00ee01d9207018a1a443318bc704521aec9e98e31032a07bc3ae81c30d1e040494b8240818b481c9408015018a042c11241f78d764f4c9408571240e07c40118007051226b40a384ce83e3481c35d87c5032a14244ef81ef8b7e0e049de4079a55601e40f08b1506862c820f0c13523c62c5c28b41df8e7a29bc0ed88f280ff06d4040898700ee01fc56085db130e2b0450d8aa30d82037c534835b25a6267203fc1df00fe0edc94b860083bf01dc4c38091148901fe36093d31ba6145c040898700fe0dcc0ef86fd1499077e0da8081130e1b0428b8dd327a601fc1ad837303a61bf45ed407f80ee06d44c38acb1592176c06f86fd135227c403f807883a70b742ed923d01be13dc57841c3a7a603843308689055a1bb20cfc1c106ad0626975873c80f300cc360803b0a0a47142ce837327ba470c33181bf0c260e244cc818913d2038410a875d00f2074a03bc1b500ee125c95590d7036a00cc4c3807725fe125c955824d033e0314003888b113e22c4453889109d610f425d9068813b0f5404e419f8d8200cc01d819f064e4bfc0e182d70d1e04045af41c3892e21443b280e10386204437541d38bf6178c410883481f70a2c07d91770c01042e11b934281eb103c2038cb680ef0f840da80330076125c80e80f51a8a042c83d847b0902137c03b41b58bbe17e465a90450cb627cc2ef93df00661b040fb803b10ae47cc159838907ca099434d409181222cac39e81af83b60162048c9811f5a190478a8361165621945b881af0cb602445e441af965609c40d78bc100664c220d7cbc50bb20d6c446862c834f487c39e419b8406458417d8aed06b61b82002c0051f2103c600280f0832300143a1418f800a1bd2008c0050021061600290f682fb307402c41698dee2d520a8ca2525c62922089c6bb0da6156c2af8112829308dc36a4117822e074c0e88b2e822f246c0ea895282271b6405b4105837e07046c240b989d64d3475140b7816e1cf44a281db164102de05780b7020a0f5c05c4105809e185492e40bb815e4c6405d40b7820a013c05b8bb107864bac4ac4105820a02dc089828d263202ba089c2b7009d041605b8105166a013c30f8b21144a0f0c94e4105816e013c59083c31ba60d744d840b78ab6498c057404f815e02dc4c3804f17ba05b496f80bb97a22cd40ed8958809f02bc4c3804f0006481c5eb889f033e02ec55692db01f3011452640bb84de1c2c16b8802809f00cc027828f160d013e9038b370176013a06fc2df13a102ee01981db17a502e65e78b3303b6255a05bc045015e02dc05c8987166e29343348bd306b607544f840b9816e02ec30b80b9149a4c0c5eb40b9930e02e45788b3705be21745d982f7026a013a05cc203130e29345788b37058241fc05c8bda817702dc2ee40b9841e177c8ac89bd07b20aaa05bd207160e24b40ed8fdf16e902be057898717bd02be4ae8fdf1672076c5ea4087a466021a050d25b203d027e8b1811f26b1026629c8fe8810f1174325408583b61cf2041c49f13dd01c65fb806917c50166492804f808a020c4ba807112e2021402789430292026446a805908da12bc04388e712d62bec87f90d506d9)) (q (ReplayFast.packedGroup 6 0x1e406f86d900ce2f740698af101e62f5c1a9835d17b62934128864f0e6903ce03c80f301a61514578406780f20d74033835b17b629341178af080cf019c5eb874901a64dac57840f386ba2932033c61100f20d7403340f186ba01e206fc0f101be2f72078c0f9009e03c45eb861f0d6103c60798bd301e2013c03c835d088629345a28b3681e702bc93680f180b24bf45d940df815e01e41ad835d15e2293416f8b3701aa020497a8bd681ab02bc57882df149a013c556836322aa2f6c0da8a9f17ad034e1ad8078816b12f40014079816a261c03c8fdf00b102f61e18002816b261c05a80bc818f2aa40108aaa817b27c40e88b36816b3f7c03c409381e60612045c045144901e61438079165e07444a9408792aa1d244ab4079850e024c043808b05ba0754902889702524c0403c4093850e022c0498a70810f0a1c0458087166e423c5384087810e024e0ea8aa6810f423c043408b930e045c95489f0810f07545e940678d622932032c8cd0e7900b64d688a4803f30bc016840080070114043801f004205b40338065058217ac001808b02aa395404989cf06b64f0c5734065803e019c0018a3d010e00840b685eb0169007e0328003010e007c51e92a925b62a3200fc065003e019c0438775007f1ad42eb803f0f7648149bc8729021a195c32a815f0321007e0328067010e1ac410480bd1d064aa400f86410c9e180c3028689150e0af451982490c7618f434f83f30daa05241188ef0803f021c9548e8321da183c0638a83003e0bea063c1db049d007e09492a9003e0d6c14e40bd84fe1ac2033c0871442019c032820925523a0c5354067810e00840b68003162619242f586b50dbe1b742c8806705fa481474181d7040617ec3a485d5161a1cdc923835b086e15bc0e58c89160d000e04392a900063d940434003800629fc97e824e8007011405e8087000600840b6824f25de28c41609205278605c41ad8ad8817b030c977824e802307ac00840b59caa019a049c1d1049d022e9548087930e024c4e6808b010e2e448b082030169021e04989cd06ba28ec043822f02d902d605a8b990e92000a05ac093139a021c588816d06ba098c8c240939622074402c408b86b62b92043c093006601940458a3b0412021c4e682fb02620162049cb1117060c64043c35b010d022e1ac808787922b94138808701162a2c0b78093036a01dc5c886c103a62dc2049c0331706021c0498b7c81170bf4045854500c9022e2f5808a8127062c5cc4087810e0d6c0228a3b01260194104872c8127021c0228a3b02ae06d41ad8b910d822b942ed80de810f273404380330259022e0408066810f27340228a3b00ca45b43bc8b7080c7075450340618cb646f40fe405b8cb6136c8b7877f05ae07b2008c4c3002101062eb85db17e100ee0ff89c0806b1bbc25686ec80470e943374021806606f4010807707ae4aa401a92630a6a1aec9e98591240e16d401181f10082016c01d806103b629c453591cd14d901865478aa7108e2ac202dc0210d764f4c01992a9037a01dc93180350a6a481c01181f10076077a020c0210d764f4c01992a9037a01dc93180350a6a481c01181f1008200ec4794041a40e008412786bb27a600cc95481bd00ee498c01a85350b6a008c0f8803b11ea47344784023802a008c0038289028e133c8f287bf0ffe4812010c06100b615b49548bc7006a1b1c01985eb0ce6481c855855b0a6216cc020814d0a6a1c042b8802109be01f4513838b041a1acc0c9850b0eba1f142c184730d12041c0d486010572080c063834b049e11943cb862502ea445c3cf4061a40e00d40e381c101ba033c9548bc7037a00cc0998dc90082053453287010ae212bc1b7868906d2022c0438bc701b608a40e385910ab648b411b8601076e0184127800f01ee2582030c5c70311016e01a803309c9010601a814d026600cc27589c7273d00d602d81bd178e0b5c16892a9010e158435e922d046e12dc3a486010d4a1a9c2f08dc916b61554253939b016a0ee41ab8035034a289a01ac0930066016c16b82d1010e1af42b0855b245a12dc35282370bc22d6c2aa92a9016a0ee48e886a7037a2f1c3a48dc927360d5c2c48601094e0edc04591ab01f601840b989c90f8a064c2428107006a0fd412781d7195205946fb403580c602f4007854303ae1f1c0dd85c503b200d466592fb03d60a7c0fd8da3008205aa05ec93d049e06242e28ca502ca4e32049c03300b60b5c16880870d7a158491684b70d4a08dc2f08b5b0aaa4aa405a83b90d4e06f45e387491b924e6c1ab85890c02129c118808b012646ac03089c9090a02f406a8ec1127a37bc65080d3201d035600781d70f8e36342e28165197d02f67b08cc320a63c9476a901507ea06cc078409380b6021c2b0922d096e1a9c0de8bc7046e1d246e492a90d7a1a942f08b5b0aaa4e6c16882d7016a180425381a5012502d67518d85135a008c1e6409387720d5c513408b847208f425940879d9208dc36b405b8d1e42ac02d842f01a9016e85592a9178e1a3c344805b185e108c12080870e024dc2043c2150d1e108c34484a1037a00cc581934307e6021c04d819526ad021e250808680b742ac954868f0d12022c822809300b64a7c32d80b480b742ac04580930d1e11cc02d40b580664d0c992811c81271a3c8e7842910fd) (q (ReplayFast.packedGroup 6 0x29843914195836e06520e0c019054d06de903806a832b0d741884181911e01ac35d8505110501ae03589a10025054e3848f9680d701140a9818100b60b7c03592f5025901ae0a9804500d219cc0ca806b035206bc35c82df021a45849e181dd03b6073c184908705924cec3b4419585be176c12886c113950606022807e82a701140ae815300fe016a0b5c71b1d721a7c2f382a682a74b6c0a94117978e210a086d205025901a64cf9319002600cc02d88770006292c00980691f5a008c3208045067e0ecc10481fa81ef12ec00140d587061b040e140638302008a009c04503a606540e581c701ee075c00981b700b5004e07b81d7002607dc0ca81d30396071c160810d00c60db4101885c80c7004c0fb819503a6072c0e382c101aa000a009c1d300c6045c00981d703820d9c0b541c18396071c0e9906b0329004e086824b0382155c0c9810d0396071c0ca81d3036e004c02d424b83aa074a0e5c0f703ae074c0ca824b049e043401981cb00b5092e07b81d703a6092c127c1d50381092e2ab810c8397082417d8777214d0436086819500c6093c0eb811703a6151c125410d8396093c0eb810d1ba645b410183b704af180402d424f86ba03de0ca816b00c6074c08b836701ee0e5a0b5c35b02d5092e1ac816a80b7261c02d4095930e02520cdc987033501064c380408123261c0484163930e058a123c987157905f64c3817c848b261c2864059930e01620bdc98702f501ae4c3806a8467261c34b422f930e2ad2115c987263908a64c38ac8844f261c43c4225930e1ab2111c9870dc1053e4c3814e80eb261c03a4221930e1b8a10ec9871071085e4c3880c8427261c453420d930e21b2100c98715a507fe4c38b5283f7261c51f41f7930e2ea20f8c987163d07b64c38ba483d7261c4ec41e1930e27ea0efc987141507664c3898a83af261c50341d3930e2d3a0e5c9871789071e4c38bf88383261c5f341bb930e29ea0dac987154506ce4c38a448363261c52d41af930e29420d4c987145906564c38a568317261c52e4187930e208a0bcc98717d505d64c38ab282e7261c5ab4171930e2ff20b7c987158905b64c38bca82d7261c57e4161930e2ba20aec987143d05564c38afe82a7261c5344151930e2bb20a6c987109504b64c38a1a823f261c4dd411d930e26a208bc98717f5044e4c3899c821b261c5e28e3f140d018e4c38063169d042e30a800280c7261c0858a071486018c98f810c80c7261c0858a071582018c7308bc480c7261c936806317cd04364c38afd021a018e4c3810b00c504365f3926d130e042c50390a11789042e4c3804514ae2d3c1ad8afd05be0bd4104805b130e042c0d78be68217261c1ae803314ae19a45fc4109930e2b045618645158903ee2da802281f3481455740e193c2042c07040d98e26008a043c0870fc5034e1df800280e31eac95b405b9692016c4be8a0280b70d6c02d880f15f201c402d8bf70a8e280a02dc059112a034c29d86d900b501c616f839722c20cf4139835d14a9016e5fb85c300e21b04908835d16920cdc4578a5520d64d945fa8bf1098e016c06c40f7a45e458207ac72722c103ce3de802281a70d6c57c40b781e602dc20884051ace3c9c13c8fbc816f02dc069840b1ac209e478e40f381e603d42038fb31e3609e46af40f59f9a3ccc13c8d7681e735947dc82791e4103c626486ca81d31e2c120827d2471038e26780df082a05940b040df81be038c2b9817881c703d466140df9962101c65e40d786b60ef2069cf1704f2356a063cc430ae632c205dc0d7000502de7da840b1f5d02be9348153260616ba04ac18703b62b4a00dc019003617a2045c557200501e68c282732665019e3299238809f4584053402380ce013c48d8023012a022c2ad80c3026a278c8ac4067809e008c0458021166a019c03c8003165e186426087391665025685580228117013c598804f1236013c01192ff01862b1c045408787aa0f9c30e4079a40e008a027c08703b6013a028c6190005013e0578051004601e402780b70176034c0718095000502ee05b807900a209d40118bcd004239545e840b780ce013c02880b7154d025601180c70c32268a03cc079004602bc10480950ad24bcc0014095810e02bc104809525b6008c17d81350175025605782090046159436986a1075604a417d4079815e082403c835b0129034e0278aa88177437454c40af808a019c0a8405180a2021c05780bb01e2034a05dd3190045014601192ff004602bc027931900a1021e01180f1017602bc089804f11ea037c94b808681bf238c03c873f06b603a205dc0f111c601e405d820922c2031205dc0bb0046013c4aa88f500424c6c4ac40bb8176008c954803f11e902ee0278087252e23d205bc2dd06d602dc0ed894526f243141cb8d95052e165c084819080a3037c02880b78e7a4bbc4a94051815e037c01186bb016e01e40ed8955004202ec16093c306b6014206fc8f503b62a9a069c1db1491019e7ef8022809f4aa4011c987008a019c5d0802317ae293410482f505f61a6409485f3076e0f041e280030a4a2eca011c0f101a62bc402780af166e008c5ee86490f29013e526802317ba2cdc160806717421b6402780d5897a1864341402380f20d6c59b8af1004602bc04080d4804701e436c836722be2f6c2ef802280cf) (ReplayFast.packedGroup 6 0x2e61ee828907ce2f1c3b3855b07ba05dc066823b0e92032c1f0866d246608d4215803b80763c0411340ab9ff615cc75e40a9866a155c0514025815602a41db802501720f7402d8045132206ba05cc025015602a425783b700a202940bc83e1003607b40de81e108e206ba012c0ab0152009405c80a507c202dc0de80a5076e07c40d4801b095e11c408f40b9804a02ac1db83dd008a016c2eb81a9041217ca012c0ab004902de1ee889a815742742ad90dd26021af408d40a9876e02a427083dd240e016c4c88045045d02a67ef8557014a028c1ea83e7000e0cd45e3863300821d9a052c10b00b5028e215808b193601ec6ec8fea80071064001408f880a000a046c40b0005022620480028107103400140818826000a03fc417000501ee207800280ef10440014071880e000a036c415000501ae260800280d3187c00140618ada43a2011c5890045017e2c7802280af060c01140438a0a008a020c05700f500e636081ee806b00840cd402d8012065a00fc4ab003d001602f8004804f17ac167402583b6016200dc00902ad00660ec8643257900560ec81d50351002e96d81748013002400592a90012002c013805b008a006400d8581002a00943858828802b002400589a10026009c02d8045002a008c00c801b0b02336c1a180030c821c2c34540278012009a00dc00900160204004800b25520b4c004800b0032006a012c1fb0a8a058200dc4970e161d7200ac00900161b0c1d6801523a6006c06480270eba0092013c08100150096004800b002a474c00d80c90b0220a4022859d0012002c36180150f0200948e9801b019209541d685810dd2322422c9277063a0c3411f40258012005400586c323a607f200dc6c3075a1604070401980b6061c2a2814c802b00240058081002a002400586c300c216049ee870b238a167434287af09a6070c08092a91042016c020822516810056004800b0d860eb434791c5002a16ec3ae40158012002c36183ad0d1e47145069290801300540048d52802b1b0400c8009262a005435393d30d1e006c11e82390daa17ec03f884f01fd006e00d80090d1e0b5c00c835b0da6213c013401b80121a3c16b8019002a1aa40fc82ef05da0d6c00d86d5048600940be81c5004f070c038807e804b2a1403b87b68037002434782d7002a1a9c98a8019096e006c03f802c8037002434780150d4e12dc38b806906b600941db801a804b0054004868f0d4e12dc16b93d3262a27ac01286ef0706481c12940258a6227aa00dc651021e08240684015806a002438b802504d200649e9868f003600540138089011e01fc4f386d30daa1aac3fb847f047a27ac28c83f080370b5c3ae801b0706067a01ac0090e2e0094134931506b61a3c16b8071003603540418356804b00243478025262a0b5c016c76500371bac37783830cc1006600487170d860cec1bf9295006a0df4281400980120064361808106760dfc1738255252a2b341ad837d0b3a023200cc359001205ac1ad86c1262a0a9c1768019070626ac5664019854e00940fe8685003201b408b838d0e3601a426980390005002642780090d824c52004c01b06b2002200dcebf058a040c3a9400980d600243d7806906b61f6c269801b015202e4066804300420d6c120864b128e100401086bb15ee1b548db800300d200b452089ad021e194430a84cf25b622fa016c6bb0daa0084016404380421aec36a86d306b6010c01180a3048200b657b92a90059028e20083f3075e069a021c6bb0ada010a046c18d0e76048c867404380060904074894715ee46dc200818d1171006e035800909a6000c00980430206006c02d861518b247fa021c0090f5e01a4269804280d701a400487af09a60404021c661269a47f2004c06906b20d6c004806b0d761b4c21782888013023419d91bd000e023c034835b00860024038807f0d761b4c2ad87ff028637447138e150c52108203fc05b030e4b6c10e407180d20084035c213041a075410b4043802a0094120820304320084741821c8037008403f400b81be052403586bb004201a4903849700061b4c0a5801b0d521424283852b0de60bfc3758763227e2c3c02285490daa02dc004800b047649fc3d280398ca226e4087400b80d6008435d92070da626dc24b814b003614ac3758763161e0a6402280df05fe1424354850702921bcc89f80b7001201c403492e90a92033c001802302a6038c05380430016028c0f38038808719442a2810e8073481c00180430156029443a874d092a00e46418c3b191a313414a884082a736c415882a701d102de35d86d5004201a405b82a507d1052e1a384008037011403586bb03de1b4c4db8555003607e4903800300421b541eb81530296066411e84cb00121e720a5c68f029609020a9d35d128e199c57b82f082970a241508f2a803701ac90380df0d7600849aa88ad07de0064178924907ae006a06fd2ff00d502de0018d53099608f411d927f0f4a02da068c65120e2108205bc0b7021d02ae20780de8087034402180df082a02ac81985731d8d010e43a874d1c1a3ef40a98e77209a3b5c2488043052a052a0a3d35507dd01c680f8071028e0704120414980d6223c0a490d70d762814102414980d6052435d8282829306540c0806b0d760eb44ea91cf09b24a043318149231e17041af8231134e)))) (q (q (ReplayFast.packedGroup 6 0x4e00c801306b600d40a84013808a004c00c81511ba6047201dc0c3003200d697580588033006401a81a906b2080401d8019006a0d740d4403580320edc01a835b0402018c8b04035803209c4061811f2142004c1004019876e00641ad805b06ba06cc0a880e9006a1802031c2030412095a00cc019008a00240b6854b0a8e004c0a8404b8096016e97e80588097024402281b2807708848b9403380d217ba011d173026a016200dc04500270d6c009401580ae008a009c00b0446002c00d8013119e00540198062802b077c00a81fe804b349c0614013801600ec00980910033088c6934013804a004c17d80670075004e01d80190ce6002c009802500ea3c8c02d82fb04060bdc34a853304ee0924139804b06c23c641cb8172809739c40b3819d0c02278c2a540258016088a00cc019004a04b40c58e550351009600c800b004a012c902816e804b002c00c8025010e022c00581b522da016a045c2451c9609143398749028a0cd414281091bd9021e0058e5504424812012c7cd0226395408f4019810e0064089817503aa06ea00cc00b01160b740438095023e078400c82c105ba1b041cb8e8325ea0d84101805b059601ac028815a8033021c16e809503c2047c0f584bf1d064bd400c8203004a016a04ac00b112e0242043cf1506c2021c096906b0375021e78a83610016021c835808b84524812043c00b01c6030a033c20304120382025c0d102d900ee00582290037349c0d9401583a20162005c01b00964bfc052804525fe00ec04e92ff00760cd497f800b001200ec467835b0129002e97f80670016006c02d804b09fa0d340fa81f3010e0edc80e849301161ac400a408b89fa0edc290800b0096022c7fe823b19ae1fdc044905481174bfc1ad84fd0a42407402c804b0076174c25183350fbe0e2c05440878016006c97f82030145019e00d800b09fa1b040334015836201ac0d7400b808a00ec97f8335010e4bfc00d8099002a016c025803b06b6022c780800b00d608ac8b08154811702ac01d92ff066a02cc00d8099002a016c0258129057e02dc045810e816f01ac1158f108167006c97f8099002a016c02583011e124074115812900d6043a055c099002a4bfc00d805b009600ec1db8301203a04a402280df00d6002a051c5f500b5026604c835b01464bfc46740a3a5fe00ec04ec3350115026601d92ff0139005601d92ff066a0054043c08b119d005627e801507c6021c0258099085628e204cc03b25fe0cd4025801b010e0114051805906b6016c04a926d0ba6026462a8a1302ca441c6d740a999220ddc0b291071bc1028e1ad809d80120cd404ac7df0835005697f801b010e0274022805b0076028c04a80148147012c9748b0309d2002401d839125fe0d6c19a87df1fb5027604392ff009600ec05483008133082407f400b801606ba00ac10f1e46005204ac0590172091a043d2ff0076025202acee520ee15cc834401ba5fe00ec19a801a803b308c70e807b1c0d006e97f8059009600747808e630036089c2748ffd00aa049464c807b01323fe202ac04b24fe4bfc02c801d1e02398c00d822709d2379c7fe803b02be39647fc939b0a6a14e475e81a501b23fec7f4814f02c6033c2b980710f4d00963a480128037012c97f801d1e02006a00ec04b25fe0074019801b8036233a00ed2ff003a2bbc46783f9003b009409e80550faa4bfc02580550602089c2748ffd25fe012c02a8301044e13a427e8521004a04f400e8129007608ec70b903f19ae0d6c04480d505e2415409f85370d550156012813d25fe0074025803b07aa147c1ad8055010e02dc19a80a2810f021c04ac3351ff9021e003880880ab4bfc025803b044e49b419a838b0fbe3f62012d2ff003a012c3ad809507aa147c02a85f7010e30340128ff9011a3fac2348232812b4bfc081408780aa022c27482271ff9007600e804b0c02147c095401d803a0d6c01d801d022a4e6c8fd910701b6124c0a083e7017e3a043c8401d822a00ec27e91d1008a027400e83e1091e02fc9cd9107096243c406e8c730901007604e8087008a045402592ff00764e6c88384b101ba20fc06c801d0156006c1af408780764bfc19a404b849a012a031cf2300b5012e27e85590a464bfc02d8045025200ec987810c808333242b98cd480771bec02082e90082012c7318f01022e025400d822709d2479427e852700b200ec443815913e900ee02084fd0a4e398c780801b044e13a429186c5008a49fc03e835b034a032c066808713ea4e1403187150166004c336803b113902560258f01119d012e04a813d0096040a04ac14106b60104094809506020f5406a8210812b025402c4117849a010637d804081ff03fc0d74095a2e60252087cf23035d040e18088ce8083040c020804500b613f4987812922e60572020c10306b6043c0208300821f0d6c4674103a602016c9889301008a3c040d7805901ff076c0d440e98a8a016a071d2ef00b103863a4805a815713a411380ab1fdd037e79181b081ab45cc0a64027804e21ba068c1370f99033e09881ea8193337445d8c4c815b01fc04680ac817304c496d811280770f740bb80cd04761d2411a80cb05120f9c21583e107aa2f1c05c802f246619b409e86330ab600ea05cc3dd02ee033491988930d3e0f9c1448bc708c602e428f90bb0aa1) (ReplayFast.packedGroup 6 0x59c9cd806d00361a9427685550b2203ec01b801700fa032c02685df135e05fc86c8080809b03ec2c890d90097002c93f804d0073002c009873d018616440ed88890b8d00de04880fa804f0d6c030401b80da01d400e86ab00c614ac06b8290801b00c402080830d521a9c2fe8027008a018c01b84370072164407d801b03c61f4c00681670af50036041927f012e004c03881a50176003445e897b03b6261200dc00b0062004c35486a7004e00e4020806324fe020c03a85fd1976069401985b90036194201cc01d0ec602742aa40378d5200dc07d805500bd00de020927f08fa020c35385fd006e0104353802700c6011435480390096001a031c00b003a4cc495b404b81061a9c2fe927f001604a4057801d034a0d6c8688060804f002c01880130082020c35385fd0d5249fc03a853100aa0fcc02f847d006e018c039804b004d00de005801300ea222401b804b83b601a402380f8808300c4025852d0a6213b43fb805507e6010402f40558ec601d400e83510c990146028810b0b720084328403781122c6405a8b3e800b001402a8886800b221c05684ce8007007c002800300ea192401b864f157e4cb43a491591432080c8b08a670006193c3248abf011a0d6c3ec408d876e177c12d8e3f152a0f845504005800a000c03a8649006e23ec55c808d24d62862046c00300ea192401b88fb1e4604d40058aa0806f1904072802100ea000c3278037156e419c50b810b0be100de3208005006e1a1c344809f057a02547bb86db072d001600186490c82001403a801f14f20084072868914ea283c04680950216082477a860b1e4d001600f80030c92190403a8a77000a29e203fc07511d9001604f8686800702ac05180930c921b643208003014a002c061800500fd000e05580a90c16181404982dd0d6a0c2400580c3000a144400580c3043e3a0c10580030a2d0016005801f017a030a001c111026a13e40c780050e0602c48d6801f000502ae01f809281530b7486280a301260b7432486b50db2190400f800b018602f403f80a5060d01fe072807f0a2d0296515835902d1028e96d8092813f12741f98401075e18e2049c09f0126247c00592ef0185027e04986490c9e00840608b4c8127024c16e86550d6a027c304821f26f21a747419205040e36540af81b902221c64002872b09f213ec392813b03aa11ba04fc2dd2189024e32786490c82024c04f8b4701ca28a204fc021169a4cb4515409385ba1ad4185864906d6195432b9379072e06ac0494035912600d204ec09f0069026611a8034812f08f401a4095846200d2046c2370069020e11d8034809710c4025407f826a237202ac055011a01fc60f4055984e020c706404b80960152016d1fd094200b2048c06d00c20d6c9bf408f8b7a12848fe408b826a009a044c06b01ee2c7203dc10b017a493a033c9bf01ee01ac4eb4059841e019a02ac07b00b2015203dccb3207e01ec818408786b6051a039c0c3017a034c58d406380c640f2009d31900250086010801280db0414009405d936e004a029c79d002500b60168012806f04cc0094031a4c6004a00ec6bb0025001e01a801d1bb638740038235047637046db8297003e49fc00086050c0e387c703805107e648d423381e4803f481c00940078026481c009801d1bb6308c077805d000e007c70e800b006a0ccc70c806d0a7214c46ff8d911c360e8c8d383e9087e06e46d8803100a61e2c2308c2f1b6e000470f82790536350a00ec013006a08c46e082371b6e07a411e8333003a1c0c89091190d7a007c01b8d91024237cc44391f91b4646e40df80a72642481c369835100df13b43fb4037803e14e470c401d803a00d411e80ed1845007601a82371b6e08f4611803700e601bc70c801d0a72221a003c0130d7a001c00f85390da5007e009801d0ac210d2003c013010e158400e80131b2200d41998ddb1c3a308c077805d0ac214c470d81b9000e3704116801f1b6e1d2470f829b0cee12640c2827104e61b246e6400780263874611856100da37fc1d18ddb000e086c1208809020e004c14b8e1d184615840368dff074636444438191090a1002043d0ab0025013602684828033004c00c802117ca259c00580698e7a02f40c440198016021c0c98bed0e7a01a404483b701a60d74529805117da2d0c160906b0cfe190c5f48adb0031022639e92eb12cd01a639e808717da2f9405e80690bea08241ae8a52810f27f400592d30103004c7ef803280f33f7c0094075a552004a038c8b30e5e01c40e68e5a802b16442ca801480cf0ac470b405b941213a202cc06d00e232fa025c04b00fe01dc0468cae8097012c65c808f1989015682a808919ad010602a805900b6018c03680411891018e81c85731d95016e03f8077018d016602c807f00ee32da02cccd500da40f202ac0c90e9a020402a404b8102020c81a403b91b2082447c4035a45a004a011c01300460fa2019c0c3010a03aa011c02109d1004e0058012803345847418018803702f401940138026006c5134013806a008c02280350096004c0b680c30cf606ca01ac35b00b6054200cc1ad05f609ec1408139053e039c04b83790ede1c3a009c0130032012c0b84019802607fc36c835b02aa05ec0aa82df06ba4ccc8b0933d0361004e01d8013008a006416f800922c200d40b680790365)) (q (ReplayFast.packedGroup 5 0x3c35b800c802f001c0008927002601fc00588dd0186398474188c304061d2449092310189004e0038017123e004c46e82091d0601fa00bc01700270d740094017802e004c00080070036031200ec07511fd006e8b080750076395407a88e8802f00040038977002e01d447d401792d200fc4914013800e004c03a8005026e01e490288ed03aa23da009c00711a6000446b88c31caa01d445f4007800e01e400581350186076c023400d80061b7a003c00b004a002c03c81db1a4e1cf2000c01f00010016005808080030004005800500da00c40098291000e03ec2c8816721b200ca003c0752736007402a806f0aa900060028001076e004c07986fd006d001600580010062004c03a801d000e03cc0e4808700b2005c00685bd0b7e14d400d835b085a1c0400287c52492049c2ef81a3135e117c157847e800b002c0188001000e072400d8075003a021c1ad800d0a6a14c402c86a705e217ec01a81190406069423c8005009d006e0058075003a0d6c1f5400d8016000400381c900ea00740438059001a005e28385090a3a4794017400d80ea0074018835b00ba1554000923523f9001e003806d00ea007407d80570531001e0368001000e009c005801d115a177c86840078002001c0368075003a005c1ad800d05324d542124017801601b400090c3004d00360d0847e800f002c03680750026007401182af08e60d74006835b012200a44568267013626ba000c01300ea007400085d3055e023c006800706b60a640298017012200ac868805b0c62109200bc00b0062004c03a801d0002174c003835b053214ac1ae800d011e13c407e81010726069402d911f08be45640fc80a10481001e00980010ba613a40068259000e005c00d8037017a19448ac802c8037002c0a28031002614d401980bd0ca2180410a80f10bf1005e00580130002174c0068075003a059c9cd80910522434427685550066164486c400d80ea007407d80f30ec60d2414c40078016004c37e80328003002c009800d008249fc00b801b034a00dc04c8083012e00e403280070002145c05e80771b8a36ec6ef80d3007900e6009800d008249fc00b801b034a00dc04180390092014481f4049817a180432840398026010493f8017001a006c0d2806b0b7100de00580328037002c00e92b700c613b47eb400d802e010493f80fb001a06940948049147245e401c400d801600c4009853101f6005c020927f028a01c4006804b0906002c0a28067000e022c37e400d801600c4009852b002e003429a8145024e010493f853100e2164414480830af2019c00385c700c9005e005800d0062010493f8075003a) (q (ReplayFast.packedGroup 3 0xe0008009000e000c5a5807903b60062001c0070022003403c8b3b00061ae4000800900ea43b436e85630b2a010c00a86508023002c03a800700222a7497e88f88023000403a800f0016002455280030d6a020436f835b1281003e00f807a801b000c3dd40078042000603c8075000e003c0008977001a004c47d80c106d6457c4b7400f801600040038013001a003c00b82710fd225442f5807511fe38ec99682dd076e25cc28a9025247a04e409784f900223a0a00bc01d11d2259c07a81d5014e0d6c46b400f801a0004003804500ea395446c88f720d60754007835b117d00360008007002e0d6403a892711da) (ReplayFast.packedGroup 1 0xb0002004400192db000e00141ae88e0800f002c06180790109000e0078001803e000c00880010012001c4b6800d123d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35447 : (runProg 6 (evenMask 217) (s35447,get4 s35447 0) p35447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h51 h54 h61 h64 h76 h84 h94 h96 h107 h115 h116
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35447 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4094,(R (R Z7763 u28 28) u44 44),(R u1 Z4 1)⟩,⟨Z859,Z5044,Z859,Z859⟩,⟨(R Z1814 u115 115),Z6714,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7148 u44 44),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4486,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5446,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6826,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7281 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4813 u76 76) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1355,Z5586,Z1355,Z1355⟩,⟨(R u121 Z2117 121),Z6903,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7513,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4927,Z632,Z632⟩,⟨Z1594,Z5689,Z1594,Z1594⟩,⟨Z2334,(R Z7036 u116 116),Z2334,Z2334⟩,⟨Z3642,(R Z7641 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4246,(R Z7785 u116 116),(R u65 Z27 65)⟩,⟨(R u51 Z935 51),(R Z5235 u96 96),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1848,Z6742,Z1848,Z1848⟩,⟨Z2680,(R (R Z7168 u44 44) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z289,Z4647,Z289,Z289⟩,⟨(R u7 Z1145 7),Z5470,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6849,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7335,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4834 u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5609 u96 96),Z1384,Z1384⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6930 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3388,Z7547,Z3388,Z3388⟩⟩,⟨⟨(R u94 Z686 94),Z4967,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1674 1),Z5730,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2428 107),Z7062,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3800,(R Z7676 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4374,(R (R Z7813 u44 44) u116 116),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5270,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1893,Z6767,Z1893,Z1893⟩,⟨Z2825,Z7221,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4737 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,Z5504,Z1197,Z1197⟩,⟨Z2047,(R Z6865 u44 44),Z2047,Z2047⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7363,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4856 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5636 u96 96),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2230 107),Z6981,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3469,Z7582,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),Z4992,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,Z5777,Z1724,Z1724⟩,⟨Z2451,Z7102,Z2451,Z2451⟩,⟨(R Z3995 u76 76),Z7718,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4447 u96 96),Z7831,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,Z5421,Z1060,Z1060⟩,⟨Z1924,(R Z6808 u28 28),Z1924,Z1924⟩,⟨Z2859,Z7258,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z333 71),(R Z4774 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5528,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2073,Z6884,Z2073,Z2073⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7387,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z548,(R Z4885 u76 76),Z548,Z548⟩,⟨Z1553,Z5659,Z1553,Z1553⟩,⟨(R u107 Z2276 107),(R Z7014 u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3524,Z7615,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z780 16),Z5015,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1755,Z5839,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z7128 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4038 u76 76),(R Z7743 u28 28),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4114,Z7769,(R u1 Z12 1)⟩,⟨(R u26 Z882 26),Z5053,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1822,Z6719,Z1822,Z1822⟩,⟨(R u51 Z2626 51),(R Z7154 u44 44),(R u51 Z2626 51),(R u51 Z2626 51)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1113 94),Z5451,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1984 7),Z6833,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7290 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4818 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5591 u96 96),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6910,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3355,(R Z7523 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z644,Z4933,Z644,Z644⟩,⟨(R Z1600 u96 96),Z5695,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7043 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3661,(R Z7647 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4316,(R Z7791 u44 44),(R u65 Z31 65)⟩,⟨(R Z969 u115 115),(R Z5241 u96 96),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1855,Z6748,Z1855,Z1855⟩,⟨Z2735,Z7176,Z2735,Z2735⟩⟩,⟨⟨Z296,Z4671,Z296,Z296⟩,⟨(R u71 Z1158 71),Z5482,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6853,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7339 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4838 u76 76),Z440,Z440⟩,⟨Z1389,(R Z5614 u96 96),Z1389,Z1389⟩,⟨(R (R Z2188 u110 110) u122 122),Z6953,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3422,Z7552,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4977,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1695 65),Z5748,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2432 107),Z7067,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3824,(R Z7691 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4415,(R Z7819 u44 44),(R u65 Z63 65)⟩,⟨Z1023,Z5285,Z1023,Z1023⟩,⟨Z1899,Z6774,Z1899,Z1899⟩,⟨(R u51 Z2830 51),(R Z7236 u116 116),(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4741 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),(R Z5511 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2054,Z6869,Z2054,Z2054⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7371,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4862 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u94 Z1476 94),(R Z5641 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2235 107),Z6989,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3489,(R (R Z7593 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨(R Z754 u80 80),Z4998,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1731,Z5786,Z1731,Z1731⟩,⟨Z2485,Z7111,Z2485,Z2485⟩,⟨(R Z4002 u76 76),Z7722,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4462 u96 96),(R Z7835 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5429,Z1072,Z1072⟩,⟨Z1937,Z6812,Z1937,Z1937⟩,⟨(R Z2872 u115 115),Z7265,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4783 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5540,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2077,Z6889,Z2077,Z2077⟩,⟨Z3257,(R (R Z7393 u44 44) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z602,(R Z4891 u76 76),Z602,Z602⟩,⟨Z1558,Z5665,Z1558,Z1558⟩,⟨Z2285,Z7021,Z2285,Z2285⟩,⟨Z3547,(R Z7619 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),Z5020,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5849,Z1759,Z1759⟩,⟨(R Z2556 u115 115),(R (R Z7133 u28 28) u44 44),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨(R Z4045 u76 76),(R Z7749 u28 28),(R Z4045 u76 76),(R Z4045 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4196,Z7777,(R u1 Z18 1)⟩,⟨Z897,Z5210,Z897,Z897⟩,⟨Z1830,Z6725,Z1830,Z1830⟩,⟨(R u51 Z2667 51),(R Z7159 u44 44),(R u51 Z2667 51),(R u51 Z2667 51)⟩⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨(R Z1125 u118 118),Z5458,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),(R Z6839 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z7316 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4823 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1370,(R Z5596 u96 96),Z1370,Z1370⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6920,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3373,(R (R Z7527 u28 28) u44 44),Z3373,Z3373⟩⟩,⟨⟨Z651,Z4955,Z651,Z651⟩,⟨(R Z1604 u96 96),Z5703,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2401,Z7048,Z2401,Z2401⟩,⟨Z3691,Z7661,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,Z4323,Z7798,Z35⟩,⟨(R u84 Z1001 84),Z5248,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1867 u116 116),Z6756,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2757,Z7182,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),Z4716,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5490,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2032,Z6857,Z2032,Z2032⟩,⟨(R u57 (R u51 Z3020 51) 57),Z7348,(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4843 u76 76),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1393,(R Z5626 u96 96),Z1393,Z1393⟩,⟨(R u107 Z2220 107),(R Z6969 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3428,Z7556,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4983 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5765,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2437,Z7087,Z2437,Z2437⟩,⟨Z3868,Z7706,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4421 u96 96),(R Z7823 u44 44),(R u65 Z67 65)⟩,⟨Z1032,Z5296,Z1032,Z1032⟩,⟨Z1905,Z6794,Z1905,Z1905⟩,⟨Z2839,Z7247,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),(R Z4747 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),(R Z5518 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2061,Z6873,Z2061,Z2061⟩,⟨Z3107,Z7378,Z3107,Z3107⟩⟩,⟨⟨(R Z515 u43 43),(R Z4867 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1485,(R Z5649 u96 96),Z1485,Z1485⟩,⟨(R u107 Z2239 107),(R (R Z6997 u28 28) u44 44),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3500,(R Z7601 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u16 Z770 16),Z5005,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1743,Z5820,Z1743,Z1743⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7116 u116 116),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨(R Z4012 u76 76),(R Z7729 u44 44),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4467 u96 96),Z7841,Z163⟩,⟨Z1076,(R Z5435 u96 96),Z1076,Z1076⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6816 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z2877 u115 115),Z7273,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4802 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),Z5564,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2081,Z6893,Z2081,Z2081⟩,⟨(R (R Z3261 u125 125) u128 128),Z7494,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z618,(R Z4899 u76 76),Z618,Z618⟩,⟨Z1566,Z5670,Z1566,Z1566⟩,⟨Z2308,(R Z7025 u116 116),Z2308,Z2308⟩,⟨Z3608,(R Z7625 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),Z5034,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5858,Z1763,Z1763⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7139,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4055,(R (R Z7755 u28 28) u44 44),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4204 u96 96),Z7781,(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z5219,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1842 u44 44) u164 164),Z6732,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩,⟨(R u51 Z2672 51),(R Z7163 u44 44),(R u51 Z2672 51),(R u51 Z2672 51)⟩⟩,⟨⟨Z270,Z4584,Z270,Z270⟩,⟨(R u7 Z1137 7),Z5465,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6843 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7326,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4828 u76 76) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5601 u96 96),Z1376,Z1376⟩,⟨Z2164,Z6926,Z2164,Z2164⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩,⟨⟨Z657,Z4962,Z657,Z657⟩,⟨Z1659,Z5707,Z1659,Z1659⟩,⟨Z2415,Z7056,Z2415,Z2415⟩,⟨Z3754,Z7672,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,Z7803,(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z5255,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1874,(R Z6760 u44 44),Z1874,Z1874⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7205 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4730,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,(R Z6861 u116 116),Z2038,Z2038⟩,⟨(R u57 (R u51 Z3033 51) 57),(R Z7355 u28 28),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4848 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1461,(R Z5631 u96 96),Z1461,Z1461⟩,⟨(R u107 Z2224 107),Z6975,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3445,Z7570,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R Z4988 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,Z5771,Z1713,Z1713⟩,⟨Z2441,(R Z7091 u44 44),Z2441,Z2441⟩,⟨(R Z3976 u76 76),Z7713,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4431 u96 96),(R Z7827 u44 44),(R u65 Z71 65)⟩,⟨Z1046,Z5309,Z1046,Z1046⟩,⟨Z1920,Z6800,Z1920,Z1920⟩,⟨Z2849,(R Z7252 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z329 71),(R Z4769 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u96 96),Z5522,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2068,(R (R Z6879 u44 44) u116 116),Z2068,Z2068⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z535 107),(R Z4880 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5653,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u107 Z2270 107),Z7006,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3517,(R Z7610 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u16 Z776 16),Z5010,(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1750,Z5827,Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z7122,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4024 u76 76),(R (R Z7737 u28 28) u44 44),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4474,(R Z7848 u116 116),(R u84 Z179 84)⟩,⟨Z1088,(R Z5440 u96 96),Z1088,Z1088⟩,⟨Z1963,Z6820,Z1963,Z1963⟩,⟨Z2888,Z7277,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),(R Z4807 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5575,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2091 57),(R Z6897 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,Z7503,Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z4903 u76 76),Z625,Z625⟩,⟨Z1579,Z5683,Z1579,Z1579⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7032 u44 44) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7631,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),Z5039,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u51 Z1771 51),Z5869,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7143 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R Z4071 u96 96),(R (R Z7759 u28 28) u44 44),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4096,(R (R (R Z7764 u28 28) u44 44) u116 116),(R u1 Z5 1)⟩,⟨Z864,Z5045,Z864,Z864⟩,⟨Z1818,Z6715,Z1818,Z1818⟩,⟨(R u51 Z2619 51),(R Z7150 u116 116),(R u51 Z2619 51),(R u51 Z2619 51)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4492,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5447,Z1103,Z1103⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6827 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7282,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4814 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R Z5587 u96 96),Z1358,Z1358⟩,⟨(R u121 Z2119 121),Z6905,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩,⟨⟨Z635,Z4929,Z635,Z635⟩,⟨Z1595,Z5691,Z1595,Z1595⟩,⟨Z2336,Z7037,Z2336,Z2336⟩,⟨Z3645,Z7642,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,Z7786,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z5237 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1849,Z6743,Z1849,Z1849⟩,⟨Z2683,(R Z7169 u44 44),Z2683,Z2683⟩⟩,⟨⟨Z291,Z4663,Z291,Z291⟩,⟨(R u7 Z1146 7),Z5471,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7336,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4835 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5610 u96 96),Z1385,Z1385⟩,⟨(R (R Z2185 u110 110) u122 122),Z6931,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3390,(R Z7548 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u94 Z695 94),Z4969,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1689 65),Z5734,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,Z7063,Z2429,Z2429⟩,⟨Z3818,Z7677,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4396,(R Z7815 u116 116),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5273,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1894,Z6771,Z1894,Z1894⟩,⟨(R u51 Z2826 51),Z7227,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4738 u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,Z5506,Z1198,Z1198⟩,⟨Z2048,Z6866,Z2048,Z2048⟩,⟨(R u121 Z3057 121),Z7364,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4857 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5637 u96 96),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2232 107),Z6983,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3470,Z7587,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),Z4994,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z5778,Z1726,Z1726⟩,⟨Z2454,(R Z7103 u44 44),Z2454,Z2454⟩,⟨(R Z3996 u76 76),(R Z7719 u44 44),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4456 u96 96),(R Z7832 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1064,Z5424,Z1064,Z1064⟩,⟨Z1925,Z6809,Z1925,Z1925⟩,⟨Z2860,Z7259,Z2860,Z2860⟩⟩,⟨⟨Z334,(R Z4776 u76 76),Z334,Z334⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5529,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2074,Z6885,Z2074,Z2074⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7389,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4886 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1554,Z5660,Z1554,Z1554⟩,⟨Z2279,Z7016,Z2279,Z2279⟩,⟨Z3525,(R Z7616 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u16 Z782 16),Z5017,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1756,Z5841,Z1756,Z1756⟩,⟨(R u121 Z2542 121),(R Z7130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4042 u76 76),(R (R Z7744 u28 28) u44 44),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4115,Z7770,(R u1 Z13 1)⟩,⟨(R u26 Z884 26),Z5054,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1824,Z6720,Z1824,Z1824⟩,⟨(R u51 Z2632 51),Z7155,(R u51 Z2632 51),(R u51 Z2632 51)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4508,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5452,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z6835 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7308,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4819 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5592 u96 96),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2126 121),Z6911,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7524 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z646,Z4935,Z646,Z646⟩,⟨(R Z1601 u96 96),Z5696,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7044,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3663,(R (R Z7648 u28 28) u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4319 u96 96),(R (R Z7792 u44 44) u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R Z5244 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,Z6751,Z1857,Z1857⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7178 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z297,Z4684,Z297,Z297⟩,⟨(R u71 Z1161 71),Z5485,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6854 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7340,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z441,(R Z4839 u76 76),Z441,Z441⟩,⟨Z1390,(R Z5615 u96 96),Z1390,Z1390⟩,⟨(R u107 Z2216 107),(R Z6957 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3424,(R Z7553 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4978,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1698 65),Z5750,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2433 107),Z7083,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3825,(R Z7696 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4416,Z7820,(R u65 Z64 65)⟩,⟨Z1025,Z5288,Z1025,Z1025⟩,⟨Z1900,(R Z6775 u44 44),Z1900,Z1900⟩,⟨(R u51 Z2831 51),Z7241,(R u51 Z2831 51),(R u51 Z2831 51)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4743 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),(R Z5514 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2055,(R Z6870 u44 44),Z2055,Z2055⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7372,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4864 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u94 Z1478 94),(R Z5642 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u107 Z2236 107),(R Z6990 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3491,(R (R Z7595 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u16 Z759 16),Z4999,(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1735,Z5788,Z1735,Z1735⟩,⟨(R (R Z2501 u110 110) u128 128),Z7112,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R Z4004 u76 76),(R Z7723 u44 44),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4463 u96 96),(R Z7837 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,(R Z5431 u96 96),Z1073,Z1073⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6813,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2873 u115 115),Z7266,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4799 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5544,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z6890,Z2078,Z2078⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7394 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z605,(R Z4892 u76 76),Z605,Z605⟩,⟨Z1560,Z5666,Z1560,Z1560⟩,⟨(R Z2294 u76 76),Z7022,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3548,Z7620,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),Z5029,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5850,Z1760,Z1760⟩,⟨Z2560,(R (R Z7135 u28 28) u116 116),Z2560,Z2560⟩,⟨(R Z4046 u76 76),(R (R Z7750 u28 28) u44 44),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4199,(R Z7778 u44 44),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),Z5215,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,(R Z6727 u44 44),Z1831,Z1831⟩,⟨(R u51 Z2668 51),Z7160,(R u51 Z2668 51),(R u51 Z2668 51)⟩⟩,⟨⟨Z267,Z4558,Z267,Z267⟩,⟨Z1129,Z5460,Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6840 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7320,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4824 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1372,(R Z5597 u96 96),Z1372,Z1372⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6923,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩,⟨⟨Z652,Z4956,Z652,Z652⟩,⟨Z1605,Z5704,Z1605,Z1605⟩,⟨Z2403,(R Z7049 u44 44),Z2403,Z2403⟩,⟨Z3696,Z7667,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4324,Z7800,(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5250,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1868 u116 116),Z6757,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2758,(R Z7184 u44 44),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z305 7),Z4722,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5492,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2033,Z6858,Z2033,Z2033⟩,⟨(R u57 Z3022 57),(R Z7349 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z453,(R Z4845 u76 76),Z453,Z453⟩,⟨(R u84 Z1429 84),(R Z5628 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2221 107),Z6970,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3430,(R Z7559 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4984 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2438 107),Z7088,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3895 u76 76),Z7707,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4422 u96 96),Z7824,(R u65 Z68 65)⟩,⟨Z1038,Z5297,Z1038,Z1038⟩,⟨Z1911,Z6795,Z1911,Z1911⟩,⟨Z2840,(R Z7248 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z326 71),(R Z4748 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),(R Z5519 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2062,(R Z6874 u44 44),Z2062,Z2062⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7379 u44 44),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4876 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1487,(R Z5650 u96 96),Z1487,Z1487⟩,⟨(R u107 Z2240 107),Z7002,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3501,(R Z7603 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z771 16),Z5006,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1744,Z5821,Z1744,Z1744⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z7118 u28 28),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨(R Z4018 u76 76),(R Z7732 u116 116),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4468 u96 96),(R (R Z7844 u44 44) u116 116),(R Z164 u20 20)⟩,⟨Z1077,(R Z5436 u96 96),Z1077,Z1077⟩,⟨Z1951,Z6817,Z1951,Z1951⟩,⟨Z2878,(R Z7274 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4803 u76 76),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u26 Z1296 26),Z5566,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2082,Z6894,Z2082,Z2082⟩,⟨(R Z3263 u125 125),Z7495,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z620,(R Z4900 u76 76),Z620,Z620⟩,⟨Z1574,Z5671,Z1574,Z1574⟩,⟨Z2310,Z7026,Z2310,Z2310⟩,⟨Z3609,Z7626,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),Z5035,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z5859,Z1764,Z1764⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7140,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4056,(R Z7756 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4226,Z7782,(R u65 Z23 65)⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨(R (R Z1844 u44 44) u164 164),Z6735,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩,⟨(R u51 Z2674 51),Z7164,(R u51 Z2674 51),(R u51 Z2674 51)⟩⟩,⟨⟨Z271,Z4628,Z271,Z271⟩,⟨(R u7 Z1139 7),Z5466,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R (R Z6844 u28 28) u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7328 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4830 u76 76) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z5602 u96 96),Z1377,Z1377⟩,⟨Z2166,Z6927,Z2166,Z2166⟩,⟨Z3384,Z7541,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z663 16),Z4963,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u1 Z1663 1),Z5713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u43 43),Z7059,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3756,Z7673,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4367,(R Z7806 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z5256,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,(R Z6762 u116 116),Z1876,Z1876⟩,⟨(R (R Z2767 u118 118) u125 125),Z7208,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4732,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z6862,Z2041,Z2041⟩,⟨(R u121 Z3045 121),(R Z7356 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z462,(R Z4849 u76 76),Z462,Z462⟩,⟨Z1464,(R Z5632 u96 96),Z1464,Z1464⟩,⟨(R u107 Z2225 107),Z6976,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3446,Z7571,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4989 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,Z5772,Z1717,Z1717⟩,⟨Z2443,(R Z7093 u116 116),Z2443,Z2443⟩,⟨(R Z3982 u76 76),(R Z7714 u44 44),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4432 u96 96),(R (R Z7828 u44 44) u116 116),Z88⟩,⟨Z1047,Z5310,Z1047,Z1047⟩,⟨Z1921,(R Z6802 u44 44),Z1921,Z1921⟩,⟨Z2853,(R (R Z7253 u28 28) u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z330 71),(R Z4770 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5524,Z1235,Z1235⟩,⟨Z2070,(R Z6880 u44 44),Z2070,Z2070⟩,⟨Z3231,(R Z7384 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u107 Z538 107),(R Z4881 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5655,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u107 Z2271 107),Z7009,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3519,Z7612,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z777 16),Z5011,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1751,Z5833,Z1751,Z1751⟩,⟨(R u57 (R u51 Z2518 51) 57),Z7123,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨(R Z4026 u76 76),(R (R Z7739 u28 28) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4475,(R (R Z7849 u44 44) u116 116),(R u84 Z186 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5441 u96 96),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6822,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2897,Z7278,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),(R Z4810 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5576,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2100 57),Z6898,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,Z7505,Z3322,Z3322⟩⟩,⟨⟨Z626,(R Z4924 u96 96),Z626,Z626⟩,⟨Z1590,Z5684,Z1590,Z1590⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7033 u44 44),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3632,(R Z7633 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z853 65),Z5040,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z5871,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7145,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R Z4072 u96 96),(R Z7760 u28 28),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,(R (R Z7765 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R u26 Z869 26),Z5046,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1819,Z6717,Z1819,Z1819⟩,⟨(R u51 Z2620 51),Z7152,(R u51 Z2620 51),(R u51 Z2620 51)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4498,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5448,Z1105,Z1105⟩,⟨Z1977,Z6828,Z1977,Z1977⟩,⟨Z2914,(R Z7285 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z386 u80 80),(R Z4815 u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1359,(R Z5588 u96 96),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6906,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3352,(R Z7520 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z638,Z4930,Z638,Z638⟩,⟨Z1597,Z5692,Z1597,Z1597⟩,⟨Z2339,Z7040,Z2339,Z2339⟩,⟨Z3647,(R Z7645 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4251,(R Z7787 u44 44),(R u65 Z29 65)⟩,⟨(R u84 Z945 84),(R Z5239 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1851,(R Z6744 u44 44),Z1851,Z1851⟩,⟨(R Z2692 u20 20),(R Z7170 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z294,Z4666,Z294,Z294⟩,⟨(R u7 Z1148 7),Z5472,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6851,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7337,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4836 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z5611 u96 96),Z1386,Z1386⟩,⟨(R Z2186 u122 122),(R Z6949 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3413,Z7549,Z3413,Z3413⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4971,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,(R Z7064 u44 44),Z2430,Z2430⟩,⟨Z3821,Z7679,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4411,(R Z7817 u116 116),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5275,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1897,Z6772,Z1897,Z1897⟩,⟨Z2827,Z7231,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z318 71),(R Z4739 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,Z5508,Z1202,Z1202⟩,⟨Z2052,(R Z6867 u116 116),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7366 u44 44),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4860 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u94 Z1474 94),(R Z5639 u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u107 Z2233 107),Z6986,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3471,(R Z7588 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),Z4995,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z5784,Z1729,Z1729⟩,⟨(R u16 Z2463 16),(R Z7105 u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨(R (R Z3998 u76 76) u96 96),Z7720,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4458 u96 96),(R Z7833 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,Z5425,Z1067,Z1067⟩,⟨Z1928,Z6810,Z1928,Z1928⟩,⟨Z2865,(R Z7261 u44 44),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z335 7),(R Z4777 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5530,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2075,Z6887,Z2075,Z2075⟩,⟨Z3254,(R Z7390 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u16 Z557 16),(R Z4887 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1556,Z5661,Z1556,Z1556⟩,⟨Z2280,Z7017,Z2280,Z2280⟩,⟨Z3545,Z7617,Z3545,Z3545⟩⟩,⟨⟨(R u16 Z783 16),Z5018,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1757,Z5842,Z1757,Z1757⟩,⟨(R u121 Z2550 121),(R Z7131 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R Z4043 u76 76),(R (R Z7746 u28 28) u116 116),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4116,(R Z7774 u116 116),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),Z5056,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R Z6721 u28 28),Z1825,Z1825⟩,⟨(R u51 Z2633 51),(R Z7156 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4510,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1116 94),Z5453,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1987 7),(R Z6837 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7313,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4820 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1368,(R Z5594 u96 96),Z1368,Z1368⟩,⟨(R u121 Z2128 121),(R Z6915 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7525 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z647,Z4952,Z647,Z647⟩,⟨(R Z1602 u96 96),Z5697,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7046,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3670,Z7654,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4321,(R Z7796 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R Z5245 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1859,Z6752,Z1859,Z1859⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7179,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z298,Z4686,Z298,Z298⟩,⟨(R u71 Z1163 71),Z5486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7341 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z446 26),(R Z4841 u76 76),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1391,(R Z5616 u96 96),Z1391,Z1391⟩,⟨(R u107 Z2217 107),Z6964,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3425,Z7554,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4979 u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1700 65),Z5752,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2434 107),Z7084,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3854,Z7699,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4419,(R Z7821 u116 116),(R u65 Z65 65)⟩,⟨Z1027,Z5290,Z1027,Z1027⟩,⟨Z1902,(R Z6777 u116 116),Z1902,Z1902⟩,⟨Z2833,Z7242,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z322 71),(R Z4744 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z5515 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2058,Z6871,Z2058,Z2058⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7375 u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R Z4865 u76 76),Z493,Z493⟩,⟨(R u94 Z1479 94),(R Z5647 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u107 Z2237 107),Z6991,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3495,Z7598,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z761 16),Z5000,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1738,Z5817,Z1738,Z1738⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7113,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨(R Z4006 u76 76),(R Z7725 u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4464 u96 96),(R (R Z7838 u44 44) u116 116),Z141⟩,⟨Z1074,(R Z5432 u96 96),Z1074,Z1074⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6814 u44 44),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2874 u115 115),(R Z7270 u116 116),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4800 u76 76) u96 96),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1279 121),Z5549,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2079,(R Z6891 u28 28),Z2079,Z2079⟩,⟨(R (R Z3259 u125 125) u128 128),Z7396,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z609,(R Z4893 u76 76),Z609,Z609⟩,⟨Z1563,Z5668,Z1563,Z1563⟩,⟨Z2295,(R Z7023 u44 44),Z2295,Z2295⟩,⟨Z3550,(R Z7621 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),Z5030,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5851,Z1761,Z1761⟩,⟨Z2576,(R Z7136 u28 28),Z2576,Z2576⟩,⟨(R Z4047 u76 76),(R (R Z7752 u28 28) u116 116),(R Z4047 u76 76),(R Z4047 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4200,Z7779,(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z5216,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,(R Z6729 u116 116),Z1834,Z1834⟩,⟨(R u51 Z2669 51),(R Z7161 u116 116),(R u51 Z2669 51),(R u51 Z2669 51)⟩⟩,⟨⟨Z268,Z4562,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5461,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6841 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7323,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4825 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z5598 u96 96),Z1373,Z1373⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6924,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3376,Z7533,Z3376,Z3376⟩⟩,⟨⟨(R u16 Z653 16),Z4959,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u16 Z1614 16),Z5705,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2404,Z7050,Z2404,Z2404⟩,⟨Z3752,Z7668,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4348,(R Z7801 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5251,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1869 u116 116),Z6758,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2761,Z7203,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),Z4724,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5493,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,(R Z6859 u44 44),Z2035,Z2035⟩,⟨(R u57 (R u51 Z3029 51) 57),Z7350,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4846 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5629 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2222 107),(R Z6972 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3441,(R (R Z7562 u44 44) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4985 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨(R u107 Z2439 107),Z7089,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3947,(R Z7710 u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4424 u96 96),(R Z7825 u116 116),(R u65 Z69 65)⟩,⟨Z1041,Z5301,Z1041,Z1041⟩,⟨Z1914,(R Z6796 u28 28),Z1914,Z1914⟩,⟨(R u51 Z2842 51),(R Z7250 u28 28),(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4749 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R Z5520 u96 96),Z1224,Z1224⟩,⟨Z2064,Z6875,Z2064,Z2064⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7380,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4877 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1490,(R Z5651 u96 96),Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z7003,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z774 16),Z5008,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1746,Z5822,Z1746,Z1746⟩,⟨Z2507,Z7120,Z2507,Z2507⟩,⟨(R Z4022 u76 76),(R Z7734 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4472,(R Z7845 u44 44),(R Z165 u20 20)⟩,⟨Z1079,(R Z5437 u96 96),Z1079,Z1079⟩,⟨Z1954,Z6818,Z1954,Z1954⟩,⟨Z2884,Z7275,Z2884,Z2884⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4805 u76 76),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5570,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,⟨Z3317,(R Z7499 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z621,(R Z4901 u76 76),Z621,Z621⟩,⟨Z1577,Z5680,Z1577,Z1577⟩,⟨Z2313,Z7028,Z2313,Z2313⟩,⟨Z3610,(R (R Z7628 u44 44) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),Z5036,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5860,Z1765,Z1765⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7141 u44 44),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4063,(R (R Z7757 u28 28) u116 116),Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4227,(R Z7783 u44 44),(R u65 Z25 65)⟩,⟨Z928,Z5228,Z928,Z928⟩,⟨Z1845,(R Z6738 u28 28),Z1845,Z1845⟩,⟨Z2677,(R Z7165 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z286,Z4642,Z286,Z286⟩,⟨(R u7 Z1141 7),Z5467,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7332,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4831 u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5605 u96 96),Z1378,Z1378⟩,⟨Z2171,(R Z6928 u44 44),Z2171,Z2171⟩,⟨Z3385,(R Z7544 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4964,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z5715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u43 43),Z7060,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3757,(R Z7674 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4371 u96 96),Z7809,(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z5257,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,Z6765,Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),Z7209,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4734 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z5498,Z1182,Z1182⟩,⟨Z2042,Z6863,Z2042,Z2042⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7357 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z473,(R Z4852 u76 76),Z473,Z473⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5634 u96 96),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2226 107),Z6979,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3447,Z7572,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R Z4990 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z5773,Z1720,Z1720⟩,⟨(R u107 Z2444 107),Z7100,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R Z3990 u76 76),(R Z7716 u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4438 u96 96),(R Z7829 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5312,Z1049,Z1049⟩,⟨Z1922,Z6806,Z1922,Z1922⟩,⟨Z2854,(R Z7254 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4771 u76 76) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5525,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2071,(R Z6881 u116 116),Z2071,Z2071⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7385,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4882 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5656,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u107 Z2273 107),Z7010,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z778 16),Z5013,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1752,Z5835,Z1752,Z1752⟩,⟨(R u57 (R u51 Z2521 51) 57),(R Z7124 u44 44),(R u57 (R u51 Z2521 51) 57),(R u57 (R u51 Z2521 51) 57)⟩,⟨(R Z4027 u76 76),(R Z7741 u28 28),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4476,(R (R Z7851 u44 44) u116 116),(R Z189 u76 76)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5443,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1973 u118 118),Z6823,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7279 u44 44),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4811 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5582,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6899 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3323,Z7506,Z3323,Z3323⟩⟩,⟨⟨Z629,Z4925,Z629,Z629⟩,⟨Z1591,Z5685,Z1591,Z1591⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7034 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3633,Z7634,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z854 65),Z5041,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),Z5872,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7146,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z4082,(R (R Z7761 u28 28) u116 116),Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4107,(R (R Z7768 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u26 Z881 26),Z5052,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1821,Z6718,Z1821,Z1821⟩,⟨(R u51 Z2623 51),Z7153,(R u51 Z2623 51),(R u51 Z2623 51)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4504,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1110 94),Z5450,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1981 7),Z6832,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z7288 u44 44) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z387,(R Z4816 u76 76),Z387,Z387⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5590 u96 96),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6907 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3353,Z7521,Z3353,Z3353⟩⟩,⟨⟨Z641,Z4931,Z641,Z641⟩,⟨Z1598,Z5694,Z1598,Z1598⟩,⟨(R (R Z2342 u110 110) u125 125),Z7041,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3651,(R Z7646 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4315,(R Z7789 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),(R Z5240 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1853,(R Z6746 u116 116),Z1853,Z1853⟩,⟨Z2719,(R Z7172 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z295,Z4668,Z295,Z295⟩,⟨(R u7 Z1149 7),Z5481,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6852 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7338,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R (R Z4837 u76 76) u96 96),Z436,Z436⟩,⟨Z1388,(R Z5613 u96 96),Z1388,Z1388⟩,⟨(R (R Z2187 u110 110) u122 122),Z6950,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3415,(R Z7550 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z705,Z4972,Z705,Z705⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,(R Z7066 u116 116),Z2431,Z2431⟩,⟨Z3823,(R (R Z7683 u44 44) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4414,Z7818,(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5276,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1898,Z6773,Z1898,Z1898⟩,⟨Z2828,Z7232,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z319 71),(R Z4740 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R Z5509 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2053,Z6868,Z2053,Z2053⟩,⟨Z3071,Z7370,Z3071,Z3071⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4861 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u94 Z1475 94),(R Z5640 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2234 107),Z6987,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),Z4996,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1730,Z5785,Z1730,Z1730⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7107,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7721 u116 116),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4459 u96 96),Z7834,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5428,Z1070,Z1070⟩,⟨Z1931,Z6811,Z1931,Z1931⟩,⟨Z2866,(R Z7263 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4782 u76 76),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1274 121),Z5531,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2076,Z6888,Z2076,Z2076⟩,⟨Z3255,Z7391,Z3255,Z3255⟩⟩,⟨⟨Z599,(R Z4888 u76 76),Z599,Z599⟩,⟨Z1557,Z5664,Z1557,Z1557⟩,⟨Z2282,(R Z7020 u116 116),Z2282,Z2282⟩,⟨Z3546,Z7618,Z3546,Z3546⟩⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨Z1758,Z5848,Z1758,Z1758⟩,⟨(R u121 Z2551 121),(R Z7132 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z4044 u76 76),(R Z7748 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4120,Z7776,(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z5209 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,Z6724,Z1828,Z1828⟩,⟨(R (R u51 Z2639 51) u179 179),Z7158,(R (R u51 Z2639 51) u179 179),(R (R u51 Z2639 51) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4532,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1119 94),Z5457,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1990 7),Z6838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7314,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4822 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R Z5595 u96 96),Z1369,Z1369⟩,⟨Z2145,Z6919,Z2145,Z2145⟩,⟨Z3372,(R Z7526 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z649,Z4954,Z649,Z649⟩,⟨(R Z1603 u96 96),Z5702,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2347 u125 125),Z7047,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3689,Z7660,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,Z7797,(R u65 Z34 65)⟩,⟨(R u84 Z999 84),Z5247,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1862,(R Z6754 u28 28),Z1862,Z1862⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7181,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z302 7),Z4688,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6856,Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z7347,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4842 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1392,(R Z5625 u96 96),Z1392,Z1392⟩,⟨(R u107 Z2219 107),Z6965,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3427,(R Z7555 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4981 u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1701 65),Z5761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2435,(R Z7085 u28 28),Z2435,Z2435⟩,⟨Z3866,Z7705,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4420,Z7822,(R u65 Z66 65)⟩,⟨Z1030,Z5294,Z1030,Z1030⟩,⟨Z1903,Z6793,Z1903,Z1903⟩,⟨(R u51 Z2836 51),(R Z7244 u44 44),(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4745 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,(R Z5517 u96 96),Z1212,Z1212⟩,⟨Z2059,(R Z6872 u116 116),Z2059,Z2059⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z7377,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z514,(R Z4866 u76 76),Z514,Z514⟩,⟨(R u94 Z1481 94),(R Z5648 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2238 107),(R Z6995 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z768 16),Z5001,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1741,Z5819,Z1741,Z1741⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z7114 u44 44),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨(R Z4010 u76 76),(R (R Z7728 u44 44) u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4466 u96 96),(R Z7839 u44 44),(R Z162 u20 20)⟩,⟨Z1075,(R Z5433 u96 96),Z1075,Z1075⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6815,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2876 u115 115),Z7272,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4801 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5550,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2080,Z6892,Z2080,Z2080⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7491 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z615,(R Z4898 u76 76),Z615,Z615⟩,⟨Z1565,Z5669,Z1565,Z1565⟩,⟨Z2306,Z7024,Z2306,Z2306⟩,⟨Z3606,Z7622,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z840 65),Z5032,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5852,Z1762,Z1762⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7138,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4048 u76 76),(R Z7754 u28 28),(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4203 u96 96),(R Z7780 u116 116),(R u65 Z21 65)⟩,⟨Z909,Z5218,Z909,Z909⟩,⟨Z1837,Z6731,Z1837,Z1837⟩,⟨(R u51 Z2671 51),Z7162,(R u51 Z2671 51),(R u51 Z2671 51)⟩⟩,⟨⟨Z269,Z4582,Z269,Z269⟩,⟨(R u7 Z1135 7),Z5462,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6842 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z7325,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4826 u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5600 u96 96),Z1375,Z1375⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6925,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3378,Z7539,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z654 16),Z4960,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5706,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2409,(R Z7051 u116 116),Z2409,Z2409⟩,⟨Z3753,(R Z7671 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4362,Z7802,(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z5252,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z6759,Z1871,Z1871⟩,⟨Z2764,Z7204,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z308 7),Z4727,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5495,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2036,Z6860,Z2036,Z2036⟩,⟨(R u57 Z3031 57),Z7352,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4847 u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1447,(R Z5630 u96 96),Z1447,Z1447⟩,⟨(R u107 Z2223 107),Z6973,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4987 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5770,Z1712,Z1712⟩,⟨(R u107 Z2440 107),Z7090,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨(R Z3974 u76 76),Z7712,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4430 u96 96),Z7826,(R u65 Z70 65)⟩,⟨Z1044,Z5308,Z1044,Z1044⟩,⟨Z1919,Z6799,Z1919,Z1919⟩,⟨(R u51 Z2843 51),(R Z7251 u28 28),(R u51 Z2843 51),(R u51 Z2843 51)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4750 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),Z5521,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2067,(R Z6876 u116 116),Z2067,Z2067⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7381 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4879 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1499 u125 125),(R Z5652 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2269 107),Z7004,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3505,Z7606,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z775 16),Z5009,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1749,Z5826,Z1749,Z1749⟩,⟨(R u57 (R u51 Z2509 51) 57),Z7121,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨(R Z4023 u76 76),(R Z7735 u28 28),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4473,(R Z7846 u116 116),(R Z166 u20 20)⟩,⟨Z1082,(R Z5439 u96 96),Z1082,Z1082⟩,⟨Z1957,(R Z6819 u28 28),Z1957,Z1957⟩,⟨Z2885,(R Z7276 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z344 7),(R Z4806 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5571,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2089 57),Z6896,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7502 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z623,(R Z4902 u76 76),Z623,Z623⟩,⟨Z1578,Z5681,Z1578,Z1578⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7029 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3611,(R Z7630 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z849 65),Z5038,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1766,Z5862,Z1766,Z1766⟩,⟨Z2596,Z7142,Z2596,Z2596⟩,⟨Z4064,(R Z7758 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4240,Z7784,(R u65 Z26 65)⟩,⟨(R u51 Z932 51),Z5233,(R u51 Z932 51),(R u51 Z932 51)⟩,⟨Z1846,Z6741,Z1846,Z1846⟩,⟨Z2678,Z7166,Z2678,Z2678⟩⟩,⟨⟨Z288,Z4644,Z288,Z288⟩,⟨(R u7 Z1143 7),Z5469,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6848,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7333 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4832 u76 76) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5606 u96 96),Z1379,Z1379⟩,⟨Z2177,Z6929,Z2177,Z2177⟩,⟨Z3386,Z7546,Z3386,Z3386⟩⟩,⟨⟨(R u94 Z684 94),(R Z4966 u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1672 1),Z5716,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u43 43),Z7061,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3794,Z7675,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4372 u96 96),(R Z7810 u116 116),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5266,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1885,Z6766,Z1885,Z1885⟩,⟨(R (R Z2770 u118 118) u125 125),Z7220,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4736 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,Z5503,Z1196,Z1196⟩,⟨Z2044,Z6864,Z2044,Z2044⟩,⟨(R u121 Z3048 121),(R (R Z7358 u28 28) u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z484,(R Z4853 u76 76),Z484,Z484⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5635 u96 96),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2228 107),(R Z6980 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3449,Z7577,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),Z4991,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z5775,Z1723,Z1723⟩,⟨(R u107 Z2446 107),Z7101,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨(R Z3992 u76 76),Z7717,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4443 u96 96),(R Z7830 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5419,Z1058,Z1058⟩,⟨Z1923,Z6807,Z1923,Z1923⟩,⟨Z2855,(R (R Z7255 u28 28) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),(R Z4772 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5526,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2072,(R Z6883 u116 116),Z2072,Z2072⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7386 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4883 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z5657,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R u107 Z2274 107),Z7011,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3522,(R Z7614 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u16 Z779 16),Z5014,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1754,Z5837,Z1754,Z1754⟩,⟨(R u121 Z2538 121),(R Z7126 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z4034 u76 76),(R Z7742 u28 28),(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4482,(R Z7852 u116 116),Z194⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5444,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6824,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7280,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4812 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,Z5584,Z1352,Z1352⟩,⟨(R u121 Z2115 121),Z6900,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,(R Z7510 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z631,Z4926,Z631,Z631⟩,⟨Z1592,Z5687,Z1592,Z1592⟩,⟨Z2332,Z7035,Z2332,Z2332⟩,⟨Z3641,Z7637,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z856 65),Z5043,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1796 107),Z6713,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7147,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z4084,(R Z7762 u28 28),Z4084,Z4084⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35447 ok35447)
