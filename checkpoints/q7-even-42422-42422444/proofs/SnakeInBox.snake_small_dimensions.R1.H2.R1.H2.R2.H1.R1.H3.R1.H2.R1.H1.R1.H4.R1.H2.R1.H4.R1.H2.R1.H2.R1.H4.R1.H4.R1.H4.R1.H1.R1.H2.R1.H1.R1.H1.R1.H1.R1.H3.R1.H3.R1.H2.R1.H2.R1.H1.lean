import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s42970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 8560009908611962896406) (lf 90117)) (node (lf 10625756950164884652048) (lf 9150395794262824747036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 8265060178308352278580) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 1103492968776024076) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 221195) (lf 3490145) (lf 8560081971703559094304) (lf 221195)) (node (lf 1035927981061849222) (lf 954857684640038952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 8486457137089800208438) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498665) (lf 1103509463195516966) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879587985) (lf 1116978478555529244) (lf 7010555475006696325162) (lf 11879587985)) (node (lf 7449600047) (lf 1053962166686400552) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 119860458373196) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662138960) (lf 6272640657369000624136) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14563942537) (lf 15436144742) (lf 14563942537) (lf 14563942537)) (node (lf 1107989974220062870) (lf 8486457131592242069548) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950553) (lf 1117009263874310228) (lf 16711950553) (lf 16711950553)) (node (lf 16376496348) (lf 8191075021639542636556) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1204359) (lf 3277119) (lf 7674638250666331865110) (lf 1204359)) (node (lf 123708011454609) (lf 8855301932278463594524) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561924366530) (lf 963869283015376948) (lf 116561924366530) (lf 116561924366530)) (node (lf 6778806307) (lf 1103496267847827476) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3506539) (lf 8560226086891635212320) (lf 95118293049477)) (node (lf 57727112224777) (lf 1080962874132037672) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 1035927976699265078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136355549880550) (lf 1103500668712976446) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161207443) (lf 981879282806915079) (lf 8191246178216592326704) (lf 14161207443)) (node (lf 131954281685164) (lf 7896017206044386557996) (lf 131954281685164) (lf 131954281685164)) (node (lf 1531272257522401300) (lf 123159664394326) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1085497268139327664) (lf 7969786148149640167432) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14698111123) (lf 1008923973335646294) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 1008900881242652716) (lf 12819259563) (lf 12819259563)) (node (lf 999920078253867210) (lf 9150593986731289870426) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 8560081960708442816524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 7453376400973216923670) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 8265096193911231774748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1035926877187637300) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 1103469879971020826) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385055) (lf 3252619) (lf 8191264186018032074788) (lf 385055)) (node (lf 26941055131685) (lf 1035933474257109032) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 8486421113790339317824) (lf 14027448519) (lf 14027448519)) (node (lf 1071985919098699946) (lf 1103503968053215306) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147925125) (lf 98965107015732) (lf 8781541999571487998020) (lf 12147925125)) (node (lf 434227) (lf 8633895976193365557292) (lf 434227) (lf 434227)) (node (lf 122610110881991) (lf 136354475212896) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040053) (lf 5903624713299868942348) (lf 2040053) (lf 2040053))) (node (node (lf 86322065875085) (lf 918820090991149084) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 7822239241346715402292) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 9150639029324633423974) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 8191048004439824875540) (lf 3178773) (lf 3178773)))) (node (node (node (lf 73735) (lf 3359063) (lf 7305703371390492999706) (lf 73735)) (node (lf 810742502000967812) (lf 8634085118581622439964) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129207314784459) (lf 9150449851752004452406) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143526599) (lf 1103489671851704356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 85770966892555) (lf 7969849215037097885734) (lf 2214731789)) (node (lf 130304007577741) (lf 1117004865827602472) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078771728) (lf 8265123235300205346880) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449960527) (lf 6493884492663606050824) (lf 7449960527) (lf 7449960527))) (node (node (lf 14429642899) (lf 963870384875814966) (lf 8781650087062056714310) (lf 14429642899)) (node (lf 4228309031) (lf 119858310889516) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 8043744303011894837332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 6493929530858903093260) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375858207) (lf 8486276978811053899804) (lf 6375858207) (lf 6375858207)) (node (lf 532513) (lf 8633941016587685855284) (lf 532513) (lf 532513)) (node (lf 122610245099679) (lf 1103496267042521096) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211553) (lf 8191237155624174780436) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 7231862349700968775702) (lf 155659)) (node (lf 123705863954589) (lf 819740900799725596) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 8855355988668131672116) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 1103509461450686476) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3424613) (lf 7969849211738563002400) (lf 1269899)) (node (lf 57727112241189) (lf 1116987273641295912) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 8043744286519220420662) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 1103490771766001706) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1204243) (lf 105557411561483) (lf 8781541985277836836906) (lf 1204243)) (node (lf 62126769446957) (lf 126450683117608) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 128656551526476) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107185) (lf 7453232278088559411208) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118757323341960) (lf 16107233392) (lf 118757323341960) (lf 118757323341960)) (node (lf 8120623157) (lf 8265105209906579554348) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224275530) (lf 9150639019429028773972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014640521278) (lf 8560027917512914272268) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1335435) (lf 3293509) (lf 7231979443291280621590) (lf 1335435)) (node (lf 2885984291) (lf 117658213859356) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 9150548929844295155764) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 1103466581167652886) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 8560289137286418513952) (lf 6346382602072256233604)) (node (lf 7046766601) (lf 954863182198259752) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 112163071557696) (lf 1695823) (lf 1695823)) (node (lf 1630363545429098570) (lf 1103492972534120516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1220629) (lf 819754097288069172) (lf 7969930285327948841008) (lf 1220629)) (node (lf 3691421747) (lf 8486313016404165951532) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 131955757547606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1666396739890462770) (lf 7453367386077380771848) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236557) (lf 1053962166686400523) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752142506) (lf 9150593961442522431532) (lf 12752142506) (lf 12752142506)) (node (lf 999919527894007962) (lf 9150639022727563657306) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 8781541968785162420236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 8781541974282720559126) (lf 4630814725)) (node (lf 55528357437477) (lf 8855392004271011168284) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575865442438) (lf 8634112153373526245428) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 65427854647335) (lf 1103478676466827296) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187979) (lf 3449251) (lf 8560289139485441769508) (lf 1187979)) (node (lf 24741897609229) (lf 14227767336) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8043735284817523802176) (lf 14966972619) (lf 14966972619)) (node (lf 16175177933) (lf 1103503968455868496) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525670533) (lf 1053941277911760948) (lf 8560262135479863541828) (lf 117108525670533)) (node (lf 434197) (lf 7822284272944942678060) (lf 434197) (lf 434197)) (node (lf 122609976631495) (lf 16643981412) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 6493920523659648335884) (lf 991351) (lf 991351))) (node (node (lf 990878240020267148) (lf 85768618180636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 819754094939258932) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 1103463281693196296) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 7674566191972782178324) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122439) (lf 3277145) (lf 7674737332057157451802) (lf 1122439)) (node (lf 56628540153895) (lf 1053928081826021404) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 119858981978166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941351) (lf 1103500666968145956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 810733703893778460) (lf 8191237165519779430438) (lf 3288473609)) (node (lf 1062946280693907596) (lf 116554944118824) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 9150566950839874437184) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 8559919828922833928200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118209782145171) (lf 12886040640) (lf 8781623067663315697738) (lf 118209782145171)) (node (lf 34638307581975) (lf 128654404042796) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 9150548947436481200212) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 7674521151578461880332) (lf 2039929) (lf 2039929))) (node (node (lf 14966595743) (lf 6715425576528734748700) (lf 14966595743) (lf 14966595743)) (node (lf 12953567408) (lf 116560312827956) (lf 12953567408) (lf 12953567408)) (node (lf 1008928926708908190) (lf 1103512759717183496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 7674755343157132083220) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3277107) (lf 7969741119849947774998) (lf 548883)) (node (lf 12953329821) (lf 7527136358968959959068) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 1103469879568367636) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 7969876233336327274528) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 918833285130780712) (lf 2751782921) (lf 2751782921)) (node (lf 121510062301381) (lf 8634040096878999814198) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960349040680) (lf 1103512761998884906) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1812127763) (lf 9328951336) (lf 7674701315354766327856) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 1053968763756265512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 119860995244116) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 8560036922513145774088) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10404098780955983101962) (lf 1008922873824018516) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362510377) (lf 8855401020266358947884) (lf 4362510377) (lf 4362510377)) (node (lf 122610379350219) (lf 9150566962934502342742) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 8560036924712169029644) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3260743) (lf 8560145016600784257046) (lf 1597603)) (node (lf 11476967587) (lf 126454307012636) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512300269574) (lf 8634058110177997701172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1053968771877191842) (lf 1103478675795738646) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 7527046286980775231620) (lf 3441009) (lf 7231871364596804927524) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 1116992771199516712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 123158187999296) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962059) (lf 1103509465208782916) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182836931262867980292) (lf 864790093830291508) (lf 8781623053369664536624) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 7084369473998944649260) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 126458467762266) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 7674755336560062316552) (lf 2007219) (lf 2007219))) (node (node (lf 1946378253) (lf 1117015861950873696) (lf 1946378253) (lf 1946378253)) (node (lf 104465551409306) (lf 8634112148975479734316) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853149) (lf 8855473106447699329120) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8781587004781436207116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 8191291199919214952470) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 9150548916650155622428) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 9150639001836842729524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 1103500666699710496) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302667) (lf 3219847) (lf 7231916401692590342182) (lf 1302667)) (node (lf 3020201997) (lf 819240) (lf 3020201997) (lf 3020201997)) (node (lf 16040845519) (lf 8634031095177303195712) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 1103509466550960216) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 1116991672695062580) (lf 8191264204709729747014) (lf 47830836371475)) (node (lf 134152566751396) (lf 864785693166534700) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976533143) (lf 131957099724906) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 7453151215494289850380) (lf 974951) (lf 974951))) (node (node (lf 2214846487) (lf 6641602571436743295004) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 6376087583) (lf 1103472077786349576) (lf 6376087583) (lf 6376087583)) (node (lf 3326231) (lf 8560036929110215540756) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3440987) (lf 7305658338692754096160) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 8855491083462813499420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 128655075131446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076870068535266394278) (lf 1103475378334548006) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 8560181054193896308774) (lf 5436219409)) (node (lf 3288719399) (lf 981902372551442472) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 1035933474257403968) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131957436268750) (lf 7969669054559328321544) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10134659209) (lf 13690830855) (lf 8560289163674697580624) (lf 10134659209)) (node (lf 105015642742935) (lf 8265060173910305767468) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 8855419056655101018196) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775456473) (lf 7305604284502109274124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095703) (lf 7822230220953321111580) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 12080414772) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1103469879031496716) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 8560262109091584475156) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8781415873493153955862) (lf 1138821)) (node (lf 123708011454621) (lf 8265006121918684200988) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953868503918561476612) (lf 8855392017465150701620) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013430876934635680) (lf 1103486372243030036) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 112709673787525) (lf 3359083) (lf 7969885240535582031904) (lf 112709673787525)) (node (lf 26940786647049) (lf 1008905279020367912) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 9150566945342316298294) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355549880550) (lf 1103496269726875696) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 12013707411) (lf 810742500255236140) (lf 8560172052492199690288) (lf 12013707411)) (node (lf 132504104607917) (lf 7084360466799689891884) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 128657088397396) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 7231916385199915925512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537361555) (lf 1053958868151468043) (lf 10537361555) (lf 10537361555)) (node (lf 1405158271735988264) (lf 8486484153190006341676) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 122610245066955) (lf 9150621006130030886998) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 8781415867995595816972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 7674728322658879438870) (lf 1409359877)) (node (lf 12013854883) (lf 8486421093999130017820) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8486511179185817124916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 1103496267982045206) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647185) (lf 3391859) (lf 8560081973902582349860) (lf 647185)) (node (lf 15772000427) (lf 963875879145439272) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 131954281152576) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690250) (lf 1103509465343000646) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 117110136283283) (lf 954862086109429812) (lf 7969885257028256448574) (lf 117110136283283)) (node (lf 12282388627) (lf 8043600165833586163756) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 15033204832) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 8560289124092278980616) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 774704900767809564) (lf 1946329101) (lf 1946329101)) (node (lf 434221) (lf 9150666019036560490540) (lf 434221) (lf 434221)) (node (lf 14832804045) (lf 9150666047623862812768) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 8560289126291302236172) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 8560262110191096102934) (lf 11074183301)) (node (lf 810742502000967812) (lf 8855419025868775440412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113813212455107) (lf 7896071254737473241142) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407277777063) (lf 1103473179177041956) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 3408255) (lf 7969786164642314584102) (lf 1695903)) (node (lf 95119232770189) (lf 16643981352) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 8265105220901695832128) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 1103512766159634536) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777044239291965446) (lf 12214919222) (lf 8781587036667273412678) (lf 10256777044239291965446)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 8043744298613848326220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8559955859918876213260) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112411) (lf 7527046286976412385308) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 8043645206227906461748) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195679) (lf 1103486371437723656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 7305703368091958116372) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188972292462395396) (lf 3318163) (lf 7010555469509138186272) (lf 1188972292462395396)) (node (lf 100066766635142) (lf 819749693805658152) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 7896161326730020814902) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 1103490771497566246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 85770967482396) (lf 8191327237512327004198) (lf 14026940557)) (node (lf 4228243499) (lf 1053959967663112232) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 9150639008433912496192) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856913489) (lf 8560009900915381501960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563860617) (lf 14362435670) (lf 8781695136252470034526) (lf 14563860617)) (node (lf 855784546461073558) (lf 9150503889449974857772) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885015) (lf 8855446078252865290324) (lf 16711885015) (lf 16711885015)) (node (lf 136905574121688) (lf 8781343810401557757964) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1318945) (lf 810733701544968220) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 136351522422836) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457315920) (lf 1103478675124649996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 7231844335302459260950) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 8781370837496880168982) (lf 155653)) (node (lf 10625756967207516225552) (lf 100066027552796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 918833286741590068) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 1103496267310956556) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 352267) (lf 3514795) (lf 8781442900588476366880) (lf 352267)) (node (lf 26940786663461) (lf 963864884028997672) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301387) (lf 8634031089679745056822) (lf 121510062301387) (lf 121510062301387)) (node (lf 66528037642343) (lf 1103512761730449446) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027071633) (lf 1116978478823964700) (lf 7305703380186586021930) (lf 14027071633)) (node (lf 1450033) (lf 123152013983784) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 123158993305676) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662138928) (lf 6494001586253917896712) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 87970997764232) (lf 15704342539) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076653868811560468630) (lf 8634031084182186917932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570708) (lf 8855473099850629562452) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 7449862207) (lf 8560009903114404757516) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1335431) (lf 3309887) (lf 7969786155846221561878) (lf 1335431)) (node (lf 8265006124671624773776) (lf 9150449837458353291292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 954875284410613892) (lf 8486466143189543338036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 1103503964429336596) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 3162479) (lf 8781587015776552484896) (lf 112710479093893)) (node (lf 3288670217) (lf 1116991671687872552) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132620) (lf 8634112154473037873206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16644964585) (lf 1103509464806129726) (lf 16644964585) (lf 16644964585))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 8781541988576371720240) (lf 12013756563)) (node (lf 131953275011216) (lf 8043591158634331406380) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311307530437) (lf 14362116182) (lf 119311307530437) (lf 119311307530437)) (node (lf 974947) (lf 8191147077034557440008) (lf 974947) (lf 974947))) (node (node (lf 8043492070650799079562) (lf 1117010364392734806) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259547) (lf 8486511174787770613804) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253867162) (lf 1053962166686482522) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 8781442889593360089100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 1351717) (lf 954848889621086236) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 1053941275965554740) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273252903) (lf 1103472078994309146) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647199) (lf 3375481) (lf 8560199067492894195748) (lf 647199)) (node (lf 3288703019) (lf 1053947873035026472) (lf 3288703019) (lf 3288703019)) (node (lf 14966989007) (lf 8633995066380284166208) (lf 14966989007) (lf 14966989007)) (node (lf 16175177963) (lf 1103509465611436106) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295408773) (lf 98962757812235) (lf 8560199085085080240196) (lf 14295408773)) (node (lf 3557187621) (lf 8855256905078282829868) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881943) (lf 15435874404) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253))) (node (node (lf 88521223348365) (lf 954848888546983964) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592287) (lf 7896026217641687826484) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034775) (lf 9150666050922397696102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 6493974571253223391252) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3408215) (lf 7969786158045244817434) (lf 188423)) (node (lf 98967590576260) (lf 8855446047466539712540) (lf 98967590576260) (lf 98967590576260)) (node (lf 120410416439491) (lf 112162400469046) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407143526567) (lf 1103490771363348516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 98965106622475) (lf 8560145025396877279270) (lf 3288473613)) (node (lf 130303739076749) (lf 963886874261880872) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 981890278594658368) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 7231754255613330292744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282224791) (lf 1035927979182309430) (lf 8191291228506517274698) (lf 12282224791)) (node (lf 4228309015) (lf 123156845821996) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 8265105231896812109908) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7231799293808627335180) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805829787) (lf 8633850931400998748188) (lf 10805829787) (lf 10805829787)) (node (lf 4362477601) (lf 8855301945472603127860) (lf 4362477601) (lf 4362477601)) (node (lf 1008928926708973774) (lf 1103500665089097736) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244321) (lf 7674737328758622568468) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3260721) (lf 8560027923010472411158) (lf 286731)) (node (lf 12953329823) (lf 8633895967397272535068) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 9150503893848021368884) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 1103512759985618956) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1400971) (lf 3457381) (lf 8191210140623480274976) (lf 1400971)) (node (lf 3288670247) (lf 819754091852234792) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227497) (lf 1103492970789290026) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1543675923) (lf 105562444922920) (lf 8560262121186212380714) (lf 1543675923)) (node (lf 62126769446953) (lf 128649974808616) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 131955086458956) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 7674593206973476683784) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118757994446984) (lf 16644104312) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362526761) (lf 963864884968865836) (lf 4362526761) (lf 4362526761)) (node (lf 1558297154224275482) (lf 9150666041026793046100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 210014103650366) (lf 6494001588452941152268) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1597579) (lf 3162439) (lf 7305766419586253045782) (lf 1597579)) (node (lf 2886000675) (lf 119857237147676) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 8265123228703135580212) (lf 116561924366468) (lf 116561924366468)) (node (lf 15504007331) (lf 1103469879702585366) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 3342703) (lf 8781695102167609573408) (lf 7526974222789667537028)) (node (lf 1400875) (lf 981884780365135912) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 116561118134336) (lf 5436465227) (lf 5436465227)) (node (lf 1630363545429098538) (lf 1103496271069052996) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801122323) (lf 864790088797028359) (lf 8560226095687728234544) (lf 46732801122323)) (node (lf 11289650596080848748562) (lf 8633886968994110799916) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9003002018649834406036) (lf 136353804124246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023669) (lf 7674728314962298044424) (lf 2023669) (lf 2023669))) (node (node (lf 2214830107) (lf 1117012563415990362) (lf 2214830107) (lf 2214830107)) (node (lf 12752142490) (lf 1035922479141126188) (lf 12752142490) (lf 12752142490)) (node (lf 15101305051) (lf 1053965465221365856) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 8191264172823892541452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 7674755344256643710998) (lf 9463472261)) (node (lf 55528894308389) (lf 9150539909450900865052) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 8855473082258443518004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 1103489671583268896) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187975) (lf 3473785) (lf 8781695104366632828964) (lf 1187975)) (node (lf 3020251149) (lf 14362001448) (lf 3020251149) (lf 3020251149)) (node (lf 16040714443) (lf 8265096213702441074752) (lf 16040714443) (lf 16040714443)) (node (lf 16175177901) (lf 1103509466014089296) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136348821) (lf 1053941275965161483) (lf 8781623064364780814404) (lf 117110136348821)) (node (lf 3557072917) (lf 7896071249239915102252) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 128658296356966) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489035404) (lf 1035913683047612444) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691372703) (lf 8633895980591412068404) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338079) (lf 1103464381204840456) (lf 6510338079) (lf 6510338079)) (node (lf 3227927) (lf 8191075026037589147668) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3342681) (lf 8781541976481743814682) (lf 1237127)) (node (lf 56628540203047) (lf 1080949679992897564) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634004080183119200394) (lf 123157516910646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143297191) (lf 1103503965503078436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 819740903148535836) (lf 7453376409769309945894) (lf 5435957257)) (node (lf 1062944631225090188) (lf 1053958868151468072) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 1008911876358930496) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994831) (lf 6124994647185017716744) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118209782210711) (lf 1008911876090232839) (lf 8191327260602071187536) (lf 118209782210711)) (node (lf 105015642841255) (lf 131952938975276) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 8265123246295321624660) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147481) (lf 7969669056758351577100) (lf 8121147481) (lf 8121147481))) (node (node (lf 10671579287) (lf 7084360458003596869660) (lf 10671579287) (lf 10671579287)) (node (lf 12953567392) (lf 117659824472116) (lf 12953567392) (lf 12953567392)) (node (lf 1008928926440472734) (lf 1103463281961631756) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178789) (lf 8191291198819703324692) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3309875) (lf 8191102048734865047574) (lf 548899)) (node (lf 15100813469) (lf 7822284264148849655836) (lf 15100813469) (lf 15100813469)) (node (lf 55531042021443) (lf 954862083760619572) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764448) (lf 1103472078591655956) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 8191237162221244547104) (lf 81000833945388945089052676)) (node (lf 7046766631) (lf 954862082686615592) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323589) (lf 8855401025763917086774) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282196222757368004648) (lf 1103489672657010736) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3422773267) (lf 131948911853575) (lf 7969849220534656024624) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 1080990361923141672) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856689) (lf 8781397851398063046664) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85232590831888008332066826) (lf 116554944118795) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705077) (lf 9150548925446248644652) (lf 8120705077) (lf 8120705077)) (node (lf 122610379350171) (lf 8634085150467459645526) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 6494019602851450667020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 8781505945485701529622) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 128653330300956) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 8855419039062914973748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139018789) (lf 1103486372377247766) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 139275) (lf 3457393) (lf 8191102056431446442020) (lf 139275)) (node (lf 10994736874783114616842) (lf 12885426216) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302214727) (lf 12885721152) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 1103512763743715396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10537312403) (lf 12080701492) (lf 8560289146082511536176) (lf 10537312403)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 128657491050586) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 8560199052099731406856) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 1117019160485757030) (lf 18143888187405) (lf 18143888187405)) (node (lf 532533) (lf 8855473077860397006892) (lf 532533) (lf 532533)) (node (lf 15101305045) (lf 9150621011627589025888) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 8191327223218675843084) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 8560226081394077073430) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 8265123215508996046876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 9150666023434607001652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 1103503965234642976) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695883) (lf 3416479) (lf 7305703377987562766374) (lf 1695883)) (node (lf 97318390292645) (lf 15435874344) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 8855392024062220468288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929895) (lf 1103512765085892696) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10256632915856606773254) (lf 1116991671687872523) (lf 8781560015069509140550) (lf 10256632915856606773254)) (node (lf 134152566751380) (lf 8486367059599694495788) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653068439) (lf 136355146301546) (lf 135804653068439) (lf 135804653068439)) (node (lf 974935) (lf 7674512144379207122956) (lf 974935) (lf 974935))) (node (node (lf 4228128799) (lf 6715389547731715719196) (lf 4228128799) (lf 4228128799)) (node (lf 532543) (lf 7527136372163099492404) (lf 532543) (lf 532543)) (node (lf 105784551419033653416149022) (lf 1103473177297993736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 6494019607249497178132) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740061023700435124228) (lf 3473755) (lf 8560036935707285307424) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 9150638988642703196188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 131953610063926) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 1103478676869480486) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731940489) (lf 954848888546885643) (lf 8191264187117543702566) (lf 9731940489)) (node (lf 4228259887) (lf 1008923970718318632) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 1080969471202197568) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131957436235982) (lf 8191029983444245594120) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14563860629) (lf 14228185172) (lf 8781650092559614853200) (lf 14563860629)) (node (lf 135802505322663) (lf 918828888695078956) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 9150566961834990714964) (lf 14564384981) (lf 14564384981)) (node (lf 136905708437736) (lf 7674539165976971395084) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14966579351) (lf 7896017197248293535772) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 126455917625396) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1103472078054785036) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 8560289130689348747284) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 7010555464011580047382) (lf 1204357)) (node (lf 12953329809) (lf 864776897073512476) (lf 12953329809) (lf 12953329809)) (node (lf 11953940561512599404548) (lf 9150539922645040398388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3391851) (lf 8781541979780278698016) (lf 95118293082253)) (node (lf 57727649128485) (lf 98962757812264) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793800333) (lf 1008906378800791606) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355549880550) (lf 1103509463866605616) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161191059) (lf 819749699509993516) (lf 7453376415266868084784) (lf 14161191059)) (node (lf 132503030833297) (lf 98967589650476) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522516036) (lf 131955623329876) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919587504) (lf 7305703361494888349704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14698127515) (lf 1117009264881107028) (lf 14698127515) (lf 14698127515)) (node (lf 1405189058732671028) (lf 8634058105779951190060) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 122610245066907) (lf 9150639020528540401750) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 7010555458514021908492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 8191237156723686408214) (lf 2483101701)) (node (lf 15235080355) (lf 8633995046589074866204) (lf 15235080355) (lf 15235080355)) (node (lf 118211393151171) (lf 8634085131775761973300) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603338648727093284) (lf 1103500666028621846) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385035) (lf 3424627) (lf 7305793448880598712356) (lf 385035)) (node (lf 15771984035) (lf 981890277923356712) (lf 15771984035) (lf 15771984035)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690218) (lf 1103512763877933126) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10537312389) (lf 963869285364187188) (lf 8560262132181328658494) (lf 10537312389)) (node (lf 1466531) (lf 8264961094718503436332) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 126458870415456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 8781695088973470040072) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 810733698323644444) (lf 88521223397525) (lf 88521223397525)) (node (lf 434205) (lf 7084369478396991160372) (lf 434205) (lf 434205)) (node (lf 14832803997) (lf 1080990361923141732) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 8781695091172493295628) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 8781623039076013375510) (lf 13221666949)) (node (lf 98967590576290) (lf 9150566931048665137180) (lf 98967590576290) (lf 98967590576290)) (node (lf 120410416455883) (lf 8043645207327418089526) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 1103475378200330276) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 927828394321723526) (lf 3441023) (lf 8191147093527231856678) (lf 927828394321723526)) (node (lf 130303739125925) (lf 1008918473160097832) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502292496) (lf 963875880085143616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546408279781031942) (lf 12214255627) (lf 8191327255104513048646) (lf 84023517546408279781031942)) (node (lf 4228309043) (lf 112161729380396) (lf 4228309043) (lf 4228309043)) (node (lf 9076798002144061571222) (lf 9150548943038434689100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8781316788803793485836) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596059) (lf 7822194192156302082076) (lf 6375596059) (lf 6375596059)) (node (lf 4362592289) (lf 8265006135112823734324) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162959) (lf 1103489669972656136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293467) (lf 7969786154746709934100) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1188972292932182022) (lf 3342687) (lf 7231916398394055458848) (lf 1188972292932182022)) (node (lf 126455045701766) (lf 864785690750451752) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 8043735279319965663286) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1103492970520854566) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 1053928083772227612) (lf 8560262118987189125158) (lf 10805715081)) (node (lf 7449468971) (lf 1080981565829988392) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 6125057697579801018376) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805747849) (lf 15033491552) (lf 10805747849) (lf 10805747849)) (node (lf 1107989974220161190) (lf 7896161321232462676012) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930389) (lf 9150593983432754987092) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007277) (lf 6493974566855176880140) (lf 2007277) (lf 2007277))) (node (node (lf 35736342749213) (lf 8486313007608072929308) (lf 35736342749213) (lf 35736342749213)) (node (lf 6644359235) (lf 7822338320538517733428) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457315872) (lf 1103486371706159116) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 7305631311597431685142) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 6125057705276382412822) (lf 286725)) (node (lf 10625756967207516209168) (lf 7527091322972686172188) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624729795) (lf 8486421107193269551156) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 1103500665357533196) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 614411) (lf 3375461) (lf 7231979448788838760480) (lf 614411)) (node (lf 2751782949) (lf 1008900880973791272) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 8855392018564662329398) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243881) (lf 1103478677137915946) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14027202705) (lf 98965106622504) (lf 7969786166841337839658) (lf 14027202705)) (node (lf 35737416605737) (lf 1053965465221333032) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 13691027532) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792259289136) (lf 7231871349203642138632) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 972865490509791368) (lf 15704612970) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362526773) (lf 9150539918246993887276) (lf 4362526773) (lf 4362526773)) (node (lf 1794139) (lf 9150621005030519259220) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 8781370831999322030092) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597575) (lf 3350935) (lf 8560081966206000955414) (lf 1597575)) (node (lf 1335331) (lf 112160655638556) (lf 1335331) (lf 1335331)) (node (lf 112163408068740) (lf 8634040095779488186420) (lf 112163408068740) (lf 112163408068740)) (node (lf 7181459491) (lf 1103509461987557396) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552835717) (lf 3244399) (lf 8560262115688654241824) (lf 112711552835717)) (node (lf 7046832169) (lf 864791188308672552) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 8855473083357955145782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 1103512763341062206) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 1116987274648551468) (lf 7674755358550294872112) (lf 14161240211)) (node (lf 131954281685136) (lf 8264952087519248678956) (lf 131954281685136) (lf 131954281685136)) (node (lf 117112149942421) (lf 126458199326806) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 8560081958509419560968) (lf 974931) (lf 974931))) (node (node (lf 1286173) (lf 119853479051275) (lf 1286173) (lf 1286173)) (node (lf 12819194011) (lf 8634085127377715462188) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253801626) (lf 8634112174264247173210) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 7674737324360576057356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 7969885235038023893014) (lf 2483200005)) (node (lf 55528894275619) (lf 8486457122796149047324) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 1080962874132430900) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 56631493189671) (lf 1103472079396962336) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3408249) (lf 8560226089090658467876) (lf 647215)) (node (lf 26941055131661) (lf 1116998268757737512) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 9150503900445091135552) (lf 16040730831) (lf 16040730831)) (node (lf 15906726093) (lf 1103512764146368586) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295670933) (lf 98965375451188) (lf 8191291225207982391364) (lf 14295670933)) (node (lf 3557187605) (lf 9150404810258172526636) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 15704342628) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007221) (lf 6124985642184786214924) (lf 2007221) (lf 2007221))) (node (node (lf 990879889489084564) (lf 963856087935942684) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11732417495893667069982) (lf 8043600170231632674868) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338139) (lf 9150666053121420951658) (lf 6510338139) (lf 6510338139)) (node (lf 3227925) (lf 7010483405318030360596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3424599) (lf 7969876230037792391194) (lf 319495)) (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 116560447045686) (lf 129207314800843) (lf 129207314800843)) (node (lf 127008828350631) (lf 1103492970386636836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957261) (lf 1105931) (lf 7305793449980110340134) (lf 5435957261)) (node (lf 792728653582860428) (lf 981901273039798312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 8634058116775067467840) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090855) (lf 7453115184498247565320) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429708439) (lf 1116992772206690358) (lf 8191327257303536304202) (lf 14429708439)) (node (lf 3691307031) (lf 11543543852) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 8634040113371674230868) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 7305586270103599759372) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829783) (lf 8855211860285916020764) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 9150449850652492824628) (lf 106115691323553) (lf 106115691323553)) (node (lf 8265145767599913156766) (lf 1103503963624030216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 7969885233938512265236) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 6494001593950499291158) (lf 548875)) (node (lf 15100813471) (lf 8855256896282189807644) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 7896161325630509187124) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 1103464382010146836) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1663115) (lf 3506533) (lf 7305793446681575456800) (lf 1663115)) (node (lf 26940786663433) (lf 864790088797028392) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 963870382527004726) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500738601) (lf 1103496269324222506) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 1105960) (lf 8781623050071129653290) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 131948912345128) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698602707) (lf 136353133035596) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074417) (lf 7969741112153366380552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118757994430600) (lf 16644137080) (lf 118757994430600) (lf 118757994430600)) (node (lf 8120705079) (lf 8486466138791496826924) (lf 8120705079) (lf 8120705079)) (node (lf 1558297154224209946) (lf 981902373222563926) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3187075) (lf 7231871351402665394188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3211591) (lf 7674701301061115166742) (lf 1335443)) (node (lf 3422904355) (lf 123155772080156) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 981883681524891700) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 1103472078725873686) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 6494001601647080685604) (lf 7527046280383705464964)) (node (lf 58827026571307) (lf 1008906378532012072) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 117660629778496) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545428901930) (lf 1103500669115629636) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801187861) (lf 864790093561856052) (lf 8191327243009885143088) (lf 46732801187861)) (node (lf 12282405043) (lf 8855247897879028072492) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 123159932829786) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 1053965467167572064) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752076954) (lf 1053936877919043628) (lf 12752076954) (lf 12752076954)) (node (lf 14832853205) (lf 1080987063388242016) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 7969930265536739541004) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 8781559988681230073878) (lf 10000343173)) (node (lf 55528894341157) (lf 8265105201110486532124) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 9150620987438333214772) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1103492970118201376) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 3506553) (lf 6494019617145101828134) (lf 1302673)) (node (lf 3288703013) (lf 14630469672) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 954868680830386240) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 1103512764549021776) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230220957683957892) (lf 1053941278180196404) (lf 8560289157077627813956) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 8043645201829859950636) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 131956831289446) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 1053928081825529884) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8855256909476329340980) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 1103466580228128776) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 8560009907512451268628) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3359067) (lf 7969930273233320935450) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 1116978477548732444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478226456714) (lf 12214632502) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 135805189808295) (lf 1103509463061299236) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 864776899422322716) (lf 7674737338654227218470) (lf 3288604689)) (node (lf 1062946280693858444) (lf 1080980466318344232) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 8634085138372831739968) (lf 132505178579089) (lf 132505178579089)) (node (lf 131957436268774) (lf 6493929528659879837704) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7896026205551422750854) (lf 1008911876090232843) (lf 8560262142076933308496) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 136350985551916) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248956297302) (lf 981901273710936148) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121032793) (lf 8559964867118130970636) (lf 8121032793) (lf 8121032793))) (node (node (lf 12819095707) (lf 98966515908636) (lf 12819095707) (lf 12819095707)) (node (lf 106115624206496) (lf 119858847760436) (lf 106115624206496) (lf 106115624206496)) (node (lf 1004422578034032798) (lf 1103464381473275916) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195173) (lf 8560226080294565445652) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 8560036930209727168534) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 7896071240443822080028) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 8486457135990288580660) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714698912) (lf 1103473178103300116) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 8781532972581023940640) (lf 81000834017446539126980612)) (node (lf 57727112241161) (lf 963869282075574312) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 9150548930943806783542) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196226605860044840) (lf 1103490772168654896) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10134659219) (lf 131948911853579) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 1117024657037197352) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569875) (lf 14227898452) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 6494019600652427411464) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404368998033136959498) (lf 1035944471588290644) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8120606761) (lf 8265123224305089069100) (lf 8120606761) (lf 8120606761)) (node (lf 121510733439131) (lf 9150593984532266614870) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7305793441184017317910) (lf 1089541)) (node (lf 15235063971) (lf 131951865233436) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504384708614) (lf 9150566944242804670516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603338648727339076) (lf 1103489670912180246) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 253969) (lf 3482023) (lf 8560036937906308562980) (lf 253969)) (node (lf 10994736874783047434250) (lf 918839882200645672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 1103496271203270726) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12147925139) (lf 12080734260) (lf 8781695110963702595632) (lf 12147925139)) (node (lf 1499315) (lf 7527091331768779194412) (lf 1499315) (lf 1499315)) (node (lf 52232775720983) (lf 131956025983066) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 8191327221019652587528) (lf 2023635) (lf 2023635))) (node (node (lf 2214830101) (lf 1117021359509012586) (lf 2214830101) (lf 2214830101)) (node (lf 532525) (lf 9150620983040286703660) (lf 532525) (lf 532525)) (node (lf 15101305037) (lf 8855491120846208843872) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 8560262104693537964044) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 8781587010278994346006) (lf 11074117765)) (node (lf 99517413499043) (lf 981870487385358364) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 105565330604086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726957799) (lf 1103509462792863776) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302663) (lf 3359103) (lf 7453277330577507614758) (lf 1302663)) (node (lf 97318390292621) (lf 15704342568) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 9150539929242110165056) (lf 1712209) (lf 1712209)) (node (lf 7584211051) (lf 1103509466953613406) (lf 7584211051) (lf 7584211051))) (node (node (lf 10256777031044682629126) (lf 1116991672963498036) (lf 7969930297422576746566) (lf 10256777031044682629126)) (node (lf 1098977826827436180) (lf 8633941012189639344172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 136355548954736) (lf 135804116066455) (lf 135804116066455)) (node (lf 974903) (lf 7969660049559096819724) (lf 974903) (lf 974903))) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 7822284277342989189172) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 1103475376321282056) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 8781415872393642328084) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188959098322862084) (lf 3490139) (lf 6494019613846566944800) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 9150666010240467468316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 136351656640566) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 1103486373450989606) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 963856091224653852) (lf 8560199068592405823526) (lf 10805715085)) (node (lf 7449485359) (lf 117654455762984) (lf 7449485359) (lf 7449485359)) (node (lf 1080978823360118928) (lf 1116998268758032448) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 131407344877774) (lf 8559964864919107715080) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10805764233) (lf 14228217940) (lf 8560289168072744091736) (lf 10805764233)) (node (lf 135802505322647) (lf 8486421102795223040044) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 1008922871475208276) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 7969687071156861091852) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14966841503) (lf 8043591149838238384156) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 128654940913716) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1103473177566429196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 8781695095570539806740) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 7231916392896497319958) (lf 1335429)) (node (lf 15100813457) (lf 8486367050803601473564) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289283) (lf 8043744285419708792884) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 1103490770289606676) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3441003) (lf 7969930276531855818784) (lf 112710479126669)) (node (lf 2751766537) (lf 1035926877187244072) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132676) (lf 8486511180285328752694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16108036326) (lf 1103512762401538096) (lf 16108036326) (lf 16108036326))) (node (node (lf 10403111059) (lf 11543830572) (lf 7674737344151785357360) (lf 10403111059)) (node (lf 132504104607889) (lf 7527082324569524437036) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531272257522515988) (lf 136353669906516) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1085498367919390896) (lf 7453277314084833198088) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120407194820755) (lf 1117009265149542484) (lf 120407194820755) (lf 120407194820755)) (node (lf 1405189058732671016) (lf 8855419034664868462636) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 122610245001371) (lf 9150666042126304673878) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 7305703363693911605260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 8560172038198548529174) (lf 4630585349)) (node (lf 12013887651) (lf 9150503880653881835548) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 8855446060660679245876) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 1103509462121775126) (lf 1892455) (lf 1892455))) (node (node (lf 647179) (lf 3473779) (lf 8191237164420267802660) (lf 647179)) (node (lf 1053936882281627786) (lf 1008911876090232872) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449862223) (lf 7822338327135587500096) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458493610) (lf 1103496271471706186) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12147990677) (lf 963869285632622644) (lf 8781623061066245931070) (lf 12147990677)) (node (lf 1466515) (lf 819749696892747820) (lf 1466515) (lf 1466515)) (node (lf 122610110882003) (lf 128657893703776) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 864776894657396764) (lf 88521223397517) (lf 88521223397517)) (node (lf 368669) (lf 100067638165556) (lf 368669) (lf 368669)) (node (lf 14832738461) (lf 1117021358502264932) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 8781695096670051434518) (lf 13221798021)) (node (lf 94569074278532) (lf 1008892085149630492) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 864791190724673590) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805324288167) (lf 1103478676735262756) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3473791) (lf 8560081975002093977638) (lf 1187857)) (node (lf 97318390243469) (lf 1053954470104891432) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540220432) (lf 8634040102376557953088) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7449960551) (lf 5682227753418909384712) (lf 7449960551) (lf 7449960551))) (node (node (lf 10671546515) (lf 12214951990) (lf 8560262136579375169606) (lf 10671546515)) (node (lf 3691405351) (lf 116559775957036) (lf 3691405351) (lf 3691405351)) (node (lf 9076770979996205891734) (lf 9150566957436944203852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 5682272791614206427148) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112407) (lf 8043555121041219354652) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 864790091213045812) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162911) (lf 1103490769484300296) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326235) (lf 8560081965106489327636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79174032212100) (lf 3408225) (lf 7305703374689027883040) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 11543085096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104516) (lf 8265096208204882935862) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454243941) (lf 1103496269055787046) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 1053928081825431563) (lf 8560289140584953397286) (lf 11879456905)) (node (lf 4228243495) (lf 1117010363385823272) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 6493992579054663139336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942549) (lf 15033171979) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161174) (lf 8043735273822407524396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 1035944469373681748) (lf 15101272277) (lf 15101272277)) (node (lf 2007261) (lf 7305631306099873546252) (lf 2007261) (lf 2007261))) (node (node (lf 53330676293661) (lf 8633886960198017777692) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 7896125296833490157620) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 1103489670241091596) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195179) (lf 7674566193072293806102) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 7010501420816051503126) (lf 548869)) (node (lf 10805829789) (lf 7896026204447548293148) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 8633995059783214399540) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 1103503963892465676) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155211) (lf 3391845) (lf 7305766425083811184672) (lf 1155211)) (node (lf 22542605918217) (lf 94564711235624) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 9150539923744552026166) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500754985) (lf 1103489672254357546) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7674638256168252833928) (lf 100064886702120) (lf 8560081977201117233194) (lf 7674638256168252833928)) (node (lf 62125695672361) (lf 1117015860944044072) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 126457528238156) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107241) (lf 7305658325498614562824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118757994446996) (lf 16107044871) (lf 118757994446996) (lf 118757994446996)) (node (lf 3691421737) (lf 8043744281021662281772) (lf 3691421737) (lf 3691421737)) (node (lf 52232909840411) (lf 8855491114249139077204) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652350) (lf 7231862344203410636812) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1204363) (lf 3195205) (lf 8781442895090918227990) (lf 1204363)) (node (lf 2617548835) (lf 116558702215196) (lf 2617548835) (lf 2617548835)) (node (lf 116561454579844) (lf 8855401024664405458996) (lf 116561454579844) (lf 116561454579844)) (node (lf 15772475619) (lf 1103512760522489876) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552966797) (lf 3285391) (lf 8781623044573571514400) (lf 112711552966797)) (node (lf 57727649128457) (lf 12214255656) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 9150639002936354357302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076604459) (lf 1103490773510832196) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7748434236364146507923) (lf 1116987274916986924) (lf 7969903263730184568880) (lf 7748434236364146507923)) (node (lf 1466419) (lf 810742497637990444) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 128657222615126) (lf 121510599237829) (lf 121510599237829)) (node (lf 811091) (lf 8781442887394336833544) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 1053962168632688730) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013887643) (lf 8855446056262632734764) (lf 12013887643) (lf 12013887643)) (node (lf 990912328639266970) (lf 8855491117547673960538) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 7969885229540465754124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 8191246163922941165590) (lf 4630683653)) (node (lf 29140078370853) (lf 8634031075386093895708) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 1116991671688265780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029808136231) (lf 1103475377931894816) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 3424633) (lf 8560262117887677497380) (lf 81605370723245044590002182)) (node (lf 3020251173) (lf 13690830888) (lf 3020251173) (lf 3020251173)) (node (lf 13893198023) (lf 7896161332227578953792) (lf 13893198023) (lf 13893198023)) (node (lf 15906726061) (lf 1103500669920936016) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626117) (lf 1053941275965161479) (lf 8191327254005001420868) (lf 99516339626117)) (node (lf 434213) (lf 105564659515436) (lf 434213) (lf 434213)) (node (lf 119311441649815) (lf 16107044964) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 1008892084880736284) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575607) (lf 8264961099116549947444) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 1103458883646619656) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 7231844334202947633172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3490135) (lf 8781532969282489057306) (lf 581639)) (node (lf 56628003282983) (lf 1035913683048103964) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 117659958689846) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805726941383) (lf 1103496268921569316) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 810733698323546119) (lf 7453367402570055188518) (lf 2214731785)) (node (lf 1062946280693907620) (lf 1008922871206674472) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 8855419045659984740416) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 7674476113383164837896) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14429905047) (lf 12886007872) (lf 8560262138778398425162) (lf 14429905047)) (node (lf 7986405399) (lf 126455380754476) (lf 7986405399) (lf 7986405399)) (node (lf 66526426882133) (lf 8855401042256591503444) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 7453160222693544607756) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819112095) (lf 9150359765465805717532) (lf 12819112095) (lf 12819112095)) (node (lf 106115624206496) (lf 112162266251316) (lf 106115624206496) (lf 106115624206496)) (node (lf 1008928926708973726) (lf 1103509461182251016) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293473) (lf 8781541973183208931348) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286739) (lf 3326257) (lf 7231871356900223533078) (lf 286739)) (node (lf 10805813393) (lf 105563585773596) (lf 10805813393) (lf 10805813393)) (node (lf 8338874188302428700867) (lf 8043735278220454035508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 1103466581033435156) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155085) (lf 3359079) (lf 7674728328156437577760) (lf 1155085)) (node (lf 57727649128487) (lf 12080021544) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 8486466144289054965814) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642281) (lf 1103509463463952426) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422724115) (lf 1138728) (lf 8781695107665167712298) (lf 3422724115)) (node (lf 91882494649641645491191848) (lf 136347495727144) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14430134467) (lf 117661971955796) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 8191102041038283653128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 963886877550231636) (lf 1269787) (lf 1269787)) (node (lf 8120623145) (lf 8634040091381441675308) (lf 8120623145) (lf 8120623145)) (node (lf 1558295504352788506) (lf 8634058128869695373398) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 7969741114352389636108) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3227975) (lf 7969849206241004863510) (lf 1597587)) (node (lf 11208532131) (lf 10469802012) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 8486484157588052852788) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 1103473178237517846) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 3408241) (lf 7010510435711887654948) (lf 7527046286980976582794)) (node (lf 10994466657705893576714) (lf 1080963973643681832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 119859653066816) (lf 6376005711) (lf 6376005711)) (node (lf 1630361895557480490) (lf 1103503967650562116) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801122309) (lf 864790088797028363) (lf 8560262124484747264048) (lf 46732801122309)) (node (lf 1482931) (lf 9150395803058917769260) (lf 1482931) (lf 1482931)) (node (lf 9003002018649834291348) (lf 14630551642) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007251) (lf 8560181037701221892104) (lf 2007251) (lf 2007251))) (node (node (lf 1946378261) (lf 1053965465221333003) (lf 1946378261) (lf 1946378261)) (node (lf 11946770586) (lf 1116987273641754668) (lf 11946770586) (lf 11946770586)) (node (lf 14832853197) (lf 1117015860944076896) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 8191291194421656813580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 7969930271034297679894) (lf 11074084997)) (node (lf 55528894275589) (lf 963856088875843612) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 8855491096656953032756) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777123) (lf 1103496268653133856) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 3187075) (lf 8560054953404329705510) (lf 1695889)) (node (lf 26941055082509) (lf 15033172008) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 8486457142587358347328) (lf 16040714439) (lf 16040714439)) (node (lf 1080994218401956012) (lf 1103503968992739416) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237015) (lf 1080962874132037643) (lf 7674755370644922777670) (lf 1237015)) (node (lf 99517816152213) (lf 8265006130714777223212) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 136354877866086) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 1080949679992406044) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550622) (lf 9150404814656219037748) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376087631) (lf 1103469878763061256) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 8560027921910960783380) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3391835) (lf 8560027928508030550048) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 8634112140179386712092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058123378647646346) (lf 126456051843126) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9076870068535266394310) (lf 1103512761596231716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 10470088732) (lf 8191246172719034187814) (lf 5436088337)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 9150593972437638709312) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913796814) (lf 7305586267904576503816) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10805764245) (lf 105559827677191) (lf 8781623070961850581072) (lf 10805764245)) (node (lf 100617327796375) (lf 8043699245025388494892) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 8634058127770183745620) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988264484952) (lf 8781325796003048243212) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14966579355) (lf 7527082315773431414812) (lf 14966579355) (lf 14966579355)) (node (lf 12953452704) (lf 123157382692916) (lf 12953452704) (lf 12953452704)) (node (lf 1843297) (lf 1103466580496564236) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 8781587009179482718228) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3227961) (lf 6494019608349008805910) (lf 1106053)) (node (lf 123705863938193) (lf 8043645193033766928412) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021381) (lf 8634031088580233429044) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976446263456) (lf 1103478675661520916) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81000834017453136196747268) (lf 3342697) (lf 7674737335355692335136) (lf 81000834017453136196747268)) (node (lf 3288670245) (lf 981883680853491752) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 981884781036519478) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803303) (lf 1103492971191943216) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 810742499986800684) (lf 7969876242132420296752) (lf 10403094675)) (node (lf 106114751766673) (lf 6715425585324827770924) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043744303020015894674) (lf 126458065109076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506789224625) (lf 8560054936911655288840) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671595675) (lf 1053958870097805396) (lf 10671595675) (lf 10671595675)) (node (lf 8120705065) (lf 981879283478380588) (lf 8120705065) (lf 8120705065)) (node (lf 121510733373595) (lf 1117010363385938006) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 8560054939110678544396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7453367393773962166294) (lf 872488965)) (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 1008905279289163828) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603338648727339044) (lf 1103490770423824406) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 385041) (lf 3359091) (lf 8560054952304818077732) (lf 385041)) (node (lf 11611234467) (lf 954868679756480552) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 128655746220096) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 1103500669249847366) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14295408787) (lf 954862082686615559) (lf 7674737351848366751806) (lf 14295408787)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 136354072559706) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 8560262102494514708488) (lf 2023603) (lf 2023603))) (node (node (lf 2214830093) (lf 1117021358502264843) (lf 2214830093) (lf 2214830093)) (node (lf 532509) (lf 9150638997438796218412) (lf 532509) (lf 532509)) (node (lf 15101304989) (lf 9150639026026098540640) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 8781623033578455236620) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 8191327228716233981974) (lf 13221601413)) (node (lf 99517413499013) (lf 8634058096983858167836) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 7822284278442500816950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777095) (lf 1103512761327796256) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695879) (lf 3383707) (lf 7674638259462424887334) (lf 1695879)) (node (lf 130304007577771) (lf 16107044904) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 8043744292016778559552) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929839) (lf 1103512765488545886) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10256777044238822162438) (lf 12214255623) (lf 8191291226307494019142) (lf 10256777044238822162438)) (node (lf 134152566636692) (lf 8855301941074556616748) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061571270) (lf 9150539935839179931724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 8191020978444014092300) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 94568469331996) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 7896071253637961613364) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195727) (lf 1103478674856214536) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 7010555462912068419604) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740061023700435124228) (lf 3162463) (lf 8781415878990712094752) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 810742494416699432) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 9150503894947532996662) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 1103489671985922086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456909) (lf 1008892087498440732) (lf 8560226090190170095654) (lf 11879456909)) (node (lf 3154468903) (lf 1035945568885194792) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 9150620994035402981440) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 6125039683181291503624) (lf 1974385) (lf 1974385))) (node (node (lf 14563942551) (lf 14362402902) (lf 8781695132953935151192) (lf 14563942551)) (node (lf 135801968320663) (lf 8633995055385167888428) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 8634085149367948017748) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521933528) (lf 8191048000041778364428) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843104918) (lf 8264952078723155656732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 131953475846196) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 1103475376589717516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 6493974572352735019030) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 7305703369191469744150) (lf 1597573)) (node (lf 15101075617) (lf 8633941003393546321948) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 8265105214304626065460) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806339) (lf 1103492969312894996) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552868493) (lf 3457387) (lf 8191291205416773091360) (lf 112711552868493)) (node (lf 7046766629) (lf 1053941275965161512) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 8634085132875273601078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16644907238) (lf 1103496270666399806) (lf 16644907238) (lf 16644907238))) (node (node (lf 12013723795) (lf 11543863340) (lf 7969885249331675054128) (lf 12013723795)) (node (lf 105564995944592) (lf 7822230229749414133804) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531270608053633044) (lf 119861129461846) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1085498367650955440) (lf 7674638242969750470664) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14698143899) (lf 981902375571374166) (lf 14698143899) (lf 14698143899)) (node (lf 1405189058732654632) (lf 9150566939844758159404) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 120410684874907) (lf 8634085152666482901082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8781532967083465801750) (lf 1409392645)) (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 9150593965840568942644) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616135) (lf 1103512760656707606) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385031) (lf 3506547) (lf 8781532974780047196196) (lf 385031)) (node (lf 1417261) (lf 105559827677224) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8043699256020504772672) (lf 14027448523) (lf 14027448523)) (node (lf 1062978719843958954) (lf 1103500669518282826) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14295474325) (lf 1008905281637974068) (lf 8560289153779092930622) (lf 14295474325)) (node (lf 1482805) (lf 8486322023603420708908) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 131956428636256) (lf 119311441748167) (lf 119311441748167)) (node (lf 1108019663920054450) (lf 5682263784414951669772) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 121506840682651) (lf 10469310492) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 8265136760400524181660) (lf 1117024657037197412) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326223) (lf 8781325800401094754324) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3490133) (lf 7305631313796454940698) (lf 1105927)) (node (lf 98967120789636) (lf 8486511165991677591580) (lf 98967120789636) (lf 98967120789636)) (node (lf 129206375243971) (lf 8633941017687197483062) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608413863) (lf 1103486373316771876) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140957193) (lf 3506559) (lf 8781442903887011250214) (lf 1140957193)) (node (lf 130304007577765) (lf 1080976068271767592) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298487312) (lf 9150548936441364922432) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 61030076833839) (lf 6124949611188743929864) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12282159251) (lf 954863185621057590) (lf 8781623065464292442182) (lf 12282159251)) (node (lf 3691405335) (lf 117659287601196) (lf 3691405335) (lf 3691405335)) (node (lf 9076798002144061472918) (lf 9150639015030982262860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 5903633720499123699724) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596055) (lf 774704904525938716) (lf 6375596055) (lf 6375596055)) (node (lf 532529) (lf 8486367063997741006900) (lf 532529) (lf 532529)) (node (lf 122610245099727) (lf 1103492968507588616) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 8781442893991406600212) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106507) (lf 3440993) (lf 7969786161343779700768) (lf 106507)) (node (lf 126456052375686) (lf 918828887084204072) (lf 126456052375686) (lf 126456052375686)) (node (lf 1495237412451287052) (lf 954863183272247350) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66527500755045) (lf 1103503965637296166) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 1080949681536499740) (lf 8781695105466144456742) (lf 14026940553)) (node (lf 7449468967) (lf 1035947767908483112) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 117661435084876) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 8560027915313891016712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563844233) (lf 15033524320) (lf 14563844233) (lf 14563844233)) (node (lf 1107986125593821334) (lf 954857685714108460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 1080980466318475348) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 7969714092754625363980) (lf 1941725) (lf 1941725))) (node (node (lf 10625612834976808796176) (lf 8855247889082935050268) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 8043699249423435006004) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 1103490769752735756) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244331) (lf 7969714098252183502870) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p42970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c362f784daa5e30184978530b8bde1382984c4c30bd94c1e1b487f6a60b04441b4929ca6074bc42195301819e0c9297fc03701294bf63d187fea4fb12ac030927ca5f7018421952f9807a496297bc0c70f6a233c42584dca5eb023406d52f381ea036a978c00700e91efe3df80c6a5df01840aa52ed8d4e115a975c5f5234d4ba63d1884e8f2701843c952e78f6a031a972c06100f54b8e40283e30629098e131826e9173234c45c8728a5c303a43fb52df8e2e0c9296ec061050e00ec03952db8f46202296cd23500f54b5e073828d05e21fda96ac06100e94b4e030803d00e94b461ee8314a49317d427047f780c249e443c87f704da003c0029248a4f301843d387cf24f1499693282729043229c41052cf8e2e0c8a400c879100120d64128834a59b1c34192528ba516031a3dbc7b7018d469e06384e1234e1ed294fd29f03fd4b2603080df25914b2e066831ea593024403a92c78f461eba962c11102a54b0e28085c30b150abe04182aea58349ac3f152bf90aa20943d952bd81ee0b7418f5295810e03dc16e9294a57708440e252b9843e18623cbc79710a94ade0fc83eaa56b15840bb8556a56705bc1f5479d8f3a217a958c58b255f2364437c8d310dd475e93587fe918f232446347bd8f7a031a433c8671106237a42cc8d310b11fee3fd91d706194ab63a985c70f114aae10881caa46703d491948d591ae235490d52a9973e17345c952a7898a036a952c4d10bd14976079925ca547233c3fd52a18456191c13a47f391821fca94fc7e30f4723043d1529d80c6031c933815aa537201418a527587fe129a3fec7fd24ea0c423d6c8d10f594a6691b8310a52f460c44252438c6e1ca49218884a52b0154054527f81060194115927f05621fc4949c8d10ff94a4626080daa4cb49943f9528f84320fba946c06524fd4a2e3da88cf0f554976043804b01511fbe36a8bb28f3320d43cbc0c70f321efa3c6c7ef0fee1e343cb879f10664972944c7b9018d1e4e06387b50f721e343c9879f105e497692e8076a50f0fcc942c0c708661ee4941c8c1105d4a063fb8879106549fe115826ea4fb0fdc219527b87ee14e421c526380c6498a93cc0730006054a93bc04f2355498693080c6a4eb234440352738222498a938c08d24df12fc06d526da4ce031a931d263018d49ae46087caa4d303b41f19238a4cf1f2c932c8c10f71498e3dd91d102a549863de925f862620363cb880ca4bb001c2195233810e070c919481580c60d2c1cc8153102a1f1e46787c6a4b7018c01d80e724b301cc91ac0c7246a1e7a3ecc8a70fb1495e10883eea4ab09e41ac8152a48b49143f7525383ae054a928c3e30619493e46787ee8fab23443ea482b919e20aa926c1ff2497031c91a87de8f9b1f3445387f4a493054c03992478f8e4916467879e8f8707fc09887e111a21f0a921c8d7116d470e04691c28fd7018c0a942518fd608a41a5804504a149063cb87f6a47f1aa491ec8d91137234c44d42638fee031c3cb87bc84b7096c00e8262a47708ac1365239861a48de0638805246b233c3da523380a602a2918c06d045e09e2459c06d045e09ea3cdc79b116548be3a48787230b46143b7522d80a2467a915c4cd0bd948a62668610a44f087c1f75225847208ec39f51ed8b7a47b2911c57f0ee91e763ce88cca4431d0c3c0521f8436036a90ec16706fd486e3a48788a43304f490bc745065a0d4a90ac7610ee9481e90385faa427471c019487f8bf613f443f921190b61472907c05504b948363aa8788a41704f4904c741065e0d4a903c85911a621f2902c13f0389480e3a185050ae616ec09f852aa4031d0c197814506a547fe3af85790eeb1d043ba48bb91761ca242dc8c910b547f63a086970eba1dca8fdc85710db235c43651f990da235c46151f782020c7a8fac72910e2232445d486191ae21828f9c3ab075a0cec15e51f1863a036a318c02d005e18c28f7c5bd013a085c0e351ed842a02740e351eb8e5a46528f4c6c50b5e118424e51e78f0a1c048f2c8d511ae22b28f1c5f909f3231c464887e89e313c406784f8a3c3006c0178422846708cc11883aea3bf0ebc8eec08b04620af28edc5510a92049a2afc4050abd476604684c7080a11c21a8c74506a1475e4678804903b233c40e51d580de11143b18442a3a720c48e8c8a70f99194622286510cb61cfa8e7c32f06a1473604583aea39707a42f451c981a6035c01951c7846608d439f51c580de131c22151c3899211c28e0c719237f134406d51bd8b6a128a8ddc7330e72156a8dcc75d0eed46de0178401080605341a7873e8bfb17142fe4877919e21da8dac5b5094d46ce36687808ef31d043bc51b1898613da8d7c6a30d3a1d743ba51ad80d203f403e51ab80d201f28d4c82b234f233c42551a5826a0954019455f811a131c23445598abe1cd42ac460d8c1a1e028cdc08d07fe466a8d1c4c10bcf01bc1fe84448bc7179c06c85e2a343130427b519f80d203fc03e519d83d2182426185e8a337120425f8468a333130422151978d9a1cbc8cac5bd0f01464e462888791a6221a8c8c72f231f1b348c6c5b50f01462e39e873503d607b41be5189889e163a8c3c66b05014616461918391ae23528c0c7350e5e16043ba517f824a068a285c5090a1600ca140c237050145f62e185010b1145ee633856918d5) (q (ReplayFast.packedGroup 6 0x4f7e3cf8072a69b14d40ad51638c5e4d328a8d151095e12e48a75151a2c612b48a846678cc2199c39f53dd8b7248829edc5bb0f01102620484070e7d49163218079248a09ba9ecc369258a1f3413653d7852248ea9eac4c108894f4e2dd81c6a7a3141429453cf90e216229e6c22725ba491413653cb899e11129e4c32d06a101160868044a5bf041496f53c7895e227a9e2c06b03e2036a9e1c29125c94f063d4885509c14efe36286bea77b0d943f553bb803246aa9dcc70d06454ce60359338a76f1e8c96a53b58e2a1e029d9c2df0f014ec606f803725a94ebe2c28194a75b182411153ab8b721e029d4c2e10f014e9e1e78335075d4e9636582eaa7470f2406d53a183ea4c9a9cfc1f5237d4e7631386bea73717dc26d539987e610c29cbc6e701b54e563648780a72720943fc5391822a05b29c7c05d08454e3601c8072a71718f422253898402024c9c3c7ad0fc10116022834b02614e162018426a70709bc0098432a7031344379537f87fa110a9bcc4cd26f14df63e68272a6f71b0c35f52e9a5d2136a9bcc55108914d769ae923aa6ef0d9492953758dee1a729b9c55108854dc62fb8200a6df1304279536d8e221e029b5c0dd25c94da63a087808f831f1c3e053678a72056a9b2c47309b94d8e11592a305694d868e38260a6bf0fcc219535d8fea20641cc535b899e036a3fec2ef0ffa0ac29acd23b0f9a494a9abc86d0b114d5607991aaa6a704440e787ab26931f4c0c853298f464b92982c3fd084d4bfe36382e88ff7020c16082290ff54bee07a80ab2692088a201c40308021cfa171c2e30f014bbe039924724a54bb63d18072a5cf22042fc52d7a4821e9c03952d1a4821e9c972438182ea0de61bc873707014b269408432a5431db41ce528b90420f123dcc06d0f711fee17787faa4ff01fc945426380ca098a932c06524c919460378650a36f016c8db479989661e623c6c0670f19496e0e8925aa34b05048d2527b81d6136a924c4af2491473617992d091af021497648d385fa4c12468c0672541233e25a927a919301fc96448c18112473245fc1010649054e0e8815280fb01bc03e48bd80de4ca245dc1d125dd22de0e892d6916b12b497d48ab80fe4bfa454c2f724fd01ce030807280f3018403c419181020642136c06504d9025603f8094812f01fc04b42b181060ac20c9c081032506560408194886b019c21a443380ce10ca048c07f0121114e04284528863019c218443980ce10e221bc067086d09c6032827084eb019413a426f80ca09ba139c06504e5056e031815a82ab018c0aa415780c6055a0acc06302b11146042845088ab021422a409380fe024a15ac0830569115e04284568567020c15948a3919222ea448c8c911212196464886491132324444484391a6210a3c8c8c10f21205e46088168f8b23043e2489f919e4b9a441c8cf114520de46788369103220c4404875910621d242fc88310bd21264418848913322d444f4893916a224a423c8b5108d222e45a888a9023235c408489791ae2262447c8d7111d209641288aa90f7209444b4879904a21ea435c82510d5215641288548f2b21e43ca48a790f222a244ac8791129206e43c881a8657229c1954869914e21a240cc8a710311f9645387e48f1f23443c7482791a2209a3f6c8d10fd91ca645f8728902722f43944811916e1ca2195c81106551e56409832a802b1e5400a47918f2200523c7c78f00294a7e0738061253d48ee032923aa4a704440319252a69f073c9a751b98e8246e28ccc06f2331468607f91a088d3023423440b1810e02c2056c08701590d563a28354a30f01b48c3427980da09e2235c08d08d511be046846e84fb01b413e427b80da09ea13fc06d04fd0af604582bc8a571d0c295444580de11120b6c06b02d902ae04380aa8153021c05440af810e02ba297c7430a5d14a63a185288a5b1d0c29643538e8a0d4a1abc74506ad1dce3a087728eef1d043bb517f811245fa0d1c0890345111e0378446889301bc224444380de110a8e7c745239d471620291c4a6a303fc93b428180da0a023fdc7fb05614a7e94f8072a69f020408681a703214d363168032a6971b143c0534989321832962c1d900ca0da4962444b80de112a970c28d25c14d1e2f485eb268b14342d3482390f2208a78ec28b1e394d0e1b287f69e3b0a4478e53418b8e2e1a41fc825107d1f4e46787d282a7042c0a9533f811207bc9934815821620528d6c04f23594cf65918b9f26770e4c5a6533983ca036a99bc4d1261d4cd60af8126a66708bc12e53318e2e03f41f58324a65f131437847bb8bde080a063c7bb018d4cb607e932b8046007403e5329820a4a42993c105264b130c06d4d598a723562945d28b0129495638b869c8f7301843dc80c68f971bf426e47b980c21ee446087cb24a94c8e2278acca60720ac3cf479980c202143cc927ca5831f54416482fa582080a3dac0c70f72230441787b5119e1e7c981407b80c21e7c03d5265a4ca031a91dc2f724754c862fa8202a63f041498d531d905a20e64688838a637022c06d446d811a11b298cc291262f018403bc0c70f6a233c3cf8077000a098a98ac31b01b501d60308074a4cf031c9338154a627031c3da87b9119e23043cf882f00eb01d4003843088e302342385311a3521382987c06d01b54c160ec80812609) (ReplayFast.packedGroup 6 0x1034235421789d6085cace55a5913221caad1c06d04f600a406d474b8e961dbaad0c7670e7d567e30e8634ab3b16dc30a559b83ce4c6aa63c5c5298e1c9c39286a92b3348f43c254c78b8a531cac555978e921dbaacac77f038e071402980acab271184252559190922232ac7c7670aad563636a861d29061aa2ac5c5c50b11562636986230d51561e36680a705d14e76046808b273956161f483030e05560e36e864cab032224458557f806e49faabec73d06a155ee35390dea15f0d8c857555d90c214ea4aac0d3011a022c399875d2ab9240e4aa812d12054026124900906ca42c2abcc2490c7540e613494209ed340e47b484751ec540e623b8479207155de3ae8772aaeb16043ba55738aea51eaaaac5b52aa955c610f83eaaadf460c3c35559811a021c01580190d8a5562ab6c1290a3d55ae20a8634aad31054ab3c7292acb217c28d55638a3a217c3945561889e45f2aafc5bd0945557635f86c10d861bcaaadc6d10f0d55563649554aab3109c2525547810e022c18c9546aaa3021c0449550aaaf16cc2b79462aaab023404384e90945554e30e8636aaa316dc10c81c6aa9f1a2c31b554d89fe1472aa5c08d011216b428385a6aa9300dc039464f8c9e1cfaaa3c6cb05d1551612494b0a83712cca0d5543a35a0fbaaa0c5c50b1554fe0468089268954f601b953ba5aa4b1c455553984220faaa9bc213038d54d63ce851caa67228c46d5531846e09eaa97c2a10c662b42a96d2d32a57491c3f5552982ce1414294855b0aba13342f35527847a08fc39f55258e7e08fc1d75523a2fa15a42e1886f10fa17eaa90c08305de1ef298ec4b307ee10e498e8456aa3f181c2f5551d896e0fdc3238438aa37191c21b55198222499aa4ac46b08e216bca4a5517810a12d444f551585fa07849445513aa2617c42fb9092aa27451c2fa9090aa2303dc16a80acaa1f1d443c3550d8202542e0f380daaa1312243c05507820254160f480daaa07133c22455018d861ae2a7fc717098213d2a7ed4fd1e4a0a4486e54fd854a0a2c1518f10a9f71a246a654f98d0619fc6a348d591aa230aa7bc50d289153d630e8638a9e74c6c06d8089075d53c623b84751e9953be381879b11954ff69fe8430a9db040c07a8f52a82f12b4a0b8436a9d71a9c3fe4803904a200aa74c66b04f9539e0eb8111032102469638090a9cb042c0888f3ea4cf018c93354e380ba00caa70c6290eca1cfaa6fc0cf0de1537618b86cd29b7027c17454d985de08a416082b0a9af12ec31f8432a9ab033ca69d32b04f5534637e8314a99f07ac08e816ca99b15042668448a913131ca44526d83a249b40ac54cb8d5653261df82ab0751531e43a88df10e6226436a86a90e461e12170c2e101ee02b2370c3c7066a0ea22e7c5cf0dc21e12a62c5bd014e072aa60d4c129862a8c3458c46a9871a3c3448a9aa983314ca5fcaa10d1a3112a5cd4b907dd52f61f094aaa97716043bc54b9a7421862a5bc18b296b01348d552b7a94a15942e394af077e216495b54b386c64042a58c61b0c6d52be27e85650a3952b630d86d90c6e19344478884a94b13f4a52520789fa15942e392070a39490e30d9242a9571594a54c5c7255a529e2fd888111bd52962b292ad0a3a216c46d54a38b0216dc30954a1827a0d4aa4fc5bb2881527639b9498a9371a343b75499828a0d4aa4bc5b30a51525628685a2a9271b543c35491877e4ab2a47c5d708d552362838528a9171b0c3c05489880a1112a43d3a107d5521639a8774a90718d4a40c889113910ae02d84248843108400f842aa8ff03e4056547d89160ffc211547b8ebe1dd2a3cc5ad0a0e14aaa3bc32f075d51d642c88870c6a1c9c28d54738a0e14b22ffc0a70bfd51c61978352a8df1b443c2546d82ce51ae3b38560a8d30cb4a2e54678ece0df2a32c8990d5d518e282852aa8c30cb41aa545f878e51763b3945b82ce0df2a2cc7450f01515e15c83aea8ab158c30846ad8daa1ab2a29c7310f01514610c83eaa89f16bc23085a0a89b16c4a24544b8ece059c2b9855aa893066c2d1458d8b8a1632908d21110e1511e2b5851d0a3604a420885ff8396129c0fc84d50bfd51163978780a88713bc30a4217842e082406d5441827e14aaa1fc6890edd50f618c83eea8770ae435d543985720ea2a1bc32f075150d618c871ca8670214041942aa863231c44e542f8b864b0c43792b790fa4adc2fd542d898613bc06d542b8c3a1abaa14c6c70f01509e27f858ea84b0194419928324824a24005826ea5e7021c97954238b5e169aa10c64d1126204aa0fc1ff270e02428dac46d08e20ffc8da53ad82064eb2a0ec7ad1059506e1fb94198866505e98180729f370bd41808f9a8b3713340f1854927ee166c10b85e4a82b07a40819324a827018c29c88cf23a6056aa08c03f00c60384a068153281f1f1c3d5540d83660242a05c74504bd502601e80e9054e01caa03c6270d71501617983dd28071ef441183c481c7038c23c8043012950062db81caa7ff00f421993fda6064b529fdc5df0a1a16829fcc6cd09494fde2cd917ea7eb033c37986270de14fce37c863f0dc54fc61b187eaa7df4e5419153ed81224e1c10053eb81fa4fa602891aaa7cf07741b487ea8bab14342d585d50b414f960b6854303194f8e072804308f602529f0c76d0d291ff616082290ff9))) (q (ReplayFast.packedGroup 6 0x4fce25d93f2a7b30bf49ec52e185e24b823ccc0eb0f31596e363965aa98f1b54a6355bf83b656faac9c5af2b254d360ef934ca947084ca51551b8976546aa7dc67f29f553fe08294feaa3f07a4a8f52cf820a4b3aa06c03f28194fc60ee93f0add70be4157524981de49228e6c0ed2399235e25b88d691a30bec46848cf80ce233a464c03711915b7e2d896deaceb16b4b3a56e980ba59e2b38c4ab2ce159a60f79668ac9b07bcb265641aaae5902b1bc03f2c6d58162de9604aab316d4aac56e78cfa52c2b72c3c124195b8e0fa83cea9ef16c4a7b53ad83d24eb20a9c06302a501f607e807c9157037c45556598ca659629aac04b26a94fde0f793f6adc3017421256d78d961b0c36496d52dae033c05780ad2dba007c23756d78d961b0c36496d508da11acb6e801f01615b56b6b96d4a89311b4235840b289150ce31186ae934b191caee458f81020214041886d112e50cc35789a50e4e163ab6fc19b0b495b763bf96db83365b662d1873d075d5b5e06782bd006211aab6ac0ad2da7007415e56d189ae17e2b67c57d0c215b3639b83a8ad970c0c1f656c984325672b3ac19b2ce95b1e19a837aaa9f092caa756c586060fbab61c3470c6d5b0633d8772aa8b1a04aa256bf805a006c12f5313a626000400693fcad7b109cb088424ad7708bc13e56b986ca5a82b5bd41904e15ad639d8674ad6703a4aee56b187e600f4148836500f21e7c415924f0866031413952d7a5ae09cab57c36512b15ab692392d4ad571cf41bf56a9865e0eaab53c3f308695a969c8818cad47132c35a86eeabbb5064aee56a1844e0a14136569f89a25a760fa85e8ab6308acad8569b80b20532b4cc41529e95a5e1dd83bd165d5a562d9852aad2704140808616ad231b6436a8d4a8d0b1a14341868f15a51a1656c86851a9d5a3e07e8324ad1b0ebc16991dead172fc468a812d145d5a2609694a4ad0f35243478ad0ad0b105456356838cfa1a246a74091806e0242915c54924555a0631d95810e0559fe06280c304da59f63e68158acf7089c17e826cacf30b4cb3bc23104b959d628385a2ace718ac01951858e9246143c2567187ea11d4228566f8cae4f2a048c0df012201cab36c0e700e559ae32c827e88370124319841aacd313242ce85e888bf1b14316845f0d71091eb34824713a2092c4ef4247848e09244fc56699372272412689baaccf0c7c3658324accb16dcb10566381d201cab30c08d00d60ddc1b792250e7e1034019565f8ce619bc1bb876302d959760f883ceacb70ae417356598e661cb439c9657a44a09ea8d3c2f301e21bfc8d3565580ae02a24d0c01f088526464d089910ad2263a4d0c56b0ace2682aeac6472ba9594e2de81caaca316e4296564f89fe146a9c4c03f2711587e113961e8913009400b8489084959362ce81a2ac9701bc035872f0e861cac2b08582ac93182c3c05647855e2004a9056458366507e070941eac87474c21c564180d601bc2ac80d701aa51e42f4563f83be58f629c8154884712048cd9479084558ee2d784a2ac7301bc00b80232816398ab1bc1b301c2024ab1ac767070558ce3e287d6a71306cc9c4563180de01b43b18674ac5f0da445b44df8f2e137ab16c22704d958ae36c864a8f3b1e743b756298e6e1582b13c0e9051a0bc444f92670f3e000c03956258456098a946c2f725194f3614393ccaa531d9ca945623802210e2b10c6cb0f01587e14195deac3b07441014f31804a005c3a184269dcf3cc423c8ee6ac37066caec56199022230ab0bc83125064744944800902a9585639c87330ab93c967928f10ac271d148ca467785fa4c1a339c6770e6619cab08c5b928c5583e7a0960d83a23cf2b05c7490f09582623086b8ac0f0da417e926cac0b1b3405384a6ac07035c0129012aa33075ca8c50138d921b0c235487f90fe404cb00c95912ce0e2c4865013a02621fcaffc967076624caa0cc013000a5062779c881295e17ec09481f9030521fe779857f10fd57f62398428abf7186c31a487f9de621fc4bd812912e615e495b897690ff57ec779856300d601a44bd89730af2060c4bb81f910fd57ee035806903060844afd9209126557ee4b9812d11dd57de2d794589de73bcc036806b2bee415c87c8365242a2562afcc4fd0a353bce779890ca0271d84af44ef380de01b403595f70ab23bcc87795f920253bce035806f0ab20a447798976a7ff0fcc9ff4f2d80de01ac282855c9de701bc03580691e6a3bcc29b8f2cabf314dc4bb55f781ae0354a3d85eaabeb09d43e6815aabe74b9c46f55f18ec21dca792c2831e4957be2d8819b038957b6169831eabd716c43c055e980da01ac196837eabcf165c23455e5a8160baaaf1c01d04f101d63d2883100e957861ec828b0629577e1788262abbb1e3413755db8e721cf412055d9866a0eaaaebc2272bab0bfc13755d3a5da213aae8d1c90889573e32f88b2ab9b1bac313866eab9708dc16b82bd0d860c8aae4c0cf0de9571e1ff8468a49b074c1ed924cab8b489413c483d88a61b8c453883cab870f641528314ab8302a48ca80acab7f161c0ca55bd83ae04440ad55bb80c6077c3de55b981ea06f405455b78a1e56d6206873eab67032c06483ff00b600caad8c2f704e956be11b82bcab5b04842a6816cab571d148d94221844213ac30a55a9a5e646d2ad3c4cb0d62) (q (ReplayFast.packedGroup 6 0x5c9423883ff081a102c2268c17186227f45f08c3b284e21bc43e85fcae4b13a48da45fd83fa17f43be84830e3a5c9439045fd894e13542fe572787760ecc64d8a17143651942c6572197b22f74a1394658c3a51944394e998e3a1c8430a87810e821cac2b086f50b0646ac32c8e991ca618e2b8ec08d06325c6c2388025005e102c20683ff2e3a5c84b91877d09061c743908fc307425c9639f86550de95c8e3c084a70e6213b49d183aaae430c64b8d808d013e123406d878107925c7e39883aaae3b0e940d181e307d95c6e272971989961c7200bd197002d085e10b931aad4b5a940c55717adf22312a40d4810d5d465e2d7819b232e168aa2dd45b28655c5636a868923095c4ea188c1e802f005cad9571190be2334acb570fad223542b44c4430cf15a0e2b18774ab6716bca22d4450b4550fe36a922ea4ff0e4c6664c5f8726317a505cb0524fe50fc50f838d141550fe09694a50726337293fca732d12366a70bc37f079d25064ff83b717c524a66278c2518861d242b3943e9203226446e878691f330ec4fe8c1711f2309247fc3b724fd23ee5ed89eb17ae23e6a5281b5295523c65ee8c4711d70e345e44017802e0e0e22d845d011a0e0c47482b7034216bc4a04383874a16bc3c0872b074e24a42cf845b0556023422682211d3e01ac036806f0706158470b874111e20eec47d88f911fe240447a88eb0c3a1ab43a484fd0652516e451889c9c2f13a410f861492a31b64a8749298b3e16bc22d845d0556023422681a1074e0e9415b87811252250674f803309d6027c30a84a70202385a494c72b0e8201ac036806f128225244a889390706158430e8749125224ec35784fd113a228c1af835b1c6549b6276831b1c33129c70bc05d05d9326e1dd83b314312c166db88f7872633b231cc9f7076e2f6a245c389193506766db8389193d005e00b85af0f02067460883bb148106763a082b7074a068400b819d08b611740468473057e122c47b8e9f00660374082810301fe13b401a82ed0de2016435186391c2e3864a60448b8e5a1cac3a082b7074a0e9c0d08017033a16bc22d845d011a113423982bf094e104447b8e9f006656cc02e805105da0c6c18b86f10d465c3c582848b04f254c4337945b08853856031926c89171cb439587410ce2122c0968a5d14c65a0cac6448b9bd63854032848a960b2c141c88cecae1f30dc61d8c3d29825632b86d4810c6d5c2e2b58a36ae13288c1ca89bcae0f15acb82c3b319755c0e67c8ac3872a2b0ab80c56b1aa55bfe1d98a0eadfb0eec1d98a1eadf723143b756f990b2226c28d87270d5d5bde5ee83b713f1284eb7b83bb0766284ab7bc9f1076e2f52b7acbd1125b0edc4f648ed93fa0edc5f048e991da24b41db88e891db0eec1d988ecade346ac0c2557f8712282262ec38918b950262b28caca4ff28047e2c38d13d13f0e18c83e89dab217ca574ea3825a07f47e183d91f8939261c48c829c4f045c0a64e238712282a6fcc56b0aca34aa048c1e30445005e0ce859f0b5e116c22e82ab011a113423982bf03420e9c1d282b70f021d0400b8e9f0066037401a8091020a040c24080ff09da0bb437880590d4618e4a608e171c3237e404a87af0f46388c0d996f09c47392c72494091b9d37e66fd8dc71c0e382c6fc8f9b03c201841538ea29c331d0409689bf146a1a3c51b4e179c4638646e48e271c2e078403082a706023a8e25e86fb253118e672a8ea31daa382474d8de71db207541798061097a49fa048c03501ba1d041558473057e129c208805b00ba0144176810106361bc4351805f29824b9c04a87af0f4649acabf80910c725bc64e18a4b0d1e292231cc1b31b9e3914150807881231d04351805f0e5a1cac096812b14665bc430e96830d5e19c4337889d04f2110c44483590a62059c31c8157049602446e556f18e825a1c5355683a9f65a0c53a557f9c4638842fa8e10a5cf380c70385f51be1017e72a8ed50bea3b2a00bc72b0e821134239801700d601b4037814d07061584b7884d509024b9cabf806f00da01a402f87412dea5bdc0968901071223aab7bce231c32386c70a8e1d1b92078402182fd0972037c93f56f580da01ac6fd8deb1bda37d4096836911d54b9e49c89412de6252449d861d0d5e171c97388a0ade33cc4253557f93360e244af448b9c46388470c8e151b9212bc07281e105fa55fa0cec5af08b611742458485014a027c0ce808d11ee3a7e0cf80da91ef24fc1dd88f6833b067474f4e53ade217c42fb8e529d3f02340d082b7006623c647883bb1271067616a8e9f0042067498d4e9f829a3a7ab25c39314e53a7e3c0964b1d3d451667c8c5f8712317a74fc08d22893a6671c8e7d1c9e3a7c74c962f1bc1592e1d283e8a28b1d0415b819f0066088cb258fc92de23b1a847c6ad13fd3f262b18fc90be217dca8985191f953f267e491450be6423ab79c56b0aca30a2b78ce510bea3b3ab77cbe51fd61a3454654318ad62fe27f5cbe517c22f74acb861d28621aba7e4c5191fd617cc7e456ed977a0e345fc483d896e20f29f6c0e127d94f960f993e4a48b0a5492254ad8cfa52b29c4c0e1271157963bd95e4ac571d44b15407581d601d2af0c2f32bc14d0e1489342ab870bccae154d181e25342a8ac0652a29505e0759416aa5315cca94525181da4942a09c1df2825) (ReplayFast.packedGroup 6 0x285a2bac5752ec31d7c2ab545b8c461d44a2d575b850a1932babc51f2e9f217c44657439b520e4c672831907d20fbc10d971b2b355c862438780ad8713fc2b597352c9621c28c8c9fb076e2f7a8a2d74f13e9423e1c98ce49daf059c2ac4d878ad634f2535c6830e95298e1be8a6183d604740d14a5789fe2274450885b10ea5d924a0c38d1799239eba19145002e47642268a0b11cd0f564a083d514b2284c1dd83b3142e295c50d4a59877629261d98a2287ab284c35686d5113a226444d88dd115e29043a48787077e29241db83d513f2294e344870294932f745ec97210c3a13fc0c7975a948328041db8be49283361c4a04a218ab2059c5e548e785560d6c2da91910f021cc439588e72ea624dc50683bb1496290c356861d0d12227444496c2941b1cac50683bb1442298427f97570d5928862b185670aae28a2506c72b0776296c36a8ed70b9a29442bb8556926f24dc50683bb1491283615583bb144229ac52c87490c3a13fc357889d1142228c43a8329284e28340c78a3f878e5762505c4cb0de124de1dd8a7491cf0d6c8c882bf1416239c60789f1126e306460d8c13076e1ab436a87490c3a1a2444e88991136222446e88af0c6e582c2e787870e021c0c2e88a5291cf464415f8a41147e27d44738a0113f2423c27f861d0d121b543a4889d1142226444d888910ea23744578637284e16242e787870e021c0c1e981db14a703c414b82f3247128fe8c88a3f14a61ab436a87491142226443a88dd284e5d7c3c34a53985a5d9c2b185670aae307251fcc3509fe1ab444e88a110b621d4a138589035e173428e8a3f1851290661989ff188a13fc30e86af113a228442d8875284e16240d785cd0a3a309c51fc5630aad282e6288c43189e30c44fe8c170e921a2427f8a0b0ede231442c886f2ec9282e2b185670aae30921adc35b141628fc52083bb14ca29745318a5314af1ab43a4861d09fe22741a088a2948329041dd8a570ad6531c5305757913a592e42d8a7186921472530d76714a9295ea638a5a9417282c1dd8a469417282c1dd8a60941729c41dd8a5714e6282c5344a719b4e29c46e29211ae6a13fc2b5921086b7592cbab9761186e30fc61e8c2b0c3a1ab436a87492ece13fc44e88991146158c2b388dd183e1e1c2ac835b02ce2f1abb0d7612ec615acbb394c718595d9e30e86890d5e22744639596aecb509c0d7851caec7531c61a576198663114a32d4652e69592e6288c43189e30c461d8c1714171d242b586891415287eb258a1eaebf0efc0c783aaaebb0ecc6685743802e45145155599ae86360c6b8875128661714acc575b91460c9c1d555a5ab4a5cd2bacc8af0e015d563a886d90f0928ae3a087810b6a0aac2268a2b2ea95d5e6078c19298e3042515d757147e28acb9dc3bb145928ae52094c7077628aa520d73b1a8d28fe1dd8a3f14815cee30e86af07762284b9d8a58aeaf2fbc5fb94c717d95d565fa9753877628caba8c24b15a95d3e1db8bd8ae9b0f341be574b8eba19baba3c44d2dfa5cb431c8bd1076e5d1ab7ed6fd17e9361e1dd8a2187662882538ca71025a361aba4c5c70a75353636a86dd1a995d1e4fa94c713fd5d1617e9342947f28fca638a489b631b5436e8db0ae871b5436e8d82ae8317142e38d6098971b5436e8c4a9a1f15a46874a0b8ede13fc505573b90ea5cd627f958aae5313fcac5856b23f2565ab8bc033067a5c0e288873e91ff132c22c84e501b2033c06b971d055611349b4871d05aa129c20888ff0c221c642b1867b2dea0eccb818a130776288ca35c7492e2e1dba47fc71d26d25c748ec844d044651acb8488fea3f713fc8fd942691ff0b542539369055623fab77ca99071e2f1a47fca1311fe0f3c0b486392de65cd4b7748ff8822284cb9c833d0756063cb9488ff0c725bccb9d48ff82d223fab9dc3b713ea2804b97c9f913765cbca135739986230ec62884ff0ad6562c8fdd1fb0a3551ae16a84a72e3a0adc8ec808d0066068c02d805128d5520630e94810c6951ae9b487810e321cc4395872d0d3e0eac33c83cf06e2060a0b4c51102d251aab99c3931b513f265099733076e27d44fb8a0113f226eca138fc92e5f1d24b97552380ba109a8a2c0172e3a422eb9696f4a0732a6c6168c41179213fc31187510dba40e27e5c47107fe0b54012808d063600bc00f814d094e4ed439891ab0756566c9e281829d47036cacd81e52c520eaa641c737075523b647683b32e76326a476c6392e722f645f2952317ad06ae15581ab11d9282e8fc958a83ef0aac1d595d903ee0c9c7e58a0b0766326c50983bb142e288c50d84ff0e9218748fa958a941745146418d77193e0f040b28a0a99073a8c6418d6f2116291a7e5d73f035723fc5ec89eb17b65ca42e281ab035e3f2ab9fcc3113fa2f8461d908b17955cf630a87812b365c7ab9dc3bb142e288ca918a14ae730edc4fa8a012a4627cab77d6ef17b95cde07892f69d473a8cb255735876e28041cb89baae672f745ed8fc92ddd24b6496970987660eecb84573187263342496c44d125a2fd2b97d1f9293527a64dd838f13d15bc6238802f003e0534206840b0e824da439f84830eba1bd438c87712de117f62fe972d87660eec50745fd874e063cb8e82ab089a17f4496c92d2e51422e2e281fd0782422ab95c39715315ca6b908bd48bfb)))) (q (q (ReplayFast.packedGroup 6 0x1cfc3b88184925b238c1f68d7b074e005c04081a301b207acb7882ab125917f606c85fc91fb0fb46b688e31af60e9401291d9002e0204155808d089a23fc9b4847101b6102c1ff81eb094e0b5474c9727135e26a447e8999136e04b490848e9819a35e2471c3ed089a0aacb8e91d914560d6a1f6d5b3074a06842d7845b08ba0adc00b807f011a238c24287811c0e37ec1f688e900663a7c93686f111c31e0c70543ed874a116c04688e11d3e040c08283ec91c756cc0d085af08b6117415b8017011a238c47480331d3e0294253805d05da04043c0807f25ce326c31c48e3ab6606842d7845b08ba0adc00b808d11c200cc74f80a5062e3862470c8e3077623826dac5b9090212fc29485090a0e11c26d6c75d0cf12abe1c48395155d36aeacb85c511a9369e3448bf69b4711c425f84a69b3f04dc99a4d8d81b20f3a27cc5fb09f21dba6bdc1e3044635e60d180cf005e11c26bac5c71b1935b600d801f034603642384d678d12354a679c3ff18b5317644e88892b3d316e2bf8528932f0e5c549493987260e5455d48f7aee22f6a473c3932ee233b2463c01f04bd1ab610883ec802f239c00b82ab089a24a44cb858d918e23dc2c686ad12720eccbbc8ccc934f0e4c1c48c5692730ecc66946ad8b1a23dc4638929055611344d395370d5a11341c98938934f269c1d9977919c52c061c98c5c94430e2462d49b58726338a4d3c3b319cd163647b88c7014e00948ec82ab089a49bc4d380a70b7a0aac510858d298e1ab44da8d748b1b0aac6bf8d792856566445088752b1616348be84fb031e359c0e49707038d28866b897791ad926d6b7c8a20934f029c012926f014e11344d3953728561ab4bb88dac934f34d4356889b115e288469748f7918e24a405385bd004a23dc4d383b326d233524d3c5bd089a4da49378d8b1ae6531c6bd4939a85633ca47bc8c7055616f49b4844d11ee54dc357861d0d5a36fa47bc5bd26d234da463c929136a231cb988929136a231c05385bd004a023422689a72ee223dc10981c7127256724d3c9b51252423c463cd19014e0094937844d134e5dc44634025804a5dca463c0a70b7a11346d58db50d1208440e3818f284e21c44638d872b2d269e05389a71b46369c93787490d12367c2b5876f118a511c44387272a9e2c024dac9290b7a49fc4da93691b1126d62de89b526d25c061d98cf8936b13fc05385bd089a4da44da926f1b6e1714b9a887110de216c43e97012e855d762878032a4ff16f49b48da8932f005c473892923b20aac2269777132e56344d58ce128d649fcb91c0a70b7a0aac30e86af076622744508899111221d446e9723199613a4b028719082219ec31a57238b8a562c2c6917d2c1613ec0c78cc70dba07240e38ccf2e0f1d8c0b78560a8d75634053844d2a6e5dc4a1583930b7a5db46754ce1ab1a16f49b48ce107663352670d58d089a54dca1585bd26d21134670976d1b5d338627f85c52e6a21c4437885b10fa5c1cba149abab1a5ddc4d58ce107663322670c5bd23b20aac2268ce109d2581430887190822158c33d946a99c30aac22683b319c2338c2b5861d0d5e2274b2584fb09fa0e2466b946d18b55636bbb83192e465c6c0128470935716f49b489ab2e463b5e1d98ce8932f005c4739777125256344d689972e465d724d6d777014e16f48ec844d09fe26b4b9284e908b2581430884110ac6146c213885700b621b40e4818f284d26b62de9369014e11346539771135a5c8c5824ca789fe16f49b4844d1b6e26d42e2958b2e4621c443a886f19f2216c46f887d2dca329c76b97438bf614740fc812929893b5e2b185651dae366aac6c5bd26d224a44d39742927312fc275976a92530aac226893912525634bbd977d113654dc4578c131832306c510c68914415df6357861d0d5a3112bbdcc2d186a30ccbbcc6890d5a2884b7cc897115956362de9368aa6f13fc05385bd011a113444e88a110b621d4a13818f039204a428f84112c0a12fc23880252df1288636a958d0e02104426a96049253029c2de91d9089a310c6188949182e313c9b48c510bfe1d24344926f17c254dc0c7942710e2231c494876f071a158c510526f8b7a023410c8221038e56740cb926eaedf2f541c68bc091d723ac5ee56f9838e040c49fc20701b524e62de91d9055611349b4976f2eee24fc6098c0f1272306c30e97230d5e2f5444e88a11132222443a88dd2df2304427496050e32104433d959eadf317142c6921b2dca063c1df95d9178124fe2de9369089a24fc27496050e321844208867b0ac65be4462959717f124fe2de9369014e1134bbc84ff28ca1d24bb88c37127e1874b9186af113a228442d88a310ea0c9ca138589031e17340e481c70756307c09481e70a3a0f3c2b18ed6a8cb311ca328c3eaef316f49b4844d185a30d4615861d0ad61d24357889d118e526c54b5777814e16f404684cb08e200941ff960509da036c3c081970e62071c0f383aaaedf30c4bb78c16aeeb083c0e3577381ae11c22ffcc310bfe305aa23c5bd118a233442c8881288d5dc627f85bd2e6a21c4437885b10fa511abb7c5bd089a4da42ff976d89d2084c30a45ff98a216f461d97390ad65cd4908841110de04a443e85feae47029c2de808d063250d4b8d848109da5c8cbb5c19701b55da62da9368aecb1d8c2ab57638726) (q (ReplayFast.packedGroup 6 0x2caa521c31f12a526f61de8b1891f300b415e41f780aa02aa05ec0bd11c223e44de93690b2e0eb41d7833b066a07dc64c83ce83ef033406c846b003e02ac0fb45fd934e306c2fe8cd4934f269cbb749bd817a23844de88f91932284a50cc24b1589284633f874a937b26f405e88e111f23264b7e49bd958602f447088f9193231244718a4314ca288c5088a1913321cac50d861d082a26f451585630ace155c50a4a6594ca266439583b314022ad42b185670aae27ca532cae114c90e0eac78382948702f447c8c9914852af61ca8abc8b1b0e4c2c643838706155c1e796cc958702f447c8ac319330c644a982e705d211ac02a803104bd312639e859f075d2f7e36e8bde95c30e4c4fb4ac391c25bf44708ac314932b845248a0095c30edc1dd8be4958702f4470856b14862ad41c98a1b1422187420a8a2b137b1a344de4ab593f227bc30e84151456293e34689ba94870edc1dd8bd094831b4426a867b0e3128ae31a91932b2d285e42f8520941b5a64505d59108fd28261c78a8c940b2f4c1c68bbe936f0e4c56149af87222b824d6c395156926a61cb8a90933316ac3c04953897e5c6249bc5150342168a47cc93711f223841dd8a26926f26a449b88f906320aac05e88e1089a26b49b48597147e47f4ba9942b0776227445088991112212446e8999140a28e43aa86dd12a526b64d4893711f20c6415580bd11c211344d689af14e6264c71149af877623e24d6d42b0776227445088891092266451e8993071228124d4cd4511f223844d483bb148526a649b88f90556238422689a926d2165c51f91fd07762824533832928b613f48ff8a4e935324dc47c831911c20eec536957f13270f1c1f448f9926e2fc447c8be892a7254c3c348f9817a238c47089a913fa301c4c98c5126d216ac18c83e9077e47fc47c49ab897e11aa4c9c415129211343a489ab1892264c2b18567184a1434bb249938632113447988c513261dba479c84310b223ca4d5c3190c3619fc31a8885111a0fa48c18849077e11f4a8784d50da250d24d4c31905561134a15889d114222244248be713331054b4c847f0486023c17649938cf61c84a1e83e9097e040cacd4953877e0fa249bc8e1142624dc15580bd11c21134b7e83b30776286c508942b113a2224b4c824b1379253e34b974a9287159c693493791c25bd2496c75f125315e42ab48ff93de27cc47ec4152bf123ee4f789f9082a5202479c521037211fa478c7630cdd23b619a94e091d3310c3468a9e91c71014263846a91c316c431cc19b288918c626586f48bfb0e14643458d87222c1a1f6c385193105a6551838b179d02ce00b80bd05c602cc24682eb2d7e05a41ea80d903da11c411988c687ab068c9d3416987520eb419d8d6d04bd02ce00b80bd05c60094046844d26d205a427486150c221e041ea85630e620ebc0c780b309961c6433d8a132e5a29048a2959723f2509a0b4c017017a0b8c0b48a1287070e0c0f681f12c520eba1c1c3a9075a1cdc0f5856082d3005c05e936905c611341c1816887ab078c0f383ac87070ecc1c18c9a82d302f40b480d908e2102c9b4801705c647641ea83bf03da07c41e683af0e6e158447d8a41076e3f121ead36905c611341d483ad064e0cd46bd973f0c7223c430e8a41228a1d2427f83a7a3ea5cd20b4c01702d20d6ea2983ae82d34da400b80bd05c647640c781a3067a0ea41df83cf02d2284c226835b193611341ad83b307070eec51196c3142d0d6e31c96f311f629048a283b72e5d0b8e18c82e705d25c6c24682e308e21cc401783af03570ea40f681a2817b023400b845b0b5e5b640cf80bd035507de12f82ea83571e04398872b075202cc035806d1c2d02f62d7845b011a1e0418c94dd0e5e0b9c17485a3014a067c06d802304bd02ce98a94db01b5005e00b80bd01660aac226858d1251005e05e91d90166005c155844d12525634bbb81ab13563384a359723132506ae4d489ad133102f68cb80b3802e0aac046844d016616d49b481ab004a02f425f848509d213ac06d8a0b03ee0f54b7e41f780fe46341e48e0711c237ea05ec0b30356476400b844d017a07dc505918d0e5e0d6a0fbc0b3035600942da88ff2e7a027c8da40bd816606ac8ec82b7002e11346b680bd03ee282c1adc5b526d20aac8c686110ac60d6c1c18937141a0eec479438392a6253cbb3894286b75d4c4a541f7816606ac01285b50c2a23fc0f195a883570e0cad940bd881604948e484708167005c040807f0166120c24280bd1bde1e0205ec3ed0166120c1ad84bf08e200bc0d188e9003e12142418481002e01fcb8e85fd05a64ed438b91ab1bfa37cc704952f1b8d02ce1f688e32e8e0e9c1f691d9002e1bdc05988ff035611c404f9274816702cc00680bd010201fc239848d1ee23dcc7bb84dd109e4a0c3d184310a6614e47ba8f5d01660004040807f02f24b5476e41ab874e238c1f68025002e0204155808d089a23fc9b48fcb08e2036c017801f029a07dc0f383cd03565c9c62f89b683ef11c4017801f029a009404680db26d211340fb8471081600948ec808d089a07e475188ec874f238c1f688e9074e5d1a1add1d9055611343c0874106b50e9e1f68d6d1c4e238c6bd83a7002e0204155844d11fa1df4243892d005e049408e847109961c6431897091f9118c634b86312356) (ReplayFast.packedGroup 6 0x531e1d983b91699520650c8bd128d7511c6bd945b876a2cbaa23c3b5164928665ec83b516450e0e05e83830632254c23688f78166005cac34383817a0e0c47b9705143226d299ac3bf1c2f0c9c1d44a19817a113405980a72ee224e247bc44d11ee286452bc3b319dd286652b8ed72e6a21c444483b3198a2864b4c4a57876633d247bc8f7136b0e4c65848f78ad65b0c423c9b50c3a0e4c65f841514561a3455d4383817a11341c180b3108e30d461f84ff2e6a1714438886f10b621f4a189742908f02f422680b3014e211cbb8972b11ed211e5ec8397152d0e0e8ec844d08de102c52b8c47181630d461f84ff28ca211c155856307065bca52bcbef0ad6385c30e926f09fe5cd42e2884710ea295c5e9526f97fe105451590398d1a2a5a70bcbdd185a35eeb9a85c510ea295e46f83d32435211e20a851b10ba222c42388992d3211fca158243011e0aac17541af94ae06bc9374d7990da5cd2617c4e908d9290e521976908d9295e05e81a5016611b425f84cb286a06bcb7e49bd855640e247cc18f075922861ca8a84836302342da84e903621e0430a80d92e361cc41f291f3075223e40d1484987122cca422cb9f2e6a2ea2110c0f5015106be1dd81ae836311c400f85b52e4a088405441af834a02f422681b1035e02cc422861d077a385cb4b84831142388c35488491651211605e81b1035e06944de41af834a4764046844d08da11bc06c84bf099600bc00f840d034605340d79435147e47cc1df8d7a835f069423680cf08de007c05583ff005e036422681af2ded06c60d280bd036221140598edc91430ef459188a114ae21d42b18c2f0b6a35e281cc18f064e0eba4dec0b3137921160d291d9089a11b423780d9097e132c4a98031005e103438c9435057a068c33d86e1075e0eb413c83270e6e0efc1f28679108a185c81c85630c3a2f9c908c415145506c60d280bd17e206c405988e0985f2c8cb9a8b2483630694226846d08de033c06c802f003e0ffc055814d035f06bc15583d4835f0694a1588a1228a0edc43a942717a606bc0d884151e990f560d183d4941b388c617973518710f561ea83ac817b4cd405e86cb0d92484450694470d96276aa29c5391ead511e1dd9334a74f227444494b0a66b28345f452e787262cc293fc2ab2855283605e86c90d9648445068d6d0d9649be1dd8b54941b28341dc926ea4eb22544194a17942e2232937c0bd0d961b249088a0d0d960eec4eb51f9866a1b841e387612b5e0dea506c0bd089a47e45f8926f082a0b44a1582cb058e2832168c41505a149be3648be6a4db1d940468a3f0dc2167cb69952711da00ca91fc3cd263547e68fc80bca43f159c51552118efe08f4b6e51f98d962c6a598c389166147d6abb86f4a32f15ac516508f8eca0dfa7e5c3630a753f262cf873e9eeb388c35489fb10931b4434b8718817b3f247ba8849017a16bc31c85af1f960ee49b489e69f974da45004a5f8c3a19ec34b863714be221444b8e229f933f2c7e48f75109216bc05e86390b5e0ee44ea87810e563f1464c4fcb87263f267ba88490b5e18e44f64fc58dc20f1c4ef4fc1a9e60274bba4f778ece059c2ad4f75817a3dce1dd8edc9ee30fa41f783c9243d3d768f883ee9dbb0ef458d4d7989d21842561c3bf0751290639e83b094171d9456149dfab5e5b1a23ec61d1116211c44c959f08fa290435449d389aa1b4438c48f3962e0e3458c484990923a8c05e88f313a6276c4f849d391e602f41dd8ae091e7212475180bd11e6282c4e98ce093b3388c51c49d3817a212475188f314163b7450588e3077227644ef89e707664da44ea85970dc235e41d783ad13a6236439d83bf0eaa1e1c36886dd129e278276ec3b91db9286e1c98a1a9dbb3a8c1c989d50dc232626bcc8871af1282e4e8844d13fa293c5008a0b26d219ec2cb83af0e6e1dca527c9f9149e282e4f789f9082a187447d86350596282a751c5b12db53a7e1c48b4091e723cc1dd8bf49d33102cada48f3877623ca521c0cf1485389e1c98b4e9c47188c36e86a891e7212447180bd089a23cc7118597075a0ebc1df873b066a35ee4de861d077a5a5c58b87551af61b4436e894f1651388e47980bd1c2f4da4b4b4ac38d2e1dca479c849017a113456185ab0b2e0eb41df8845937a18745f38415077a2c943a488450ad611f44798a2b09aa236433d955b0e312b0e42480bd089a23843c08731075226f430e83bf17ce10541de8749108a11fc23e81b709aa2b0c6bdd23f0f0d2b0e368871d07ca10847254845908a22245618634937b0ef459348e1876e26f211ec8f92da65b54ad7808d2892066c0e380d908c647242d181c923e608f439a816f0422385a424c0bd109235ec5f488e113b70ee44ed4e19876636fe1dc8b489af70eec05e884915c30ef458f4849817a0aac2268ae111c235b44708849189250ac44e83b9111227646bcc2472d3121264f789d113f21054a1582d1913a228444488492d320b4423f4d6d93fa33861dc89e299370ee464cc38913a531261dc89de95c302f447c96d3055606940a68ae107762d5422683bd2d2e2c9c58e9369285610542d58597113a2284592885b109211fc23e81b103723f042f8852095c30aac22683bb15c22d561de8b2a95c30ef45938b1d082a50ac44e88892b3e2b0e3468a76956b0ee45aa4a65876a))) (q (ReplayFast.packedGroup 6 0x385ca374047a9021b84023812b187e302c5978c3528ca171420a82c7217904ae30e812b035e51ac600841505a250ac16382cb1f0d06be81c8b4e82572c94a358b22808f24ac6234017817a163c4ee8017008e06bc8ec85ff148604ac8fc96c908da11bc4fe89e314d228ec2658031003e10341ff824d082a09e4130894f217642fc858864714dd17fe05e858f13ba005c3a080470f020ab42db846d099650d4b7e458f817a011c00b8741035e17fc6b6919508de00c400f83ff04c234cc5fa8d450aea163c2e685c523fe364a2ffc0bd008e005c3a091d90f020ab42378031003e102c1ff825f1a662fd46a285750b1e17342e2892d1b25163eba890bc8aeb10546844017835e011c00b80bd13ba163c5194017808e02f400b844d08fa2fd42ba81b11b6d15d669e87492e6a17142b5972910ea21bc33d88df10fa1e144e985f888fb2e6c1dc8c3083635b0c097c3b9176d005e05e8047004a02340d882ad11ee005c059878106321cc41d78197262a13940979604836311b425f84cb286a06c2097c0bd07fe11c4265844d008e06bc09785ff014e476423e88e7194d06c622681b108fa2c140d896c32e0111f6b998ce4836330c45f08c511af630ea097ca1f13f9011e02381af017a476422681b1025e2774521812b2d9211b423780d9099600c4017840b081a1c644a782bd034615d433d8247075e1cdc3ba8563141a187431b8885111a225c42f89d911fe11f427f8216941b295447d8a66825f1d040979195141a120c9b44a0d889a283430e8a23149e1c6426591f4949f187433d824714be18dc4428d79042d288e4fb89f52b4a3dd2506cc4913f104be8ec844d08da11bc25f84cb006210344a78719057a19ec09789bd0c3a0ee450684150c6a221444b8e2316cd28365b788fb16e926f66978d4311f713fc31186dd0ea2388c4de889d11b2228c99a87868363011c3a081af017a11343c082ad08da11bc06c84bf099600bca1a8719036219ec2db96ff11f50ab62de80b283634764226846d08de12fc265840d286a253c38c867b025e06c430e82ad082a0ecc31a8885112e388c65a42ad876632a20d8cd2f03620ecc67541b1ae6a21cc44c83b31c4633c2097cbf1025e2214acf841517cd04be4368897141904ae4ee96c90361011e05e82ad13ba06bc023812b025d277625f8c2e825704ac2da861513ba084c49749dd8726084c0d889d587722752095c44d08da11bc06c84cb006200bc1f882bd0e3204ac42396c9125f0ee44f34847876624ba312c3b5144504ae33d862502565b243708c9a825704ac2b186110b6e0f52312d4472d92085e1dc89dc825f011c15681af017a4764226812f0b6a13a430a86110ac6085c265884714021894597496f876a2f92423c96f108d085e012808d08e246d400f80f52b8256e40548731075e082410b496f8e921c7438c867b2b2e23143c0886f113626f4398872b0e5a509c0c783af07560aacad783e51fd650ac33c83b51755211e10989f4825f011c15681af017a113423684bf025e2804597959d0c4b0ed410c8be4825f04bc2c7c2132b3904be52789d0808f0ab40d780bd008e295c09743458c3a092c31b412f889a11b423784bf09960fc438c867b286a04bc76b84ff076633d46628a2308fa16dca2a412f908e04ac2b186110b6e5c22095c4ff0e920e4cacb964b118a230c43888590b1e1624a13851d0ba204bc0958345032222e43ec86250c3a25bc00a4847908e158c30885b72ec5011e15681af017a295c226846d08de036425f84cb005e50d438c867b11f616dc3088563008e311c61a8c0b09fe11f2023c0471c4d23ee1ea82ab11f5011e27f9597118a2164437851d0a361624a13810d008e17440c887d70f8a04c2713cc2d13ea18742db945524dd295e27480170166581405383ff2a460baa450c44d1142389c76b8a572e6a171443a88df07060ecc67b4e27889a2284aad83b91c4d26f631184ff10de226c45c9427137a50caaadd6c3288f0ee499e48a194322f24b9a85c5114221d46268bdf91be0e0a5e4d44717b522862b597350b8a21d443788df10fa582c90d85fb07b62f7a1c1c6dd0ea21e12156c1af017a11341c182ad17922284a37954faa9e13fcaad83b91089556e30e887310ea2264a1583b905561b845a283290eaa1ca2aa7c3b9173d51be1dc8bae9143113470b946f28d62282a9bc389167522861dc88a0a8df51bca6dc3b9172951bea3783b913ba16f43c0872b1f8a2ce61c48b38a8df15ac23684bf09961c6433d9597077223145b79211882a51d270bcb972d860ee45d04b9787722e5a5e4c44d1792311c61a8c3f28ca187427f97350b8a0aac43888750dc2237c5e7920d0eaa0efc70b88a2979311345e4921117da2fbca35c4ff0c3a1d24b9a85c510e221cc43a88a31132237c193942b2992486a926c61d2b2e2314443889b0c6e0b1ca1552118e9211344fc8c2d186e5cd42e297292ee221d433d848511be51bc38c4bc9889a11b423784bf099600c438c82bd0cf61b84495861d169e5ca4b774b4f98562ffc2b5921092572a6c1c78bc888fb105423e885d0a350ab61c181af017a113415694c7076624ac497c3b916b124aeb6185cf87722d3a156ca1928d62c645ee8be5125e24ac5ed87492e6a17142b5887310ea21bc44c88df10fa50ac2e7921b0bf617e415680ef2499) (q (ReplayFast.packedGroup 6 0x173e1d985ce96ab0ffc2354b538afe1de2206c5bb08192d3e0319272960b480c6c84ae18c461b74a65950e91f31c941df86ab0b160aac47c4ab58b8e15a4af9960a94f704fc9554a6f878e5b1a535c3c72a7115c628285710a5129a636c86830e01299e33a867114bf133c2214a5983ea47ca52bc5c70ad2461250ec335143910362bf840c93bf0f1c370876713bd29560948a4f83f20712521c3350ec2287251dc7651f89288e30d96e7110a222c8c1888f11965d54b15853314d5287e1e383ea93fb05f41f549dd87722e924ecc735244527564328870929f35443448d44926f0af437040b3808e2fd449b80b3055a11b426584bf13a611bc1ff840b008e005c4ec96fc816724dc02382ad002e287c05948ff87662ad2206c13f0a5d0e9e3649368855b005c2d69675008e1d0c3c086cb055a2d544fe42ad8e8616b43c086cb2cea02ce1dd8ce0808f005c05980470b6615ec30884bf1b6a2774235850707fe525a023c0b3002e0e9c8ec863108da11bc265840b081a253c1568a230b76113447f84bf09965cec02389d32e59011e1dc844d13aa011a511c3a7002e02cc318846f081633ca47fcbef17da171447f8bf293ab23fc2e285c707722e1a1eac5c51ae90e9e00b80b307aa15fc1d343d5802e16b44ea42ad8ae25d82059c017055a02cc2d989dd2d9d02ce156893708de1034205803108da132c05991d9002e1d0c22683d5186a30fc2e288ff189a23b40d78c47179e1cdc3b18c2922fa21cc43a889911be50aca64920c87ab005c1ea8a230d961d0c9ed4a23855a24dc23684cb097e0f544e980b314b10f561568937002e0f5450fc46f08160ffc4ec43d581660f5250ec9df075127ae3b2862b0e7d0fb61e791f28153014c07b80a8868b17342e28d9485970fb467440b3855a24dc23783ff08160d1400b80b313b211b42378031099612fc4e982bd0dc2103401780d923b2023422681a323e60b2c1df89bd05c72ca41de89fa81670ab449b846d002e0b8c1a282ad126e11bc1ff840b002e1d0c4ec846f081a102c017803108da132c06c91d9089a068c8a280b313d64642059c0b311fe17145ed4a1b8c3a388c33f948294270e5c54a4a0d964e0ed45ee42cb8596280615e83ae868b0ab400b83450c6211bc1ff840b13b218c4236846f005e03640d18a3f097e132c4e983b9077632624f1c3bb18910d16156893708de0ffc206840b08da132c06c83bb23b2005c22689e313b200bc018874303460e4c1a28a1d13d723b41e78c83035d278e156893708de0ffc20583bb002e286c4ecc5bb027e14b24eac6c924410b8e2d982e2926f005c318c7430d924eaa215c73b07510ab600b87430b5a59d43c086cb055a10ac2c7d697140110ae15680170b5a1d0c3c086cb2cea0f561dd892e855b005cb3a82ad13da0ab400b85ad0e861e043658edc855b0ab400b83bb0e8616b43c086cb2c0624dc226967518920f54936838914050f561a283b913c10d161a38344874f16b428383d4868b19fc9d38e22855b0ab400b83452cea0e9a1eac52928f20ffc2154345855a005cb3a83d485c712fcb6742ad8d96005c2d69220817b16b4283805d00b214b2059c3d313790096baf921a802f005c68c82ad0b1e1b241718017017a00948ec808d016627549b48483068a1a5c38c84cb08e200c42068a0c868b1b249b48483089a18c438c867b068927562c786c905c61d048ca801714250ab62c786c905c61d0415687808167163c36482e30e82465400b89f101662b822c7c017017a163c5f4846d099612fc4e983b916b90d164ea8e23113a22241dc834493ab0ee45c049bd8dba388c91e950e8b1f02f423682e301b211bc205840d12520f3c26591d9129e00c400b844d137a0af41d487370b1e38646078c15181a173447f49bd9252132c4a78741089a1b2c3c08be9137a16dc50949bd93aa0e1465549298e820cd43b0873e85c726f400b80bd13c624a417189d913d5283615e86e10e420c7413c8a0d0e6e19d2506c0db057a0f241d449d9817a1b241718017141a27621a2cb7f068a2a02506c3350dc228fc1e382bd2b5e00b4018847101b2068c8ca872b06f50b8e3648a0d2e3a0b8a506c6c92b19278e4de8017017a11b423784bf099600c44e982bd17d2278c4e989eb87722e124f1c4bf0996274c3708be913b30e241dc8b3693ab320463d8c7d0b8a23fa4e9c6cb286926f600b8cab076624a2496d1e32b2d06c62b481b09253005c5f448ff9c4648f41c148fbaaca223247bc5b711c1239e27e8d9091c3068c1d748a1849a092c53d458f881624a21eac8e113a20ed44f543a787660eec4ea41b18b8645f44388865114604ae1af853a808f0eec4f04017817a005c36586c908da11bc01882bd097e1dfc023861501b2087c017821307a9011e00b86cb008e2fd41dc8b68808f02f400b86c908de103423684cb23b2011c4a786cb00620af4226812b137a18740d891f907722d8427f88fb167e2e8c1948755074d06c6a6388fb07720ecc5a9412b97da23ec5f94047817a005c36486cb089a011c23e812b036234f2095cc432e7210546034047889a02f400b86cb2dae1b2423684cb08de0ffc00f803104c20af402380d90ef604ac2c786e12a9e17fca35887d877254da2ffc3b91671163e01882bd081a102c8ec88a111da0f3c1d482cb8e6e06be13c86788257) (ReplayFast.packedGroup 6 0x594a3c5d1ff0f152dce5e3926d18792d9e2d8819b08ba55fa3c5c5b103360ab43a08b6728661e043c58df90d9e1ce439e91ed1af60eac1d78a01077e0f2415595af0046036c22d96df0b8213442668dad1b625b1a5b3cb67055a173a5b3c5b103360ab46fc958f0e7a0e9c1d583af077e0aac9058c1f187a1d4c36a890094ff48f4ad2478b833637e439e83ab07921d042d887811c465b54b6f96d30bd5123e194875b114510360c781c4855b47fc15643d586525b72156d3db23f20ab49058c8d081a0f54247821107de0fac1df878911b22164437878b07722eb45c592c322fa063c2278b730b7a0e9c8f683228f17308462192c322fa063c2278c030b7a0714094813f295e304a247cb97185910369ed91f9191a1d040cd85b11bf21e0427d87350e7a141c1d583af14020efc00e82110eea0fbc0e381c50ac6544424781292dbe17043c488d910b2147468a42ada7b647e415685e31766482c3c585c5081a08441f583bf1922236442c886f16ce0ee45bb8b8f16821d4c28083291172186c5d8875d24461dd45c1856314fd2d9e6128c0716ce16ec60b856514ff1054b27440d99260d1c64983b90b8a47e420680b304b643042278b35070e29fa649c21107d60efc2e291f92b661e2446c886f1136324c8f18b212ac22c728f1c249058e2a44227942a9927171410883eb077e47e4ad9878911b2221c2069553016619ec12d877321821d742278c05163a55145484b8da94e1e223c5cbb324164f6c8fc87410b7a1e2c2e2821107d60fbc1df8c9111b221bc5b383b9171e4b0c0c791ed27dd2d9e61292c3031e4814b67478b8b7a0e9c1568bb324164f6c2e2821107d60efc20683470f162cb41248aa08f171b54b6382c71635103610883eb077e171430e91f9081a0ee43c58b911686324c3a98501065254ca3c5c6d50f16236444395532dce19ec3b9875d16cd103610883eb077e17148fc95b30f122364443886f29ea554c208867b081a1dcc39b8b8d031e478c5f456ddaa6649b2b6dc6d50d161e14b6cd2972aa53246956920d1921324e956920d19252ece156920b17652ffe60e8c0f17fe5b5e2b288fcadab16f41d34bb397da0ee45b04b8d8e82530c1d7875d05562eca156d3db0e82066c2d88df928661e0427d87390e7a141c6bd83af075628041e48023171a1b3c11e82ad268e5b4e10880cf2b292e361e483bf2b5e0aac0cd94330b6247e48f683a72636116cb6f85c1273e13346d68bb32d9e0ee45c78b41171a2ec43a9832911b2186c45c56cf984a305cb66d4ab14aa52925d9d6c70daa1b7462583b917655b1ead2923d0f155b0e1dc8b4687af4ab41eb85faac6b090c1aa55f98e4a162a9edd20b27b657e247cc5c50c3a1b543c588f90f0958a65b083b52bf32d1c90595f387722f42ad4c61d0e060b0c166970d2b495666ad48be2941b56645064c8d8ea61d5464655b987720ecc5a355b58daa56929a0c5c5268156ce3a98755178556a61dc8b5692032404ad2c61d0d5556661d983b916a11fbe36e87ee971b4ab45c88951171956460b7855cab1f16c40cd8df90e6a1cf450083af003a56bc8c8823d1dba17ac93980cf015a0dfc0b781c6aaff55fc5d25525aa4a2802ac6cd15294a348a11ec5b1033608f42d24df98b62066ca2685a71dba37e2abfc13b01460722ab2d4a5164129662d8819b1af649cc1038a590b4a556e24781c6aa9f09a487b5431833650c2aa0c2690c9927564ea853aa997132c74c8470a6b701bc9ad451f8a3e5d3cacf53db87664f6a8fdc243239d217622784152c9e47ec42e818f113249fc1d74dbf88061092678cdbf17a92d361d98cf095772d341248abaa98728041d7802d2985531e204844aa98700c428b9526a97f1054b27974f0c75520e2ad855d099a17a2a40d47f282a071aa3cc0cf0bd551bea528b92a8cb0364279545b865e5282a2ac50f0e7d509e2e284ff065e15aca13887111b642fc90d818f077e5aa2a13c85b284d511e226943588221272a13d4270a3950ce1979431a3be473aa13c12906a54f6e1da8b1aa757171cbaa53a7881219d299ad273019a079caca5273879e0eaa5efc87517bd49be1c88ae4a4db1b543aa8784a443132423551f582520712533c50d14cd25064a08be28bf313542e085f8832306443ec8014a3c713fc2c55191838a072407a80aca28b059cb1a50bf89fe550285ec84728b62f9285dd0bb14130e3450450bb95160e5c5dd50b1990e0e1c5775039872a0e245544aad87122ab27f5cbef28622fa25bfcb7f070a0e1c5624f8787260e541c48aa49eeb4ab49068c949dbb034452c42ad855a29647114e2787260e5455b4e23855a37e626485ea9b4701a4035818a9a1f368c6fc8d0f1a3938668b690a50bea45d270bcba5075136d601180da9b47344c6a085671a41365622186729b2701ac03481889af702240148a0093b316ec09f857f13b214aa6bcc4d717cd35d62e28c309adb2fe4697c56917d533ce61a8569183933c658e83b517a5338659083b517ad329e3a7874d1785326e58d83b517a1326661885c31849320e197814b82960d4a640c5c70b8a30720b4c16917c931f659583b517c131ee59683b517c50b8617083ee989303dc1914c2fa98652fa5d5cb9f25862e4a5d2c33b067a00ca5c0c089010e07225bfcab1072231825bacda309492dbe25280f909ed))))) (q (q (q (ReplayFast.packedGroup 6 0x178416594a10f2a04c42e2920311d2305cacb84ff004b2314461886f230600942c541318b0a06946128c99042223a4acb8131118a305c43785bb027e103496141318a02565c46288cd10b221bca3a88810a3a4b0c20b85fb021a04c4b19934e8f2b52843ca8b1a94132cb455d8b1c8f2b187408985e1059652843ca85bb027e480c10881c5031e1d242e29715108a287c0d8c749036204ae2e28749179a309c280812b14124ab24eac501029e27520d8c63115222a54227850103622a2a479c2ab113656923cac113059652843a48795108a277c4218a8a908b09245d94843871e2a3a3cac11314d60b2ca5088431516528416585e110861d2430e87950fb6217454848438d1a21123edcc0d17f6140459d4795822617842c285e30b8a0b2ca5082ad0f2a2aec2c18ece8f2b1714b8a87490c3a306461384ff02564ab41df83ab031e50ba089c11329420ab43ca92031ad91e5608994a1055a3faa089d4a118fa044c2f082cb294217145e883b511e61d9c421921b11be22041f085fa8227178416594a114760d6430e858519021d24670850102260efc1d483ab2b5e063c4ea814f06f1044e28081a517164ab40c788d911b6280445c8865044a044c29d87950fb6539a51dc2cb294217fe2ff88f294130d8c4ea45ff94120ed45dd45e18bc217fc4ef82cb294217842ff8a3b149e0e246344a3b949e2fb22ffc5e10596528451d85bb12de2fb42ff85630ad204fc1c4852b19121cd47e245ff8bfe1b84ad78a6f0eca2dec5cd8da5049a186c33f8a11232618da51dc5e10596528451d8bed0bfe1b84ad78a6f0eca11f45828b7b87724d045cc86dd0cfe4612095c8d911b622e4432812a94770b2ca50819b07560ebc51d83b9033628fc4244b49872a29e251dc19b147e37e415584fb055a28ec570c5692de6303251dc3bf0b621d24b67861d1272526c10881c5147604a446c88db10b222e4432851d178230341af974894774ab454a4939918a230c44d91832856486c22685c10b49178649c82cb294217845a48a188bc3066c28694f70b6228042d385e10bbe008c0188fc108d524e651d8ae112de24e41654ae1859628ec5708b4987724cea582c5690ad63582570c2cb033637e41d584fb077e0ee457085690ad62dea570c39316922d2c956964b11b528eea508a3b12de286252ad55d118528eea508a19059652840cd85b107560efc51d8b21163e15a4a548a552ac928ee0cd83ab077e16c41da8ce12d9a2f52165c08f24060b2c2c282ad294228ec57086e1147e56bc0c78a6f0eca17145828bb110ea0ee45d54bb191be0ee45db838317692c162e28c51185231345ef92c295c30b2c04782ad29422ec40c78ae1160a0ee45c94ae18b8a30a45c592c3077e21cc1d4889905562b825d8c5c507560ebc1df82ab1eea236446d889b15c20ee45db8b451726187428093ee95c331445e7861d0d5e388c2278ae118a52c162c2850117612b863188c0a94770ab4a5090bc8597023c15682cb1476293c2988b04949f35ec0cd8db5140128ee04782ad294225bc5cf83b918690b2e0478743055a0b2c51d85310a0a1d9ca92819b160928ee04782ad12de23e2165d4a1055a28ec04782ad24e63b74b3a82ca9477066c165496f8a0e37e2492ccdf076a2e4a47ccce9076a2e7a422c3b90492329c5b84843877e2872047c2ad011e2ebc421832f0429210e156808f175e528410ac3b9188d023e1568d4128b60ab4860896f279e2cbc5db861d14761cf43988335168a023c5cf84ff27de21c444e88db108a23e42278bb915762de2047c2ad124e066c2d88df9289a169c2e08edd0bbe11348f98927124a0efc90680db11b247b410a884316f2071c20a808f08fd28ee1568bb7149e2e7c27f85c527b6063c85f887110e621d444c88df15c22ed49f78a3b16894fbe194875511454f6e51f83ab168a0efc19487552a664832527c2ad124e066c2d883ab14020efc5278db5833600c41d583c90b6253dc28685df0b4e36d48f6846a949f51bc5c98129149e52aa9e7d45b07724d5e1568bf892df0ab4a2d896f108e2cba957c17d2b2125be156945b12dd48f63b3921c92df211c4b752118d92129a8fcc415142e5a628f1c6d50d160b1a8bec5c5217e4abc90650c1855a2e14a2d83b91835388e36a926d197f48f43554c93970a0ed466a4c91a5ce23ca646c689058d28865108bd885970b2c61a4c5da4222312621cb3707122c7a163d5a9115e221c44d9553058e5692616cb1f07262d225e4cc5d2b492f1e177964697671a345b84bb1976218740974bb187722eac5a28bad891e21c25d3d6190edd2dce1c98b1e96e31dbc8c995529677113c0d84abb8d92465253fc4151a1527564ea858a8f174d5c44245cf997e335c55d841509fa0b4647d9698855b0ab41688d388b1355bc45642d1855a0b4469e43d5877e2e2a168d1ff0f160ab42e783d524162e5c1688b890772307a168d1f90c3a14042e6858913b20b422c4c50107722dc459d844f091e4f3a168cb251802304422784150b120b44438942b11120b1ca7a43d5855a1e2c2e791f90b7a0e9c905861d172e0f545928c1f187a2eb42e686d5058e29fc5b943d587722e2459d83d5174d2eb660f8c3d2b661734b6d8a98972f536c6154b8b8ea614042e692b10f11173e156920b0b9e2f221eac7530a0217341ea4b778146) (q (ReplayFast.packedGroup 6 0x1b4e36988f90fde33ec1da8bb88fdf1b544928753058d1b4e047819b07560ebc1df82ab059617641e696df089a50ac44c88dd0da61e1c36a8d548da71d4c3aa8c948c731b2427491bd008e13248da46218b6e066c31c83af23de175c2ec931a8c3f5b14381434190722132095c19b14b20eac1e682ca802b023c00a8585025608641a08197091716dca518581082717b427186188683023c10c85b726d2071c24c85810c3104ae0958b6906570ed465b42ad99a20ed45c1412b811e16dc1d3801502560cac3a3875d055a2e443f782c68657023c2db83a7002a04ac2c287412986063c1568b9116ae2e2c1df83c114862d0a156c3b5197104ae15687470eba1b541638b5f02563492156c5850e82530c0c786d5055a32b41da8b5e858f17341568785031e236447983ae855b1d4c2e6850125621e1200ac08f0b6e0e9c00a810f055a1d746998d3516c204ac69842adaaea023a116c0cf0bd9043e0cd83ab07920b2a00ac08f0b6e0e9c156834106b21d8452183bf079a0b2c6578d330c3a0b1c4908923170e2e7436a875309fa1e1c46c8859113622e428d851d2b4a0ecc20b8413021e08b41958014858f34d43b9867b0daa0b1a1a0c08f0b6e4da452c9628855b023c2db9369074e0ab452183cd059635c46b78b7d23c62b92165cd7b011e066c50091ef0046036c22d85d72dbd0ab652c8b7d076a332210accbd19a2315c66391890c3a2eb20d8c3b519f104be27f85011ad104ae33e86d3058d044e27584e301b5023e0478113055a36bc095832f066a122c61b412b811e044c5d083b9294230da089c12b066a0cbc089808f025d0676118920e83230e245f8412b825629ac0478113294204be495838907722cf2095c113011e04bc095808f24322832095c113011e04ac0a5808f022604ac0478113286206441c68c7f284e325a0c8cccd284e338a097c335065e04ae58088ea8227023c1568baf042a0cbc165408f855a044c19783350256023c0ce8c3a811f044c39e808f0b7604bc1a081b103210d060c8812b02260cbc5278b2483230ab40958113065e2d2c61f408f83220ee40898191011e04ac19a95368323023c0958113066a0cbcb77412b82261cf40c885bb025604be2b194408257044c095861f0682187c09582ad025d187e0c8812b02260cbc595861f076a2f84901832f186216ec612813f042207140c783a3285d187e08981910e7a480c6fc41918256044c19a832f011e06442b58e49182d0646089812b011e06441a0c33507723a7a0c8c113011e04ac3a4832f064e06944a58947182e0d046188d7509fe23a4acb88c51186216443788b928ea460c28e90bf0c3e188420b921b021a07640c8434182260cbc0958c17011e25244a6873d033616c42d38b6711d2301c170cc5d2b2d04ae423812a836306c4089412b8256480c1a08113066a0cbc170856b0fb72f041c78a9285c30b841a08113065e1cc43ed8b23163e1714a359715089e28223edc749108a2a3a2ffc7490fb50b86095920302260d040d8811306820cd419782e1162e0e3c53b42e182260d0419782e10ad62fa2170c113065e0d040cd85b10e7a169c22687310bfe08440e2813b038e49346d38abb05c21e02095c12b108f044c1a081b1866a0ee4424412b822617fc39e8df90682187419a832f055a04ac640884716462c5c6b69715071e06c2423c113065e1cf42ff8df9190204ac19a8341194e187415688471ada2114b8a81b18b7604fc10881c5031e06c2423cca719e61f6e4228a968257044c39e85ff1bf20d0419a832f0e620c9c1568ae1190204ac59197150fb62aec596412b9902329c30e887d0bc21f6c2de8abb02551f6e65387db17822efc227946a8fb718743ed84ff28d622e4227886311b2211c5fe412b994e04ac60c8c27031e13fc10881c50e5204a476a487d8c3a303c60e85e109fa30cc3948abb10be2ffa423cfcb241917fe2ff834102260cd41dc92e68bff0d040898335065e17fa1a0c08f24060d02355c6ff25310d0604785bb0c3a044c19a83270e7a0ab41a08df9108e2d145c98b9f0eb6140445188710d562eaa423c2ad02260c9c19783350c3a023c1a0873d1bf20ee42dd8bcf18521d6c61a8501114621c496186ab831e04fc95d4341855a211c089832f26ad044e53c811313ba0d0490189df0c3a044c1a089b512de29e443e86e1055656bc53787470eca1aac5c48b951746173436e8cbf0f091aae1a085bb136a277c53c811310fa1b84ad78a6f0eca1cd415583c70d5604fc108852d03960f9c02b95108d57093430e86311b621aac44e888929f6554a5a5c3b9175126d64da89de96771d8c39f8aad8c5259ca4efc2ad022635021a0ca790226023c1a08b4b071229ac64f434186822d2c0478a7902262ab41dc89de955b0e5459d4341955a023c53c81130681277e4ef953686831d2430e8d13067e0d041a48b9709fe558a556cb4b011e044c0cd8a3f14f20e545564b4b811e26d653c811313692cee573856715e5293e3a48845153125be527896e960b27ac0194a8b83360eaa53cd4a102262fba51dc5cd0049219e018825c8f2b219c29d42cb8296023a089c1130f2a0b2a3f4c8550fd11e561ca879504220ee41c48a1f14f11e561c996c282630e4c5a5411385965284098856b02260ab46b6920315260e3ca2f8bc08bc31b5464641318226) (ReplayFast.packedGroup 6 0x480c00a8743011e15c455d84130a3621ce109808f0b6e184c30c87ef09ce17b22b8c23f0ae242f242bc08f0b6e1e02209c08f0a0e066c500803110ad00962db8413004906c600a851b2406023c2db81b1240a533c09f81868ae3146c2ff851b242a023c2db93690d9e146c00a87430b9e21ccaab85710376124c30c4873811e00542db93690a361b3c3a185cf004a066c0cb85ed09c618640dd94852d29218e47f8c7c90bb15f404748578b6e59d4a4785a6909303341e74845ae0231422e7c08f0b6e49cc76e82090b9d2046126824b15111d3e351866e8da7084c30c40258b6e00940dd86128c731cf4a2045ff8e6e1dd228dc08f0afa005223ec3fd088d0cae27384ef29e50b1e30e86a8847f320c00a40478d1a1a2456b40258a5e124c3084015808e29ac012801528b608f6638838917e9009630e808f008e00542db80250e7a0c9c398832f066a1e0411e8abb08fa08fc163874910fa13fcab38415166a0e2458e42c795760b1c1dc84ff0c3a1d244229567082a2a42163c3b90bfd08fe19783350da62c7c1ca8a80847b023c2db8047004a1cc43c08335065e0c9c39e861d04320054367851b047e027411e874909fe204458d885714e102761dc82c6804b011c00a94a1021e0cac535809d188621f40128b49162d00961c4838f0049027608786d30e9e1d2442283b9004b21740878a910e92023caa885b70d9213a431c96c9004a02743f7876f0cf624148e0474f8e9221145558749108a0e2454b46d38e922114554838915250cae02394a1002a29ac19583ed90922c6a195ca6b06561784639432b87120b1e2f08bf6847f310c1638c85047e2f02163c3890bc2306211fc24d0d121d245b8410f8336043c163423d973a1a24a1f85d9077e5b2a023c015008e0cbc19a889d047a18740238335065e1cc41938015047e2aec1f6832b072618741958a05082a0ed45918b1709fe1d3cab3432b86560ee4598432b97b22eec5e984ff0e9e55a211fc047066a0cbc00a823f07260cac3698b2c86570e4c2f08940847f08f40238335065e0c9c00a83ed10ea288427f83b90c3a2f8c5dd86890e9e2e9a11ec015008e0cbc19a89a6808f0054023823d10e6218a11eccb706560e3490c8b40808f08fc00a88eb294208f447988f91202217402383931639011e04794a1047a24042db8abb0d9213a431c872b013a0e4c48b8025071a2844acb8b1711d22ca2012c6c909fe231401288590b82593c023943492031da499e48f9876a23ce5a394a12be523ae00a94a119560ed45b948e98cf61c6450e86e9079a53ca11ec19b0c4208f244ec89d071a0e4c5e5489d98be2f8243ecb39164521d65988b18869b0e4c607423f802a528411f9599076a216a11fc23f002a52841a686d310e521c6a6495a48da71a24a1f83d90bb10d363698cf109fe218c34485e116321d24acb8b71069a54d242dc393165908fea508015011e16dc0cd83ab14020ebc1df823f055656bc42d95990726313c3a4893912022504acb86d1189619ec3b2867090b721c442d887387262992438c85b10c723fc5f0485b8d1250fa394c39318311b4e6728ce70daa1a249179597077e231447983a88bb31b54a7795968b9f173c0e3448f882a343223ec5b70336169cb019551043251342ec85d71eb9005600a848f065e11f22e7c5b70f021264ace451b8336556c2d343ed866a1cf404785b7033651342d385d9011a0fb2247c08f0e6e55d200ac015042b0854a2d847d96da0ee45fc43d5910e5d62168c0e7055b12cc9ff4215aae6023a0d8c213011d005600a821503620f5415682d11b36357c6d484fd082a173428d885710da162c0c782c685a3023c10c85b70c3a528423e885d082a2e7c6c882d1186911f66ae8d5b181604bc2e687530e52287c63b42ad811e005410a81b1043216dc0cd82ac87ab005410a81b11ad236246ab861d058e063c0cd8d73025e113c8c4887110e62264a1582ab0dc2321c24794a118350b1e04782190b6e0ab650083af038e0074a8883ee8363324c15688f9058e21740d842c796f20ed466242ad833608f61569273011e16dc0cd8a01003a46441d795af0062008c6bd823d0426175ca40861908d605cc2d3873506fd0ab604785b701b21764a2496de842b023c2db93690d9e085410c82ad032e066c2db94a30b0217b42738618855b023c10c85b726d235ec1d58a012b2a0f2401180cf1eb90856163818f03360854905847d055a0f5466e83b5171d0f5627f85cd0b1621c442d964f082a2d346614215858e066c90585cf042a0f5442e8cfe87ab331c606839115c50856163818f042a21745a68ca8842b08541ea8a42842b173428082150b1621d446f96e5076a2cda10ac21517a9173e36985cf07662862369ccc924de303a168c4fd049a0b42163c08f0b6e4da41d58a01075e4cd411f9181125100566bd808f0b6e00543698219021e0b1c27486c90c2a1fbc2f680d709921344266849d0946023c27486c90b6e086430a87ef15761cac8f580a3013a4704213869f006224dc0d747ef832e3b72163c2c7176e0ee43f742c78da6218c1638d2a8e53123c19488710e52162c42f818f23ea1472163c75329420b1c36a8bb90772314a431c10f1a6d211e3a987950f091b4e36981b183622eda3f7d4a118a11b4e36986c92c2642f2310c6c9011e066c31080231401))) (q (ReplayFast.packedGroup 6 0x106a5cdc36527ad2e66256853727312e5e07f806903ea4c925cac0690992023406d80fb0c312e4625983f708612e3e08e964c9713075c0aa4b8783be4d9a0a9d637281e054a5bfc0ff0c0a1b3a4cfc6b50de121fe43f8b7f1265266e3138b4c90ff25ec4cd89a3133e21fa4cdc99b170d25964b2897a9323158ca4f89909707042c281853a891324cc2448b7f872a24324d9c06d00d60de24cdc5c712f525962e3887e891325ec2448b8316fe2e2406b80d50bd6266c4d189b100de01b40358b9121f2415c8ad8b8f0e8e1e243c283690c8e25943b289b2972312245c18b7f0b052e3e035806911b2237c42c8ef297072dfc43f897b133f171c4bb448996fe1cd44bd80d701aa17ac5c1877f170e2e242e385c5133e16842448c5a9713171c4d14b8790fe262a5c1c98b12f621fc2e385c5133e16b49b44b7f8ebe262c4998767071225625bec6d1245d2dee2d685a096f354d43b74b738a722af25b3c887113652c45b0d5a504860aac1734b5f8d960c6438d4b578eca57a25a6c6c7287526c62988991133615944d84b4b8cd609ea5a4d21704bd2d163a894ac80eb12b403a4b4385ea53425a0c36525c124e62e0893893bf1b0c4ef48758b6221d259ec6c52b252ce6070940c966f16b4a464b358ec255d2598c0652c0d2cae0e9940496330bdc9b144a180c6585a24fc4a10efe127a58bc3612cf52c0617987bd101a570a572c64725925752570c7f50f4a01cc002826e957b01d48e888bb0022000c9fe4abb81025462199c16d06660d4a55cc103254d2aae2be9694955307f42fd4a819b0e346246ac8d52b2d29e62e2920c94e303643784a6f811202342d34a678e5221c2532c15f06fd29660b38f770e7a519a079c7350e6e049a056c0f30159138e271911307c64222527c7d50f41290e01f81d3283d28ae334873e944312fc27944938eca19d21a2c3450926368250cc3352479284e3b39454942306ecb5481e724e523ce508839711e528465e88395156526be4d78c0a935b26b45e94a0d845e48f2504c32d29c1281665585671959277e37286ba93bb1d8cb814947811a251a4dac1f50755269e26185ea932f1cd453349898ce605248e2450d8a1a56824b7c1491b2925369a385a492970334a324949819e0c7a4a3c3ff0065250e0aa8009113d25060858154927f0c641764939896a454249bc4cf0ac124ae272871c924b1a9c15849238e7a0d4a116c0cd0459248613d923c923b133422249178a725462473c5630ab2343a42dc0f710b504be09788e71ae5241656494a5159d24066328c6b0ad631d247fc7650e521cfa47ccab311e70e4c54748eb87fa2172474cafd0722337a44ec395157121f6713899717a921ce090873e90e31d9cb81486396c615ac5ae485d86620ccc0194729866e1ca242dd5c90e391fbe0f9818a8e530ce401946cf898613ca31ccef50a723cba310c0652c4d173e1c98a128927171c6c841b1ae82124a0b4c1b102d11636899913f07ba42a222cc45919a915c6053955e8a37059c1bc44eba8da160a274ccbb195615ac65844e387b20f6c83f44939ac617346b5448b80ce4c4a22ccaef0722306a1d6d4fd05520a941498f02869b16dc9b441198232046c39f4215841e24fa104cf3711923ed20d8c58d157a33ba0b4cc3f15320e5c5ed414b825604c65bf816882573e1c85d410f832e0eb2051c09b062e0ba204ec09d14d6005404e80a328b608f404785b70ac6086430987ef0c32554427481131312178448e40a3802a027410a808f0b6e158c10c86130fde186427184eb0bda066c08781c70e62028c24c95c0813b00542b1808f0b6e027427486d2813b04ac098809d066a052c4314131825602740d8813104122d1c1c98b1a836300542b1812b0362485485e4209866a08242f0839317ed082631c874917a20934aa988852306225c65c86d510e2524a0d8c09d025604c619a814a813b04ac04e921910c502760958131013a48645a3885b168e1b543a483df07a6294c8f29492813b486404e4131802a04ac90c81310ece5a0c85e4131825648644318015025648642b181b104120d34616856702622c821a6c34d0ace0ee42f08c26869b0d3422c85e10e51116630e8bd519a6331c12687490d121b542e68637252e1e121a6c34d19910826095820908b106c619a808f033606c48f783af14020eac2718023247d116690c90bc8363066c0d882ca841300542b19215025700542b1808f0b6e04ac36484e91576186430887310412188493981bd094646d422c91c2825704aca2d8c9128b604ac04e889c8827250c68c423f9a22159c68f412ba8b604ac85e41b1811e3b7410486168257023cab980150ac617fc04785b726d21d042e7812b032e084c24541498ec619c2012d1dd286d005604785b7002a1d0c0a48781004a1b3c28d808f043216dc30c93b507dd009642e808f0b6e1d0c3c082190c32184c24984990fde14a40e385070a0a00920a4c015011e16dc0a4873d0a3651020a4c51b002a1d0c047823f1576104c0d888730e86023c55d85b72aae14143b381491b7e14a211fc571047e005404785b70a3621f409f852f2b2e104446288872b3e218a43ec57110fa0e4c31c487d8a3615c411f801510c6023c2db861d027e14bc63d84110d1228aa31cc689197115c600a808f0b6e146c31c857090eb066c2d34571802a) (q (ReplayFast.packedGroup 6 0x844107814b02ce3ddc2ae84cd0429263e50a81850e821d145848e31131e08440b4856b11d1263e5848a15131d23d650a85630e821cbc10388f51322268a718c7410e861d14b898c0c931f263c2b58a3c9b0738e438b8e309ad3399c38b8e5c942b061410e821f0ac61cc43a08745142a052c713945c942b0614109821f0e8a28f42e78a148a3314646c145fd8e821d140a541858ac604a40c68129030a17f2584c7410e861d145718d69072a30322fec563030e1df43a087430e8a17f45848d0f1fd6059c797c901070e0e245774185830a158c094877d0a324d540e58d7f0c3248b47258eb10a32158c094877d0e821dec3a293551e4a1a8c0e58d7f0c3248b438b8e611e5e37f27bac1b3048d3cbe0d982ed048d3c963a2804f04be08c412d877b26aa46b41744ef3833628fa777c2190c253b7615c86e09dab3ac402e8d629d9f110406d45fd8e821d0c3a285fd02ce39246b44a5b892a1082528d30300f128f63a0874514a11e2e3a0874314e629b452d8a4b0f1628f274fc7410e861d1468e8bf9025a28da713ce270e621cbc1038f770bb653ca724c7430e8a173c5024e278efa08340fa86129b071d0c3a28be894a330a43a087431ad204b45284d7f8e8a1d043a18feb025a5c2c5164ba3949a081c395872f1746036a5bac77d0e5a1d0c3bd808b003200ac043808d0192034ca9f86bf084e2dd42794d7d8ef61c64103872b0e5e470406d8557899e155a6b1c7432609339606c877b0986470210ac21501b607bc6724a4d8e561cbc0f481e50ab526763a1899d0d061a246be499d8e8635fc33f8d82920704a43be87410e861d145c08903133923c639888c0840f1cac397806b00de15720c2c18515961d04695868d1a4506162b18a4d030a23c42b58207193329343a28ab8953b19fc54e4ab9951e04b44df42078252081c56748f1830a1d0456c4207842632620c2c563149a19ec0c286810d1a1a2c094872d0e561d043a2898b17f226346a78d55025a28dc64c8207041e358c55c88f10ce211049874d638ef61c64374821499331df40e59355031906163a08d490ac62934094877d0e861d142b586871932358c2a88d392d16084c0e593550309358e2b1877d0e861d1469c968b0426184a64cc67b0ac604a43be872d0e561d0c3a2872f0aba155c03581f31a72350cb4581670bb619d410981cb193203e430c4a4d8e86293468a87410e861a3468e4a4d8e862b224c7c7430e8a293460f812d1ac523d63a18745131e23d4096893a942b1d0c3a28cc717ae04b450a4e238882156262ec0f118b937e6b6c94929b7f1b1c31386ba9b770ae415d825c8eb31d64aa0488b8606222a6dac6792b8a0dac39f4db1a46209e411c83509b5315048e24599881616642384da7823200ca6d2d4752df53686198835094cf299c0194d9f89a2541a6cac4d10992501a4dac1ef136936466c88f251dfd36466c8828d050e42e26c8d0b5053243726bdc0611af5361e17d82f705de437a6bdc06300ce3bba6bac77f038d32266438299191135ce28383350342367a6b8c5050ece059c2ae47958ea61e543c44d6f89fa1d4c95685c70aca1e526b6c5ab0b6e068a6b5c77f05d102b602580ac9ac30b5c1904d5d8a0a512a3c5c4ff0c3a105431a844f0f15356eaab85b30ade016c2944d579f920eba69ac4d10de1277e31389de9a271c34b514d118b7614b2679c67d0db21d448f34cf18dca501a677c36119c1339e0458ab899cb1df40e24ce185fa09ca66fc27325025a9a669c22f06e209e24d2c4bb1349332606f80729987074c07787be997f13042244cbd997a0a9414f8293215932f665e8285052e437265ed0b9051642d23c2c5c5230621b4afc8784835b18440818612834f069c72081b31bdd069e0d681a71be1329e07f9199193f00ac06d4b09993e0fba347c4bb0d1d2b967a68f451e9e12ec113868f87e62b92342c6850d1e329c58686831611327e03586190c26327ca434ca78cfe1a24589468f8d0e1a343478dba8d0b1a146aa4c9f8c3203fc9dd49858d4e2612102c0e1036658dc9c382049933036c0148278990f00ec6434c97854e4b92649c03b25a9324626495c6991b196413d4c89a5b60c32643c29900e532163f2820298ff0e1c5994c7d819a036427a4c7b824205b25aac4bf16a9316e00d8c5a98ef0dc41f34c5f896212ec7d24c5d85ea48dc5a147fb9e923d0c3fd8f4698b700bc2124c5181fa0fba417c1d1105e1faa627c08305de0b0491c4c4786c24012621c6c7069930ee0779370986708dc13c4c31898e10142254c2d84b64ccc60ec32d00b20d4a60bc1052355303ea128433181700340098262980f4c043794bff8d960b9a5fdc46128452f8e0b3818a8a07140c3c74bdf895613725edc85d006604d41a94bd98c5210fc33a4bd389fa159c5e7d7110a3928361968a0d12412f36a998788979716c49b44bc18e7a1cdc2ad4a098e8a28225dfc6c526d10f5636a83d52aa52eee36c94b116c2221c1df88af2b092ede36c96e7176756045294a238d06288a5d8c9530dce1ae25d6c20b07960f9a449c89311b92d864a892972dcd222e30e888b11322d8431b461f8daa1d241f583bf292623743cd861e975701744a34ba785e25aca5d1d4150982155a3e5c0f10f952e860309258973b197c2f34a4f807204340d380e70326293c96a441b88ea) (ReplayFast.packedGroup 6 0xbac07b80aa8fb7473ca3880591b751dee308877f0e3106162b481848d7319e48e286b880bf0d2402f45578e863a4c9828e9480bf2e04503874517e201d402f877b0e8a155c33d86890e422fda2abc3ef02521df43a0877b0e8a052c0b381831e4a4d542ab8e6d03960bb47048f751ca9017e02f839711d1017e03a88f50fb624c449d805f0e8a2f4202fc3eb02521df43a2805f079607b40e29355034e27a202fc0fd07d623c4034877d0c2a24f402f48f180d21cc4397946d2356007400c8ecf1241017e1f580fd00d21df430a87410ef61d1447896ef2746017ca6087191afa05e449b493d8e8a0efc33d893d11e24e8c54a8a971b565bba54bca97071e2f1254ac77d0e821d0c3a2872f0b42119400b86a2927b1cac39887410e5e4874a36865f0d3d24ee07e80690efa18543a187450e5e24f46068c2117ae307c1f5893b077e2a541c78bc30796565c06d88d5118a320444385a108b611945fe8c25082a567a498c77d00ea1f6c30a81290e821d0c0c681831262160a49dc74518421a3454a493182ce1d145de874510851f6e03a88f502521f6c498818d0a86060a498c74512620fac5e8493181fa01a42e0872d0e561d141df81f512762f74498939f01b6133446a867b0d1a19bc54e493b825207d407e80690efa1cc446093a30bbe24ec61381a326aa072a613c0fd003646aa5bec365105d24ee094877d0e621d140e283af1276069c4f6493b85aa49723edc07511ea04a43a28bd707d61f6c49d81828fb707d41df87450b8223d4094877d16fa07144f987db034d2df61e394ce8fb7235407b87da927707d41df85c101fa23543edc745127624f43bd867b23821f6a51ec61509d526762fa81d50405264696388aa80eb01d41a48b8080eb1d1403a834917a20e5c1a488e98e8a2a3a2abc72b0e621d043bd874502961a7c351921d0cb21c7203ac8e900ea0fa40f383d10e561cc43bd821f0436084451e921d02ce01b471881810aae19ec39094f913222df462c899d025a28c24c8c77b0cf61c841ac87450052022c00c808705d20984617834b1931155e3958731243a079c03a88f50efa1d043a1872f0aae02240148019004e00ac04680d3268e13acae8866b0cbe31e476c45578e561cc490e806d02ce079c03a88f50ef6036c49b85570e3a264463c4a3d80ea1dec1f488e9043623c46138a3d0da21c743a088f507a21a8c63cced11d363b2c0c080f11bce0a8c9c692db1685309e3bd867b0e422df462c8389184d2df60f3872d0e5658c406d84411c0a2df2613d4f929f632825bec72b0e5e4ad251ec07507d20efc47a922e8aaf23d4395872f01ae28f4769939f0aad28f603a87410ef605dc0c089371bd21c7476c8ecd1d3a00e415186990c7a1104a0b8eba926f035c395872f273e24da474c07507d20efc47a877b11d219ec4c88b7d0e3926463a086a291d3264403a88f50ef61c844748ed093231d043a18903843e160a474c8e90fb71d146108689184d081e8c996e680eb23d42e78a3d0fb6081c1a5807502ee0d6471b8d7f246238b41b18e5e80eb264448188f50b9e28f43ed820706961cac3988177030201d464c8c7906fe325263cc1010e5a1cac398872f00da48c463c88b328ba51b4702d39f0cdd32666e88e671c5a0aa4075938d0216491c0ab4c958e8231d263cc06f116648c4220950d28b901d67658e6d1c7a379c085815701d647443d2807525a63b5475c49918fb60e541c987430e8a2b2455982111571081e1a581291da2081c73491ad1bc60aa44c88c9898b31d145f8867f17e51f6e2e788f50fb628f25c0c7410e8a2fe23edc7410e8a1f6c5fc4a9d8e8a2a7454d47db82021d043a287db1da22934a6088f11af91f6e08081290efa1cac39887410ef61d1439785770fb6052ca2e921d03ce088c8fb83250e3201b45c093152382133ca3647db8e621d141f2821128ba210c3ed87451e5d2c260bb837c947b0d24503c74517d5263e3a087430b0523a63a08b09113a04b4474839504222712474c2111479173e3a0898f140e0f942e7889d91d20e4c44e45cf8e821d1461485cf17ad281e4c7810111ea1d14503817702ea07947638de301d631641a58e691612096c09682bf05ba23247024c598e561cc43a2893d18b22f0c1bd930f152a12a414e8e691166573c117825f0c7a3adc02e93ff1d5931663a0874518b230a2503c72b0e621d043a2837d140e30a45e18c59871e2a52503c7310e560df43a08743140e32541c38afc940f0e241c98c7918b204b41088a069aff35fc73a83651c653cbe5de812d140538de0f383e5079d263e33d88f50e561cc43a087450e5e263c0a5945d243a0efc34f865f28da170446a8e2799760ecc5fc49a38e561d043a2873102964874036945d1c4e26444d1498f8e82263c38686a2931f0f94398945d131d360e6c18e371c6a03ac9ff4d7f86c60d84717498f91e20f943a0971f03c6263c6bf806f0d3e1a8c22091f09aff1cb43958741142b19e434f498f87ca1cc461983a891eb04a42b18185142a23d44c789911e5e059c6bf47db8e821d0c3a287db2162306a3edc74320721d0c3a287da9e5f04a42b189911346086c5268e309aff1d043a187451fd635fc7974e318e561cbc2ad855d099a1df406d8a6f2905268e52687410e8a052c111816701f606224c8c77d0e561d043a2872f1702)))) (q (q (ReplayFast.packedGroup 6 0xec14e91d11b071e9403c41618efa1d0ca8681e702fa088c27386111c06109c264849d0155057602480710e621cbc0b0815d024e078c0c14251969606be32f871882c31d143a083191d060c6408487452d7e012476a8021004e4c540b08251005e006c37b81af1cce12a439587410e861cbc2138e6125a61ea442a84dd09c211d42f78e650b0613242638560835f1cc43978127063204243a296bf00923b540108027262a058412884a91e4a00bc00d802d0e561d043a1831b0d961bdc01d8e39084e06bc767871925aa133c3d4856110aa4c2c2c141af89521d04181870d0d3e360c0d7879f192506be3a0869f0c7a19ec3be87c7106e38bc0d784c7099a110432f849d1cf639fc73b84752ce2173467f41af8e5a1cac0d783590fd6077c0ee88d51c7f1d043a28d4915b2092c5fc4e2fa49e1f1c14393e72bae4a3475283a51d21360e31e8e3f1c6a360c969865f0f3e38bc92782872bad38e6024831902121d14b5f8ed50042009c98a816104a200bc00d8e391e621e7c25480610e821d0c2138eab2a5e3b2c386869f1d9a18f49ff8eb5098e133432f8ebd1d9239f40ef82ff2a2d3cc6649804884a31d043a282bf016a03ac07380df1c42393c701817705aa38e4746814b06b21fac3e38e67053a09420b0c021004e1cac3a087430e5e22f499384e70b0605842b04ed5809201c418c8ed49e4b012418c8f249e5f1d043a184e71a1d3c962b180711dab1d143a08e8303113aee2fb81688093006c18d91ab00911f1639587310e821d143e24e538e821d147638e5302d13a0e0af814a9cf336643468af6842b085432086431d750856741863f1cf1012618c8049042a37824a0c9411b8d085638b8de70e8a5afc6e8801b005e1d043a184271bb618cc6598d49072e2b42048d50d06f9012600d802f0e86109c10a84d506320c6c2fe815f1b96018c1ac87452d7e37440848021004e00b436582bf1bb601240488de70e3218cc6cf8de503be1fac3e487ad0fda4f8c6e382d51baa020c114878f04a60fcc1448ddd1696374a048cddb0e1a37a425885fd02be372c1ac81090e821a7c31e8ed51bba0fcc219882d10621eb48e893e324a6055cb1f8dc71b9a14dc6f281bd0122181c6f14ed582be1cac398865f06fd08566e780ef063217f41ac831b02121bdc10a8115022e04cc6e58dcd03ae1fac3e888551daa37940998f25022a03bc01080270e561cc43a0874509ba12a406d81f506fa052a792c02f00361d0c23984290156376c23d8dc6842b373c07784d50e8a5afc6e883190636006c0178021004e1d0c36586f71e4a3b3c3868de909623cbc42684dd08e610a46ed847508f6377c6e384c9042a02aa797cde91b9200bc01080270e5a1cc439782bf25261eb459c8dc705aa1aec6ea82fb04520ac43538ddf0992470c06d859d02ba049a792cdcf09aa1df430a8de50bea1d043a281689dab12bc017801b0e86492426e8473015610a46f8847b1c953b3e01080270e621cbc8e081f303de049a70ece1d1bd6384c7108e1f095a01040728477012a3a4e95f84dc9c631b2c38c87430e8a0c6c798842127d23a4c2138031005e0ffca058571029a358c3658571005600c423987190dee3b5498a84a90dd209ec7188ecf01d6137442787a319264b5401c8e129c631d0c3a28de71bba37246e986431c613b56365877d09460b543988e049d9f1d0c3a28ecb1cce38841508ab995722b22749c74308423cc43be87310e8a0c6c365801900ba029417584a309961ad474980da9d3b1d0c1758e292a452dd6a9888b305d513ae39887410e861cbc2c184eb16ea4e84a2e4e958982151c0b18443005622f2242c48511c538a6018801f2bc9383e1ac814a92831f3c45387c90f5a0364068806f0efa1b2c15f86f708e6129c252809511561c3ca448405016e02e40708de90c7a1b8c6e786a5282a078ca4a47c586fe052a04bd1ab003e46642988035009a4d54792877d0e561cc40c0857706fa072c9b783a508e6025c7098deb1c22383c14f86330352272204bc745034e1f143d780971be60a7c1a589ba8f8b1f1493589411c5a01147144e25a6aa1cb43958ecb1c12389438788bd27aa46640b286710a6238f461988f506b23b44a0881811ca93a4e4da80b29ceb0ffc2134e37a4ce128400884309c6738cc85a82a91df538ce14e829f1e2138c668b8a31025a2fca702c3af03da0ea26c8c73b0d660eba613c2432cb52a766c88e05184e2a746c88e05184e3bf2450ca8d11422afa702cd9105360a841448f02953b0a3c77d4945876a0edc4eb49118b0215e42f1490b8062109a483c945153a2444346808b1c0a242c3708389120d381649d8934928b24ec7028a9c922324ec4a28a9d072a2442702c3931269326664a8c989b570234045937a929b16bcaaa894c9aff13f42b3851c9afb021c04493d29933021c04593a4992b0064014825e929b034c068808d0112253263cc6c7273931663669194985f1cdc39d866e984f0a5415382a121592a7654e898c984b1cdcb5a4bdd9e8618cc7a64bd78bd616ac2d34a9d953a5b025e2c17f06a52f0e06493ba97031c7cb33871891830cd44604a9d8e6e230254bcf010d4e3c4a54ac1a90401281e31e843293d3019c0729284927b4a0c219493b81160224a3b4937919e4b04adf49318d964da2478c211027e5312474c2b92cb6) (q (ReplayFast.packedGroup 6 0x4c2e888d683271d0c3a28ebd0e2e3b0c46481a52d362ae470f41618e861d1400b410d806e0b4c39686cb057e1a944ef86bb11661c343878e7d1d963a3411582f7052a0ac497e8cc8802f488400b40ab80720574030831b06321b2c15f82eb1be6022c03f80df006e4b54a9e88c90f3e06940558e670e1e05849d68e6f1cc239ac23c84bd1cca12fc99c8e2d03be227c18082ff1cbe39640f3806d263502ae01c8df301be0afca9e847b1cc2135401c8df301be1d0c15f86f71c62108438684731cde22ac2588e928073157c242819305ba0b540ae87430d961bdc05581a5014206f40e180a71c86384c01c870d260a20f473040398072043403784d50e32133c96a92f30f3e07349a440ab8abe01bc242819305ba0b5472d8083010e057403080490e861d1436586f71a8a384c01c80ab003a029402b8e61107a133c6cf8b4b25e639ac72c92d5039a12bc17b9234907b396c39686bb1cde238c2588e6507ea293a055c55f00de121426a819305ba0b5472d808302ba01843be874306361b2c37b80ab08e620f4736870d260a39bc24e84b105f6131c97b81cd25e520f62af806f090a13540c982dd010e057402486cb0dee19ec41e8719095e367c735455f85ba01243a187450abe1c347368a5b1572384c6a2c05302992ae63a187451d3e5a2c3468ab894b7057416a8731037a0eba41ec7430e8a11cc05384dd029a213c70987a300724b522afc48505ba398c256819305aa396c37b8e6f0abe296c73286a707ee3514239883d09b935163a1842094b7015c3a1947c8abf0b7416a8e5b1cde1b2c39686bb090a398c25684d50326021c0ae86f71cc20fcc5278e650abe01b472c864727fd157e2af84c92a0d293e23a8bdf0d4e20f6426883908a5157e73787451cd61e0c72f950d0166134a242c19305ba0b5472d8303057e399c6b4870f02c239bc17d848505aa021c398855e83270b7416a8e5b010e1cc418182bf016e03ac7338d69032612142afce0511791216730870f1cde39b4396872b1cc619bc1f994d71c5e20b413d9293044a0aba0c9c74314b5057618c815d01ce037c72292bd1be105760ae84850e860c6415f81931cce3aac95e82d300ba380c714846dabfa54f20c9c15d090a01243a18745057e064c236855f1c9637f446481a503665a6c70d455f85a638a43be87430d960afc02e842908e6128c2af953d1be1157e3a2805d04be08bc11280230e860b4c714842908e6012415f86f7107a5a6ca9e8df71bea37ac17b803925aa1e7c3d492a310aa0ac492484dd0abe1a9470380c31bde470c2c28a4e907b1d0c714842908e61df415f81a5038e23246fa855f109e1e8c9e1455f8dee492426e8e07095207bc24a446d8e861d147228e611be623240d281b31c26016c0a6419382ba1d0c16e8e6100ae51f40ae82dd1cc2015c02487430e8a1bdc732819325aa00e4709814d014e10820c9c4ab0e861ea442a84dd08e610820aec48506320afc37b8411007a20f40ae82dd1cce4b543d187a9109e064c5ef8e6483270b7496a879f0fa6399c16a80490e861d1436586f7106a21549248e6b0992064c2369605014a0534b268e13269e390a236c72d08da157c35d870d1cd9064e2c2859d0326390a2afc4690abe11b401883f11cc6277c13d84ad0866190c72c4193839e1d0c3a292d5149e1e7c3d28e130fa61f94029814d034a30ec0c98e69022205cc716415d857e0c64242883d007a1044024877d0e861d1436586f7094e05747018df305a638a496a87a910aa492470388d109a22f7c70084690b0a16746f781c7039e293cb4d8dea97bf11d45ef48d18e5a382c35d84b12442137423a8e0082bb012415f803d11a2057473348d1807a1d0c3a292d511921e840d281b30f5a5a6c9f18e20907b00f47228e4f257a37c40aec15d27c5121639683190d960afc3878161090a39147258e57257a0b4c6f88e291c8e1aec01e883d08e654ea41ec9ab1c9a11e43538d08890b058438b870f0e5a1cac18c86cb0dee234431e86710cde01b4260849509821cc43a28485088600c400f827904be39bc4da83cd1cd61e0c72f4485839a0afc2988485257a08bc918940b06b205ac01a805925aa1e7c3e381591c6a4b4c3cf87a10f8e1eb40ac8e0d167237b2242c531039a39842428c3306b205ac7168159248e4b4a242ce6f0e5a1d0c1758e5b0d760bec2428e6507ea1a9c6a28d19082a20f2468c7170e1e1d0446888b304f639b4737803127aa398c31f8e3891a3058438b870f063238bc95e82d31c524f5410a8eb10bfa3b647408e8f1d720d641f984bb11a2191c96442158e82085471ccd4f15a61a346a14e2f9cda39bc72c8641052a2b4a0b0c74302c2108224ac74506361b2c98a931b010e325417541618d960afc23984951d3a0b4ca9e8df282bb4edc3d7404982c200b4395873102ba045418c87450e82052c1bf827b0c7a0d6408b80492d7e1b2c37b8e2f04a223e43a18e2d1c86399c7319253095a4ffc3e88e6110aa4d948f04e2f82c200b4395873102ba045418c87450e82052c1bf827b06b20124b5f8109005e006c013872d0e861c5c387866f117a073421388f91c5a54b473048f98e8a0a7447c8e3e82c31cac398815d022a0c643a2874102960df41ac8133022e0124b5f802f00360084013831b0d9603ac07380df02c238ac7208e4524a6) (ReplayFast.packedGroup 6 0x64c034877d0e5a1cac398831b0d960afc37b818706fe0df447c83bf03ce12549aa93e929aa0bac4a0866f0cf61c5c03a8223074a072203ad35501561df43088b950b8238741a580751c6a146471d40758e821d1403a834b034e23545fc41a78a6e146475340ab9cd238b473180ab1c2501161ac819300821cac39886cb030205e4715837f06fa23e49aa8e451c220bac1d28e41034e494c3e08044812f0d64395873106361b2c9aa91ab003a06a40c0817906fe2d2c5ba8097035d06a61ac8041035205d42af898f1ca106a618d83192356007c00e935503261cac39886cb030e0dfc4d18b4b16ea46640d74193863652d2020c7410e8a0c6470781f911ea1e2c0c18319002e1e2c47a8dcb0ac237842fe819300da0124395873106361b2c1be8041012a2dd413d8a3d006212a4222409584ee0942020c72b0e6223d418c80170f1617f41be8dcb0ac237840c9806d00920c6c3658ddd095a28f45ba827700820164a05404183260c6400b878b0bfa1b2c6e385611bc203bc47a8dcb0f8a01b40fc82bf1ba20bac0208a1503ea12542648ddf08ee0e9404a8dcd03524d4a51ec1d101de1d0c3a2808705aa35140e08dd5034a3734041811124a6498c93582fb0fc637a4100939f0bea37923c5c7c502fe0c643a087450296064c47c87c511ea15842b1806d03f21df439587310e5e0c6c36582bf0dee0df41df91ab003a012c028827b04a20bac0e584a7074a250438c867b142a17040fa8495099236542d38e1d034e23543c54a158efa1d043a1872f1479250637483cd092923e602788c891eb15843e28193002e0c6415f8179029e158c2fe817306e237246ec83db00be074c47a8dd1257a23246e380352c8923d66ec87410e861d141a58bd517ca2a3427e874d053e379c3868de90f062954acb45618f8a064c00b872d0e560c6438b870f0ac223d433788b304fe05e41b88de71bd237746e88dd90c7e0a7c1ed8ac091eb3a542fe45618f8a064c0fc8561012f01b426084950636025c93b88f91191025e03684c1092a0734068871709aa005c3be831b0d960afc47a801d003e09e447c922d009605fc0e582eb1c4a025c55c8e1a91f3007c8cc8531006a073400b831b1b96060c2bb815900a6016c4a0936e91eb305c6b18de71ba2376c319c63311c70a7c56845618e2e1c3c0c9806d002e1cb439587310e5e0c6c365866f16ea09ec13f8087003a0df49d085612356379c6f48dcb1bba379431f85391a491f160c981f906361f1447a88e30abe263c387871700da012439683190bfa3b440b18907092a22f4b2f94d491eb07e43be8619032601b418c88f5131e17f41b888f8931f1d043a1890102ce343a47cc1f90efa18643e283190dee17f47508ec71ca6058c0e980ef092a12a426684d109923adc9f58ed31d7e019c7568301010a11d497b48f58f8a0c6c0fc88e3a96a061a3e2c1f90f8a062a468d199003e305a22cc4cf08b123263a2883d845e097a22ccb4b0cd600c42254185830a05a20c9c1f90efa1cb439587310e820c6c18c819300d611642fe816302ce125406987c506f6263c273861519ca13349cf8a148f8b01ac18c80170bfa058c24a816703f21d043a28de30abe3cbc75d8de088b307e40c9831902f2157c0a7872b0e621d043a2814b02d2059c1bd83bf08b222745f544598e861d1422c8d6f10f911666b787410e861d1422c41858e821d0c3a288f5030a159422c455f80d61df430c861309ce07cc24a448583a211b629b8158842b12b42fb84e08387007c222419386321f120aec1c31a89043625e889e802f005c18c88f8815714dc47a4039a49e1e7c96e4017821a03ac01c80ab05a638a43a28c9502ba1b2c37b8017032608546fe92d30f52215426e84a9095e12b470396392a0d0856365803901560b4c714810d002e064c07587430e8a1bdc02e825f045e37d410a8e0b09624c1426e8dff109e191c94187a308534bc445a4215807202ac3a2805d04be08bc6fa86cb021a13543be874305a638a421484a3004603ac64a815d06361c342658e0926721254a8682951bda073433b8dfa83271d0c239938f08e637dc07580610dee37f401e847525a638043cf87a910aa064c38684cb1c1211ac4ef88b3279637d46ff822b05ee49120c9c82b1bee020c39686bb1c16234447184b105f6381c6ff84e1113e0fcc2e48430802f043426a803901560b4c714874500921df439687430d960afc0c984a7042a11dc23d8ea911920694b4d80171c361aec3868ab91d610856075953c832703ac3a1805d08d9043601c80ab05a61b2c74e810c82c3037ca9e410d8e8a02ac64a803902ba064c0868e030e1e382c25e84bb1c0e58e4a0a410d832602e418c815d015600e41698e29057e0434a9e88c908e606940b082150e1e4eb42428ec5097a3b02242c4b708f23aca10aceab08f23af20c9c039015605740c98e030e1e1cb438b8e090e8a32543958485117a19bc4598214890b382c0f381e91bf61e0c7034193857e037ca9e803901560b4c7148745192a018439686cb08e6064c7018df71bfa1c5c3878083007a382435d8e0b13560bec70083f525aa1e7c415889f29ae073445e8dfe832711cc01c80ab05a638a40ae804906320afc0868161032611e47558e870e1e3acc35382fb006e01fc03092d511921e7c0d292a3106e227c9d682b11d5e))) (q (ReplayFast.packedGroup 6 0x20c494191d1109e3324034815702b253940e681dd03be02247a58f57172e036c7a984c9008a1f2a672c2f509762104323836504e61fd43fc91d1106a588c0ab4ba394b612ec9f58f4d273220c4419928323a249044278ba31e8a0bfc323836504ea003c0ab4ba3a7d63d3407d8ba319930d6452a4ba381f656f40ac8f3f039a02d40ee81df01124c3c7a58f5707ca1324261968f1ea23d4c37b8bde972b1a94a6c8f4696ab4c3c560cf45035e2b9255ccb9114b71cac29b85c890d703ac03948278b92106e07d806910d63d341f98ab917463d240278f4308363d6c37c829f14b5106e5ee8f431e9a0fcc2168563120e12b46cf8f570a6610c4416882708363d4426593390ab2348a435c90701f601a4256806700a22e8c00683f71ea2332456084cb16aa10bc06d81cd03d2079c7ab8f4b0be2469c7a48b950fa21db4435856c96ab12b45aa4cc980a212b47ad863f19922d565aa843699931be431f8ba3002220c441991d1112a4f84149829f02ea3d147a18f3d246214dc64ac35902ad2e8e5d18f5b0c7e535c37c8833112a4f84149829f19233d147a18be5a4622f561178b48974712b4560843116ab14dc3954ac1920e03ec03484ad10624a0c8e8884f16aa2e547a48ac116812e5607d80691b3e543406d93391eae3d2c0f18f3d29ca0d8c5c34b55906221a42688f570a6617c43b6856c968303c437f84e095730c6c7ad86ff01e22ae426884cb1eae3d442998bdf23522e4255cc6ff120e03ec03480f1095a2ae4941884f09c22b062f895051ead2ae65cc872a8b9306047aa43fb8b2e58820ecc4bb116a49f421b83fb1ea217240ec8f5694b718fc5ee94d724ea1a4252ad5e3235529361548078947b05e476d480385f60ac440186e2942b0c9418f873d05a60d542ccc2b9016613242cc49a3834e3d2a4c7c3a51283494c79f48a587ea4fa47a6426391ea3d1c04588a51db60f441f18f4901fa250479f808124ca098c1b282271e7a3d0c9e282d31291250647a88f9874a3d1a47ac0832c492296032888390fa0d847a58655113e098c3cf80052cd921f61399265249e00049ef484185060a347a18edb092a4d447a9449585161bf407882ff104a202424a8b42904b191c25d92830fe610cc00995d48ffb03c417f828d13491f162408b548d5f03b40ea86ae8f8312cc2568f511ea602345cb478b8d921c6a395c1751e791abe37d8641051e173c32ac0830102193e7a383a51e7d173e178806504c61ef494c82250456229c15f8f470dc60e9435283a11401172e2e584e08abf18f40f484cd00de19ac32b8f451eb20bc41478907282a036c7a980fb1db615842af8f508ac3021425593168abf13340f4806f0cae3d6448380db01f63b6c3358f45238a15442a7cb411e7914669838f3c89d707e40e881cf1e7a3cfcb298b8e88ff37ac3c041d9895a076445288832506212c21987cb07e2004c1f9847308fe3d320ecc4c9011a01b40e682f50dfa03c425686e30d4a13ac2199283109e13842f796691e7e07640e781d71e963d0479e837101b6086cb2e44eb9bd60fc41f9922123863d342d7950888ff132404682f50dfa12b464892210b3a1a9479f96e103b2073c0eb8f431e963d0479e847f1e8a191c14186e3272609ba23fc06b039a1bf4078837101b603ec76d82a30ffa30cc7a343fb87ee3d441f98f4d0022001c00682f50dfa03c425680670f7e031c97b8855104a1f6423984e10bde0fec371863d0c8e3d1423f8f57192259a42c281951e7d11fe07886fd09c20bd42f892491eaa3d040c08edb11662e8414c8f4287f70fdc1f983fb002603c4256806708fe210444b86af05862f1a18dc31b09d60a945a144eb854a0c6c17a86fd01e212561da8310863718fc17a86fd01e212b44048805101e4a0c441885529ae10dc9f987cb09c20fc41fb85c70d4a11cc7a892211ead094618a83e31e81072625684bb1ea63d6c9cf95a709da4fd20d7d1ad03530a147a141a78f063d5a0c9c7831e95061648386f90df63d4c45e8f4882bb191c1f984bb087102ae25880eb05461bf49e092e48137195432740978136072a04ac5450a7e1cfa048c5490a9e489203ad6eb23ae56f202fc16b0ece156a024c0451fd211e47a9404588f611d47a8404181d6574c5ef40178632005c02285fd0082373c395873100be378c024837f247a01ac0f284951e5e01d4386877d0e5a1cac3a087430d3e343c914867880eb005c02280491ba6017c6f187411bce1db41498ad88093011400b805f1bc601046e783190bfa1cac398831b00da012438b8de7120e2e8c797933901210126036805f0082005c0228dcf063217f402486cb012a09dc1288074812b17f439887430e8a2dd4a98815d03120dc41d44075808a005c02f8de31bba01046e7874106321b2c04a87191bce1ba43b68075092a293469540959bc6377439587410e5e01d42e78dc902de15747248d2a80eb1d043a187450a6214dc6878dcb042605bc6e48e9f0ace21f202fc045002e0c640208dcf0bfa1cac39887410d9605f40bb8dc906fe0df403681e7092a025c02f8531012a01d46ee4095812a116434f871880eb14c46e587410e8601d204bc72b0e6205dc1bf806d0c1e130427540758a72160c3038de4808b1d043a283190296064c02087410e8a0c64022807502ea157c70881851ca101d602280970632) (q (ReplayFast.packedGroup 6 0x382629882ff1c124d44b5c8f429c131fd48e8836502b1381e008801302aa1f341374e03906220cc8e8924102aa003c13741a981fe49dc0d44e01809e06a24a1c84f109649ac4a14dffa4ee46ac7a1801f1bfa0a147a24dfd8cbe53542224dfb819246aa6f9c63d0c861bcc3868f5897ab01a407e80da971f50045c748779eae21dc2998f5502ee3d040ea924f0abe0d6403080dd17aa3d2c1b88f4505224b943d287e51be637de44f800b04d937ce0ea80dd019e03340658ded1ea617d41f0820297ab075440e855f02ce0d6403080dd07b631dc6f1889f1e920bf418081051e8a3d6c7a983fb0bea3d4410188370fc62f549944c7781760f1243bcf570abe31dc7ab88771056033c2f7821d1e8207542e9858508622e441f883f31ea211a47a6919b090e185263bc1670abe37cc7a081d501ba033c06680cb091637d47a981051bda3d247a283e318ee32b26fac5f51a4137cea768101043608740bb8f491eaa17c429983df19b12f5614e8f4300ba2f526f8c0dd01964b9464992d505223d0c01a8f45045e251a6f3c0710202060c2af8167020a3d4c06e80cf106e4dfc7a7927d106a1ea49728c9325aa0a447a1803517aa3d1241bc1051ea604047a080dd019e03347a694f125a61e7c3d4883710aa59c426d85850bde17d42f28f569bc7074c179889e9bbb0aa421987fba6064b921fdc3711e960dbc1bb855f02be058c03583591bd6023426580db01ba1fec7aa81771e8237747a386b507f6532caec86631f9137761ed81d301060be4a0143fb846e1ad4b5194cb2bb20fec15e4ce781060be494447fb81ba132c04680710ac606340808f4905e60a8c1ec8dcb0f4a1e9c40c880d25420c547ac86f70cb25a8c37788b30d4a1fea2afc16300d612a46f38de31bba059c254844900d6059c6ef8de7031a157c7a98edb0172058c1ac8ce71eb612dc25e8f511eae0234a0a4ce78c7a339c3358f471e8a56c414892d08abf02e406184ad095612bc2588f4f1ea23d5c7ad808d1862367c2af8f489bcf377c76d80b9018a12a40b383591bce3d4c25684ab09623d3c7a88f5b26fe30c47a6863d0cd64b4c7a2879f0522493c1394de79bbe3b6c05c80c50952059c0b18def1e9e12e46f38f569bdf0d646f5937f197e110c7a6863d0eca102401e836f1e8a0a4496b4ddf82f2377a6f6c2f105ee3d2498f8f469bd313146f3c6050bd5377e0ba8de71bbe3d4a6f3c1671bcd378e0b38de3031a03fc7a98de7895a12ac7a78de5a38a3d426f1c0b9018653b408084ad095612bc2588f491e9e3d447ab8f5b0abe30c26efcddf1bc303fc0c64ddf831a059c0b1806b0952329c6eecf4f09664bd47a84ddbac9a3cfa6ecc40329c5372e0368deb190e01cc7a18035045e00f401984031e991b5e0e881791e79114607781f907ee019c255808500d21b5c7a48c8d08a220ec427928903a607540e881cf1e963d5c79e8f3f1b9608546e34dcb811212ac37b86fd1eb64e7ca6f86a508ae161453094012d3d1b5e07783f7095601a407e93eb29e2372c7ab86d703a607440e78f4b1e7a3cfc0bc80891eaa4e7c9cd8f5b109e4a0c5c884330a62191ca67883986e23d1236bcdcb1eae4faca788f4d01fa03bc0fc83f700ce12ac0428dd9086620b49418839109e4a24b38845309b62f7c2c285ef0dee1b5c1928f5b2d3e0faa6ecc4d5089a4fac24f94f101fa18f493b91ab158e3d0c00e828504f63d126e5d3eb29e203bc25585f509b6213c9418dca88a34a0c5c884511b9337247ab4451a5062e4429887f308a2074c0e881cf1e963cf479f94cf06b20dc47a2828b247623e2228cc8d09560fdc94184330c7a2e4429880ef00ce021444f87b70fbe201441c8dd91e8649dc6e680cd019e17bc1f188b30bca3d142c2828b08a2135c18a4dd9991a019c04284ab01de227c40283f7250610cc31e83e3052e317418a8f5b0dee4e02646c2ef05e20bd47a38f451eb608dc6464ab985e212b403380f109a2132c7ab8f51010a2ae47a081d50bea227c6e7c7df1b9b0f8c1014dcb9722372629c85331e7a371e0bc8f5495730214256806715724a0c94481df0e5535160338f4901e20a6401d80730f3e20ac9278d451e8a0bc411387fd04da3d6c1ac84d109963d5c7a895171722077c0ed85311e7a533c79f4d459e9203c414c803b00e61ea442a87a7101a1e7c4158d450c7a35a47ad84d109963d5c7a88b910a7236562998f3d1adf05dc7aa4d699e920a6407882f50dfa54c418882c11e8d351625480f124fa3d442658f5b0dfa07660ec84e09a5714e498e4ce582da3cf2664c22f1e864cac542cdeb003a00c411d8239199208dc12180cf01f603fc07e8f4905ca08dc7a382c11eaa3d4c7a085f7006237ac22184450122197c30b8f5905362a12664c0950886313e06791aa97333cf40318f470f8246ac06e80fb01fa3d047a483e303a20a5c6274a83a73e514a3e0c4b90f823d5a211c56327323d340288b9108623d441f884228f971f2c7a280fb03024fa47aa8f4d05e20a2c1b28a831e864d447a98b99106220cc8e8924102ae2e8e007826c95070d9411396a12cfe1fe441a93988f970c0c0228f5b01f601a421686592a6209ec13f88b303023d1c01483371e860b947aa817505823cf414b8537150615649cf945c808b296c0ba8f3d17463d246728f45097603ec9f48f4d2732) (ReplayFast.packedGroup 6 0x1a413887f523a2296c0ac87eb04c60f8c29c94e505fe3d247ab80891eb603f49cf472b99861f2c7a580751e82074464f8f4519be1fd48e881590fd614c429c872b29c9337e11395d52d4209c47ad82f1098a37cc7a44c9f81fe01d47a081d1178648b48d58b971e9a00747ab83f304f614e431e8c9e99871f2c7a580751e82074414f8285052e2f0c7ac8f451e924fac07e8a5523563d343e08359003a0fcc13d863d151a3d4c5cb8f570a72327eb218158951b4fac7a683f306b21f0407e80751e822f0c0e8806908a23d44219883123a205643f583c70a725394b47831f1eae07bc26493148f9701d47a081d100ce0d8c3e58f53095a03bc43d8f45151a0a7c14b8f591e924fac07e91ab1e9a00741f9827b0c7a19642198f5b106220d418091d11046330a546c06700ea3d040e884ad01de21ec7a2836307b6296c54687cf10360d1c1cc4ab187ee10ca546c0751e82074403381590fd614e400494e51eae031c04481ef05e60c047a48f5b01fa4cda52dc0751e8203bc0e887e5103207fc450c3bb073121ee1b18227050a0bf413688278fea1fcc8e89289104700243f547cb86c601d47a081d10c663d14113828505fa09b49ec87f51e7e47440ac85310a721cae7ab81ef0c0a269a319c633245a3d3234ac819101518ce07f80751e820f6c1df824303a22954a30863326623d241f382f31e920a5c54689090486019c4508abf049a0b949349531097619647ad46338c663d62349c3631e79172693b8f4288db3d6420dc90701b50e063c18f5a80eb3904022cf4500ea3d6c1c08f49008a3d6432082ff030205d47aa8f3d05261db41b282730ff221ec20d922d1c763d4a20dc6410d2646b45ee4381808a3d6432082ff051e1bec0c08f5502ea3cf43b6836504e61fe443d869480eb3d1403a8f4907023d3c26788231e8e01147ac890701f601a42e480da870301147ac828f03023d54178841b0c863d4c9168f4d02ea3cf429b836519bd01d60c08f4508da01d41f2838080eb11b41ac8f5500d201147ac89071b3e3d5c07d832523ee1c3c15f8f53104e3d3c26788232a1a2f5499c8f471e96078c79e822b1e7e14d403a446d9eaa01a40228f59120e367c7ab80fb02ea3cf429a846d064a47dc38782bf1ea6209c7a784cf104654345ea8f471e96078c115836900ea3cfa236cf551eb21de41f28f4b06c20a4c3b68ab0808b296c7a780450f963d6c7a5872b1e924fac0c08f4d1eaa327c7a2836102ea3cf429b81dd08da1f4441a96a7273212a46f94c9f8e1a1964b3592150d35296e07d8a5b1e8a37f400f91aa94b7327c7a5826501f646ac0ba8e011e7a0de41b48aa68e57296c39547cb808a3d6c52d80fb1c863d24395c7cb0e553916b508f429c870f949664e4181f646ac00e827b1c7e3d6432f86591e9e01147ad4e3f80a2013c471cf4317ba238a705d37d02b1327e64f8e0a9c771be49f04e39a9123d422e4c2ef039a07a40f381e303ca3d5c7a58f3d07b20d8ca7283c5103e49ac2e44823899e03ec034808b2b363d2c06d933905fa07340f481e31e7a3d5c1b494e50b921f3c41192412d423d0c71c8f4907b20f1271cc2d3041647da2e4d34d0b91382e03480fb2b363d1c93b8f4323560064a8682851e920b941608a7c993f327c7a2865f29a9327e2638f5109823d4c26684a900d203ec0f38c9f1eb638e47a4807d27d638047054e3985fe03ec93b8f51010a3d5c7a9828b01e23d0c113826502ea38e479e826d248256ea64fd66f099e327a71ccf4506ca1caa71ac1dd00c60da40059289253a1fcc00782748017002400595f49c63020c115961f2bbe3d0c1468e13a4ee3b6a3f6c6fd2e6d1eee160829914f91a460e881d307ff3cf41b88f4a84a7020c3358f4f00ce19647ac80dd019e033406482531db603fc07d8bd51ea63d047a484ad0dfe0bbc160829b25320c4440788550dae08547aa42538452090c3358f4f0cb23d6431e80dd019e00ec150807328361e7c3d087a71ea24a8c34887ed101a3d2417782c129b2094c18886a517ba1bfc1ff8f53090211aa348c1051ea61a4425684b11e9e19ac7ad469182023d040828f5301ba033c06687c7105600ec31e80831bd61a447a79417116a21ac29880110f4a1f9470980c105f20bec7a58f5b0cc619a44398f3d0a721fac7ab83592dc617ac1e887ba90e70dc40b6811f10e5384e030925b113e3cf40e781d31e7e3d2c1b894ce8d2304047a081051ea60374067803b00c2020c3358f5b05f6496c44f886b1e7a0754709863d04861e7c3d3924f112a38bc7a2866b0cbe3d6c7ac82a10df21a449bf8bdc9c5f08a417b828704dd38b60828f53095612b425784b11ea23d3c7ab8f5b080a154452f4e2981fa3b6c0808f41020a3d4c06e8e291e8a38b4715827a9c5b037407e8edb02023d047148f451c5e3d3c716827a9c5f04047a080fd1db607440418061020a3d4c06e80cf019a2af429c8c930a623d5c3cf87a9113e215417d8f5b27021bdc98585ea9c5b00c406784449c5737ac25584ad095e3d447a78f57012230c2714c1d105ee4d0a157c2ef05820aba672c5310a723392712c1df03aa3cf47a081751a8a3b6a70ec82b0f8e38741ac83711c3f056479e4e1da30e0a047a78e1b8c7a10da709c5511ead384625792ea9c1f07d435a8bd797ae17b2706d3431e89382e24f94f1158d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59ba086c9411e7a07947a080e703d63cfc04081f31eae01dc7ac83b11e8a073406c80cd051a0f7457082030bde13dc1d88f4505fa01940e686f70e1647347ad810d10092b864a08f3d03ca3d0407381eb1e7e02040f98f5707623d1417e8065039a1f7c3f2889f15c212e431e8e9f1e9d25061d88f4506d20bf40e68b8912823d04073934297130ec47a287cf24820a441d88f4506d201dc7ac81cd0cee59ec91d80e91e861f4e7a38f490cc30b4c967407787623d1414a807701ce3d040f281e303ce3cf479f8f4b06d225049ec91d1000a360a06ac70f09ed01de3e983b11e8a0a540e680771e9e190c60782fd1e9639ac068d24725c901de7508f51010a0ec47a282951d4a3d5c3e981cd01b203540688deb00ee3d6c5c48f551d4e4b4c0398f4d006a4dfc1fe91a30ec614fc3308ba50e7d3a9e04283b11e8a1e7c3d187c72a2a3d2c0f881ed1e7a4ddc79f4b8987623d1414a8ea51eae4b943cf87a30f8e54547a581f103da3cf479f853529ca2e22750c40507623d1414a8ea50cf60364a4491c523aa18f47508f4d007a01cc3cf924f251a3d1c75391d9033e5252753c6270d6a19c2750d1c50902252caab84208fa70ec47a282951d423d6c05c8ea51eae12e47a787d300f53a961d88f45039a07cc0fa8f3d0cee3d2a750c0b9018a0ec47a281cd097a3d5c0f981f50a323d2a45dc3691e951f4e92787d30f8e03141d88f451d4218f4946826f04e63d1c0078ea51e7a0da47a581e703ea3d047ab88bb096a14c46f24ea5839a03640f581f31e7e3d5c25a8f51080a1ad49d784709d431f1c05c83b11e8a07347508f4b1d3e3d5c0f986771e793a860f381f103da07d47a08f3d29ca3d5c45d84b50a6230c47a84e9f896a38e274ec77f0e413a5607680e91d273d0403a8eda9d1b07cc0f78f3d29ca4fc2735c1cd03e207b40fa8f3d29ca58f47ab4c9f85de0b049284bad9e8600ec03c494183ca078c4a049a383e207b44a0c9411e7918ce1ec82f307890ec664f83b10c663d64735835900ea3d045d68f5b1e7a268c0e68e3f1e9203b417a86fb1d1a0f8c0ac8315101a1f3a319ce6b175a3d6c79e80cd1d263d3c319863d29a53a4e6648e918cbe09ea5d6c9a3175a033400e91ab07630ec472d8f3c87633d040f38f4b03d23d5c4d183b1175a0e021d8cf4103ce078c11c823707613a3e01d8f429d1b07e40a781870a6203344d08f4f0a723d5c0fa8f4b1cf71f2c2e449a181b203344d091aa9cd7033452a49a393463cf464fc1f11cf63d2a4d1ce6b193e268a740c7d1106a10da735c279003a03348d589a2993f3a0431e8e8d0cb2197c7ad8f4f0c6712ec06693e91e9a0d6403a8f411cd63d4c9a88f43193e18cc7a54e6b89760fcc0778e6b08663d2c41881ed03ea4744a728b871ead3a367ac8e3f1d0f0a947a44e81819a534a4d1cedb1c923a047ac86591eb63a1c79e81f103e6268a743ce811eb219647ad865f1e9e12ec7468e871eae07a473e4e8d9db609e41178e429d0f3d3c29c863d039a0d640ac8e838fa220d473b4e8185523b6a5d6c27b0cb22d2c7a786d1175939fe8e981589cfb396c7a04bad9eb209e41ac81cd02c63cf45d685391eae07d40f781e91e963cfc7a092531cb61f3c9358e3f101a206c3f18f4901da0f8c8e6839d1b9a1bfc55a4bad84f2058c79e835904f618f40e681590fa2474441a87a5175a3b6c03c800708692eb613c80751c7e3d047a48bad07c62aca73dc3bf03d6058c13c8c3304720ec273bc539086d39be3cf87c727e139ae0e683010976399429c8f5703de3cfca728e698102498a732c4a11c2a020c0068f47087218f4a984e6185a60c8a72fc8710885396e0fc8a83829e060a528d37f1e9901de03082ff0c8201da2e5c06f0835094e17f82950952133426084c71eae3d4c7a880eb0b9615820a8c63f14a210da038c2371e8e020c1178f431e7a394c29c8f5703ea14c4112863d00e2094c7ad84bb1506396c7a881511ea653b40828f411e920a6492d4e5b846e08e4116859d075d2a0e7a18f3d0a723d5c11280290046007406d84c309923d4c7a881510f1f46ac76d415187ee019c01d927d0f3220b40a8878e84a708dc7a3822f1e8600a40118e5b0cd6094c5418f4e9cb708dc7a3822f1e8614c401880290046395c7a785390a6e3d5c7aa84d1273e07d4714951f1bd2041a729c2371e8e08bc7a18531006200a401182fb1eb6394c9cf8f570a723d3c3358e57899e112a729c2fb1eb60bbc7a482531c5139460f8816c9c9b0bbc17d8f491eb60414262930e9c7f03f48d58e3f1eb1392e1b880751c964cc47a94e4ba7d63d3403a8f4106e23d2c1ed869106b2392c996827a9c9718f432f86591e9e3d6c25683f3060210cc94588309c9322cc721c29d1e853906080933887c312b401d886b0f5221543cf882b01d60f847ad86f90c7e1384a0b927d1ea213242e38f5687c300ec435879f1056132c2688f511eae2e4429985391eaa3cf401d886b0f4a1f940bb8f4107c22676075899c9c770f8c9904b998f963d2c31e84ad04c63d140a7827b2a6200745cc4df39eb217d45a04a5baa623d1a131c0751e8203bc03482630c7a191c3218f5b1eb211447a88df301fa3d2417883e32d42296c3fa4df3899602349cf80db1eae07b429c8f3f01024d64a8c8f4705e2344c7a44263844e01d47a080ef03a2) (q (ReplayFast.packedGroup 6 0x247431e8deb01a23d4c0f78263039a3d6432b86511eb60bfc55d8e351e7e0e8c7a541cd83de03447a984cd00ea3d040228907021a0734178827197aa3d220e6c91d0c7a133422185310aa23cf40e881cd1e96098c47a8abb0c9d07be0688f5300ea3d0426684430aa23cf40e88531123a18f406284b11eb659bc7ac810d06ca382a0e6c3692cfa3382086c289051e3d0c8d68f4881a31334221855100d2011407f80771eb659bc236407780ea3d0479e81d11c11011603b8f53008a12ac7a884af1eae04347a780d11b523d52068c3b11e8a01dc7a98045095e3d5c0fa8f4b03e63cf41b481e91e8207bca7282630bee0f6c417404580ee3d4c13180d1008a3d043108edb039a3d2c0f88f3d03ea3d5c2fa81ed29ca3cfc1d88f4506ca4ddc41787cf07c649047a491ad1e86089c1428270839b01dc7a9826301a2188476d88bb008a3d041d88f4500ca073417e80c70fca234c79e81f31eae17d41ed820291a70ec47a280771ea6098c17e810d1e9e38d429889a0917701dc7a98263021a3d3c1d88f4501b2021404080bb1ea23cfc20281eb03da3cf47a58e35104314c4221462180ee3d4c13183b11e8a1884040800100123cfc0f581ed1e7a3d2cb5693e68c4301dc7a9826301a20ec47a281cd0c423d6414a931705fa3d2c0f881ed1e7a3cfc972879f0f8e4dda310c0451e8201dc7a98263021a3d3c1d88f4501b218847ad86570bce3d3441082fd05ee0bc47a58f471e9207d46898f5725a601242fa92e8904301dc7a9826301a20ec47a281cd2631188603b8f5304c604347a783b11e8a01940e680d905fe4a243d192d325aa3d3401a800307fa110c98284250a62584493384498a8e3cf2022c0771ea6098c1d88f45039a01140f281e71db63cf4ba28f4a84c703ac0778e9281a318f406882631db5099e11882d30579098e03a8f41021a3d3c03b8f5307623d1406c8445089252241fe84070a623d4424f808529e2059479e8b311e9607b40fa8f3f0b523d5c2c38d0081a318f40868f4f07623d140e680d901a21114a4483fd1ea23d34042803d05222e82068c3b11e8a0bf413582671e9603444d1410d87623d140868f3d03e23d2c17e80771ea607947a080ef04c63b6c25687cd0c8e18847ad47cd85225772310c0771ea6043479e81e51e8203bc0f58f3f010207341d88f4500ca07c47a582fd03e63d5c70886f701b20e7631e86f284c7043479e817900ee3d4c0868f3d03ca3d040f98f570bea3d5430b853302ca3482086c0771ea612b41d88f45039a0e747a080ef021a14e47ab81f503de3d2c79f94e505fa0da4734410d80ee3d4c1ce8f4101de12b40868f4b03da3cfc55d83b11e8a0bc47a4810d1e9601dc7a9839d1e8212b40778abd1db60ec47a291ad1e860a141b28262821b01dc7a9839d1e8212b40778abd1db604347aa80cd1cf50e7603b8f53095a0ec47a2804503c607a40f38edb1e7e3d5c7a580eb0a72234a086c0771ea612b41d88f450a6e04347a0804503c6079c76d8f3f1e9603ac469410d80ee3d4c0e680ef0bee0e7493587e318760edc101407787623d140868f59052601da1cec3b11e8a121473588ba80ef18841ce8f4900ee3b6c1d88f450f9a3cf40f88f4b162e202e8d68f428f9b1f3403b8edb0fa701d40a781868f9b18841ce8f4900ee3b6c1d88f4501b203348d68f43162e089c7a581f11e7a0d94136827119be0bfc31e8f4f1eb6112438786838aee13da310c0771db601d47a083b11e8a07343fa91d11042188479e937706ca3cfc0f68f4b05fa0f6c1e2462183e23d2c34186211ea91a0e03b8a3c8c431fd440c810d1eb201dc76d80751e820ec47a2836107b64a821cec0771db601d47a080ed021a3d641d88f45051e073406c80cd0f9a13dc2f786210fa6202c7a583dd04061f8c40b836119de1a0c1ce480b8bde01d47a080ed07623d140f881ed1e7a53941f18b7c8fa701d47a080ed039a1fd43f28dcc8f9b1bdc310c3b11e8a01dc76d810d1eb20a3c03a8f4101da0ec47a282f1039a0f8c18a8809101649ac3f987e5040618847ab85f31eaa05e479e836517461faa310c1f51d1a3d2a086c0771db601d47a083b11e8a37ac3108f4905e203b4086462181b2033438b832309ee463c63e410d87623d143e98f5710f6188404080091e7e07ac0f68f3d1e9604341b487cc8fa71f4c0f98f3c8fa707bc79f81f51e960ec47a28369258a1f363e687d290f712e45708f4e8fa70ec47a280771db64d44722462180ee3b6c9a88f4307623d1403281cd018e1ef48e892410fa6188479e47d387623d140f88f4b06c25a82310c0771db64d447a183b11e8a01940e6810d29ca07b443d8f4a821b0ec47a281cd277901de1d88f45021a3d2c0f881ed1e7a3cfc03b91d126ed01de03b8f59021a3d2c0fa8f5703da079c7a080e70c423d3c5708f3f01020ec47a28065039a1e9496e8f430fa6031a570c4bd096a25067ad8ae11ea11f4e1d88f4505ee0bc43e94621821a3d2c0f68f3f0102079c7a080e703ea3d5c0f88f3d29ca01dc7ac83b11e8a073425c85392c7e188448b91d11e920bdc3d28f4725ba19847a1410d80ee3d641d88f45039a036406682fd12823cf40f581f303ca3cfc7ab8f410102039c0868f490e2e0f6c5c487df040617bc27b4b8987623d1403281cd2a2e227c7a884bd09723d6c7a78ae1880a) (ReplayFast.packedGroup 6 0xbd47a495af05ae03040848deb0dbe3d5c2f1815b0a6e3d54300878082b728ac0ad46df8b0e14e4a0986df1b1d02fe05d8109005a02fc26784d109963d3c7ab8f5110f209f41ac89371e7a14e45c38a2ba3a62e4249bc02d017621e413e811d06e2576243cc0bf099e3d3c2658f5107ee13447ab80bb018a0424017801b0042009c6f5863d086620b43ea8ba52b7e1e440928f3e8fbb504c79e40bf804e008405d802f003637ac5d280bf0dea1e463318a2a817f00bc05d8109008a048428a81250a223cf42388f3f1ea21bd431e866b1e9e24dc2f68f5681770084013802d008a3d1417f82f105ee3d6c7a48f47017602fc15e93150de102fe7a282f71e8e0bf47a583a5005e009c010801b174a02ec17f8f5b005a01146f586b3017e3d5c2e985112e2e154c09345d39c1e14542f640bf9e8a0bdc7a382ff1eb61ad47a886a505fa3d2c1d28f3f05e23d2401380bb004254347a087971ea603140608109005e17d42c395bf0fba20fc43c84570ba60fdc2988a5f1e9d02ee7a282ff1eb6132c7a884cf1e9e0fdc2688f5700421e5c7a982f71e8e0bc47a482fd1e96031405f80bb021200bc00d8027174a0e9479f85872b7e1f5c3ee883f08ae59c43528f4d2d1a3d0c113879100764fac76d479785fe3d6c02284c51bd91e3e72682f71e891756b518f4684772e8c6f580911eae08e411d80951eaa08dc018801d088a3d6c7a382fb0106098c06784c71ea21b04353878f0ba317c425880611a7a1754b488d3309c217443cb4ba38062111a5bfc1d51c21094e32082ff052a09bc3fc885504a500e63538f46804718f4016801d008a37ac13180231e7a05b4ad687632a4e471c9128f471e863d1403e8edb007238ba011c4b104c618f4018806300462dfc7a282370cbe3d1c7ac808305f61be43de889f114e212c37186a50d4e3d44263936508d52dfe0118263044a00a402282ff16fe020c0428f471ea208c42638f4317aa3b6c143803904dd2dfe17f80630962098c11292890fe60d9413a40238052008c0ef81d103ba3d5c7a08f4b099a543241cc06300ca20e479e4a5b896212ec25b8f531e9e3d4404688bc88b30774031826316fe2e243cf87a310561f1c0ac87eb0a6200240088b7d1eb611647a784ad116a339c31e8a5a9713098c96a4b7f83ba018c1318001000e000c01d87eb1e861f4493588b3106a18f445a8f4f0cd63d6c5bec4b106024a22572c2632785208e14696628feb0b4c721472b84c613547a880490956136a36bc4cf008a2f5400c807c8d1f3d141138f4f2baa1fe441a951b1b923d147a782272baa1fd48e887f309760bfc03280751e8215047a982630d1e3d540bc86d71e7a4a241b288228d1f098c7a28f4f044e57543fc885500ea3d0457282150dfa4fac7a441a9820a01140348bc3254e3d6c9f58f4d26a23d0c3958f45044e06a445e8f4e835306a4347472b808a01a40828bc3254e3d6c2a08f57097a46ac00f93511e861c5c32e8a551bfa1a8c1ac8e4b1e9e1dd43958f3c9663039c96a4b1780ea3b6c7a282910da210b43398f450c7a01d476d84bb0f6a575c9468f430cc23d1a3dac7f9249e20d43cf8433000e01e2214c4bb00ce0bec041842903c2077c0ea8f4b1e7a3d0455d87b50c7a2c5a3dac4bb0f6a2c5e0808263064a05dc37b8f550a6617c498884368f6b191c7a2837104fd10a613184bb00ce0bec041889f0f3e10a43da86471e8a22cc7a1803b1c9201ca3dac08305f612ec03382630f6910a603382630f7e20d444f879f0c7a10a2570c26300ce01d49f58f411e9a07549434abb87a2098c1f28f4103aa492c4ce42b386460afc26482b11ea249f4416929315763d1c17d86a705652aee2648f5124fa20d43d4826305a628f66498f4293433d1c112892585f62492158c263008a18f44d08edb147a3d1445995312b4609ec1918f431e8e13442648225057e00ec7ad8f5105f61a9c15887ff0f460a740394a3d8c7a191c4d1d3811eb5268602280751e822f0c2288f5111a713245ea454980ea3d042288f510992023402285491e9203f4987870d1e8a191c7ad45498c7a1524310c62111770a5c7a1462191660a2c7a24549991a1bdc03a8f410dae18f4256826300ce15247a1817911660f8c79e8f45062a0d9440488050fe637da2a4cc8d0dee18f403a8f4108a23d44256826300ce01a431085491e8e1f4c7ad86472a623d123e9c6b52b911886264808d008a036a2a4c08305824a622a0c0ff0986129603480451786036a1d8cc9f03df4c6c7a341cd894210c2068c07500d2011426680d107fa10140f78f5908da07341d8818688db007c03e8f49191a01d47a080ed080a3d4404283fd1e9a101c01780451bd63d4c24f8049095611b47aa85f709b625c4425889f03a23cf49bc855111da05b2236cc8d00ea3d0407694cd0dae195c32f8f5b1e8a1bf4032889f07c60a2c94d41ef81a210141fe8f4d0056133402281ef093e01245ea8f49054a2b1a0f7c4cd00d201140f78f3d0763154465341ef81a20ff402284050fa6073626685410c0a2dfc2f291a10d9216bc25240d1899a01d47a0891d088614c42a085511eaa3cf40688f450cd6197c7ad8f59120e0a240e681ef1ea5073625881cc8513011417a827083df3d64483804501fe4c3a0e6c1d100c6098c2fb86f912861382068c4cd0886154479e85490a62))) (q (ReplayFast.packedGroup 6 0x7443f5926323a200043d292d482432d2c7ad411d81361a4a063c4cd098e3d5c2c38f508137047479f802f035e16447a7809b03b64dcc7ab409b804e008402281af01b6031c7a094ed08de3d6c7208f490dfa12c404d80dd0d623d2c1308f45023a3cfc04081210b9d031e2378f5b0512031a090c5911e9e06bc017938a818f047479f81cf035e16447a7802f271609847a28065023a3cfc04080bb004e008402281af01b603743de88a7018e1f642c88f4f08aa3d442378f5b0136048408f8109005e37ac47a8f47032a161423886a50d6e1b8c39f81850aaa3d6432d844a8b2311bc7ad809b004e008402281af01b603741308f45023a3cfc05d8647097616447a081cf181d164606e845780ea269476d445588de3d6c25b8027004201140d780db01ba09847a28065023a3cfc040811f0176042422b8f4f08aa476c49b8f5688ab11bc7ad84b7089a009c0108045035e036c06e82611e8a047479f81210176042422a8bd71ead115e2378f5b04c23d14323845688df0474090811f1bd611bc2c88d910e7d168e3f89293056916460d785a30de61bdc022811d023e1ac47a5846f0b223d4404d80270042036c06e8f3f017604241ba83af079e0f448f88f49062a201c3ea95bf1eae154c2e945a39bd6047408f812108de16447a8863d0cce115c7a745918d6a0eba237c1af0242047c08e802f1bd61bd4378863d0cce3d3c22b8f510b4611c480985910f01115e04d8027004201140d780db01ba09847a2811d1e7e02ec2598c0f039e3d0403a95dd1db511560328081126d026e01381af04c23d14090811f005e37ac3eb8f59013619447a7409b804e01140d782611e8a026c7ad88411e922f5443c409b823e04840d780271bd609847a287d71eb2026c379870d05163d220d7c2611e8a019408e8f3f010202ec08484a908de115422b8f4f035e28aa22bc45504c23d1423784571e8e12a40678065023a3cfc04080bb099a131c2678f571ea23d6c0ed85870f7e20fc46b88a510f30a4476d445584c23d1423784571e8e12a4032811d1e7e020405d88791e9e133426384cf1eae3d447ad81db0b0e1a9c3df883f08a921e61308f4508de115c7a384a900ca047479f80810176042443c8a2b9eb613442658f571ea224de0ed80c70fb256fa43cc22b0952047479f80bb2baa191c3fc88f5106a076c43c8f5707ee21c62648f5088df09847a2811d1e7e048413186df1ea63d6c26084c3097e3d3c7ab85a91ea2191c2c381af08de3b6c07480e71e923d0458b8d3088df3cfc1318f53097e3d442618f570b0e13047ad80751e8203b47a4846f035219ca237cf4504c63d4c2608f4f0c8e2bfa0d7c8411e920a440d78eda88af12a41308f45023a3cfc05d845703b6073c7ab8f4109a2133403a8f5b1e9e3b6c32387cc88af12a406786b11e9609847a28065023a3cfc04080bb1bd6031c3de92890fb24904453928310e23d6c22b84c7099212fc7a78f571ea6191c43c801307e657547a688411e9211bc35286e30dee4fac1928abb1db511be084802f005a0af40ca858508de1b34b904879895210ca22bc11d1e7e020405d84a904c23d1403280c70fb221c47ad9289250604247a895bf1eae13347a7864715611156254802f0036115c22a83f508e610947a648718212134426585988faf011414782951e922f5476d45a388e211ac2d785a28dbf0084013804501ba098c359c0db098a3d4a358c11d077e047c1d54289823e047401784bd096212ec7ab8f531e9e476c8cc426182be1b7a05fc6650cda1cfa05dc02d017609e41448f5b04c23d3c05f80bb018a04240228deb06b20ce4358863d0cc61bac3c888710242145479e85ed1eae3a0c5c346b181760be6016827a851302fc05d802d0da20c0417d82f51e963d1c7a4828904f209eca0386c3078e3582144c0bb005a09e405f82fb1e8e1adc17a8f4906023d2c36882611e9e02ec06280c1016e0424016835906e20dcc79e827b0c7a19bc1448edb03522a347a94289a7fe1fac7a691d12dd21e9451e4261817e02ec6f582611ea20be47ad830105123d2a17cc02f005a53a433586b1067221e2144c027004201141308f51098e02fc05d802f003600b46f582fb05ea0a247a38f490d6e543417c827d0cda5c5c439818285f309847a884c7017e0bec7a386b7005e37ac19c8e5e84c31f5c17c82611e950be619c80bf017600bc6f5830105f23d6c7a3866b0d6621e64388e5684c31f5c1ac80bb018204241b88f3d04c23b6c3f587c90faa21e426784cd1eb63d5c17d95bf0c9d21e605d802f004e0a247ad866b08891e3e010802701fe4a42130c7d701760dc419c802f004e01141308f530f1e13047a383a5024e1444221426181821f5c05d83711e7a0d6408487eb23a21e94a38802f04c23d6c33593ca84c302fc00d802d05f63d1c15c8b8904c23a3a3ebc0bb0dbf00b413c40bf817600b405f82788b333d5cadf8f50817f02ec05f8f5b05f63d1c1808f4b074a3cfc01780270042006c5d28109008a0d641b88f3d024e14542cc8f4f245647647ab8f512b7e1f5c93592528b3300bc0138021003602ec05f8f5b05f63d1c5d283011e960e941b881270a2a0f1c17a8f492b5e0b4c1aa86df1ea211c42cc93008dbf00bc0138021003602ec05f8f5b05f63d1c5d283011e960e941b881270a22145479e83591e7e) (q (ReplayFast.packedGroup 6 0xe47ad81231e8a002c7ab8021004e0be47a080751b3e3b6c1468f4885f300e47ad815700163d5c08e812501363cf405d810904eb0744933403980163d5c08e812501e63cfc0908f4f01363cf405d81090042009c02282751e924cfc7a980391e82074455e8edb17aa13247a8808524cd00e617c800b1eae008413a8f49024a026c79e81231e8a047405d81211e9e191c71a8f4b004e01d4a8383e502023b6c2648949064a546c1438f510dee20cc7a188a705a600e437142f980163d5c0908f4f02463d14323811d024a026c79e80bb024e074422b8f4084eb04847a781231e8a191c0058f57023a049404d8f3d017600840138841024e07447a08075282a3b6c3fe8f52824b002c7ab811d02423d3c04d8f3d0a6e3d5429881231e8a002c7ab80bb024a07447a0807508aa3b6c7ad82911349049604d8f3d02463d141b2853101363cf405d810924c6002c7ab80f31e7e00840138045010a3d44264859d045a036a091c12302423d3c04d8f3d021200b417c863d086e20c48e88c9504f1048e13a800b1eae04740798f3f024a048c04d8f3d017604240168deb07023b6c03a8f4103a216647ad879102ae164413e459981e63cfc09281211e9e00bc00d8021004e00b46f5827904f623fc32984719eb238fc18d8f48870304847a7809b1e7a14dc7aa853104ea002c7ab811d01e63cfc05d8109005a0e043dc81d11e82181c0d085e288ab1344a8f438180163d5c0798f3f005e011404280011ea24b54264859d08d21ea42f2847310aa4c3213ac00b1eae04740798f3f02423d3c04d8f3d017604240108027005a01147a9941509863d0406d81d101fe3b6c13a85310a6e3d5430285e50b3a3d4404287b884eb04847a780bb091504760108027008a037413180db09863d4a005c02d00163d1408e835904f104760058f45023a026c79e81df02423d3c29c80f31e7e02ec0848275253a020c47c4275805a0e0208ec00b1e8a00b47a5811d04ea0e062e782898c7a09ea13acf4b02423d3c084809b1e7a04740ef853901764a740ab838080170a240908f4f04ea3d6c323809b1e7a077c29c80bb0212173c005929c84eb026c79e81df02423d3c29c80bb02121b7c933815781e63cfc0178083010a3d1c0ab8f508393191c420812682af132c35a81a108e1049ea128c0b087103ce0908f4f01363cf405d80810d623d2474a80f31eae12e448b40f382ae3d2c01386b11e92008474a86930ba609d47ad84550136063c07981211e9e00bc00d8127096612b47a88f53039219d4385899f0ccd049e01386b11e9200840228e950d26036c04d8f3d03ae02040c7806301760424017801b0f6e1f545d28195024e16142cc41578d623d2422a8f4501363cf41b481568d6309d47ad84551e8a026c79e81d70176009c02286df0d262f549a18eda8d2709d47ad809b1e7a075c04081211e9e018c05d84a9099613443df8f511eae20d41fb85390861174e04d8f3d08aa3d141b285d28ccf2e941d745d39e9211547a281211e9e026c79e8021004e01140ab8f4b0ba612a425687c101b653b476d88b71e81174e7a481571e963a5413a8f5b08aa3d1404d8f3d03ae02040c781211e9e018c05d81090042009c02287bd253a490429885390a6e3d5c7aa84d1273e4e04ae48de90d86547c2e98f53020e3d1c39085492b61055e74a84551e8a055c0908f4f01363cf40108027008a12a425680db1ea603fca768edb2c5e3d0213ac1211e9e11547a2864701363cf413a83650b9d09d604d8f3d08aa3d141b282748cb749f47a845cf82423d3c04d8f3d02120084013804501ba098c06d8f53098612fc7ab94131ea11156016845504f51666288822c88ab063c0908f4f01360084013802d008a115413c83590672049c28a851102ae12a425c80db045a3d5a2c8c35924c5115631e81211e9e026c79e81090042009c016804501ba098c06d8f53098612fc13c8f571ea20d64a09427582423d3c25d815781363cf404081d7021202ec931412181363cf403182751bd6055c0908f4508aa3cfc0eb80bb010216443de88a70f6e1f5432f8f590cd63d6c33686650c7a0424017801b0042009c0168045030a2e94b8b80bf0a2a065437180c70d4a47642f685988b230084013804501ba098c06d846f89823d4a22ac123024a02fa144c09b06ca3cf2090c09b1e7a0d94090427584ea3b6c2548021004e011406d80ff01a23d4c2578f5684eb09d40ab812106b200b402282791e8a0a541468f591e92195c52d8f5a84eb09d405c92e484eb00bc25481090186026c79e879f0f8e20840aa41af8dee1bf44d1415782420d6404d8f3d005a09f41b28f44824304842668f5701363cf425481df09823d4c13181090176131c7a8808524c5048602281211ea6055c3c78eda82af055c0d78f4882af04847a98027008a22f2090c02f088a18f422180bb04c611547ab80d11db606bc0ab8f490f9e474409092410f4a3d1496a800504e906be01784430176055c3e791d124821e940d782891e891156131802f088a18f422185110a62026c79e80bb021237ac0ef84af253a02040058f3f1e8a048c05f41af9d2a4b4c64b8f4d173a3d62090c02d008a06bc52d812084c309840394289851a208c130c00504d9055e04d8f3d021214c40ab41af81363cf405d81090042009c02280db17aa03740808edb1e82) (ReplayFast.packedGroup 6 0xfbc559451980ea3d042288f51085a05e479e8519250615147a4857b1e9a153c31e94d50c4212522bdc069001601449f48947019e08bc45d84948a9f12b49af4545895a4fac07e91ad14aa3d347a1835907e6330c5cc84328a3305e479e80751e8211447a8808d008a14647a48bd501fa46b452a94d51e8618f43e58a8d1e9514663f180751e8205e479e81d1095a019c131800b05ea0f8c6e6928903fe17d404081a51bb63d5a24acf4f06363d6403a8f4108a23d4404686fd05ea01a4256806704c6011424a880d02f23cf40e883e30f7a24547ae8908892b01d424a448780ea3d0425684cb09a23d447ab84511be509867a78f4504c23d0c11384871eb61ff4aea8edb0fe601d440484959e820f8c5a1426185e2019c13184a9019e002c02284951eb6132c2688f511eae02141fb85190f7a227c94492410f3e4a0c2188ce506b20984709451983aa077c7a08f3d00ea02ec76d87fb1721121e178830309963d442688f57010a098c2548ab91db600ec6a28ba103aa3d0211bc3031eb613447ab822500ce098c254822f046e3d0c7a382c11c4a2f1a235cf490dfe3a5426784c71eb63d4413d822f046e3d0c7a3829b29d50ffe0ef81e107fd112e0488f57095e098c6f588b31e8600ec22584cf098e3d6c7a8846b1eb20a8437c807300821e7c3d48f4d0f8e21541fe84e10be23d5422385310a8e14fc2a28f3d244a077c13e835902b111ae11d8e9088970b0c02295a2812313346f584570896024413d4457806209ea1cec04505864c3a1c0c2a9053a3d647a1865911650b0e161827e85f34f947ab42c391663d0c01d81011e8204147a9806101ba1a4414e80730f4609eca988e2b1e8e339c71483fe84eb3d0c0678f4904ea1bbcb518b9484eb3d247a180dd019e1bdc26e847308d61f4c5ca42738076037459880731e820a640808f48835f002c02285310a6e3cf41b8816c830b0a3474a932882af0ff474a8b4109c23d6437e966f1eb505467a6803d051a06bc0208e3881e73cf40ee851880ef01dc7a240b981723d247ac870b098a135402280f30192032ca7680ff1e823b6c0ab8f4502a2061479e82731e8e09d416181d51eae150c6f442c386b20a8c1f182c31e9a00f4b36929f0f4a206445042c385e23a541ac93cd1e8608c4151800b00ba251c0198f5107fa3d3c259839d10f909d67a48f411db63d140c28f3d05e20a8c0308e950016011413a427381723d2426a8f5901e653b47a080ff1db6131438581571e8a061479e815105e20a8c0308e9500160114139835904eb4f940b68f570af221ec0ea88830c7a1a62139c0b91e920bc415183e31d2a48ec3f9880905860c320c2c365116d054607984d529da3782079cf490e16131402280f31b26036c0458f4702a23d140abc6590de505461458e950e1613140ab924f02a21e7c1f18f4100ea048a0abc39d2519054614582f11d2a1fcc92788090f3e0c341608f4326a2048e9728eda823b0ff4b3740f38e16131427b84f51e920114302860f1eae3d0443d81d502463d1408e863d02a21bbc07980da82a301a403581258a9e3b6a091c04502431964ad1411d9d2a011403282f1051638c44418f471db6022c03480da81733d6438584c5020a02e431e81a90cb2195c76d8f451e9e13d4148811d1e9a12047a884b307ee10cc3da8835251a1ea47a380790cc23a3a08ec03d07e6011414896b100f23cf43cf806b1056009c0108432821313d42da84f681e755642bd869881733d64262870b0de502de1ac809b1e8a0a44139409b86e2064a002c06b01ce3d0474a8f4904c63d4c05c80b701ba011448392a7117a4c9c04d8f5b1e9e3d5c419863f248202ec1548151006a001401d826f192102ee2998d6e816b241c74a8f4904c63d4c02288bd1e9e02e405b8f3d016a14e47ab932700da0aa47a2864306ca1ed413940b59e7a241c74a8f4904c63d4c02288bd1e9e02e405a80b701763d5c99384c300da3d143eb86431c0e380c21940bb9e7a241c74a8f4904c63d4c02288bd1e9e02e405d809b1cee01b43218f44817720c441a91d10f5258fc0018a4c8137011406e82631ea6241c74a8f49254e3d6c45e80db1e9e12fca6b83f71ea101260248f4f04f618f402283f3007a026c7ad8a5b27fe10cc13180e7106a3d4c7a087a907ca01e496f82a91eb1026e31e806d008a19647ac809b120e009c7a9409b84c612b46ee404984f20dc479e836b04f61d941ac863d00da002c0228deb16963a4420480bf1eb63d6471f8a5b120e061476d88bd00660aa47a9803504c62e2497787a70f523cfc44a885527c213747aa847301363d3402484c70b3e11a204dc523084100e695186d1008a026c7a386a700723d3c32f95cf1e8653647a4827b005208ec45e8f5281371f1c619835906e2263c79e4039896e0fdc4158a070d4e4a8c13d82250569009e08292a68043002c0148019005602344838f511eb212cc7a786572ba1002e0228027004200bc0908f4f01e63cfc00584a9097212cc2568f571ea23d4c2ce8469022659a2005c00b1eae00e47ad8157023a049404d8f3d0176042409182751e81048e17c800b1eae047403a8edb0ff604847a781231e8a009c01080391eb6002c7ab8d9f1e920be403a8edb174e190c7ac863d024a4e0438384d101e63cfc0178b9108623d441f9859d08d23d34243847e85f3)))) (q (q (ReplayFast.packedGroup 6 0x3d4c17782c1053612b4355407d8386073403e8f4304a23d14542827a84a301947ac80d11eb61b5c7a481c301fe3d4c37f807d1e860a6c03a8f4104a2214c40691cd1e96213c3f98e9505e2089c18a826d07a20d64424407d839a01947ac80d11eb61b5c7a481c301fe3d4c37f88b31e8a0bc4147825110a6203403e4251839a01947ac80d11eb61b5c7a481c301fe3d4c37f8e95099e094422241cd80ca3d640688f5b0dae3d240e180ff1ea61bfc74a890700d2002c31e866b1e8a0bc414781cd1012203c3f9885504de08941138f43009e00cc128c3fd080a3d345ef8f50839b03447ad86d71e9201947ac866b1e8a0a3c17881c301fe3d4c37f807c838703447ad84cf09490576160831082ab46aca6a81c281a30344086cf53245a03fc0328f5924ee238a068c0d11e9e019423840d180ca3d6406880cf0982131c7a98f51021a3d248d693e9093e53c45ee8d04821b03442638f51010a01d47a084cd1eae07542608f530bea01947ac86f904c612a406786d106060bd438f810d1226137c9f494f0821b033c0328f5905361722068c0651eb2034474380d100ca3d64483804501fa4c3c0868f4481a301947ac8907008a03447a281551e9203f4987415581a23d1466480751e8205747ab81551e96074c1ee85411ea612c40328f590df60c0c3688f530e3e24544898c5c82ab01947ac86fb06061b4448380751e822e5c13c8f530e3e1a4441c84b102a905760328f590df60c0c48386d100ea3d040348045097a07543c18f4b01b609e407f88391ea61c7c0aac91507c63172068c0d11eae064c25e80651eb2241c03a8f41008a1abc138407d9d2a01d4128407785e212b43218b41109e4a0c3f9938280cb01dc7a9826300ea3d040328f3d03a2018c03e8f49191a05747ad81551e9e195cb37948908da3d447ab95170bea373a0aac15d1eb601dc7a980751e8211447a884cb00ca3cf4005804502aa14c429c8f57039a020479f964d0b3a50042f241cd80fa3d2464680651e7a018c03a8f4103a201dc7a98263095a227c3ef81550a723d5c298815d1eb611447a884cb008a37342f785ea82ab01d47a080651e7a01dc7a9826300fa3d2464684ad03a238dc03e8f49191a019479e80771ea612b403a8f4103a2098c25081a91eaa05747ad84511ea2132c0418009001a3d1c0aa84390d6a49ac31e86ef0fc6152471d8f56835312b40e88537039a003471b415d80fa3d2464680771ea6098c03a8f4100ca3cf40e8806309621bf40ae8f4f03523d5410a8537128506a67a780771ea614647a2884104c212520aec0771ea612c403e8f49191a098c03a8f4100ca3cf40e8806307c603447ab85f509d61f9c3ef880d113e2d0c041800905163d1c4178f4506b230ca03ec0751e822f0c03b8f5304c6019479e81d100c603f403e8f5b096246b48d58f43003e061c0ae8f4f1bfa3d141b282ff104e5a820aec0771ea6019479e842d0a32330c347407d80ee3d4c03a8f41008a1b5c2c88f4f08a23d4203bc06500ea061c0328f3d0a823d5c03b8f4900fa3d3c29c867b017206a438b86a11eb64d447a1857919862bdc36c8afa80ef057433d80b91eb6019407f91ab003e46646fe807682bb323474a867b01723d6c0328f3d00ea3d042a08f57097a07447a7919f0a72007402884a11e9a05741f98f45087218f4732835904f901966e380651ea603fc2a08f5707464d447a180751e8201a402285f30846130403e8f49052e13ac3f3880d076101f626081a9038601f2211c0751e82108c0328f530a823d5c2f9867b01723d6c25e83a30a623d3c8cf80511e9a4e6441887e510d213ac2b68f490ed206a438b86a089d73a546e643a380ea3d040ea85411ead019621180751e8237ac03281d503a6073c7ab8f4b1e7e15442a98f4f08a23d4426484eb0b3a11a41d195b680cb108c02280651e924fac07e8bc30a8a16442cc8f5b1eae13242a88b551015151603a8f411ea211442a28f4e8b3317040328f4900ea2f0c2bd84d5084601142c88f5b0b32151c03e84050c2e37f45678e011e89166625785c100ca3d249f58f4d0af6098c26a84230a6201d47a783f308624a0c42784e10db21b6c57081790c2e25f22c8c4cb17a9108e03a81791eaa16442118f4f1ea615ec2cc8f570c2e167e2998d208b3301142118f5300ea16447a78f4108a23d442cc80651e92023446945999e8201140ea81cf1eae3cfc2648b8f0b3a1792211c5911e9e002c022816d1bbe05e47aa80751e8215047ab81d50be614cc2cc8f491d2a0f8c10187e32506108a2ccc67b01723d6c9a88f4327d6392c5604591808a01d47a0806901a247147ab81d50a8a3d4c2608ca68a8b3d4426a80651e924fac07e849f29e237fc56340658af6323418180751e82098c26a800b008a15147a783e302f203441018f570c2e1f7c2578065238a05b47a8951710720f9c4b5406580ea3d046f583e304061f7c646830302ce15542a68591113e0194ae28f448b23020c040896d1e8e3cfc1d283e68af701d47a085f71b8d15160bc80751e8211447a884ad00ce32341318f550bee0f8c2a282031e8a1f8c3f387df05162094406889f181e0c547ad80830c7a1bdc2ea454580ea3d0422885451ea107360e885370399151603a8f4107c60c0c0468069001637ac2a282971e8608bc0278033081648c4b3081868a8b) (q (ReplayFast.packedGroup 6 0x1e7c3d4882b10aa49f42708f5109923d5c2fa85391b2a3d020e1c00d1db6070c7a2810d1c85070e0068878821b30b49184077800a3d640068edb00ee0434191871328b20a7412d8f42821b003476d847f05be390a04dc8031eae1a9c4384077800a009c7a78f59001a3b6c6f580771ea6026c9dc84cb1ea249f441a87a910d600ec9d98f42813712a47a7800d1db6009c03b8f5304c61e34a0c8deb1eb657547a2809b1ea213247ab84291e8e572c3c040bb8fca267204dcf4f001a3b6c03b8f531eb600147ac8deb089a134c15987130f0101de00280270952035c0698f59001a3b6c02280b90e2e4c9c25f8f5b06463d5c7a8807700763d0c16f93690d4501de15f871700f23d1403b8f430cc23d1c35388a880f301e43cf92a3105602ec467809b1e7901e61fb8079087220b4418929323a202ec1ac83ff0136387a05dc2791866268203cc00d1db614e479e80bb2cda3d0203bc2bf2bae089c3f892930d4624949b482d71e8d009e0138f450c7a00147ac8077259a3d6c3238f4f291201e47a9871729fe468c260832102124fe203cc0051eb201dc9668f5b004e3d143238f4f0c7a52247a884b7010a01bc17f800d1db60184022826300f24c6c18f8325099a0b4c37b8f571e860a1c01d80d11eaa49640ea81df1e8205dc79e40d18be24f04435407984c600147ac8077259a3d6c0138f450c8e3d3c31e94891ea212dc04282ff001a3b6c7a3822b0d4e01e47a683fd0bce111c48e89491eae599c15f86bd124a17444008f552b76112203cc4b707ea4dd45274077804e3d1431e80051eb201dc38687171eb63d4c17f86471e9e011452d800d1db601840329489099a3d447ab80851576064a03bc0050c7a1a747ac406580de036c0158444804f18f40028f59004e49547a940278c7a00147ac95311e8e01140138f5b2b4601dc7a7800d1db659642148f57056213249bd8f510d4e003476d88b31e860a7456a40278e1a4ee45ba86c70dd900160068edb008a241c002863d01a201947a2806d073a22cc7a180771e9e18fc7ad8027021901de0068edb089611ba032c005120e011432086431eb64d6c7a74005800a2604002806f00da01ac33d8c25211e00140368f4500d65abc79e4005801a3b6c15480651eb6241c022800500ee3d12011d2d12519001600280651eb6241c33d800d1db6011498780231e9e30bc0e18f53097e130c7a88f5707ee535c41a87a900f248c45d64079801a3b6c1fb94d7106a1ea4483876500ea01e20e1c00d1db6241c0058deb04c6070c7a19231045e1d946ec8f4d0a9e00f405ac8350f5221aa011c4a9120e002c02288bd099a131c21e8f531eae3d4405a8035239209dc01140b5810a003476d8907008a22f47a986f904c601846f5886b00821ea43d18f4d10aa492427084dd1e8217c423984211eaa148c05f81771e7a077c5d08b7d05f63d2c1d08f46800b241c0068edb008a02d47a2839d11663d0c00281c31e9e22f42258f528387003476d803b28363d4425f810d87c23d4a05ac0651eb6241c022807781b60bfc483800d1db6011425480052bba3d3c45e84cd098e3d4c7ab8f510df2158412981db03c208ac79f88f91e9500160068edb000a02d2032c907001a3b6c02280271ea6036c13184cf09963d3c7a8927d106a1ea403b80d1283600ec7a188b300ca3d12068c00d1db60a541508f4500fb22cc7a14077808a241c0138f53001a3b6c2658f51099e3d3c93e88350f5213447ab826300ca3d143348075070201ca03ac00d1db6002c6f58003007a00ec7a68f43246208bc6ec835906de1f72032c00d1db60a54972400d808a01a40328f59120e03447ad81c30c7a003403a8f49039a1ba406d4075821a00340e1863d00fa3d3c0688f5b00ca3d644838069008a12b406d84cb090e3d4442783f7127900360328f5901fa3d2415281c301a23d6c03b8f450cd2198c0328f5901fa3d2407f8f530dfe01f47a784ad0c7a01d47a080451bd6003479e857b1682213c4299283101a10dc8e6853104a321cc7a5400d80ee3d140328f5901fa3d2407f8f530dfe01f47a784ad01ba070c31e806700ea3d04034800b03a209445a0884f10a6212c941880d0866153c21b91cd001a0fdc7a68f4b113e3d440288e53128d09460e180d11eb601dc7a2866301fe3d4c07e8f4901ba033c31e807d1e9e01947ac80751e8201146f585ef0bea3d5c12882ef05e63d1c7a58c332d3e0dac28685ea84a30744256806704a220ac44f800d0865094637f92e280ef01f47a780651eb203fc7a984ad01fa3d2406e80cf038618f448380751e821f5c178827100ed070e03e8f4f00ca3d6448380751e82070c7a2864304a2033c06e80fd01fe1f5c7a48f5300ee0bc425682718af65834607425180fa3d3c0328f5903863d1432180d11eb6241c03a8f4100d2011412882711e92009c2c88f5301b63d4425684d107ee3d5c21991a9249109c67a2807d01a23d6c0328f59120e01a4022828f01b613141308f5284a301f47a780651eb2070c7a2864301a23d6c4838069008a1bdc0e68f490dfe1aca0e6c07d1e9e03447ad80651eb2241c03a8f4100d201140138591064a3d4c06d8f5107a2098c25684d107ee3d5c21981d50bea321441841c380ea3d0413f953104f622cc3488f47003a3d0c8d5808300fa3d3c03380651eb2037407e80ff1e92) (ReplayFast.packedGroup 6 0x130403d863d088a0fc465f802b1ea23d6c022806f00ea4c6c7a386a700ca3d640108deb08a611cc27a936f0e22026c7ab81d50c1a3d0204dc5510c12583a03ec1d11e8101ee0158f511eb600e47a784c1008a01bc98d8f470d4e009c7a2822b000a0bc40068edb051a168c946407580563d440428075000a009c7a282f11d2a00ac7a88085001a3b6c030802100723d3c146863d23464be47a64075804200140138f4505e2003476d828d1d2a4c5a032c0391e9e130402285ca805700e47a784c100de003476d8005004e3d14146804526363d1ca44863d00564a347a6924f007a1e7c411402180ca00847a9406580ea3d5c00280271e8a0bc474a800d1db60a3403d80f31e9600e47a7806f096212ac7ad8f51011a4e7a010c04500723d3c03780211eb612dc032402180ea3d5c00280271e8a0bc474a800d1db60a3403d80f31e9600e47a7806f00424e7a03ac0391e9e01bc022807480f700e47a7806f001601142af816d0aa23d5c03ac4af096a3d4c032d2711ea100e600580450072030c03280750a62157c0b64039804e3d1401c8f5300ee0014178800d1db60a3474a95dc80ef191c03b407580ca01ac03d84b300ea3d4203dc0391ea600140138f4505e2003476d828d1d2a049c0e480778c8602e47ad407580723d4c022927080cb00140138f45001a049201cc42d000a009c7a282f1001a3b6c1468e95008a1ff413084ad1eb6577431e86431eb201947a3808b01b601ac79e803911ca00d2032c0271e8a003476d8005051a0bc42568e952bba18f43fe8f5b085a098411586f5030a1a943ff82b48073002c0228deb03ae077c0e88f3f1eae3d049c087070f0206fc2c981a2806b018496c402b8136277c3e2402780da00140068edb008a009c7a992711ea200ac7a782a3006900ae0138f5300da011426080db0056241c7ac865f27a900d60138f5300da011401a8f570986243c06d4035896602140138f5300da001474a800d1db600d47ac80b91eb60bd401c8793174218f401d807c8073003476d81e11e9600e403d403587ee001474a800d1db6011448380db098a3d6c01a94d6804f01b40028e950606003476d8061008a009c7ac8907054e1bfc06d84a900ca11ac7a7831b1eb608dc26884cb04fa3d5c7a8835907fe021403a8f3d06e22c047a540758a72056c5c88003016901960068edb1eb2001437f82a709aa0c0c0328f4f0cd61c7c56b40658c7a003476d80051d2a0c6c7ad84cb1ea249f401ac8350f52325a013c005001a3b6c0138f4f00ca18f432c8f5b05ea1bf403a82a31d2a003476d886b006a001c01d88b51e8620cc117880d04ba0afc18840758dfa12b40068edb1d2a1e7c3d4882b10aa0762032c0271e9e0014181800d1db601144598f4300760a6443587a7101a35a413d82372b450106177815c804f001474a800d1db6018432f95cf01223d0c7ab803b053212bc0138f5b04760bd413e83ff29123d440429258804f197c02284cf00c900160068edb1e9200147ac807500ee3d4c0138f450cbe112a013c00d1db60a4405b8f4300823d1c7a48027251a493c3cf80771ea600345728eda808301dc7a98f4900ea01bc0068edb008a4c6c73096e9098e1bdc7a68f51007a010205bc0771ea63d2403a806f004e003476d8045016e1e7c9278e2f2bae3d1c7ad84cf263502de0068edb04c64b7203bcf49000a3d6438b8075098237ac05b4075800a3d646f5807500ee1c5c05bc32309ea04248d9409b890213d203bc0751e9e009c0228f5300ee3d4404d8f4701164c3c7a2800d1db649f441a87a915c9026e15580771ea23d3c7a98075000a3d64022809b1e8a5964090930f0d8226147ad409b804e003476d927d10664904148928c80ef3d4c03b8075008a02349878f451e9e009c0ed8f5b0136267c7a3409b895a003476d826305ee1f3203ccce70fe656c203bc075008a02349878f451ea63d3c0028f59001a3b6c38680d71eb501d67a78027000a3d640068edb1bd612a403b877f038601d496692df064a3d6c7a986f700f23d14b2c8b750cba026c7a884c91eae10a47a38a151b6a064a04dc00d1db6098c022927d2506213c2708bdf09ba17bc7a684730842149c2dd8f55044608547a04079857e12a40068edb05fe07341438f4305a63d1c214822b013501d60138005001a3b6c1e880751e8a069c7a080b71ea6076c7ad84d100f23d5c05d883083b7003476d80d785fe0a440e640b7801a3b6c0d38f4101ce12a406b80d300c2002c02280b9264e12fc3cb8f5b1eae3d440ea808525124a0c3f9951d119e339405b8f3c834f035c069800d1db601141f28f4b05220bf467787f9106a01e47ad81cd1ea64c9c0d341cd801a3b6c13189a480f3003476d80b90996196c7a9407583860c643bf8005004e12a406b80d31eb201145ba86591eb601d403c8f53264e3d5c0e68f4107ca064a0e6c00d1db6039c9ff8f4d092213c42d9842080f3070c0028f59001a3b6c1598f5708521fd47a34075800a3d6432c8f5b0cba070c18c82bf004e12a40068edb00ea3d4c13182b31eae10a40e68f471e9630cc1b883e51e7a2dcc7a040758952035c0698045264e12fc7ab8f5100ea01e20e6c0051eb2003476d82b3034d070e002802709523d640068edb27720c8c7ad86f70e2e3d4c13181c30f1a5064aea8f45021a3d0c01d941710d6))) (q (ReplayFast.packedGroup 6 0x1e8c5c44001801e003476d800105320a3403a8f43045e3d12000c00501ba003476d80071e7a3d2c0ee80010cee3d12000c00f001a3b6c000803b004d00060038f3d1e9607740068edb00c2001406e9259001e3d2c0038f3d010600040048f4700723d0c11880751cde019203ac00d1db60a3413c8f4480cb001406e800d00e63b6a01ccf4b001a3b6c00480071e7a077400280dd06c60192007cf4b001e00e47a240658fd6491c6434039807200240008359000e3cf40ee800501ba003476d952b25a900e61ac8039000a03740068edb00c23d4ca7681051e822cac7a44045845e376201cc00d1db6001c79e835908b1008e011889f24c61e7c00192d4804700140038f3d01ba003476d808300123d1c3f596e923a23d343d292d2801f001c1328378800f003c0b38007001e00140068edb00463d1416187630089008e00280070202003c0068039004620ac002800702023d040828f53001e14c406e800d1db6002c256951b172210dc7ad8f510c7a190c7ac8d131e8e0bdc24581d505f10116011882b000a001c0078531001a3b6c6f582c30c7a57142a68f4f1c5a10da01cc18d0a8e3d3a011c00f000a003476d800700463d1416187630f3e037406580c9001637ac13992d31e863d34918822f06de3762011c79f0043003476d82910027001406e800d0245001e00780071e9e15447ab85471eaa003476d8f4900423d1400280dd030a1f8c42780131ea612bc2f884db09c2055c5a094f10dfa25047ac4013801e001c7a785511eae151c7aa8f49000a040c7a081d50be613aa003cf4900423d14178800d1db60a34007853100721e7c415924f000e01dc13780130869001e0118f55001e14c401c879f10562e447a88f4900423d14178800d1db6001406e828d134a3d6c3d48855249e4a8c065800b1ea6041c2569399174e10c47a6863d0c9219141f8800700260fe4136827506b22eac118821b1e8e0d741b088131e962264b718b191eae5624068402380721e7c0108f45001a003c29880050a863d5c011807702ee041a01cc00d1db63d240108f45051a4dac0024021801e37ac0b380211e9e15342aa95c48043003c0b38f49000a03740068edb00421e7c6438027a4623d0a010c82b001e059c29880211eae008c31e827e804712e441584368043003c2988005001a002c6f5854b0aa64f9491294ed04fa12b470d400f800a0374064800d1db6002c022816d001e3d3c0108f4900463d141b8837706de3d2c1518dcb0f3e207443b8359000a033c02286330d223d0410e85ea804700847a4800f1e9e002c022816d000a0374067800d1db60a340118077020e0874972879f0bd621da011c0211e920bc40068edb051a003c7a7800b008a05b42af800501ba5772010c00f1e9e002c022816d0abe0d6400280dd001a3b6c0108f4b06e23d1414892e50f3e493c01396b68043003c7a7800b008a05b42af835900423d1401180278c7a191c3218f5b1eb21c3434e4023800a03740068edb05fa4f347a181011e82074c03093ff1e9a5ba403c8f46804300140808f4103a6003c7a7800d1db604147a9800b008a05b42af835901ba0184161863d07b64ffc6f38f4d1ea237c41fd879f0f463d6c40e8c7716f9003e005804502da157c00280cf001a3b6c007817726fe008408388371bc90086005804502da001406e80cf0196003476d8deb020a37bc7a49199197e37b417986290eca09447a2400f800a003400794ed0319003e002800d001e008c7a4400f80423d6c0068edb1eaa1354005804502da157c00280dd019e0c0c083821d05464b943d48855001e009a015c5690ad6331a013cb4102ae3d647a6865718621caa010cf55004e00847a44027801a0014011c101031900860068edb09aa011400280cf0606041c10e80ab001f17c42f58f56800b003476d800500723d3c0158f53001e008426684cf1eae3d6c0ea81df1e823cf40bb8f550be202aa010c0391e9e003476d80271e8a008479e804500de4c6c7a380230f3e493c5cd4021804200e47a7806f000a009c7a2800d1db60a34005804502da0d64011879f249e48ec0f74023804200ac7a980391e9e003476d8005004e3d14146806514a1008601c8f4f00de003476d8005004e3d141468e95008a4c6c7a380210c7a008a010c00f00563d4c01c8f4f001a3b6c00280271e8a008479e81df1eae179c0a8402180563d4c01080391e9e009c7a280051d2a003476d85470aa23d547ab85f1291206147a8884f09b6055ca78400f80ea3d1c045802100723d3c0378005004e3d14178800d1db63a540308045001e4a240428f51098e036a007c0751e8e022c01c8f4f00de011406d87f3001a3b6c03080051d2a00840138f4505e200e47a784c71ea202143db87d5051a13347ab9517100a00ac7a984cf1eb61bf418a83d100ea3d1c022807b1e960f3c1ac83a504da3cfc00780c7032901ee00280271e8a0bc474a800d1db6018401c8f4f098e3d442668f572a2e20140158f53099e3d6c37e95e080eb00ac7a9802100723d3c00280271e8a0bc40068edb051a3a540308083045623d4a9092890c7a20043d180651e9a0ff4a4493cb1ea23d6c35382b480cb00f4435402b80723d3c0378045098200ac20d80b8805700e47a7800d1db600140138f45051a3a5403d863d23463d3401e802b25da20ea015c0391e9e) (q (ReplayFast.packedGroup 6 0x12561818c26892318e479c448b85724bfa1aec35d0c29115e6fe865f08ad0fee1fd941d27c505268dd81488913022c8df44878b9a307a240c4750d5111fe8f485f9289d11e61b290ae88ef07540ef900088db11b485085f11c3111c61b2903088df01a40268da688db17cc70c42059fe645d48a690a91f7245c42fb847b040911ae25887ec83cb07c40f283eb2595046e39f83530236376222cc32d242e1cfc292938482730174117825f00da022c619832d242e376409c938488ab041427b4453882a285cab544518e6e1cec338444b8946595424e4449837e19e2211c423118910f626b8704886b03ec93b405f8bba017a218c68d196510b606f954888531414a4b442390b2553220dd1832a1d10364d683931351101e2448f2c823f047c72842d7a2ca45ac7d98f3508ee05820a1c137028600ca0e7c1cf05ad0a26081828884eb1d4413a42718cfa09c2202c4b91ced06a607781a8842b03bc10a43ff8d862ec21b4c73906d100de082803687f712b49cc43f98d9a57da1fbc2d51891026e3b1809a833b0b640ce43f581fa29521f0c04f26650ec618c8bfe874715cc6b8439d8ec62f620ddc6cb127d049e0dd812687031b0c67843778a0a356a1b9c75d2d110da6289899686bb16ac47b4341866e27aa18fc3fd080e14b218dcd1f0b8e34b2188c50524062dec0d142ff898e52248e2853f017e19444b742f980b2484a16bc0e115290b2625a84750bea59c41a0927a858716748e142c18e6a5aaa159c61b0cfe487a158d6350c750abe20a856b1b490a9e18182a189aa1c1214dd5310751090613b8240853316dca5c9450852b13fcaa6858b02521032147c5b71ddd0a26262950a81ab1d743ba4073908a26dc54f839717c101860308dc30dba3712030c6d50db2370201bc4c501a9004606f803700e61e7c3e3882b00fe01840ef84b92c7e14e492c801102b209ac21c4155898203fc0348c1711a2055452a80190ec65434a0a80650ab509ee05a8bda84eb188cac1427383aa074c46a42718c365d54449962a84db162438042658b7214a2131c41516b509862ff835084a706d42fd42518d8a465211dc3c7046f0cd4a2e422ba42e4f240a093328453008439c8bfa83df458c9bd41259f9e41bc7c4900b2186431423b81528247049409141db94fe346a0ecc4fd0e9a2de20e6c4ad157901be03788ea83933cac23b8f2883873da481b41bf8812110a0d7c47b08f244920d3cbf1032b2f9c20a8be8830b0614568419380b64e120c2d685159105760e380530389056e08d975c82af087ca1e41518d8e4da20a3c32d14122c1208bc1170345049e08b81e3034504961498e32824738cc14882851dfd04863629608821318bc01040f3805a006c12e40d78d8e0ae417540d189ae1c02065c6c92319031ea3887750252158c2904075828e01d2061c163066a5d3205dc6e5133502e636583190e4102de20f9650816b30749e440ab865a05041aa407d82ce15dc03d8277279201f4287843f0ab901f6048807c813718a421f866e81230164027818880fb00cc09a8b4880f70cb491e40798d9a0bb203bc32d2792485c1bd8059266501d612b835680e3135430b400b80163e847c482c11f2d019639a873d06f9012636586cd09e901162b994628077140451d403983ea17aa01ac6c705721afa013cb3d083a008e019862f0576008623093be802700cc285841d1a21003e3668570801b161c6ac400b8016441c16490b880170b3c16290b6800f03bc9e34005893e1b348ec85af094d000e37686f309961afa000c0071e7a00345418001018a00140068edb02023d2417882f31e8a3d2c005800f0532000c7a1400b800200140808f4905e63d2c1778f4705ea3d6c1788f45018a03040038f3d00163d3c009879f1c3a14c40d785391eaa11547ab400b80020bcc7a582ef1e8e0bd47ad82f11e8a0314060800501ba033c064800d1db6002c6f5866b230e0dac1b994c70a62372c70e879e8003001c79e800501ba003476d80010186008c01094ec8047001c79e800d1cf9008670680211e9e12bc2588f571eb619ac0484021800e3cf4002800d095a53b473e4003800a08bc13d8765019603240068edb001637ac1b58dd905463d340248f488003001406580c9001a3b6c0058deb000200847a28003001e0dac1b982a3053a3d247a1822f008a01247a6400f800e3cf400280dd001a3b6c13c827f24623d0c14c82a11e923d6408281010cbe3d4c7a08f4f00e22af2001c0071e7a000c03e800300261e9c406879f10564a8c0038f3d03ae3cfc00080211e8a19540078f49000a53b4011836b06e6009c7a780351e8623e400280dd29b2010435286f70dfa537c7ad4035800a53b406580c9001637ac11780451e9a0a242a74027800a001c79e81df1eae075c79f8deb0122166c05f40238006004c3cf92a3000e3cf40eb8f3f000200847a28655001e3d241d28f47004e08a41574003800200847a28655000e3cf400280dd001a3b6c0309259000600ec9318f4306b248c2010c00100421e7c92787c7000e3cf40068edb17364ddc327400f800e3cf400281011e82074406e800d006a3b6a000c0071e7a001406e800d1db601847a581dd00023d240078f4506d24f340118f42801f00047a4800f1e96003476d92311e8600ec00280071e7a04147a981dd01ba01846198f4719ce) (ReplayFast.packedGroup 6 0x10042a7883110661f944068b4902fe3edc7bf83e30dfa07440ff83bd062510062568400880708bc9aa804f04f210d48d691ab01ba22cc31e803f027209642568069019213d4329876506b2033c06688c900fe0bd4219817f08063f1c085926303ba077c842909306d636d429e853f0459100e256806303a2385444f92630a6214e43ef810b08063f82219c4ad029e018c1ac80690aba42440e88e15113e14e43ef9147080717ac2f783e32c39100609c814f007e013c8d588b300d20324117827909ea194c3b2835901ba10d4464825f16920cb490c854702fe1664848906503a2020217ac54f105a1eb499982bf27c509660278b4902fe44c483f8f9f222e074403f85488273013c1178279235a172c2918069009e46ac45980c9045e09e427a803f027210cc2e58067009e46ac4598653045e09e43b280ff01ba033c06680c9086a4d5446480691ed6416c8278fff00fe12ec37e818708de0f8c12c836b0602100c24f81c319523d7468542598a8e40bc12c81d3057e498209cd1ad0272407c0bc911e827304e40d9c2bf07c104e601f804f235603fc06e843526aa04e482290491ff63d94821817f0dfa3ef459c83e324be1ec209cd1ad086a4d54669817102f2138c7f28fa7227242640d98a42807f08bc13c8359235a10d49aa803f07c20afc09c82f50802334c0bc913905e6447a17ac43905ea3ea48af909b282205fc7f34439a23e41f47ce817f0a3104e68d6803f009e46ac4598069019208bc13c83e101fe033c066843526aa10e411788c90ac6053c2ae854b057e031406084f50ca61d9431e835904be04e41969219039e14fc39f917f0bda12142539158890b158c30b82f520c2446c8908587063510e601f804f045e09e48d68b4902e2100682482f5203d0c06117804f04f222cc3b284351192334c1b58593030d0bbe2b180c9066a14fc39f855301c7142c687822d0c2d00fe1f080c500d2013c8d588b3019208bc13c84f50c7a0d648d6843526aa0afc01f80e305de0bcc18084010866429a200d355086a013c8d580ff045e09e41ac82bf080222cc3298765019223240348b4902fe046489e83e306d6164c6ec849f0af60f1c6544401a2de428c7d8817f28223fba180c0c501820d6429b81590fa220d421c83f104f6097a177d083090a173a071c03f116608bc13c80c10c7a0d640718537095d038e17a803f00d2013c8d588b3019208bc13c84f505de0afc329876506b203fc06780cd235a10d49aa88c901c60dac6da853f0aa60c042a8846f0b26100424f83a50bda0032180c04f045e10cc13c40e385ea0c047cd9079222650440bf8fd6807f46b4071830105ea00fc2cd8cd302f2444a2cdc04f045e09e48d68523a04610ce0bf8b48807f038c17a830100d2013c8d588b3019208bc13c84f505de0afc06286530eca18f407f91ad086a4d544648563007e406c810843306d636d40c3846f0b260fc420081c3074a039201fc2f50602030402791ab01fe46b421a935519a605c47cd911120f23f5c2fb803f03664fb2071c04f045e09e48d680e30b92409a071c04f045e09e415f80c5018210d49aa82f30b36172402791ab116601a4064822f04f213d432987650c7a03fc06e843526aa232482a8f6f20660dac6da818708de164c1f88401209a070c29180e3207d166e0bc817f20063dbc7df803f03660f8ca0f42ef857e08bc13c8359235a10d49aa859b05de168c669836f07510bbe17782fb05ea41d47c99105282205fc7e942ef8b9e0bbc8868f9920ee05fca088fd48b9f44c47d1908302fe50447ef45a3a35a168c2e7459b916608bc13c863d235a166c2d185cb0b9f406417790268b97013c11782790b9305c45a445a3a35a0c0417d82f5202e334c880459b818a03041ac85371d0205622a5c54b22460bec881454b85de0bd488444a78a96044492984a70f9245047d487ad27c5152e83590670a963de22ccc5711b6912be2578158880b077c29c8e7f080902060408b4e8b27023439f840b08dd16462c4858b0352452c23d8fb68b17450423d8fa88b13425423d8f848af7452c23a91688ae302248c5853f022d075e25880630102075c088846b24c603bc83e40ed81da0f8cb0e82a50fc6205c1cc400da23e445c89691272252418c23a800c8adb0f8c41745618a9e20b494187ad109e4f8c5ef8faa8abf1bec37e90a08abb1d9c2ae96150e7a154a185d1550dfa447a182c30506162ee2042c08300fe02147ca45558a1614b22a4c3f30a91154e5098a668aa33e7c83f94111fb5138627090828a9714dc1fd454980ce12ec94245478eca1516196837c8a870694b264541a08641247fd902b203e03bc1ed81d3096a1fa41014433a0423fdc2fb9022839f0234292827a81cb073c07280ef1ebd073e29184db109e214494187e50866073c81a8f6501c6410229fc73f0a2b145428980328a4f013c12f4525881628220e1cf6903863d9c23d904a8a471ebc3d9928310aa10cc26d90450bee3fea290c1d10fd51466a088fd88a0326bc66244a7894e1faa0e7d11f20fa41847ce85f7039d13de2b3856b15e513d63b2822f0cde097c314827a89d712b425884ab22a513860d49122897f12fc29b83dd223912fe8168537226d0c2658a8a8906122b1225ac4b10dfa1382257c4bb1d01121624284a78a6e3a02252c7612445128601a84cb1699))))) (q (q (q (ReplayFast.packedGroup 6 0xdc41b5800101f605ec0c081e723560d548dc80190036036c26084c7099a11040408093017e1844055c5ab0b66145a049c77d0c21020601f8063017e00fc0408fdd204a42e4897912b22660d2c2f88535183d020624f803f01022cdc29785bb22fe28fc11140819a1e431c8a482970309018e3a18d0f1da10006006804706d609dc332866d000e115c03183550001018e026817f012646ac8dc87430efa0fbc07f803f0c323b4472a8e9b07c613a2000c047001a0dc49aa800908ae001c0c3800101fe4664260868280030dc40c3866b06d60d643328081015600040318e9b21023f74812911905fe06bc0a940ab9cda0bfc0924063852e02ac0318e3d20a6417481e82ff08f61bf424f8ade81570a5c7e690ab0abe0d2c550406380c60b3c14b807f07c60744a088fed1fea12c462e40019f4200047c18f891eda0f8c0e8829710290206af8803e801b011c22b95f1000e011c0718443019e46ac055804d099a466400493550102115c33683e9007e00340bc804e801b185c006846d02d1038e11b8046812701346fd846e8103011c0ba866d009f0cd41be4047808e0fd413c801d235603ec1f7404788ae011c221804f00a336c40a5404f8af246e2023c0cf14a900fe01f80472d0e351a01fcd552d0e1a2c56c400d8b1a0812004c05107fa0024006828108fa2474222948901b209f4016823912160c441d7400d80120fd40288457000e01a462783fd084e19b46b184430a0a15cc8dc96bd028a04dc91280330116021c48382e50016246449383891235002602891ab07fa01446b180690192033c3948445088609dc3328552800f013c11788c9235609e445980070eca03240348527065a102413d4007845e013c13c91ab11661d9431e835901fe037406680c9235a10d49aa88c900d2001c32c8663001200fc19f832d243214fc2a9873f22fe172c116947104f60ebc08d81cf02fe0fc424f800d1b76537c50086f7057e02040499155213241148ad85f501d9024e30b809312720c6c20285c5209e070c0724093a2d615848a34081a0b245742029174808746b421a83ee801b0034811403f809e20f2004c04f2356001c45986630cb208bc13c84351192097c2b1876501fe0324034832d0a7e154c39f91b901c5001e117804f04f246ac45987650c7a03fc06e80cf019a03248d6843526aa232403484f50ca600fc18981390ac6172c2ae800700ce002425680430102024c80e8ff91ec61bf403f821516fe212c81d8de30bda40a41b5853e8127153c17a92831ec23d7c42785f7096902067b782f5207d010e2568359035214dc20284372506213c04084db00861622040c5630bde17ac7c082f52a25010e25a84db20f611ec7bd40098192158c2ae87650c7a0d6406780cd00123ff42028081213d002606485630aba1d941ac80dd019e03340218009010317ac59a82ee8013158c30b859f0011010e1ac85ef0be617ac004d05122e63ebc29b84bb00fe3852003c069009e08bc46482792356032409c85630b96157407f80cf019a10d40039097001217bc2f985eb22ad002602791ab01fe001c8ac8435212e46b488e806911660324117827909ea04e42e590431192158c2ae865306b2037406780cd001212f425b9157229e0c0489b85ed07ba1674417811120d10026034804f235622cc064822f04f213d409c85cb01fe001c8218435212e07449aa8fa500fe018c01f86530eca0d6406e91ad1192385444f926301021f7c0859069040258747f181a5097e0dac2cc4007809e46ac11782790272172c9aa91ad007e0d6407f80dd086a001c7b28f7d1f523e7403181d10bee317c25a884f109649ac44f80090a41001e034804f235622cc064822f04f213d409c85cb235a1d943298313007e03fc21a8007206a11ec7fd9049008601fc2fb80930dfa11ac4c389710d921c72049d01f222a05c423d93891fb1010e003804f045e09e45a481390ac6013c1178279235a46ac459876500d2032427a865301fe033c0668435119205c42ae8ffb0bee07542a0904706d614fc2f6400780fe04e42b1804f045e09e48d691ab11661d9403480c909ea194c189803f06b2037421a88c900c6053c003909b20fa423425886fd08f6010c26e92f703ae21340ee905f0f5a421c049836b1b6a06942b88186800f018c03f81390ac6013c9aa822f04f246b48d588b30eca01a406484f50ca60c4c01f835901ba10d446481d10bee10040d9859109c245047f3804302320f8c2b6961d02221f843ef906b0f5a227c003809309d6150c8b041b3809e46ac06e803f027217dc0e8806300fe12c444f87ab0fbe5874027822f04f246b48d588b30eca01a406484f50ca60c4c1f082bf27c60f8c88a4139807e013c8d580ff01ba46b421a93550272018c0ff8259080605fc7d3911f2132457c03f81d107c60c2c25881b324c1100e0278be48803074403f810b02a6498c258858a84b307fc09c804f235608bc13c835901fe10d49aa8fa522aa425c0bf8fe3036650420ffc04f235622cc03480c9045e09e427a88c926aa10d48d680dd01fe0d643b28653007e0c4c09c82591692018c0bf912922de42747d6846f023212ec1f181d100fe227c0408e150fbe41b429c81ff22d60694b2693f7081d0c4e464822f08b2097a12cc139007e013c8d588b3045e09e431e80dd235a10d49aa82590806) (q (ReplayFast.packedGroup 6 0xf246b6878080cf0ac4098806701e20ae4087945b2b0e029c28c830304862eda033c06701e303c40f0c10b077613d2078c2b9065e24ec8e7947128ae381420181170c5a028e233803480cf0afc3a483d1021e028ca2d85190db2186c24a876f0a8222144439183111e22bcbaa89512c5619345348a5303c20bcc03384b906c20a2c078895b247115062b196e702220d1c20881a709d216ec9e845198a3231ba051c5b7014506a64628859110e342468c85752ad61c9c0d4453f94620eec5f9449591961e6c46288870db25b9c24a8a528147554436382b90f02028c398872d0752128422c40098b7623c4108813f293e072c004850901421092068c6d501a1043e63c810e88e31164238410f8d8e0ae44cd80a3021d0ac6636838f15a1043e3758459021e036a10cc2190c3d04c609882b10a7b0e3c55942b1871a04c20d4d56d056104c662a8131076e280a098c131029501d60cd832f035201d40fa9272826304c4a3845358ade10a2262d197144d11fe901917a86370c6c2e285cd1a410f8e619898885ff1b5417f4121a3d211fc1f18739098a0482147c2192aa20a3a14cc5631202257410c828f85320a3a25fc4bf144d14c6210840e8a4f16d4ad545238dd65734263940684bf015412f452187222fc228cc38917e5145626d91de8a231a1c6a1450b910e554a27ac843177913ce44288972b4913ae0a2921683930724773847508f63b92153c2a72c0913a66978bee89c334ec2b48d2489bb1a3433f8ad289b7068c08b80f306ad12fe51b8567145102be07b80ae80d301a42aa448980d2122225ec0690ae112ee034853e896f01a428a41cf80d2073a25ac0691ee10be603482f8828701a40a1428980d20a2213dc06904f50a66034829883df01a40f7407d80d201f20adc06902b512be0348aac894f01a459d414780d2051a247c069272d121e0348dd8890b01a45d5447d80d2542a009c069002511e603488fe88e301a470b446f80d22f6a235c069128d116603493a288af01a442e411380d2044a195c069065511160348728888701a47ae443980d2566a21bc069263510ce0349314885701a4a16441980d24e7a203c0692741101603491f0880701a48d240db80d2036a019c06900651006034850a87f74c8c56a4251928a283c1de8b46813b46cc128809c87eb105451242b3882a0aca1f8c74529150f8e36284610b5e2dbc8f442e18d120b821f0c2a31e090f76366936886d71d1419681be855f105415787230e4a23ec31a43558e82032a189d4b115a50c462c086d286171d1406543018b7a2efa053c6cd014e0baa17fc79b11161c0a011c41d083e008a17ac06917f60684a2784610d860e940f786bd273e13b404c963a85df0ae42158034804f01a4013841f1679008601083a517f50086362846100421af4313938085cb513c39c85af08c200841d285a4859f34742478d48804701a42128bfb0342008a14ac06922c509662d58612842b14e46fa407580ea085211cd56b2e9e23f211bc56909f1088e2d7934a842b01a4751944d056e1452102c41d04c907f629c83fa826304c465d8c55071204f45e84131826204f4b764131867e0e4c09841c983923b8a0ebc67d177501a603491ff12ee01a40eb896500d106be23c8c47200d05961f9841880d301a448641558d8a01b62da945880d3262c1c7895902ca01a4035c21f143d01a60d7806b0a6226c42c1874d0a6225ec036806910fe0e3c6c9812902aa52bc42f88cd0ede0aa41498f0c82ab257c4d98b57077e0852035c1af02ca01b4035806903fa160c0aa838f031608144b082a3052226cc1f290d883fb0e3c4ac839500da01ec49941af844607f40d7887f071e051490b8960835f15cc0d79640844707f4298887f071e051490b8958842b171ca5288d50d0e2652102c06900da3c340358ef102ca368c14583651e4225841f289b28403171414a41ff8d9251620ebc58103ad07f62be81d782ca01ac034821f0315075634095fa838716b4a3941b38d362a7203cc0a700f106be0a2840683530cbc5454165abfe259cb009219076e23ba0aac9770ace25ca0a9c1fd2955053e1458efc8273035434e41378d965162092c36306c2405208dc47121c5044630d867d0c69042e501838913d903fe4f18b27077a27e207dc9e507762cb2076cad91a9e1a046a440e58b8e13e2071d0cf05223c5a049c73b0e6e1cf4ae28674808f1a8c33a40098b7614ba000c0010126038c07f94b50002024c07180ff088219b422b800701ca05d40c08155008e00a400c80870011011e000809301ca11040c080e301da03fc03480472a162962076c18101c605d40aa80ff0cd6115c304878b0d9d0396000809301c603fc22091ab003203940b2930e81cb000404980e301fe11043358457030e15dc27986c901ca0fd438d40e58002024c22080e301fe46ac00c806901b619b406140e38cda19ac22b871f07ea01a407e84412356006406180da817f2a3c1cb8bd0812700048cc8443019e19ac22b871f07ea1c64ae586e12ccd02063bf92ab2ccd013e5578bf68017253c6de8d671b890026034817503020024045890705ca002c48f40098066036c28881e90ab50006023800101fa5a3c8d5804d0012060450f400d9902121c61540098cda00240c3837107d500260ba83e5009d00060239355000e002422b8069001a) (ReplayFast.packedGroup 6 0xa661e4943682c707841f481630e410a260fb82e6811f0a2404742058d9a4f72022c5730a0a16e41028143008908361c48aa683233dcc4eb83b913d903ee07d8299077a27fa012c3c9004900563b6820d000200546368b65077a28bca2d8190802b1a3400a82cd94fa0ef44df42c196660ef4501420d80021da4004820d00cd0aeeb328acd14f22b3a158c3c908b2086c22142a1872a2fc214dc3e907d6082c2024299867e0ee407d408f96520ef404789fa85130ee41dd808f13c109ee1f58613080e186212fc2d30dc1026e27b809a847b13bc27393c4805700ac66c8567199507de0fb82e8841b50f4483867b01732d7c05c82891f8508062e38aa8839713b427280da837f13f42e38795294a2e340948e5a8363486412841ad866a0a6c8a2415f8062007c12e406580ca595a000c001020f13742888ad08003057c0008765078e030c7e18107143906a60c3818b009a467a0b1c28907dd04860c3818b027646aa087c18327d214b2083c9070cf61b0c29186e5080a1c6a066c0cd019e17a2081c0cd28f102fe3a185070e7d026e571856915cd017e0d8960a80730f3406d4001817e0cb4a4c805f017e00043b2815f01361ba408180390bd607cc2a241038002017c05f832d01361d140af87650dd20dac08387910cc609dc90c87650ed2160c100832d0e8a241c0619471239e09ec0e780db028212f400393330a265aa41d782bf06360dc40ce82d70206062a083c9070cf6124c31581ac813702fc19687450eca19ec04d8277020e18a4204866e820f241c13d409b865a1d143b289070cf619cc33884090c5609ea02fc107017e00040af809b0dd2017c2d586010c064f2411685ed24ee1fba02fc09b000202fc083815f0dd206a419687450eca241c33d837b021e07d42f693c906d2048402f409b82be02fc196874500021d9433d809b04be072c0df866e820f057c05f8765120e058c10686e90dca0cb40619471239e036c0bf817d026a13bc11e835d2d1a0674083420d817e00040b1815f0eca19ec04d8149035309dc0d441cb84ee241c0d6c62904f506a63a29471239e58840a0825c82c7057c05f832d0eca241c33d81ad03521ba406d8163041a0dfc0c58007279106a60af81a90395098e2dc82630a5614a420e814284c716e428484010286107c297425f819e139c5c0423d81b635b4a21421d85ce097c174420184021a3410ccd230ace3452100cacb0ace2b220e5c9070cf606b43bd84e701b60834a5b81868353241c33d81a902c613bc27380da813719cc22886710e5a18a40df9199019e2e02000c001039602fc3a2832d0136517491e969f0cc614320e5c907017e026c03d82770cd651b4287827a813719ec04d80bf120e072c13b827a839701ec05fc201072602fa02fc2f928e100062bb815f00021ba402f815f120e19ec2ee842b01b6087430c877f0e422f545f1405f80be057a000c577000105263bf860b0e3100060af80010bb617740a4416b86ee072a02fc6e9120e19ec0d680db02d6017c2ac866b058106b6b4984ef1d3a06b2100c43115650526483867b0856036c38c821d0efe1862000c67b02ce026c48381490ef61564711800109de036c1068be283c31dfc38d41cb884a10a20d4c7190efe1dec0bb8614817b141c05e41a783ea036a0afc769007d04c619a83c714c628fa090c3691411043e19c8a64817b1d0c05e93608217057c01940ad83f20efc5c64071865a485c036c40306a1019e033853d18a9019e1c68397154d013eadc8c9a801300fc004401382b604d4253400980e2013c038800907da0ac400985e10479012e10f861e802701c4004813100ce01b40878211027e16ec9018d7d2bde072c0e294cf063606640c18187009602b42b1801311aa0cec15d8ac280cf01c4004806700db3dcc085406780e200241f682b10e9204c4087821102421dbc46288cb10b221bc3cd806d0772019c1668be917de16f438294750402135420891e917d904867f58389053101b646288cd110e216443788810c760ee40368411034e2fa45f785bd024208045f6410f8e920a3c94794510ac60c0c1df876f11aa232c2e0879b05425b22038c00900e22daca2d83bd146901c600482b1026201c4900945b239e090c3a481a903c2178408741e196d2218c5b841a9843e187c0aacb69021f0ef4519407180120ac43a4813128b606a43b7920100e2218c1de84c480e3158c8e7824302aa043c45788d92ae2087c91383bf0606486c38285c100e1043e443810f0c7506a6a388129239e090c3a488c5110e18dc31d87272402043c0aa81a9077a289c2628b7883532d744318b78821f043c1de83f5144d043e1318b5c81e3143c253406d90c60ee47f5406780ce0ee45f382e117d1019e5ae82e116b500260048c73071e2b5a004c2b10e92019c07886cd00da08f417f88cb001101b63668749239e51c40368243028a043c17f8b7107aa2374480926d071e17c4567410f98e20e3c56a40f180ce0ac43a4813101e208f436a810f00131dbc0f08563026208640d4838900123faa0d4c47f0531043e30e88c51196221c44d879b0c6e567c380834709022f9a078c7490e8a0cbc49d91cf28e2090c12b8255026a0514078810f0ede2a044808d0f1bf20e3c0ad84a706c22d14569410f918a142c0d440f1a8e204d48e7832f0e8a489cab882df2d1a))) (q (ReplayFast.packedGroup 6 0x12c00591ce8097489cab8821f06f60f2c19180c9019e5a4c13d85ab0bd9002e0828115016a02ac19981390096002c04840b5809604e40828359009604e41998105097204543b2832d016a0f4419f9333001601dc1bf80e91e6d0cce09c86a283130ccc0c442d1a56e34f209cc105027104568e78115020a04e4025800b0d460b441b5c4131aa50b4637682d086b31bb400586a309720b46b879176822b041409c804b00161a8c048818b031a095c12a811503e24aca08ac63d020a012c00586a3012206341a781150e8a1d940e7836b03260b44687852b244d0b4679b90a522ba459c1689148827304e43bc4105820a473a0ecc867084d04162b1804b020a1da400a85832ae2087c08f81291a4e076468c41058096354c082804b0b021dcc39b8353025227f41df8494820b14640258d5314660fd4082869c847f485c1968c2d02e60dfa082c75d04ae1d14904893b065e04d40be89fd00da12bc39f83ef0792144c8bf968c8097012c069c043239d012e069804b27920022074c35923ba0dc487d8291071103063a2893b065e12ea055c1f109ce0f9a025c0d3002a1da428c804b0123087c2c18d0f1e6e082c1e8833f015644bc15180c101e603a40b6809120b24cccb3b845281d30f4419f8359016a30b4b3b8388818344bc07482a307a20cfc15f8255018209e487d82f1061a20243d18817271a0e647f8836502de4162060c0e905460f4419f8359242e0e640b7881710364164404927901820c32055c21f04364a541918d0f0b063ed479b82bf0a45012e06987450096062c0c681150252016429792272ae20dec1b8837509ba08fc12e83230062471c08280ab257108feab883bf06f6489c00a851904aa149c16f836b28b219cc2d5852904320f3411f8d1b03b613fc28f452f8096063402c81150316034c28c80150ed20f4419f8d0f1e6e14bcb3b9333221643ec148935d06b20d84728913a8a5f14bc1f383c703e114be15f80d3002a14643b48d0f1e6e4a547da85238a46108423981608a47343c7da8f370a4645243d087ad27c622ac8b6847309e1012e06987690b06158c00a804a8a5300546a6922e8097090c3a4804b16e2351a28cc7690d45143682c8453a1f60d941c440d3a39e1434069803f08a6086c21a821f1a1e160c79b852f07ca3984a1b445381a600fc28683d1067e010c2948519244e55c4459811f04ce04a4229837b06b20184376910f21fe3cec148935c88a7034c27785630a4e355468e8d4f1a92114c686451987de0f44069850d0086343c2c18f37067e22cc28c90fb06b20a4413383888a53034c01f850d0a52489c68785831e6e14be89782a315b114a628680d3007e14ac91885192ae20dec08f80590a5209741918031046a033ca6f896e8a53158c12187450a5114ae13386e08a530b7c29387810b5634746a48d37297e3432291cd0f0b063ed49d88f368983130422a45198b0614560f883ea8a230d5c026817b18a246aa286c0d30d4513be51b83bd16d90dae196874506d610248e444e783160794b5242618a1a139a069c26101a61dcc39b835106a604a4af895772d761de426289fd077e13bc28844e789ce0a4c10145118dda35342848f3b05263c4a277c3bf025213ba286c2a90522038c87f86a721e913be3768d4d0a120aa4224c29121fd0dce1fc811684c3010c13040db85460a7414890ac81a7473c34e875d0eea034c4fe920881a713bc262869d0eba1d141df83e5023e04a41a781350282060c25780d329be29c47308323075e095425d811681a70f9408f8135028213141df8129030612bc06980cf062e4ccc12e803106e5034e1f2811f026a050426283bf0252060c257834f0eba1d14730832304aa034c06d83cb246211220c1c97512fe52944bc40d3823e050409a875d0e8a034c06c84af0976238208fc353023e060a277c69d0eba13bc3ba450b9e3a3c9c3538f1489371084ad5849b1ad514264828aca89ef4334abd90d484072a5c784405d81ce080a02dc05b00ba0d5a130c26102fe0d5a277c3ef02fa4822273cf331e2e1a9c79d426d8daa09b226ecd35265e185a262d227166a160413091ad06f512fe0949208897b1d1433c8db5246255f223fd471239e0cbc08b847f05c112e66938d190aca34f224acd271a32529469e448182f6550a23fc2db075d114e33e861b08a511e631186dd070614cc3254451999a159c66d42c7910e226cacf9447058d10c6a7084af08f1083e045808705d5025e10780968857188c36e875888531da425f437786ee30342b48c1086db0ebc7028116854f16ac09b4079854e01e2157c401056e576a083c56b055d02762de809c81db041c076410d863204320e6c0e703990c462db8310823f0db408f407d8ec601f220fc07f13d1051e3a28146804f552c013441d8d8e23a2203c0e919110fd61de8b6887db33b466894af19b90f3600a8769079a343a004c76900110f360258412872745fc939438d828a248c5554389a2164d7487d436989ae0da21bdc21f2ae207c6b5281f1031504b60968d7e86ef15ac2b38c1e86d31b5455a4115831a04540c541c183d607040c1435d833e0ce42d2873d13690ce60cf85a683ef1b2c0fb83b080db0cbc036947081271cc4049431b822e477a17cc2f905ff0eec1dc89b885f326ec1de8a7685c3473c197851485af0cbc8e791dd0751) (q (ReplayFast.packedGroup 6 0x1d1418c8db1239e51c402c81350022477418e871706320b34064815481e30fbc10d83e903ce000c49d832f056251c48e7817d02de03c40818441099e1a7c38f41038ab2585426885df07fe274c18d40f1a6de1b3c2ac40cf819e0c8a074c6190c2e17746b640e7846a0252071c62701a727740788032818b03b434f84f10012009463a80b52a9e353a012c00915b1000e062802500060d5c8d69256818b04f400140b98b8e2b3a05acd551a1a135c6a040258006084409e802481631dfc0f08719129622f2055c6e507020f8c4ef407f8c621092001d201000500a6055943c80173534b87400381a6473c001807f017204d40a0800b0d8602c410d820b01560044247802904b902c6001807f017204d40a0800b0d8650f41f580110dce02d4058808d056102d604582b081634dec317825c81233ce414890fc80ff002c00191cf01621d14a4580910436087c1058903016a016409a80c50d3e1b0c372807f0701031636183190e1a0042058d1cf0d86024410d820b241205f43ba873312aa123c3ed86ba80ff01fc38e40918d860fbc012943d0e1a016409a8011acee0382001d1cf0022000ca38817d0ef20242001c003001651c419787450fb650dc14c83af0dc207c408b85830b561e043638083801213ba001c93b001651c402c8135052a0044abb87db00061b1c12e8031088e0044abb83eb07de002c49d947100b204d414a87db00061b1c19184c502060974112874507920cbc1d78117044613c494a83bf2be209fc3bc81730ed204a435283d1067e142407480e30106017406282b50ffe1e8c40b839b0162039c1b28ef481630a449d88f908007000c35d4011865e002c35287450d461a7431e86270eba51c43ed87750e7e04a402c8119032650dc14c83af0dc231ec9fb81a3077e48c417284c502fa00442c28d570a2602c427883ef0d82297c19180dd0a1204340e48cfd19fe5294681410d8522043487490ef055a43ca086c939021a4ffc83890ed059243aa086d0e5201e34ac873410182020c8a048c03f0121038635d86bd011a0a52008c6270d8e31e4201840b0d7d002e06991cf0022002c05c4015802a13ba05cc3530e6e1dcc012820b043e160c05a4025823e0faa005c0110016009405582d700160044012817d0ef2087c0b7805902520cfc05591dd07ca343c1e89333075a143400a8b0715de4adc57e40abaa8e02e2012c00b287a02ac00583ef287a0d3c09a817301c21314012874500160fbc0708011287a0fac086805902921c6430a81f504ba00a420285d708fd0096384802523bd04e602e893922a212ac8b8410d8e2a5922070c17300160fac1df83ef252a0c74a1e91dd00b204a400883d10e8a160cabb88b30a12060c24a80c901c2540c20c86f5099612a4042805d01d30aa414980e79dee3c1c7758f0b042a3c3a02ec05d052243dc87890fd20e6405429c81cc81c31c640ec825d0062111c01ec03d05520a4c77b8f071e0a3c4c76f8eeb1e023c2c1f984b10c7e0bec0e8841e807b1b241309221202612a4071808300ba0a4487b90fd20e617d423b803c81934ed4387826100ff120c510405d9e223c5c77c8ee91dea124417b80e106ca3852008c0d3239e004402e922707de160c105807f016b485c0c4407f8022017491385831a1e0fa41df812902720f1c918405da8e2002c08687130632004409a807f00ba00940b980aa80bb05bc02e40ab87d60f1c055407f80160c641a791de80bb087c1f2817d1a1e0de402182c0807b039c02e87e30f464ec496a803d1f1900961f5818b0b0607b46b694588023473c90484c5002204a469382d11a3100460058697098a1d140088563242a1dd4918873706a604a402c802507de0fa410d816f077e02d412e81d92cee48cc0148031088e142403f870b083211f426580c90516127c1488eed03920d9463140c9893e058486b90d121a6403486a84750a6e33fa03fc69700fe03a4064871d0d920a2c1488f191e3e3c6c7938ee108f6191c68340e985160a44285407f9af61bdc07480c90e3a1b248099221095201fc0b0c2a31e0a3b7c7878f0b1e0e3bac78082c503f901fe86b90d11e063e2c80690cd21b603ac2f8847b00fe361c0ef84de819303249b640e984060a8c27b40c9890626aa05ac3e9077e158c3ba873706a60fbc10d820b02521ccc39a8697098a19ecaa386cb080602d44a980c901d20aac4e986d12a06103c2088bc92b1a34e2012c5630eea1cdc1a98059242a0c6427383e52cee50da008c00b098a009490a877524621cdc1a9812900b200440559677020a0fa41df81398a12045608a828b05223c8208acf0d05464362082c3e5286d010e021836506c240ba021d4b321c100463ba873706a61ccc39a921524621a5c26287690dee0f4419f82bf0632551ca1e86cb1f86100c105821b02de02d44a980c9033a03a44e995030912103c210847300223c340b08f8e80230044178828b00860c3a008cf212046447c8968f9f05220042074c7330e6a072c9b7853081930a241b983ae816b551c23e4025804a4822021c695073d009600587710d2e010c3a2805902fa0d3c12e83ef046a1c4c3c0802523be0b84025c5950e7d010e00583192a8e50f412a82570d963f0c10d817d08de0d4c39e873b074224c40fb849b05d2125c24689d32a06103a005c00b0a22010c005c105022a) (ReplayFast.packedGroup 6 0x49e48c3d0dc23b741558bf52b6a1b5444d80e3115e0a5c52940d3800203ec08283c7066a135ca2e818d0b8e15a4496401f837e068c00093c902ae06f417c810703820eec1a389cf01a6007c26b83d5139907069e482f9037a2a8454986e1003e0aac5fa80d1ab6a5be406841bf834600049e4815702ce0f1c19a8a1f05f207e41ca874928ba063408285c7046d06f654c83bb138d06ce600839515b506b630d888911225d6ca5841ab878e06b20d1d1cf022d06761dd8a2e832729741dd8c3682af01ac0ab418d96420ef44f941578012055c8e7819082c30a340b0413d8c5604f20c4c753037d01d649d8074830706f40e0402185ea008417240638e82018a0b0c4ad174d035e206850080a70584604401f8572107406b80530036007c0e1816b0e7606aca2b416b806a12842344167878e3f0a0b1d5310365058661e81071831057e044808d0b490556192822d2d2505266bb8201148d00ae01583970135051e2dd8a7a809728fc06181a300961e0209ec337048104e62f589a709a21c72093c5050ae61d9c0b39482823f1b8451f953114c20de2025c335009628fa08ccb23077a27d208bc4f5072a0832089cd7917dd041608289f6821b04341dd89da821b2c7c1de89f08207040c4f74105877a0eec5924103877a0eec58e4101932210b206bc41d00ae035a064c0c9061103ce1bf8173242d03c625b814681d3189c35c40c9860a33ec18280c881cf160c350912e81c713ccaa940d9998a33e42278ce881532c340548ade81a727244e389c3020e2702064c30716b1031635d8c330d7102c65758b0b15ba2c441598af8815f09f4b5d8da081532bb457d82b31625025666a83b71495024e08991bc810b0ae41b640839b3236142b28db280ef186c01b4053883a014c06b406f8ede23144438b712962352a01ec03d1b5500ce019846703dd01b668d85671a5101766608415199d016e30d864c808f1354163403d8e7229ba00ac3830dba2d9c46c401380262d640098014806f1054bab956a805b0ea470283ce804b33e41db8a7280331fbcb524015876e279a009c3bd0c4900161a29178800751c40018481239d000ea2d8005043e004c00280030aee2f8a009c005244e001410f91cf00060014009831912760fac2bb818d03160d3c02c823d0029004e0029227000a473c00982d305be51642d5810528e20d3c00280030aee062c53083ae802b59dc079857701d20eba009c005000655cc04140118ade14d41fe816a800b000c8ff8077000a004436481ff002624ec0b1869f127651c40018011000a004c1f7817d02de00541a780590d9257dc09383e90e8a00f48dd823301a500561f483ef0d9257dc1a8803d1781004e002801300220c6449d8015291200641ab8353252a00dc012849e8033005400283190022004c90080a9239e016400c802582be4f5200cd48903b2127a00ad471000a0c6449d80130006110420281e50e8a473c02c834f04ba082c073818a800b0014037893b28e2000c0098005002a016421f84030d464ccc02e4015800610fc0364005a8e200449008013098200640029489004a4a5402c801480330064043808d002b4c1424f40058026480400880030e8a1d8c220843f08aa01b494a8059069e005412a80e3270a001200ac34f00b21d1407984af094e02542a681010315004e0088003005a1b24afb801307de00541f4403d8d925a7c8ce871c802751c4900802d002224ec0098319063a473c02c929502be59dc01e84e508e100f6364869f02be59dc0ec8719093e132c2384015a8e21b2400a969f1256472a016c93b00260cbc1a88243001235546a781d71a91004e00187630022011c36495f7007a0d4c1a880592462004c0168235019219d438686e9096900f600187630e7a1cec02d92af041600f41ab9231254a19e202dc0930e760fbc1f5870d0979011e0018763010a016c1a98059002608d4117804680271d141a78012810b016c1a84011802201de00183c728d1004600891ff000501b61a8814108ad0046036801104fe0312012c6a100ee0092036c00300221a8c012807724620e74041893b00d901de1a88123066209e2037c6a1239e5aec02ec3ad0049016e35180928023000c8ff800301e20c64008876700ee0f943b393c9047e2f8a008c00300de00441f5805b099a10eca38816f02fa050409a8bc123920d44118943680b701bc078801107d6480418c80030e8a00f42ef85bf29160b5a01ec01506a61cf439b92b4802b05bc0be8558802301bc06c80f100060c6449d91cf28e201640088441098e133c21d846f04661a7c26d80b127f500460788003127601bc06c9471239e0164197803d026a00442ef805b022e0a54b46401181e20c7418c893b00de0364a389201239e00f409482431b620f9400880af09a61c3424786e923ba01740b982cd010a00542368090810b35041c78c6a80bb239c04280ed02722b4456a8ac923f22b1a01ec0f100060c6449d806f01b251c48e78059065e36c41f284a92402004405783d1089a132426581351cea032408183af022e165c231846528b21a7c076810d012200f40b9846d145a0ef45b1403d807a260c02e410d830a2b4456a8ad314362b62081c3192ced03263b184af0cf101be078831d1276116414d405b81b213442ef81172a025a3201bc05b00dd004607880370e2a)))) (q (q (ReplayFast.packedGroup 6 0x553469940278ed21b343b58a0500da0dac1e9804680171d240058b711a96009c6a8400b8ed21d24502806d06d6002c023955307b22eca02ec5b52851014e0178003000200bc90b93c904aa018c09a9219009600ac1218059025201740fb82a701e2014a02ec02f243200ac02e82a702050176000802f242e4f2412a8063026a4864025824300b2014c078810280a71d24029876f118a221c31d81db030a009c1cb805c80a728140368397039a045a025c02b071a00ba015c02f000600bc02586cd0d8e24ec015404b805e24ec01793c9242e051490c8255048604a4000807100c6017c025802b805e485c0a2800127920954031802b026a090c02c812900a603c40f6405f87f2017a031c13500b20cb43a28a0d02b6129a029c001005e4f241219217028a1d240948a0d00562dc43ce81e4809700bc90b81352792016414a8071065a1d1450981452432090c094800128b2012c111805e809700bc90b8145026a4f2402c829500e2486405185be805f23cc03588f30476012c09b88f3005200bc02980010ed2018c04d858300de1b342de806880df1da42c1809b084213c48a4916d030a01bc0ed40699da21e02031c211010e1d0c4788147027e025c2dd80a124ae0b5409e840100d2043c62d842508620c7c1b78c24809723cc12f88f324ae00be479823b00a623cc09b82bf00021da4054809b00f2007c23986cd041e160c03190c701620c5c1e3802f00963ed40528f37235601347f8834b037227b2052c29d0201012e3b280a505aa111409e810b06f900be3b2802f0c52012a058d0c70d9a0f4415f82ed225e4d5479b840705e60f1c89d40a980f2081400f407991e6097c4c988f280df0e54089405380a606ac479405380de04dc479802900021da42c180a9016208440b18079062e014c09080a7298a05c456b9531024502c603787691a1e04dc00080a911e600a41e8801f0d9a1d243b788c510b202c4181817d038204b2058cd0f0b06431c15f80e705da0b9c9aa95311e6e43ec178840681531da403785831a1e04dc15f8001048602a40d28163235a0b7410440a98ed2343c0de405380a60e54054407982c60c0c00088f30e9201bc04d876f11961e6c108870509aa02c405394c5027601e40078133056e11aa058c0010e92026c3b788cb0f36294c36c809b11e600042ec80b1072a03ea058cedd016104b64e78aa115f604b4576417d80021d2404d876f11961e6c52986d90e92026c3b788cd110206fc4624163a4ae23ca037c06f24060e8c6ae81df123a06cc00f406f8e8623cc03781470b764ea492b406f80de23cc09b80290002007c0b1830302fa2b5c0e0c39517ed05f63a4817d0ede232c3cd8a530db22fcc1ca8ad282fb1d242b184e909c21b645db861b14a60d0c45788b9110e13ec088841104c9058e00088f300de007c3a486cd041e04dc01482e70ed20bb49aa816303821dbc462888702fa1044afd8ad282fb23cc037801f0d9a0bb417395310b72083c05283c7055e0f9c132817d0a59070600f8563056e098a037c8f30486070416e814700dd070647981d1048601be3a4813711e600a4000806f09d213840f083950776288c4e241bd8e9206f2037cedd00dd06fe42c81c9038106f6000876f118a23cc0de81be83c313a41dd8a3483bf16e4a9441279aba0e8c2668573024e5a740f4851b000e2f8a09bc13703be07849e48a0d127601f20efc1e1000607849e48243242e05140949219026e000428c82a703be07f463c81f683fb14640ef813703c20a9c9e48243242e05140949219000201c40fa81f783ee07b63a48b710f3a07b20fbca05076e10a20fac525070107b60f681f199a20e5c575414991660dfa09bc1e1065a0d4412a921700b21d1409b8a0d127601c40ad88ec826f078449d81e1242e04d40a29219065a0d4412a824300b204a43a28519000201c40ef8765095e000c25d813700bf1d2402f4137a432485c0a2832d06a209543a2876500b204d425784bb0b7e04da02fc02b0ede2dc446288c3119a21648c1888103da017c368845f07da05246b241edaa9a35fc578839719ad07961f683970161078628c816711e5077e3b4869e810f022404580871aea0baa0ecc6eb096907461e386ac812f16ec09f809681f703ec60241cd8db20f7c1e98a5323ca25420e4c3470379070661c8c23182a27ec2e38253295d06fe0008b711dba2fd20dec859110e52c431b872707760d2428e8a44808f1b54a49826d008e23620b2c165061a2034414413b82762dda04dc09b072a0dda0d9c031118d009e103874a8047141caa586310e861b14a278bfb1332008c0d091b101f2009a0d1c28b1689064e15c802c8047141c01191e882af113493f402188c200d417787390041046608c83bb042e0462095c2b928721284a6e8458820f041c0334117876e272a083c003022d040ea3887db065e0db207fd4b10836221207dcc39020e3052068cbd315d1007e06893c9003e422a069c4232b2d004600883a281a3007c8e7812a803f055c00f81a3279203fc0c981671dba0f1c19a945d01a20e546018c4517ea0da461040d195360eec4e4401f82ae068c9e48001037e007c0d980d1072a040c60483c7066a3b74a2e8bf517fa1b5452b40d195220eec4e0401f837e068c00093c902ae007c1ca80d301f61b8476e82ab17ea03445fb40fb872a) (q (ReplayFast.packedGroup 6 0xec3b2921900e204d40a281f50c5203c402580690bc60d1403c867b05520a941b6840904ce124c0038f2280f304bc0949553012a223442f8d0f0a3900ee00792170252004401a800b0076051402586811cf233dc6d980651b0900ee00780132792090c90b8129006a0044196800b243201c40a2807300d2554c442888d230622040298cf7007636ca039c62d00e501ae145913280d336246cd8cf900ca36da009c0350022002c00792190025012e5838ac515de019457e4005801e0014017c32d0e8a00bc90b8071026a05049e4850f094e2832002c035007e003c90c8035001e0cb43a2804b242e4f2412b8255000a1d9409a8071028a03c4257810306da073c243840905b60b64a2c85bf093e4cbc3a74005801e012c9e482570486485c094803500220cb4005869b026a01c40a2806b00d201e445f8c0705ba0b4c16f80e100c200148558fbb2d02025401283f9036e10540298a3880f3008c14a807381460212011c6ed004501ae03483df158a018c67b406999f636e46c580651b39012e01a80110016004a013d3c9001d008e03091348023000c007c00b006a263401a800b17f2008c035803500162fe401a801114d6003a011c027006a002c03c400f806a003c008c00b00f2009a007c00f006a02240b3803e801f002c01a8bf900d200d402581690046002c008808300e60cd404b918310da225c043889d0ece517406183bf01363b5c2e287890e4a562c226844f01ae072c007409b8b62066c1d781572689025e44283472aa5021e19a80350016460c43692ad077e0eacb0d818f25863b5a041c011009600d4034802300160cd405d82b928ae50e40c7819b077e3b5c5c5889d1432248445980310c5e029c0b540118096004203cc391197501a60058035217a012e01180350016012c0b38a6b0b1d012e5358023006a002c0b380868047002c011803517f1008e01180350016389a011ca6b0045004601a8010804700d40118010804f00d40058ad88047008c01a800b068e0eec53a86e11dba0aac03c8a72804700d4005825b0046012c6298aa3165e0c1c124808300d200d40058c3f1546018c6268765066a08ec51f83c71de630a40138c81031e0df404b8c34810700d4005858f009700d4005825b1022020c0118035001602240d283b900960cd411d8a3f078e3bcc5d48b850eca2e4c0c7837d173e4aa42b280978ea62752044c00b006a021eb4b892e804700d4005825b0046314c5518b2f060e09240438069864201a2043c00b006a008c5518b2f0492314c61f830704b6163c90185bb027e051c1088c29038a171c3519355219242e40c180cf0bd5008e01a800b04b62044011808386420324034c6a32171008e00580351022096c37083c700d2008c0a383f70d5901a67e287650d361bb403090ca80470f1c034869b023e008c05a84f1218901a619a87650c4e02fc0984035966a00d40348003243232c41db8a2c809f1d848fe877502e6013a034c76100d21dd203cc6d501c501a601a921702521d840b9817f0a8a0efc2bc8563000613ac90c806900f201941db8a2880f30edc5134069995606246564065a94a0f6c903404f865a052201ac04f006a01940b3806880cb00d48ff804f0d96019403c80830136021c0368bd0810f1d843b9867b0eea158c3a0824b0722025c845408380f20194252808680f300d40b3804e80cb00d48ff84a5009e019403c8a9307662ada032c7610eea158c8ff8fc3287a0efc0c08ac903122b2a01ad1ff094a013c02e804700d2020c0448065006a026e5f58391195900d63b0874100da1d4c2e38bd104960eecb6d8a0f196e189c19a82b9006a515c4948e991aae066428b409798b257ac65494bf195d0226041808797d20e44655408380f22b2203dc565159501e6565806d156501be1a492b680db0f4ca5e40638d161d4436c81ad11621c0c14b81a2809f013c3b08775065a1d8411580f2809f018c0274069959e32c41c88bee80cb2fdc1c88cb880c7287c90a817700ca0f1c8fe806280cb0f1c10d832307d1018e3b0874100ca0de202fc05f01b6053c77d405f852e0a1414e8f0280bb1a74af840538dba03fca6480e2809728fc0c7800b07720d1c5d489e717722ed477996e70db22e7c3c28884808f48543b08335078e2c2450f40458b8e09c201dcd990106171c1eb402b8cfa34ea013cc3f2de6306a00fcd07082a345a008c00b149100162f180048017002c0448a3f004d002e0138003004e01ac0088027008e009c11d80450022002c000801f0e920be40868395164227445928bd3036a039200fc0450022009c1e8800b00021d24acb83b9118a230c17c810d077a0634082888710c255e45e985c7125a13e420b8b8301de09cc3e1401180160044022801f009613a200fc00b002201140009597003e0be408c8335072a00ec0c6401f808a002c12d801f004e00ac025c39505fd00ae0009597118a226c3708d73004618c4155802b17ea312cad240478476026a022ca6b004d00be115807a802300440ef8045066e09dc91e4011a40613ac3b38011003e02f4093402b8e86141c01588ed0682050a015c7430a0e02dc19a8430804f002c0d8804f001700bc49d802b005e1d1402980cb000600bc00092172792095403187490e8a0164015813500a601742da86cd0096090c094800b01e2009c3ce8b7103e2) (ReplayFast.packedGroup 6 0x488caba803117d22fbc27e85c7006a011445888ad10ca460c29d8363255900d60018001151e47fc018875d2aea2fbc2e38bbd0eaa2fc449a8303052e0c1cb6d8b1b17ea076401a4045887a1c0c5f386d10daa2fd431386c5018900ae34e803e802300448ff80308023001400880d50b0215fc015806f009500ae0008c6b070e2b3a008c04700ba001400180110056345c4ec853e805717bc0154011807e01742f78005008e004433d8045009e00ac68a404f93b20672022c3d10c361d6c1c383290b8e4eac36c804f008a015467988db110a22b427e84d709b2224408896e70e06016c126824f04d6059202ec047000a00fc008838715a6011c002803f00221d6c36c8005007e19ec02380610f0e0efc1dd83eb043e0172030c8dd0f360eec3818303244e0fbc02ec2111459004633d800112ae256c637805d002231b202ed755275617042e68c6b18d2087c2c0825880231b6430d875711b2236c46e888711221e6cb73962b0c9a1c0c1a18245049e10bc00888b90a061fc201fc0050ee61d7c01887470ef2158cabb80030002011c5a994bb007e2ef45f98be917de1b6427e85c72756211c46c835f1172186c5f8404b800231941c38ac8807f00145a99577008e012c68a803f1a2d012ea5d87730ebe00c4abb802b805601bc69c402b89fa00040378c6b005634ec194861b00a90016002804b00020ecc62a83871565013e36c87552306223c027895080ab1b643aa88a32842236c1b08950809f0d8402d404b80022f445de838b151d0016000800500ce31d462a8aa7009631ac0238c6d00c6013c06a8c6e809f00042bf8579009e3192025c001000a019c02a8c74800b0004033804b07162b640028acf00ab1604aba80610ef10016025838b00aa00048fd800480ab0004033804b07162b643ae87750afe15e4564804f80da00c2025c04b0002019c65d8047156632cc0318cb512d2473c12a825708de18a412b82550eba1d149059209065e48c406080730e7e10246d68a710725012e00080671976482c12840478002012c6398bf7008e000c65c404b809635540008aae8097017469f804f1a8e012c51a91ff00624ab446c885900d2342cb6b805480d3012c51a8d470e82027202ec05d146a012e0258cb900060eec5fb40618eba1a7202ec00118e601740238cb880bb1604147405593b2346a027c00118e60f0465c8ad700060e1c5fb404b800231cc023c047070a2fda023c00315ae32e4000838b18e500fe1a381d680771b0c15c83190762122c10e96bf0366015411a833b046607bc250812b2bcd00d63638dbf186603a2007c627001d00c6565803117d600041c38c66806300045658003195a0e2c633402f805e008e0008022805f0e54000820c804f00045de402398ea2b641c38bf8802700040a5401185e20a0cb16400f8d2e02aa003c731075d00165688ad7154e2acc56983c116c100064608001005e003a000c00f002200140098007141601dc90c80230002013a011c005001e004c00880071416051490c812900b9001e0078077026a00440a084af0eca0cb43a2802300e2009c00386a3274d001e0078077028a004c094802700f2001401d8135028200440118071006203c49e48007006a0554351803f009608646a44035828a04a40028563141213ec01f8d15179e3522013c00f00ee00443b2832d0e8a009c8478173235e1dda013c011001e01dc00993c90eca1dd40038005166a051490c856302e6151c1df8027145e345469181531a71009e66d8ccd031233aa011c005001e01dc0a28129004600ec009832100220cb4351822b004e423a011c00f00ee00443b2832d006a008c84740358456003a008c00f24320042013c1710759008e0b987748023003c0028013004601a40138035242e04a403c803b054e013c0008397008e00446664035804e008c009800500ee04a401d8061000a008c0098035077a29b201dcb0f000200ea03cc00500f201f4030c00100c101f66cb8cf51b0201946d74079957e2bd4581806515d101de90b800e80d3003c0118013000a1a1490b8129028a017601d805d00c30e5c66d8bd319990176002804f94da0edc67a404ba25e0a8c79b4047872e114201dcaf501a22c3a01acb51150e0e5c5d7402789d6003a011c00f00ba485c02793c88027000c007c0050046004c0028047001d00962d783dc80470a845684013800a3522008c0d319c5003e56885211965002e0e59210800b003c49d800f000a002c9e4807d1419002e0079219000a0cb401a800b00221d94009921700e204d40a093c90062090c078800300461b2c0fa836d01860aac133832b0e421c7433d86d101c60092011c035001e00140088013000648640059217028a04d40a08071006203c49e48765065a1d14011807306da46dc29282670d4600fc167911922860f7c06c4023a432485c0a28135028201c401880f127921d9419687450b6a0db48db852505b24fe2008c00f2432001401a800b0022004c90b8129028a012c01182a7025e0c2c07682cf0076147c04a4023806a002c00780270026012c34d868515b222cc376806121fe11241458f3b235a008a025d21700e248641968072807736246e080771abd001600787450026485c9e4825704aa00140ad807111da2832002c00f00264f2412a82570486485c0948005006a004419687450016))) (q (q (ReplayFast.packedGroup 6 0x158c01f8005006247f41c38bef0b86008449a804b17e6186c134823900162f9c5fa8301032200ec4984019805e00045de838f004500360308023007e00048ff85812aee2444006800104fe0062006c00d070e17142e68c8a8033010c149828500324322021d0fd053e0aa415290b31e1e46b486d403f80860e1c01f800317d900fe01f8043800231a201fc38b195d006604890fd235a01aa00ac6cb17960a22008d47b00621de400280030092010c33d87750e660354008803f17de06442e3800306321b2c64c801917ea0054010404980421dd419f873301aa485402489550032003c1dc8c7e809348543ba87370ef219ec021800f00920e1c63840498496014a021c0470772003c0088047067e1de433d87750e8e1ccc06a947b242a010c4b18c8f1942327459f85c70496006465195532db62214652918329223f0a00cc01902a1010e1c38046803300ec25086f316990046a3d9215043e010c00c80110b560fac1168072808f03540018bf28087087c06a87790c2e49541f7404187de0fa491381f9077e52ac5f7403fa8f6485410895390a2a0fbc07e8072807b00f414582911dd900f677582a3201900e63ed8266806b00d478c829121a100d614583e0805f0cfc017401b8ea211e2008c581166a18643098019233e06a400d81f302d9003e01e80390022003c2db834d0622528c10984c30086065c0cd9308801f00f4018800f151e00e40088741159e02e40008035255a237c44083b307722acc53e89d904223164a1e8ac9158e011c03d96d0806b00e41df804f2a722aca007c00500062acc0078001009d003e008800f0486008401c803f19062b240c280410ec257c4063974f006901060018ab300922b5400e804080932a9c008803919062b2401f8ac7001e090c0018ab300421d04b4c83b5110a29f48c18075057500fe00896d50071003e01c8011007e011cb6a803f008e00e400880031566003c5e586cb00830ed453e400f958e003c56a8011007e011c0018ab32792013c1fd89bd23fa2b4a007c011007e011c01c93c9154e1d540018ab3009e0084361800f07e20d345e58ad30b762b3c566861b159213fc2e2917d076a2f340c78a7d064e515a01fc6f7000900f68ff8010807300e454783bb137d00e600189bf076e2aca01ac0110cf61a5c18940118022000c0178a8e804300cc0108bf080670004636800315a20e2c6594021800231b41c38ad0803b0cbc0c94017ad760a041d84013986648c41734011807e2b62005c383112609d2003c5af0d92004c008800728b202cc22e82c306b5001e009894d0b5e001c00584ed033e007401a85a48017072c003c6c90b5e128c24e80570026002c0088007089603dc38e8721002e196402e81a10c7a047407a80dd08224974a2c86f70f02008412380330c620532019c0331c9e06d471040338066155c74b8e851ce6375c25982870f6a38ba019c0331ce21eec6e940338506089c178826f0fe6202418a80411c8e37547448e8b03f61e62010ce671ba2397473181611cb1004636485af08c200f41148109277e1af4019819f0e72123c0e585a10132004200ec19f14820ce200bc6c90946216c22540078336001c42b40138c6216bc3649459002e118400580210f021cc4a2289b50596116c1d3845d0e6226d43988a01003a022c0e58427242208842218012804316743c087450165005e36485af0f02022c36485af0e5e0ce4031872f0b5e0ce400b84e509da10da00bc72f10ea002c2d787410d92112c24e80f701321c8400b83810d3d005e3a1890b0579002e36485af0042002c1ae83f90f02326400b803905da0b9c04f848903961c7201cc00b0d9216bc3c083f919320d7401083a700720b640314039802e1cc464c86c905d20ea404f84190e3a139401c84590295002e01086c90b5e167422d800b0f021cc400b89b5075e10dc04f84ed0091002e010845d08b6167404685af0d920cf44da83af086e10cc04f82ed0016006c03440218b5e057c01085af0b421cbc9ca402180420fe405940498d920ba41769211056e1212021c1c702ba03e4024402d805a50dc8e7947100b259e4a3891cf00b200b4b54832f00a217f4021911321b20d8417e8067154a138c1e1817b02de28440f18f2120461fdc07580df22524bec7cf4067805a010c889805121b20bf41b0947102520cfc08a806f02f605c4271907f2046074c1e2881f240249ac40b8c5702b22f4c1cd404380e20a2c1ef9471005a5aa40288aa5008607ac9c8806728f62b12038d471005a5aa419f805121c20f64179807700ce01c203bc76900ee00b402890e1008640440ee83c5103e205c1cd407783d651ec9c84071958a318408a8171008501be152829321b100b6b2e806f065e00b403791cf1092363421c927703150116af6804480df2124009806f00e201cea3d91ab00360134728818680e3079c1e7406f879e59740f3818a80a3014406a827e80d301fca91404b80962fa2024c499009251fa031c1cb2c750186000810680bb508caed84b680670684019405b870e01560008c74809f0f045534045865e00b201fc00100cd00d626181a68057049408d4011ac76024c0664009876a0ee462a8003177900160088009000a000c017400980220014001800100122fe2008c00500060004023803f0cf600445de802b0eba03542b1875523fe) (ReplayFast.packedGroup 4 0xc643658025002e004c105821b086a05dc00a81390842090c01a803d074a10dc1af836712a616a427d801f18260104610401fa486007a011c009071e008a009c00106321b2c0dd801326aa017a00dc009071e006c011d1fd0045006e000827f00120e2c0178bd1004e1b2c12d8123197a03f48d5804d27d64d543648009005e0e3c00681c3010200a400d8d4f1882011c594801f02f24022014c123197a00241f2817500560a7c0d74027801200bc1c7838b17a20034011802904b632f4091831d235601349aa8741002257ac0c082e3003709a400d86810041006e12d90b51f223f447ba90728013002402a839700023154001802680130004013803b18ca0024002800318aa1d148ff8031019631ac25f80648013009c000803b000a000c631802118ca47f462a841523fe31bc0ea80310d02186c442823900da00241db9183111e006c6358b331406310c6384039a39e00e4a1b4027804e00be1ca802e80775274911402f80b60cfc0178005003200348ff91fd0022158c1c380010042012c63780310d02186c1dc823916660094631402f872200041c38c54803315fc008400d801a004400c400d807e00042b1801923fe16040068c6b000a00045de800123fa00c42e18c6f0eae0ee4599943d015a3f0a006c0190b0215fc00691ff0cf6)) (q (ReplayFast.packedGroup 3 0x1c3af803b00120e2c0008cab001a32c4a04802c801b00348fe8009071632d430d800b0ebe00c4003803b195613f433d873706a604a401b83551951003601980068017001c01991fd00120e2c65a87750af200c4004800700760e2c655861b001209a43ba8563000e55d43b9867b0716000411c8cb11952171c00596d5196e283c1de801d168d001e004802f07162f4400d867b001200bc00680230d3e1d0400885810026008400380150d8657ac0c8401597ea567c442888f0856023a003c02f00360034011869f00320084009825b000e0652009c009005e006c011869f003200442c091ff001a19ec0008fc3287a) (ReplayFast.packedGroup 1 0x3c0028007000600241c7838b1976001c0058737001a1de45e291fd001a001c0008011015e0eb2008c007000209fc091803910920112006c00b0ee2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42970 : (runProg 6 (evenMask 217) (s42970,get4 s42970 0) p42970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h63 h64 h76 h84 h87 h93 h94 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7200,(R u1 Z4 1)⟩,⟨(R Z780 u12 12),Z4950,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),Z5366,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,Z6078,Z2481,Z2481⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,Z7442,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u87 87),(R Z5063 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1951,Z5468,Z1951,Z1951⟩,⟨Z2670,Z6442,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z368 71),Z4114,Z7634,(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5168 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R (R Z5655 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6806,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4494 u36 36) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1392 u92 92),Z5272,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2287 76),(R Z5777 u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6943,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3610,Z7243,(R u65 Z25 65)⟩,⟨Z804,Z4988,Z804,Z804⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5384 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2516 57),Z6150,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3808,Z7481,Z290⟩,⟨Z986,(R Z5085 u84 84),Z986,Z986⟩,⟨Z1973,(R Z5494 u114 114),Z1973,Z1973⟩,⟨(R (R Z2717 u84 84) u100 100),Z6586,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z428 65),Z4221,Z7715,(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5199,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5673 u36 36) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2930 u128 128),Z6835,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u93 Z644 93),Z4594,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1484 93),(R Z5292 u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2342 u125 125),Z5821,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z6990,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,Z7272,(R u1 Z41 1)⟩,⟨Z859,Z5014,Z859,Z859⟩,⟨Z1808,(R Z5403 u114 114),Z1808,Z1808⟩,⟨Z2620,Z6234,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z314 7),Z3854,Z7554,(R u7 Z314 7)⟩,⟨Z1077,(R Z5122 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5603,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2771 u125 125),Z6662,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4290 u114 114),Z7802,(R u76 Z480 76)⟩,⟨(R u30 (R u28 Z1289 28) 30),Z5218,(R u30 (R u28 Z1289 28) 30),(R u30 (R u28 Z1289 28) 30)⟩,⟨Z2220,(R (R Z5691 u36 36) u100 100),Z2220,Z2220⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6886,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z683,(R Z4910 u84 84),Z683,Z683⟩,⟨(R u63 Z1560 63),Z5317,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨Z3412,Z7065,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,Z7346,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u114 114),Z5038,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1905,Z5441,Z1905,Z1905⟩,⟨Z2651,Z6370,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z3899,Z7601,(R u7 Z336 7)⟩,⟨Z1118,(R Z5146 u84 84),Z1118,Z1118⟩,⟨(R Z2055 u36 36),Z5625,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2839 63),Z6720,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z523 76),Z4334,Z7831,(R u76 Z523 76)⟩,⟨(R u28 Z1346 28),(R (R Z5250 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,Z5753,Z2241,Z2241⟩,⟨(R u121 Z3048 121),Z6906,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4932,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z5348,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2440,Z6010,Z2440,Z2440⟩,⟨Z3470,Z7149,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,Z7207,(R u1 Z12 1)⟩,⟨Z788,(R Z4960 u114 114),Z788,Z788⟩,⟨(R u65 Z1701 65),Z5370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,Z6094,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,Z7457,(R u71 (R u65 Z231 65) 71)⟩,⟨Z974,(R Z5071 u84 84),Z974,Z974⟩,⟨Z1956,Z5473,Z1956,Z1956⟩,⟨Z2677,Z6466,Z2677,Z2677⟩⟩,⟨⟨Z387,(R Z4139 u84 84),Z7672,Z387⟩,⟨Z1197,(R (R Z5178 u84 84) u114 114),Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R (R Z5659 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2908,Z6812,Z2908,Z2908⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4502 u36 36) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1398 28),Z5278,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5784,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6957,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7257,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R Z4993 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),Z5388,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2547 121),Z6170,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3824,Z7486,Z294⟩,⟨(R u28 Z990 28),(R Z5092 u84 84),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1977,(R (R Z5587 u36 36) u100 100),Z1977,Z1977⟩,⟨(R (R Z2740 u54 54) u61 61),Z6606,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z4254,Z7723,Z440⟩,⟨(R u57 Z1239 57),Z5203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R (R Z5677 u36 36) u100 100),Z2183,Z2183⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6857,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z654,Z4635,Z654,Z654⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5296,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z5833,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7021,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z7277,(R u1 Z45 1)⟩,⟨Z877,Z5018,Z877,Z877⟩,⟨(R Z1816 u100 100),Z5408,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2633,Z6306,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z318 71),Z3861,Z7564,(R u71 Z318 71)⟩,⟨Z1082,(R (R (R Z5128 u36 36) u84 84) u100 100),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5609,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2812 126),Z6678,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z484,Z4298,Z7813,Z484⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5237,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨Z2226,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2226,Z2226⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6890,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4915 u84 84) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1582 93),(R Z5321 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2408,Z5958,Z2408,Z2408⟩,⟨Z3424,Z7077,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3729,Z7378,(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5043 u114 114),Z926,Z926⟩,⟨Z1919,(R (R Z5446 u36 36) u100 100),Z1919,Z1919⟩,⟨Z2657,Z6386,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),Z4058,Z7609,(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),(R (R Z5151 u84 84) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,Z5630,Z2070,Z2070⟩,⟨Z2857,Z6729,Z2857,Z2857⟩⟩,⟨⟨Z535,(R (R Z4424 u36 36) u100 100),Z7839,Z535⟩,⟨Z1358,(R (R Z5254 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2248,Z5759,Z2248,Z2248⟩,⟨Z3071,Z6912,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z740 71),Z4937,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5353 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2451 u127 127),Z6026,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3475,Z7158,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3559,Z7223,(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z4980,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R Z2501 u128 128),Z6110,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z268,Z3787,Z7464,Z268⟩,⟨(R u28 Z978 28),(R Z5077 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1961,Z5477,Z1961,Z1961⟩,⟨(R Z2689 u36 36),Z6490,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4168 u84 84) u114 114),Z7700,(R u1 Z398 1)⟩,⟨Z1205,(R Z5183 u84 84),Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R (R Z5664 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2916,Z6816,Z2916,Z2916⟩⟩,⟨⟨(R Z620 u29 29),Z4562,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u28 Z1405 28),Z5282,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2323,Z5794,Z2323,Z2323⟩,⟨Z3321,Z6969,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,Z7263,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z4997 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u36 36),Z5393,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2556 u114 114),Z6190,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z298,Z3828,Z7493,Z298⟩,⟨Z1046,(R Z5100 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2757,Z6622,Z2757,Z2757⟩⟩,⟨⟨(R Z461 u12 12),Z4264,Z7729,(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),Z5209,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R (R Z5682 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u121 Z2953 121),Z6869,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4666,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5303,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2384 126),Z5844,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z7030,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,Z7284,(R u65 Z65 65)⟩,⟨Z885,Z5027,Z885,Z885⟩,⟨Z1893,Z5413,Z1893,Z1893⟩,⟨Z2642,Z6334,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z324 71),Z3868,Z7580,(R u71 Z324 71)⟩,⟨(R u30 Z1093 30),(R (R (R (R Z5132 u36 36) u84 84) u100 100) u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2023 71),Z5613,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6694,Z2825,Z2825⟩⟩,⟨⟨Z506,Z4306,Z7820,Z506⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5241 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2233,(R (R Z5702 u36 36) u100 100),Z2233,Z2233⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6895,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4921,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R (R Z5340 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u63 Z2417 63),Z5974,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3430,Z7105,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7416,Z141⟩,⟨Z941,Z5051,Z941,Z941⟩,⟨Z1923,(R (R Z5450 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2661,Z6402,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z344 7),Z4082,Z7616,(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5157 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),(R Z5638 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6760,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4469 u36 36) u100 100),Z7846,(R u76 Z574 76)⟩,⟨Z1384,Z5261,Z1384,Z1384⟩,⟨Z2271,Z5765,Z2271,Z2271⟩,⟨Z3105,Z6925,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z748 71),Z4942,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1659,Z1659⟩,⟨Z2459,Z6042,Z2459,Z2459⟩,⟨Z3500,Z7168,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7237,(R u65 Z20 65)⟩,⟨Z800,Z4984,Z800,Z800⟩,⟨(R Z1734 u36 36),Z5379,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2506 u128 128),Z6134,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z286,Z3801,Z7470,Z286⟩,⟨Z982,(R Z5081 u84 84),Z982,Z982⟩,⟨Z1966,Z5486,Z1966,Z1966⟩,⟨(R (R Z2713 u100 100) u114 114),Z6514,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z421 65),Z4192,Z7710,(R u65 Z421 65)⟩,⟨Z1223,Z5195,Z1223,Z1223⟩,⟨Z2151,(R (R Z5668 u36 36) u100 100),Z2151,Z2151⟩,⟨(R Z2925 u128 128),Z6831,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u93 Z631 93),Z4575,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5287,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2332,Z5809,Z2332,Z2332⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z7267,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z5007,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5398,Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),Z6214,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3835,Z7520,(R u7 Z306 7)⟩,⟨(R u93 Z1058 93),(R Z5118 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1995 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2766 u125 125),Z6646,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z476,Z4274,Z7778,Z476⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z6881,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4904 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5310,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2391 126),Z5850,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,Z7034,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7288,(R u65 Z69 65)⟩,⟨(R Z911 u84 84),Z5033,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1898,Z5434,Z1898,Z1898⟩,⟨Z2646,Z6350,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z3882,Z7584,(R u71 Z331 71)⟩,⟨Z1108,(R (R (R Z5136 u36 36) u84 84) u100 100),Z1108,Z1108⟩,⟨Z2050,Z5618,Z2050,Z2050⟩,⟨(R u63 Z2830 63),Z6710,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4322 u36 36) u100 100),Z7826,(R Z518 u12 12)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2237,Z5717,Z2237,Z2237⟩,⟨(R u57 Z3033 57),Z6899,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4926,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1611 28),Z5344,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2431,Z5994,Z2431,Z2431⟩,⟨Z3446,Z7121,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3756,Z7435,(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5058 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1931,Z5464,Z1931,Z1931⟩,⟨Z2665,Z6422,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),(R Z4098 u114 114),Z7627,(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5161 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u100 100),Z5648,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2884,Z6791,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4480 u36 36) u100 100),Z7852,(R u76 Z581 76)⟩,⟨(R Z1388 u92 92),Z5266,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2278 76),Z5771,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6931,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z758,(R Z4946 u114 114),Z758,Z758⟩,⟨(R u1 Z1674 1),(R (R Z5361 u36 36) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6058,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,Z7194,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z7201,(R u1 Z5 1)⟩,⟨(R Z783 u12 12),(R (R Z4954 u36 36) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5367 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,Z6082,Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,Z7443,(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,(R Z5064 u84 84),Z971,Z971⟩,⟨Z1952,Z5469,Z1952,Z1952⟩,⟨Z2671,Z6446,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z369 71),Z4116,Z7636,(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5172 u84 84) u114 114),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R (R Z5656 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6807,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4499 u36 36) u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1393,Z5273,Z1393,Z1393⟩,⟨(R Z2289 u100 100),Z5780,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3231 63),Z6944,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z7244,(R u65 Z26 65)⟩,⟨Z808,Z4989,Z808,Z808⟩,⟨(R Z1760 u100 100),Z5385,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),Z6158,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z3818,Z7482,Z291⟩,⟨(R u28 Z987 28),(R Z5086 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1974,Z5499,Z1974,Z1974⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z6594,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z430 65),Z4223,Z7717,(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5200,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2164,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2164,Z2164⟩,⟨(R u57 Z2939 57),Z6836,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z647,Z4614,Z647,Z647⟩,⟨(R u93 Z1485 93),Z5293,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2344 u125 125),(R Z5824 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z6991,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z7273,(R u1 Z42 1)⟩,⟨Z864,(R Z5015 u114 114),Z864,Z864⟩,⟨(R Z1813 u100 100),(R Z5404 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2623,Z6238,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z315 7),Z3858,Z7555,(R u7 Z315 7)⟩,⟨(R u30 Z1078 30),(R Z5123 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2012 71),Z5604,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2800 126),Z6666,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4291 u114 114),Z7806,(R u76 Z481 76)⟩,⟨(R u28 Z1290 28),Z5219,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2222,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z689,(R Z4911 u84 84),Z689,Z689⟩,⟨(R u63 Z1563 63),Z5318,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2402,Z5866,Z2402,Z2402⟩,⟨Z3413,Z7071,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,Z7349,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u114 114),Z5039,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1908,(R (R Z5443 u36 36) u100 100),Z1908,Z1908⟩,⟨Z2652,Z6374,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),Z3911,Z7603,(R u7 Z337 7)⟩,⟨Z1121,(R Z5148 u84 84),Z1121,Z1121⟩,⟨Z2058,(R Z5626 u114 114),Z2058,Z2058⟩,⟨Z2848,Z6723,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z525 76),Z4352,Z7834,(R u76 Z525 76)⟩,⟨(R u28 Z1347 28),(R (R Z5251 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,Z5754,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z6909,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4933,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u28 Z1623 28),Z5349,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2448 u127 127),Z6014,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3471,Z7153,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,Z7213,(R u1 Z13 1)⟩,⟨(R u76 Z790 76),Z4962,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1703 65),Z5371,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6098,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,Z7458,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z975 28),(R Z5073 u84 84),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1957,Z5474,Z1957,Z1957⟩,⟨Z2679,Z6470,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z389 1),(R Z4140 u84 84),Z7683,(R u1 Z389 1)⟩,⟨Z1200,(R (R Z5179 u84 84) u114 114),Z1200,Z1200⟩,⟨(R u121 Z2119 121),(R (R Z5660 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2910,Z6813,Z2910,Z2910⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4506 u36 36) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1399 28),(R Z5279 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5786,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6960,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7258,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4994 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5390,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),Z6174,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,Z3825,Z7488,Z295⟩,⟨Z1023,(R Z5094 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z5588 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6610,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z450,Z4261,Z7725,Z450⟩,⟨(R Z1256 u29 29),Z5204,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2185,(R (R Z5678 u36 36) u100 100),Z2185,Z2185⟩,⟨(R u121 Z2949 121),Z6858,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4642,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5298 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2377 126),(R Z5839 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,Z7278,(R u65 Z62 65)⟩,⟨Z879,Z5019,Z879,Z879⟩,⟨Z1817,Z5409,Z1817,Z1817⟩,⟨Z2634,Z6318,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z319 71),Z3862,Z7566,(R u71 Z319 71)⟩,⟨(R u30 Z1084 30),(R (R (R Z5129 u36 36) u84 84) u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2019 71),Z5610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2813 126),Z6682,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z485,Z4299,Z7814,Z485⟩,⟨(R u28 Z1302 28),Z5238,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2228,(R (R Z5698 u36 36) u100 100),Z2228,Z2228⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4916 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1585,Z5323,Z1585,Z1585⟩,⟨(R u63 Z2411 63),Z5962,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3425,Z7079,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3732,Z7382,(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5044 u114 114),Z935,Z935⟩,⟨Z1920,(R (R Z5447 u36 36) u100 100),Z1920,Z1920⟩,⟨Z2658,Z6390,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z4062,Z7612,(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),(R Z5153 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,(R Z5632 u114 114),Z2071,Z2071⟩,⟨Z2863,Z6751,Z2863,Z2863⟩⟩,⟨⟨Z538,Z4441,Z7843,Z538⟩,⟨Z1378,(R (R Z5255 u36 36) u100 100),Z1378,Z1378⟩,⟨Z2254,Z5761,Z2254,Z2254⟩,⟨(R u28 Z3081 28),Z6913,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z742 71),Z4939,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5354 u36 36) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2452 u127 127),Z6030,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3488,Z7164,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3560,Z7224,(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z4981,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1720,(R Z5376 u114 114),Z1720,Z1720⟩,⟨(R Z2503 u128 128),Z6114,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z269,Z3789,Z7465,Z269⟩,⟨(R u28 Z979 28),(R Z5078 u84 84),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1962,Z5478,Z1962,Z1962⟩,⟨(R Z2690 u36 36),Z6502,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4177 u84 84),Z7701,(R u1 Z404 1)⟩,⟨Z1206,(R Z5184 u84 84),Z1206,Z1206⟩,⟨(R u121 Z2126 121),(R (R Z5665 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2917,Z6817,Z2917,Z2917⟩⟩,⟨⟨Z621,(R Z4567 u114 114),Z621,Z621⟩,⟨(R u28 Z1407 28),Z5283,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2325,Z5798,Z2325,Z2325⟩,⟨Z3322,Z6971,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7264,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z4998 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),Z5394,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2576,Z6198,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z302 7),Z3829,Z7498,(R u7 Z302 7)⟩,⟨(R Z1047 u29 29),(R (R (R Z5115 u36 36) u84 84) u100 100),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1990 7),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,Z6626,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4266 u36 36) u100 100),Z7730,(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),(R (R Z5210 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R (R Z5683 u36 36) u100 100),Z2194,Z2194⟩,⟨(R u121 Z2955 121),Z6872,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4702,Z663,Z663⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5304,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2386 126),Z5845,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,Z7031,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,Z7285,(R u65 Z66 65)⟩,⟨Z887,Z5029,Z887,Z887⟩,⟨Z1894,Z5415,Z1894,Z1894⟩,⟨Z2643,Z6338,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z326 71),Z3875,Z7581,(R u71 Z326 71)⟩,⟨Z1103,(R (R (R Z5133 u36 36) u84 84) u100 100),Z1103,Z1103⟩,⟨Z2024,Z5614,Z2024,Z2024⟩,⟨Z2826,Z6698,Z2826,Z2826⟩⟩,⟨⟨(R Z514 u12 12),Z4307,Z7822,(R Z514 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5242,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2234,(R (R Z5703 u36 36) u100 100),Z2234,Z2234⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6896,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z713 7),Z4922,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5341,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2423,Z5978,Z2423,Z2423⟩,⟨Z3441,Z7107,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3738,Z7421,(R Z162 u12 12)⟩,⟨Z942,Z5052,Z942,Z942⟩,⟨Z1924,(R (R Z5451 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2662,Z6406,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z361 71),Z4083,Z7620,(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5158 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),(R Z5640 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6761,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4474 u36 36) u100 100),Z7847,(R u76 Z576 76)⟩,⟨Z1385,(R Z5262 u114 114),Z1385,Z1385⟩,⟨(R u76 Z2272 76),Z5766,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6927,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4943,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R (R Z5358 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6046,Z2461,Z2461⟩,⟨Z3501,Z7170,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,Z7239,(R u65 Z21 65)⟩,⟨(R u76 Z801 76),(R Z4985 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1735 u36 36),Z5380,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3803,Z7473,Z287⟩,⟨Z983,(R (R Z5082 u84 84) u114 114),Z983,Z983⟩,⟨Z1968,(R Z5488 u114 114),Z1968,Z1968⟩,⟨(R (R Z2714 u84 84) u114 114),Z6526,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z422 65),Z4196,Z7712,(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5196 u36 36) u100 100),Z1224,Z1224⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5669 u36 36) u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2926 u128 128),Z6832,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4582,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5288,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2334,Z5812,Z2334,Z2334⟩,⟨Z3335,Z6983,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7269,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z5008,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1802,Z5399,Z1802,Z1802⟩,⟨(R (R Z2586 u54 54) u58 58),Z6218,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3837,Z7539,(R u7 Z309 7)⟩,⟨(R u93 Z1067 93),(R Z5119 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1996 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2767 u125 125),Z6650,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z477 76),Z4278,Z7792,(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5215,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2212,(R (R Z5688 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u121 Z2962 121),Z6883,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,(R Z4905 u84 84),Z679,Z679⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5314,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2393 126),(R Z5854 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7036,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,Z7289,(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u114 114),Z5034,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1899,Z5435,Z1899,Z1899⟩,⟨Z2647,Z6354,Z2647,Z2647⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3883,Z7585,(R (R u71 Z333 71) u87 87)⟩,⟨Z1109,(R Z5141 u84 84),Z1109,Z1109⟩,⟨(R Z2052 u36 36),(R Z5619 u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2834 63),Z6713,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z519,(R (R Z4323 u36 36) u100 100),Z7827,Z519⟩,⟨(R u28 Z1342 28),(R (R Z5247 u36 36) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨(R u57 Z3034 57),Z6900,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4927,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1612 28),Z5345,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2432,Z5998,Z2432,Z2432⟩,⟨Z3447,Z7124,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3757,Z7436,(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5060 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1937,Z5465,Z1937,Z1937⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z365 71),Z4106,Z7628,(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5162 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5650,Z2083,Z2083⟩,⟨Z2885,Z6793,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4486 u36 36) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1389 u92 92),Z5268,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2280,Z5772,Z2280,Z2280⟩,⟨(R u126 Z3204 126),Z6935,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z761,Z4947,Z761,Z761⟩,⟨(R u1 Z1675 1),Z5363,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6066,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3517,Z7195,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,Z7202,(R u1 Z6 1)⟩,⟨(R Z784 u12 12),Z4955,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1698 65),Z5368,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z6086,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,Z7453,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),(R Z5066 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,Z5470,Z1954,Z1954⟩,⟨Z2673,Z6450,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z370 71),(R Z4126 u84 84),Z7639,(R u71 Z370 71)⟩,⟨Z1193,(R Z5174 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2112 121),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6810,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4500 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1395 28),Z5275,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2295,Z5781,Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6945,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z7246,(R u65 Z27 65)⟩,⟨Z811,(R (R Z4991 u36 36) u100 100),Z811,Z811⟩,⟨(R (R Z1761 u100 100) u114 114),Z5386,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2525 57),Z6162,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z292,Z3821,Z7484,Z292⟩,⟨(R u28 Z988 28),(R Z5089 u84 84),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1975,Z5500,Z1975,Z1975⟩,⟨Z2719,Z6598,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),Z4246,Z7718,(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5201,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2171,(R (R Z5675 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u57 Z2940 57),Z6837,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z652,(R Z4627 u114 114),Z652,Z652⟩,⟨(R u93 Z1487 93),Z5294,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2345 u125 125),Z5828,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,Z7017,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,Z7274,(R u1 Z43 1)⟩,⟨Z873,Z5016,Z873,Z873⟩,⟨(R Z1814 u100 100),(R Z5405 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2629,Z6294,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3859,Z7559,(R u7 Z316 7)⟩,⟨Z1079,(R Z5125 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5606,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2806 126),Z6670,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4292 u114 114),Z7809,(R u76 Z482 76)⟩,⟨(R u30 Z1294 30),Z5220,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2223,(R (R (R Z5694 u36 36) u100 100) u114 114),Z2223,Z2223⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6888,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4912 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1574 u29 29),Z5319,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 Z2404 63),Z5869,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3415,Z7073,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,Z7373,(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5040,Z917,Z917⟩,⟨Z1911,(R (R Z5444 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2655,Z6378,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3927 u36 36) u100 100),Z7605,(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),(R Z5149 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,Z5628,Z2059,Z2059⟩,⟨Z2852,Z6725,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z526 76),Z4362,Z7837,(R u76 Z526 76)⟩,⟨(R u28 Z1349 28),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,Z5757,Z2243,Z2243⟩,⟨(R u121 Z3059 121),Z6910,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4934,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z5350,Z1640,Z1640⟩,⟨Z2449,Z6018,Z2449,Z2449⟩,⟨Z3472,Z7154,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,Z7216,(R u1 Z14 1)⟩,⟨(R u76 Z791 76),Z4963,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1704 65),Z5373,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z6102,Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,Z7461,(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,(R Z5075 u84 84),Z976,Z976⟩,⟨Z1959,(R Z5475 u114 114),Z1959,Z1959⟩,⟨Z2681,Z6474,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4142 u36 36) u84 84) u100 100),Z7684,(R u1 Z392 1)⟩,⟨Z1203,(R (R Z5180 u84 84) u114 114),Z1203,Z1203⟩,⟨(R u121 Z2121 121),(R (R Z5661 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,Z6814,Z2911,Z2911⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4508 u36 36) u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1401 28),Z5280,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5790 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3318,Z6963,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7260,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R (R Z4995 u36 36) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5391 u114 114),Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z6178,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,Z3826,Z7490,Z296⟩,⟨Z1027,(R Z5095 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R (R Z5589 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6614,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z4262,Z7727,Z459⟩,⟨(R u121 Z1265 121),Z5205,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R (R Z5680 u36 36) u100 100),Z2187,Z2187⟩,⟨(R u121 Z2951 121),Z6866,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z657,Z4658,Z657,Z657⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5299 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z5840 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z7027,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7282,(R u65 Z63 65)⟩,⟨Z882,Z5022,Z882,Z882⟩,⟨Z1871,Z5410,Z1871,Z1871⟩,⟨Z2635,Z6326,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),Z3863,Z7567,(R u71 Z320 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z5130 u36 36) u84 84) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2021 71),(R Z5611 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z6686,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z491,Z4300,Z7815,Z491⟩,⟨(R u30 Z1305 30),Z5239,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2230,(R (R Z5699 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,(R Z4917 u84 84),Z705,Z705⟩,⟨(R u93 Z1591 93),Z5324,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 Z2413 63),Z5966,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3427,Z7080,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,Z7388,(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z5045 u114 114),Z938,Z938⟩,⟨Z1921,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1921,Z1921⟩,⟨Z2659,Z6394,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),Z4070,Z7613,(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),(R Z5154 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z5634,Z2072,Z2072⟩,⟨(R (R Z2873 u87 87) u127 127),Z6753,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z545,Z4443,Z7844,Z545⟩,⟨Z1379,(R (R Z5256 u36 36) u100 100),Z1379,Z1379⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5762 u114 114),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u28 Z3091 28),Z6915,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4940 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5355 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2453 u127 127),Z6034,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3489,Z7165,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,Z7225,(R u1 Z18 1)⟩,⟨Z798,Z4982,Z798,Z798⟩,⟨Z1729,Z5377,Z1729,Z1729⟩,⟨(R Z2504 u128 128),Z6118,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z270,Z3799,Z7467,Z270⟩,⟨Z980,(R Z5079 u84 84),Z980,Z980⟩,⟨Z1963,Z5479,Z1963,Z1963⟩,⟨(R Z2691 u36 36),Z6506,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4179 u84 84),Z7705,(R u65 Z415 65)⟩,⟨Z1207,(R Z5190 u84 84),Z1207,Z1207⟩,⟨(R u121 Z2128 121),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2920,Z6818,Z2920,Z2920⟩⟩,⟨⟨(R Z625 u29 29),Z4570,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u28 Z1409 28),Z5285,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2328,Z5800,Z2328,Z2328⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7265,Z35⟩,⟨(R u65 Z847 65),(R (R Z4999 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u36 36),Z5395,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6202,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3830,Z7499,(R u7 Z304 7)⟩,⟨(R Z1049 u29 29),(R Z5116 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1992 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,Z6634,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4268 u36 36) u100 100),Z7732,(R u76 Z469 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5211,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2196,(R (R Z5684 u36 36) u100 100),Z2196,Z2196⟩,⟨(R u121 Z2956 121),Z6878,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4714,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5305,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2388 126),Z5847,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7032,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,Z7286,(R u65 Z67 65)⟩,⟨Z895,(R Z5030 u114 114),Z895,Z895⟩,⟨Z1895,(R (R Z5431 u36 36) u100 100),Z1895,Z1895⟩,⟨Z2644,Z6342,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z327 71),Z3880,Z7582,(R u71 Z327 71)⟩,⟨Z1105,(R (R (R Z5134 u36 36) u84 84) u100 100),Z1105,Z1105⟩,⟨Z2030,Z5615,Z2030,Z2030⟩,⟨(R u63 Z2827 63),Z6702,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4308,Z7823,(R Z515 u12 12)⟩,⟨(R Z1339 u94 94),Z5243,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,(R (R Z5705 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6897,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1608 30),Z5342,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2428,Z5982,Z2428,Z2428⟩,⟨Z3443,Z7117,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3739,Z7423,(R (R Z163 u12 12) u36 36)⟩,⟨Z943,Z5054,Z943,Z943⟩,⟨Z1925,(R (R Z5452 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2663,Z6414,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z362 71),Z4086,Z7621,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R Z5159 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u100 100),(R Z5641 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6762,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4476 u36 36) u100 100),Z7849,(R u76 Z577 76)⟩,⟨Z1386,Z5263,Z1386,Z1386⟩,⟨Z2274,(R Z5768 u114 114),Z2274,Z2274⟩,⟨(R (R Z3120 u92 92) u128 128),Z6928,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4944,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5359 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6050,Z2463,Z2463⟩,⟨Z3503,Z7172,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,Z7240,(R u65 Z22 65)⟩,⟨(R u76 Z802 76),Z4986,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1743,Z5382,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6142,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3805,Z7479,Z288⟩,⟨(R u28 Z984 28),(R Z5083 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1971,Z5489,Z1971,Z1971⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6530,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4206 u36 36) u100 100),Z7713,(R u65 Z424 65)⟩,⟨Z1228,Z5197,Z1228,Z1228⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5670 u36 36) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z2928 u128 128),Z6833,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z638,Z4584,Z638,Z638⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5289,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2336,Z5814,Z2336,Z2336⟩,⟨Z3337,Z6985,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7270,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,Z5400,Z1803,Z1803⟩,⟨Z2613,Z6226,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z310 7),Z3839,Z7543,(R u7 Z310 7)⟩,⟨(R Z1072 u87 87),(R Z5120 u84 84),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u7 Z1997 7),Z5598,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2769 u125 125),Z6654,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z4280,Z7793,(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5216 u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2216,(R (R Z5689 u36 36) u100 100),Z2216,Z2216⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,(R Z4908 u84 84),Z680,Z680⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5315 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2394 126),(R Z5858 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,Z7292,(R u65 Z71 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5036 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1902,(R Z5437 u114 114),Z1902,Z1902⟩,⟨Z2648,Z6358,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3884,Z7586,Z334⟩,⟨Z1114,(R Z5144 u84 84),Z1114,Z1114⟩,⟨(R Z2053 u36 36),Z5621,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2836 63),Z6715,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4324 u36 36) u100 100),Z7828,(R u76 Z520 76)⟩,⟨(R u28 Z1343 28),(R (R Z5248 u36 36) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2239,Z5730,Z2239,Z2239⟩,⟨(R u121 Z3046 121),Z6901,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4929,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5346 u114 114),Z1614,Z1614⟩,⟨Z2434,Z6002,Z2434,Z2434⟩,⟨Z3449,Z7126,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3759,Z7437,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z967 u84 84),(R (R (R Z5061 u36 36) u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5466,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2667,Z6430,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),Z4107,Z7630,(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5163 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R (R Z5653 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z6795,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4487 u36 36) u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1390 u92 92),Z5269,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2281 76),(R Z5774 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3205 126),Z6939,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z774,Z4948,Z774,Z774⟩,⟨(R u65 Z1689 65),Z5364,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6070,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3519,Z7197,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7206,(R u1 Z7 1)⟩,⟨(R u76 Z785 76),Z4957,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1700 65),Z5369,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,Z6090,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,Z7454,(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R (R Z5067 u84 84) u114 114),Z973,Z973⟩,⟨Z1955,Z5471,Z1955,Z1955⟩,⟨Z2675,Z6462,Z2675,Z2675⟩⟩,⟨⟨Z386,(R Z4132 u84 84),Z7641,Z386⟩,⟨Z1195,(R Z5176 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2115 121),(R (R Z5658 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2905,Z6811,Z2905,Z2905⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4501 u36 36) u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1396 28),Z5277,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2310,Z5783,Z2310,Z2310⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6951,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7247,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4992 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5387,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2544 121),Z6166,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z293,Z3823,Z7485,Z293⟩,⟨Z989,(R (R (R Z5090 u36 36) u84 84) u100 100),Z989,Z989⟩,⟨Z1976,Z5504,Z1976,Z1976⟩,⟨Z2735,Z6602,Z2735,Z2735⟩⟩,⟨⟨Z436,Z4248,Z7719,Z436⟩,⟨Z1235,(R Z5202 u114 114),Z1235,Z1235⟩,⟨Z2173,(R (R Z5676 u36 36) u100 100),Z2173,Z2173⟩,⟨(R u57 Z2945 57),Z6838,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z653,Z4634,Z653,Z653⟩,⟨(R u93 Z1490 93),Z5295,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2346 u125 125),Z5832,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z7018,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7275,(R u1 Z44 1)⟩,⟨Z875,Z5017,Z875,Z875⟩,⟨(R Z1815 u100 100),(R Z5406 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2632,Z6302,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z3860,Z7562,(R u7 Z317 7)⟩,⟨(R u30 Z1081 30),(R (R (R Z5127 u36 36) u84 84) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2016 71),Z5608,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2807 126),Z6674,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z483,Z4297,Z7812,Z483⟩,⟨(R u30 (R u28 Z1299 28) 30),(R (R Z5235 u36 36) u100 100),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨Z2224,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2224,Z2224⟩,⟨Z3018,Z6889,Z3018,Z3018⟩⟩,⟨⟨(R Z702 u94 94),(R Z4914 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1580 93),Z5320,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 Z2407 63),Z5954,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3422,Z7074,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,Z7376,(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R Z5042 u114 114),Z924,Z924⟩,⟨Z1914,(R (R Z5445 u36 36) u100 100),Z1914,Z1914⟩,⟨Z2656,Z6382,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),Z4057,Z7606,(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),(R Z5150 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,Z5629,Z2064,Z2064⟩,⟨Z2854,Z6726,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4422 u36 36) u100 100),Z7838,(R u76 Z529 76)⟩,⟨(R u28 Z1351 28),(R (R Z5253 u36 36) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2245,Z5758,Z2245,Z2245⟩,⟨(R u121 Z3060 121),Z6911,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4935,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5352 u36 36) u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2450 u127 127),Z6022,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3473,Z7157,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3551,Z7219,(R u1 Z15 1)⟩,⟨(R u76 Z795 76),(R (R Z4979 u36 36) u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1706,Z5374,Z1706,Z1706⟩,⟨Z2498,Z6106,Z2498,Z2498⟩⟩,⟨⟨Z247,Z3784,Z7463,Z247⟩,⟨Z977,(R (R (R Z5076 u36 36) u84 84) u100 100),Z977,Z977⟩,⟨Z1960,Z5476,Z1960,Z1960⟩,⟨Z2684,Z6486,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4144 u36 36) u84 84) u100 100),Z7687,(R u1 Z395 1)⟩,⟨Z1204,(R (R Z5181 u84 84) u114 114),Z1204,Z1204⟩,⟨(R u121 Z2123 121),(R (R Z5663 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2914,Z6815,Z2914,Z2914⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨(R u28 Z1403 28),Z5281,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5792,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z6967,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7261,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z5392,Z1779,Z1779⟩,⟨(R u121 Z2551 121),Z6182,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,Z3827,Z7492,Z297⟩,⟨(R Z1044 u29 29),(R Z5099 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1986 7),(R (R Z5590 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6618,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z460,Z4263,Z7728,Z460⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5206,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2188,(R (R (R Z5681 u36 36) u100 100) u114 114),Z2188,Z2188⟩,⟨(R u121 Z2952 121),Z6867,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4659,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5301 u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z5841 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,Z7028,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,Z7283,(R u65 Z64 65)⟩,⟨Z884,(R Z5023 u114 114),Z884,Z884⟩,⟨Z1879,Z5412,Z1879,Z1879⟩,⟨Z2640,Z6330,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),Z3866,Z7576,(R u71 Z322 71)⟩,⟨Z1088,(R (R (R Z5131 u36 36) u84 84) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z5612,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2821 u114 114),Z6690,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z493,Z4303,Z7818,Z493⟩,⟨Z1322,Z5240,Z1322,Z1322⟩,⟨Z2232,(R (R Z5700 u36 36) u100 100),Z2232,Z2232⟩,⟨(R u57 Z3022 57),Z6894,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4918 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5325,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u63 Z2415 63),Z5970,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3428,Z7093,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,Z7409,(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,Z5047,Z940,Z940⟩,⟨Z1922,(R (R Z5449 u36 36) u100 100),Z1922,Z1922⟩,⟨Z2660,Z6398,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4074 u36 36) u100 100),Z7615,(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z5636,Z2076,Z2076⟩,⟨(R Z2874 u87 87),Z6757,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4445 u114 114),Z7845,(R u76 Z573 76)⟩,⟨Z1381,Z5260,Z1381,Z1381⟩,⟨Z2269,Z5764,Z2269,Z2269⟩,⟨(R (R Z3092 u58 58) u64 64),Z6916,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4941,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5356 u36 36) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3498,Z7166,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3583,Z7227,(R u65 Z19 65)⟩,⟨Z799,Z4983,Z799,Z799⟩,⟨Z1732,Z5378,Z1732,Z1732⟩,⟨(R Z2505 u128 128),Z6126,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z272,Z3800,Z7469,Z272⟩,⟨(R u28 Z981 28),(R Z5080 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1965,(R Z5482 u114 114),Z1965,Z1965⟩,⟨Z2697,Z6510,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z4190,Z7708,(R u65 Z418 65)⟩,⟨Z1222,Z5193,Z1222,Z1222⟩,⟨Z2131,(R (R Z5667 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2923,Z6827,Z2923,Z2923⟩⟩,⟨⟨(R u93 Z628 93),Z4574,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u28 Z1412 28),(R Z5286 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2330,(R Z5805 u114 114),Z2330,Z2330⟩,⟨Z3326,Z6980,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7266,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R Z5000 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),(R Z5397 u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6206,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3833,Z7510,(R u7 Z305 7)⟩,⟨(R u93 Z1054 93),(R Z5117 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1993 7),(R (R Z5594 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,Z6638,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z470 76),Z4273,Z7777,(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R Z5685 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u121 Z2957 121),Z6879,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4715,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5308,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2390 126),Z5848,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z7033,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,Z7287,(R u65 Z68 65)⟩,⟨Z907,Z5032,Z907,Z907⟩,⟨Z1897,Z5433,Z1897,Z1897⟩,⟨Z2645,Z6346,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z329 71),Z3881,Z7583,(R u71 Z329 71)⟩,⟨Z1106,(R (R (R Z5135 u36 36) u84 84) u100 100),Z1106,Z1106⟩,⟨Z2044,Z5617,Z2044,Z2044⟩,⟨Z2829,Z6706,Z2829,Z2829⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4321 u36 36) u100 100),Z7824,(R Z517 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5244,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2236,Z5715,Z2236,Z2236⟩,⟨(R u57 Z3032 57),Z6898,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4925 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u30 Z1609 30),Z5343,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2429,Z5986,Z2429,Z2429⟩,⟨Z3445,Z7119,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3750,Z7433,(R Z164 u36 36)⟩,⟨Z958,(R Z5057 u84 84),Z958,Z958⟩,⟨Z1928,Z5462,Z1928,Z1928⟩,⟨Z2664,Z6418,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z363 71),Z4094,Z7625,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5160 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),Z5645,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,Z6780,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4478 u36 36) u100 100),Z7851,(R u76 Z579 76)⟩,⟨Z1387,Z5264,Z1387,Z1387⟩,⟨(R u76 Z2275 76),Z5770,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3121 u92 92),Z6929,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z754,Z4945,Z754,Z754⟩,⟨(R u1 Z1672 1),(R (R Z5360 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6054,Z2472,Z2472⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,Z7241,(R u65 Z23 65)⟩,⟨(R u76 Z803 76),Z4987,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1756,Z5383,Z1756,Z1756⟩,⟨(R u57 Z2515 57),Z6146,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z289,Z3806,Z7480,Z289⟩,⟨(R u28 Z985 28),(R Z5084 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1972,Z5490,Z1972,Z1972⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z6582,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4208 u36 36) u100 100),Z7714,(R u65 Z427 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5198,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5672 u36 36) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2929 u128 128),Z6834,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4590,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5290,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2339,Z5819,Z2339,Z2339⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7271,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5401,Z1805,Z1805⟩,⟨Z2619,Z6230,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z312 7),Z3840,Z7545,(R u7 Z312 7)⟩,⟨Z1076,(R (R Z5121 u84 84) u114 114),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5600,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2770 u125 125),Z6658,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4286,Z7794,(R u76 Z479 76)⟩,⟨Z1288,Z5217,Z1288,Z1288⟩,⟨Z2217,(R (R Z5690 u36 36) u100 100),Z2217,Z2217⟩,⟨(R (R u121 Z2964 121) u125 125),Z6885,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z682,(R (R (R Z4909 u36 36) u84 84) u100 100),Z682,Z682⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨Z2396,(R Z5860 u114 114),Z2396,Z2396⟩,⟨Z3390,Z7052,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z7300,Z88⟩,⟨(R (R Z914 u84 84) u114 114),Z5037,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1903,Z5439,Z1903,Z1903⟩,⟨Z2649,Z6366,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z335 7),Z3885,Z7587,(R u7 Z335 7)⟩,⟨Z1115,(R Z5145 u84 84),Z1115,Z1115⟩,⟨Z2054,Z5623,Z2054,Z2054⟩,⟨Z2838,Z6718,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z522 76),Z4330,Z7829,(R u76 Z522 76)⟩,⟨(R u28 Z1344 28),(R (R Z5249 u36 36) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2240,Z5748,Z2240,Z2240⟩,⟨(R u121 Z3047 121),Z6902,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4931 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z5347,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2438,Z6006,Z2438,Z2438⟩,⟨Z3469,Z7127,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,Z7440,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5062 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5467 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2668,Z6438,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),Z4110,Z7632,(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z5167 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R (R Z5654 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2897,Z6804,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4488 u36 36) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1391 u92 92),(R Z5271 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u76 Z2284 76),(R Z5776 u114 114),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3207 126),Z6942,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4949,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),Z5365,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6074,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3521,Z7198,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42970 ok42970)
