import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s14390 : Store4 := (node (node (node (node (node (lf 286739) (lf 864796144299262110) (lf 9445854497302812360920) (lf 1130494776001740822)) (node (lf 14027202705) (lf 1495245659191197764) (lf 3244337) (lf 138002669437008)) (node (lf 4228112411) (lf 14564368585) (lf 125354795368476) (lf 4228112411)) (node (lf 8707709976289488437388) (lf 55531981545509) (lf 8412724209487914467392) (lf 8707709976289488437388))) (node (node (lf 4630683653) (lf 13624713411) (lf 1941693) (lf 1130507970409906202)) (node (lf 117108525670547) (lf 16040845519) (lf 3457357) (lf 1130534362313244752)) (node (lf 1335331) (lf 9224362949183415074970) (lf 105564659515436) (lf 1335331)) (node (lf 11745452199) (lf 1908841) (lf 126458065109076) (lf 11745452199))) (node (node (lf 109960827576452) (lf 1026937276495052932) (lf 3260675) (lf 1130494776941264932)) (node (lf 118759605059720) (lf 14295916739) (lf 3457381) (lf 118759605059720)) (node (lf 10773348923200854310916) (lf 15101304989) (lf 1785946) (lf 10773348923200854310916)) (node (lf 2523172) (lf 15906668716) (lf 1130496974085505032) (lf 2523172))) (node (node (lf 1695919) (lf 128106595131529) (lf 3277077) (lf 1130534359494672422)) (node (lf 1286173) (lf 5973368855) (lf 3187075) (lf 1286173)) (node (lf 102266125508770) (lf 53332287299617) (lf 8043645209526441345082) (lf 102266125508770)) (node (lf 12953559227) (lf 2023603) (lf 1130500272888872972) (lf 12953559227)))) (node (node (node (lf 1597573) (lf 35738356162593) (lf 9445854496202495295672) (lf 1130511268676403222)) (node (lf 5570207763) (lf 5436465227) (lf 3424565) (lf 1130511271360757822)) (node (lf 10671579287) (lf 16711885001) (lf 8412553052910864777244) (lf 10671579287)) (node (lf 4228259887) (lf 1603336999258325028) (lf 8412670170690432434248) (lf 4228259887))) (node (node (lf 11074084997) (lf 5704851525) (lf 25636487262) (lf 1130525562596212762)) (node (lf 1237015) (lf 123159329751240) (lf 3359063) (lf 909831590682116158)) (node (lf 2886000675) (lf 761947) (lf 1409068) (lf 2886000675)) (node (lf 16040452263) (lf 136904835916005) (lf 126458467762266) (lf 16040452263))) (node (node (lf 95118293082253) (lf 15436726472) (lf 3383707) (lf 1130507971080994852)) (node (lf 50031738724379) (lf 51132995625029) (lf 3285391) (lf 50031738724379)) (node (lf 125355399856260) (lf 6510338139) (lf 1884262) (lf 125355399856260)) (node (lf 20804255782) (lf 909391) (lf 1130514566271811592) (lf 20804255782))) (node (node (lf 5435957261) (lf 647243) (lf 3178785) (lf 1130514568553513002)) (node (lf 18143888187405) (lf 6510288981) (lf 3416479) (lf 18143888187405)) (node (lf 26941055131661) (lf 1153045214564942040) (lf 8265123232001670463546) (lf 26941055131661)) (node (lf 12953559197) (lf 1859763) (lf 1130525561656688652) (lf 12953559197)))) (node (node (node (lf 106663500726404) (lf 9445602264933595545776) (lf 2105595) (lf 1130525562327777302)) (node (lf 10403094675) (lf 14027448523) (lf 3359031) (lf 1130525565012131902)) (node (lf 14966579351) (lf 50033349713947) (lf 8412670146501176623132) (lf 14966579351)) (node (lf 7449468971) (lf 9003056068993060733092) (lf 136352864600136) (lf 7449468971))) (node (node (lf 13221601413) (lf 125907571876035) (lf 17249018049) (lf 138000520839200)) (node (lf 12416376981) (lf 123159329702032) (lf 3473755) (lf 12416376981)) (node (lf 15235063971) (lf 6510321693) (lf 119859653066816) (lf 15235063971)) (node (lf 1369121227842879504) (lf 136355080093896) (lf 136354743648356) (lf 1369121227842879504))) (node (node (lf 94567664820356) (lf 48933166948361) (lf 3178765) (lf 1130496976098770982)) (node (lf 10404369013426501148690) (lf 51132995510293) (lf 3424627) (lf 10404369013426501148690)) (node (lf 126455515504802) (lf 6376087631) (lf 8265096202707324796972) (lf 126455515504802)) (node (lf 1531963) (lf 16040706222) (lf 1130534357481406472) (lf 1531963))) (node (node (lf 3288604689) (lf 13826089154) (lf 3260709) (lf 1130507971886301232)) (node (lf 990895282651873428) (lf 8120967257) (lf 3539325) (lf 990895282651873428)) (node (lf 97318390292645) (lf 6913040483) (lf 8265042170506912530496) (lf 97318390292645)) (node (lf 4362592315) (lf 2007269) (lf 1130494775867523092) (lf 4362592315)))) (node (node (node (lf 2483101701) (lf 1597507) (lf 2105581) (lf 1130494776270176282)) (node (lf 1220629) (lf 1695947) (lf 3391803) (lf 1130522267282505802)) (node (lf 53330676293649) (lf 122610245066907) (lf 8412724189696705167388) (lf 53330676293649)) (node (lf 11879702699) (lf 61029942616103) (lf 8412724220483030745172) (lf 11879702699))) (node (node (lf 145136608681988) (lf 125907571875973) (lf 3187075) (lf 138002668584992)) (node (lf 14564139145) (lf 745555) (lf 3490145) (lf 14564139145)) (node (lf 1351717) (lf 15101305051) (lf 119860995244116) (lf 1351717)) (node (lf 97318457409680) (lf 6644391979) (lf 1130488177992351752) (lf 97318457409680))) (node (node (lf 1433745) (lf 15638012041) (lf 3211535) (lf 1130511269750145062)) (node (lf 981871590655615122) (lf 9003002018649834406036) (lf 3408249) (lf 981871590655615122)) (node (lf 10994520702001000833058) (lf 122610177917086) (lf 8486511174787770613804) (lf 10994520702001000833058)) (node (lf 9224227824150620029098) (lf 2056437) (lf 137998104789004) (lf 9224227824150620029098))) (node (node (lf 11879456909) (lf 5436432453) (lf 3195179) (lf 1130525564072607792)) (node (lf 1302559) (lf 66526963769417) (lf 3441023) (lf 1302559)) (node (lf 130304007577741) (lf 15504023779) (lf 116561118134336) (lf 130304007577741)) (node (lf 4228341807) (lf 206716307046488) (lf 1130525562193559572) (lf 4228341807))))) (node (node (node (node (lf 1161964990027153412) (lf 105565935485086) (lf 9445854497302812360888) (lf 1130496975025029142)) (node (lf 1204243) (lf 1495245658788495372) (lf 3260721) (lf 138003206307928)) (node (lf 6375596059) (lf 16711885013) (lf 1277980) (lf 6375596059)) (node (lf 1433647) (lf 57731139018789) (lf 123158187999296) (lf 1433647))) (node (node (lf 4630814725) (lf 14161584323) (lf 1810621) (lf 1130511268944838682)) (node (lf 14295474325) (lf 1712209) (lf 3490125) (lf 1130534363252768862)) (node (lf 2617548835) (lf 1810525) (lf 116559775957036) (lf 2617548835)) (node (lf 12819226795) (lf 66527500755045) (lf 136353669906516) (lf 12819226795))) (node (node (lf 1155085) (lf 15503843529) (lf 3285391) (lf 1130496975964553252)) (node (lf 118759605043336) (lf 14295916691) (lf 3391851) (lf 118759605043336)) (node (lf 125905692565667) (lf 14832803997) (lf 125359358771296) (lf 125905692565667)) (node (lf 2523156) (lf 1957999) (lf 1130500272620437512) (lf 2523156))) (node (node (lf 113261375897744) (lf 128107132035209) (lf 3162395) (lf 1130500274902138922)) (node (lf 18143888236565) (lf 6376071191) (lf 3219847) (lf 18143888236565)) (node (lf 102266259726498) (lf 12986944728738600517712) (lf 105565599039546) (lf 102266259726498)) (node (lf 12685107373) (lf 2056419) (lf 138001058463756) (lf 12685107373)))) (node (node (node (lf 1335443) (lf 175926223028272) (lf 2056411) (lf 1130514567211335702)) (node (lf 1812127763) (lf 6375989323) (lf 3473717) (lf 1130514569895690302)) (node (lf 12819095707) (lf 1794139) (lf 8043645193033766928412) (lf 12819095707)) (node (lf 7449485359) (lf 1603338648727093284) (lf 116561655005256) (lf 7449485359))) (node (node (lf 13221568645) (lf 6778593349) (lf 25636487230) (lf 1130534358689366042)) (node (lf 253975) (lf 114912791167120) (lf 3408215) (lf 999903583229689918)) (node (lf 11208532131) (lf 6241869853) (lf 116560715481146) (lf 11208532131)) (node (lf 16040583343) (lf 128108608659657) (lf 136354072559706) (lf 16040583343))) (node (node (lf 95118293049477) (lf 15436726466) (lf 3178761) (lf 1130514568150859812)) (node (lf 10404224882845128286226) (lf 51133264076869) (lf 3482023) (lf 10404224882845128286226)) (node (lf 1368103) (lf 794719) (lf 2031736) (lf 1368103)) (node (lf 20804255766) (lf 909359) (lf 1130517864806744072) (lf 20804255766))) (node (node (lf 2214731785) (lf 6107521091) (lf 3211553) (lf 1130517867088445482)) (node (lf 86322065875085) (lf 5973385289) (lf 3441021) (lf 86322065875085)) (node (lf 24741897609229) (lf 1153045214564942032) (lf 123157785346106) (lf 24741897609229)) (node (lf 12684992669) (lf 1728691) (lf 1130534357749841932) (lf 12684992669)))) (node (node (node (lf 1089541) (lf 1153027620231151800) (lf 2056429) (lf 1130534358420930582)) (node (lf 10403111059) (lf 1712335) (lf 3408183) (lf 1130531062570352702)) (node (lf 14966841503) (lf 12765570287955625001034) (lf 116558702215196) (lf 14966841503)) (node (lf 4228243495) (lf 9003074083391570215076) (lf 8265123246295321624660) (lf 4228243495))) (node (node (lf 11074183301) (lf 125908377182403) (lf 17248821441) (lf 16845832224)) (node (lf 12416376969) (lf 1728595) (lf 3490139) (lf 12416376969)) (node (lf 11476983971) (lf 761941) (lf 125357211287616) (lf 11476983971)) (node (lf 1369129474381430800) (lf 7449894987) (lf 136354877866086) (lf 1369129474381430800))) (node (node (lf 647215) (lf 14027399365) (lf 3195149) (lf 1130500274633703462)) (node (lf 102815008792731) (lf 12544200349672429731908) (lf 3539315) (lf 102815008792731)) (node (lf 1400875) (lf 123160269373646) (lf 116559775957036) (lf 1400875)) (node (lf 34638576050203) (lf 131407076245678) (lf 1130484879725854732) (lf 34638576050203))) (node (node (lf 5436088337) (lf 14631420107) (lf 3211559) (lf 1130514568956166192)) (node (lf 990895282651873420) (lf 8120901705) (lf 3359103) (lf 990895282651873420)) (node (lf 97318390292621) (lf 827491) (lf 8412616123096857378880) (lf 97318390292621)) (node (lf 4362592303) (lf 2007253) (lf 1130496974890811412) (lf 4362592303)))) (node (node (node (lf 4630585349) (lf 5570601027) (lf 2105565) (lf 1130496975293464602)) (node (lf 5704491029) (lf 14966972619) (lf 3408193) (lf 1130525565817438282)) (node (lf 10625612834976808796176) (lf 9224371956933029675210) (lf 123155772080156) (lf 10625612834976808796176)) (node (lf 11879702695) (lf 61029808365607) (lf 123159530176596) (lf 11879702695))) (node (node (lf 1188989885118226436) (lf 125908377182341) (lf 3195139) (lf 138003205521440)) (node (lf 101165137297544) (lf 680003) (lf 3514795) (lf 101165137297544)) (node (lf 3020202019) (lf 14832853205) (lf 123159530176596) (lf 3020202019)) (node (lf 105564995960976) (lf 199018987405386) (lf 137997836353544) (lf 105564995960976))) (node (node (lf 1695889) (lf 128107132035269) (lf 3244303) (lf 1130514568285077542)) (node (lf 981886983952629915) (lf 9002984002601856041108) (lf 3424633) (lf 981886983952629915)) (node (lf 102815948431523) (lf 1843297) (lf 123156845821996) (lf 102815948431523)) (node (lf 9224227824150620029082) (lf 2056439) (lf 1130493675819008012) (lf 9224227824150620029082))) (node (node (lf 14026940557) (lf 6241787979) (lf 3244331) (lf 1130534360165761072)) (node (lf 2214846491) (lf 123709622493385) (lf 3539327) (lf 2214846491)) (node (lf 8707709976289488486564) (lf 15369789635) (lf 8265123235300205346880) (lf 8707709976289488486564)) (node (lf 516155) (lf 25233924200) (lf 1130534358286712852) (lf 516155))))) (node (node (node (node (lf 1204357) (lf 105015844126878) (lf 9445854497302812229816) (lf 1130500273559961622)) (node (lf 1543675923) (lf 1495245659191148556) (lf 3375413) (lf 138003608961118)) (node (lf 4228112407) (lf 15101272265) (lf 8043555121041219354652) (lf 4228112407)) (node (lf 3288719403) (lf 1603338648727339076) (lf 125357211287616) (lf 3288719403))) (node (node (lf 9463472261) (lf 1663171) (lf 9445858999802391134396) (lf 1130514567479771162)) (node (lf 14295408773) (lf 6510223433) (lf 3391829) (lf 855785093665898508)) (node (lf 2885984291) (lf 6510321755) (lf 119858310889516) (lf 2885984291)) (node (lf 16040452267) (lf 66527500755017) (lf 123159932829786) (lf 16040452267))) (node (node (lf 3020136461) (lf 13826064578) (lf 3318163) (lf 1130500274499485732)) (node (lf 1269787) (lf 14698569923) (lf 3457387) (lf 1269787)) (node (lf 94569074278532) (lf 1826911) (lf 1835104) (lf 94569074278532)) (node (lf 20669825044) (lf 909415) (lf 138001058430984) (lf 20669825044))) (node (node (lf 1140957193) (lf 1663051) (lf 3195163) (lf 138001058709546)) (node (lf 18143888236557) (lf 188022797303890) (lf 3375485) (lf 18143888236557)) (node (lf 1417261) (lf 123710025179345) (lf 8265096210403906191418) (lf 1417261)) (node (lf 12685107357) (lf 2056403) (lf 1130507969470382092) (lf 12685107357)))) (node (node (node (lf 1597587) (lf 175926223028256) (lf 2056379) (lf 1130517865746268182)) (node (lf 5570224147) (lf 7449731147) (lf 3506485) (lf 1130517868430622782)) (node (lf 14966579355) (lf 51133398212635) (lf 8265006121918684200988) (lf 14966579355)) (node (lf 3154468903) (lf 9003074085041039229124) (lf 119860189937736) (lf 3154468903))) (node (node (lf 10000375941) (lf 6778691653) (lf 25636356158) (lf 137999849668640)) (node (lf 10604437650) (lf 123159329751184) (lf 3359067) (lf 8191327260602071187536)) (node (lf 11476967587) (lf 6510321749) (lf 1523770) (lf 11476967587)) (node (lf 1450033) (lf 136904835915977) (lf 125359358771296) (lf 1450033))) (node (node (lf 774704907479523460) (lf 1646665) (lf 3211529) (lf 1130525563267301412)) (node (lf 10404368998033204142098) (lf 51133264076821) (lf 3359091) (lf 10404368998033204142098)) (node (lf 1324114368627269666) (lf 6510338079) (lf 7084387488397454164012) (lf 1324114368627269666)) (node (lf 16711688377) (lf 16040902862) (lf 1130525561388253192) (lf 16711688377))) (node (node (lf 3288473609) (lf 745547) (lf 3244321) (lf 1130525563669954602)) (node (lf 846763051944411276) (lf 8120901717) (lf 3473789) (lf 846763051944411276)) (node (lf 26941055082509) (lf 1153045214564909264) (lf 125356808634426) (lf 26941055082509)) (node (lf 1564735) (lf 9224480056518695862450) (lf 1130488178797658132) (lf 1564735)))) (node (node (node (lf 872488965) (lf 1153027620231151792) (lf 2056413) (lf 137999044313114)) (node (lf 14161207443) (lf 14966989007) (lf 3424567) (lf 1130534361105285182)) (node (lf 999903581552459926) (lf 12765570287955625000986) (lf 8412697168098940895260) (lf 999903581552459926)) (node (lf 7449468967) (lf 9003074085041038983332) (lf 8412697198885266473044) (lf 7449468967))) (node (node (lf 13221666949) (lf 125908377215173) (lf 141303889002688) (lf 138001460477984)) (node (lf 12416360585) (lf 696403) (lf 3318163) (lf 12416360585)) (node (lf 12013854883) (lf 6241820701) (lf 1572928) (lf 12013854883)) (node (lf 106114751766673) (lf 7449894955) (lf 1130480481410842632) (lf 106114751766673))) (node (node (lf 1216014783430770704) (lf 14564335817) (lf 3260685) (lf 138001058676774)) (node (lf 120409073885339) (lf 12544200349672429731860) (lf 3252619) (lf 120409073885339)) (node (lf 3959791659) (lf 123160269373598) (lf 8265123224305089069100) (lf 3959791659)) (node (lf 172627486793770) (lf 811091) (lf 1130485979237498892) (lf 172627486793770))) (node (node (lf 5436219409) (lf 14631395522) (lf 3227943) (lf 1130517867491098672)) (node (lf 8117414155484147122316) (lf 53332287332425) (lf 3383707) (lf 8117414155484147122316)) (node (lf 95119232770189) (lf 843875) (lf 8265096213702441074752) (lf 95119232770189)) (node (lf 4362592287) (lf 16712130791) (lf 1130507970007253012) (lf 4362592287)))) (node (node (node (lf 2483134469) (lf 6644392003) (lf 2105533) (lf 1130500273828397082)) (node (lf 10182981046450943836164) (lf 1827023) (lf 3522881) (lf 1130534361910591562)) (node (lf 10625756950164884652048) (lf 9224371956933029675162) (lf 125354795368476) (lf 10625756950164884652048)) (node (lf 12819243183) (lf 16040911015) (lf 9150593983432754987092) (lf 12819243183))) (node (node (lf 1188989885118226436) (lf 954873085387358340) (lf 3219847) (lf 138003608223776)) (node (lf 118757323341960) (lf 679955) (lf 3391845) (lf 118757323341960)) (node (lf 6778298403) (lf 14832853149) (lf 125358553464916) (lf 6778298403)) (node (lf 12550824099) (lf 199018181902378) (lf 1130493675550572552) (lf 12550824099))) (node (node (lf 1433759) (lf 114912455598217) (lf 3260687) (lf 1130517866820010022)) (node (lf 981886983818403986) (lf 9003002017000365523092) (lf 3449251) (lf 981886983818403986)) (node (lf 95669055742114) (lf 53332690018337) (lf 125355869110316) (lf 95669055742114)) (node (lf 9224227824150619963546) (lf 2023651) (lf 1130494775330652172) (lf 9224227824150619963546))) (node (node (lf 11879456905) (lf 5436432397) (lf 3522861) (lf 138001461477438)) (node (lf 2214846487) (lf 15101272277) (lf 94568469331996) (lf 2214846487)) (node (lf 8707709976289488486540) (lf 15369789603) (lf 8412697187890150195264) (lf 8707709976289488486540)) (node (lf 105565935583406) (lf 25233924184) (lf 1130488178931875862) (lf 105565935583406))))) (node (node (node (node (lf 1335429) (lf 1581121) (lf 9187586568371679461560) (lf 1130507970141470742)) (node (lf 1812111379) (lf 1695823) (lf 3391797) (lf 138004682702958)) (node (lf 6375858207) (lf 16711950553) (lf 8043618171436002656284) (lf 6375858207)) (node (lf 3288719399) (lf 1603338648727339044) (lf 126456722931776) (lf 3288719399))) (node (node (lf 10000343173) (lf 1613893) (lf 7449862207) (lf 1130517866014703642)) (node (lf 954848892909928580) (lf 123709085573321) (lf 3490133) (lf 882809992917844030)) (node (lf 6644080675) (lf 6241869909) (lf 123156845821996) (lf 6644080675)) (node (lf 12819226791) (lf 66527500738633) (lf 125358956118106) (lf 12819226791))) (node (node (lf 9887652997286160605188) (lf 126457663258818) (lf 3449251) (lf 138001058660388)) (node (lf 50029725442067) (lf 1744981) (lf 3539307) (lf 50029725442067)) (node (lf 1026915284114751620) (lf 6510338139) (lf 1867876) (lf 1026915284114751620)) (node (lf 4228177943) (lf 7449927759) (lf 1130507969201946632) (lf 4228177943))) (node (node (lf 2214731789) (lf 6107553867) (lf 3277083) (lf 1130507971483648042)) (node (lf 15944730714125) (lf 1777753) (lf 3391869) (lf 15944730714125)) (node (lf 26941055131685) (lf 1013431976714764496) (lf 116560715481146) (lf 26941055131685)) (node (lf 12953559213) (lf 1859795) (lf 1130514566540247052) (lf 12953559213)))) (node (node (node (lf 1597603) (lf 106115691389105) (lf 3113052) (lf 1130522263792844822)) (node (lf 10134659219) (lf 7449862223) (lf 3522869) (lf 1130522266477199422)) (node (lf 12819095703) (lf 52232909840411) (lf 105563585773596) (lf 12819095703)) (node (lf 4228243499) (lf 9003074085041039229092) (lf 126457259802696) (lf 4228243499))) (node (node (lf 11074117765) (lf 117111478853827) (lf 17249018081) (lf 138000118136864)) (node (lf 10134659209) (lf 1008921229322158224) (lf 3391835) (lf 10134659209)) (node (lf 12013838499) (lf 794717) (lf 116561118134336) (lf 12013838499)) (node (lf 11215908654132681342992) (lf 136904835899593) (lf 136354475212896) (lf 11215908654132681342992))) (node (node (lf 85771571798148) (lf 44535120437257) (lf 3227913) (lf 1130534359360454692)) (node (lf 10404369013426501156891) (lf 48933972254741) (lf 3391859) (lf 10404369013426501156891)) (node (lf 11678310562) (lf 778331) (lf 8043618180232095678508) (lf 11678310562)) (node (lf 16644571321) (lf 16040902830) (lf 1130531058946473992) (lf 16644571321))) (node (node (lf 5435957257) (lf 6107553867) (lf 3277089) (lf 1130534359763107882)) (node (lf 990878240020267148) (lf 6510288969) (lf 3506557) (lf 990878240020267148)) (node (lf 1351104630041640972) (lf 1153045214430691536) (lf 7822320312737077985344) (lf 1351104630041640972)) (node (lf 4362592315) (lf 2040053) (lf 137998641659924) (lf 4362592315)))) (node (node (node (lf 1409359877) (lf 1153027620096901296) (lf 2056381) (lf 1130493676758532122)) (node (lf 14161240211) (lf 16040730831) (lf 3359035) (lf 1130517869235929162)) (node (lf 53330676293661) (lf 12765570287955624935450) (lf 119857237147676) (lf 53330676293661)) (node (lf 7449600047) (lf 1892455) (lf 119860995244116) (lf 7449600047))) (node (node (lf 13221798021) (lf 117111478853765) (lf 3162371) (lf 138002265882656)) (node (lf 14564139157) (lf 6107603027) (lf 3408225) (lf 14564139157)) (node (lf 8338730055520019054755) (lf 761885) (lf 1638472) (lf 8338730055520019054755)) (node (lf 864788446912544912) (lf 7449698347) (lf 1130485978969063432) (lf 864788446912544912))) (node (node (lf 1302673) (lf 14027399305) (lf 3162383) (lf 1130507971215212582)) (node (lf 837756402579759250) (lf 9003002018649834406084) (lf 3375481) (lf 837756402579759250)) (node (lf 3959808043) (lf 123160269275294) (lf 119858310889516) (lf 3959808043)) (node (lf 172627486793754) (lf 24831082578) (lf 1130488178260787212) (lf 172627486793754))) (node (node (lf 9731940489) (lf 119860593516738) (lf 3309863) (lf 1130522265537675312)) (node (lf 990895282651824268) (lf 66526963769429) (lf 3408255) (lf 990895282651824268)) (node (lf 97318390243469) (lf 811075) (lf 8412670166292385923136) (lf 97318390243469)) (node (lf 532543) (lf 2039929) (lf 1130514567077117972) (lf 532543)))) (node (node (node (lf 2483200005) (lf 1614019) (lf 1941725) (lf 138001058578458)) (node (lf 14295408787) (lf 1958095) (lf 3547567) (lf 1130525566220091472)) (node (lf 10625756967207516225552) (lf 9224371956933029609626) (lf 102266124582956) (lf 10625756967207516225552)) (node (lf 16040468655) (lf 9076870068535266394278) (lf 125358553464916) (lf 16040468655))) (node (node (lf 145140366835721) (lf 1026930679425286276) (lf 3227907) (lf 138004682096672)) (node (lf 118759605059732) (lf 14698586323) (lf 3424613) (lf 118759605059732)) (node (lf 6778363941) (lf 15101305045) (lf 1736788) (lf 6778363941)) (node (lf 12550824083) (lf 15906676909) (lf 1130494775062216712) (lf 12550824083))) (node (node (lf 1695903) (lf 128107668906181) (lf 3293455) (lf 1130525563401519142)) (node (lf 981886983952621714) (lf 9003002018649834291348) (lf 3539321) (lf 981886983952621714)) (node (lf 102266259734699) (lf 53332689952801) (lf 136350985551916) (lf 102266259734699)) (node (lf 9224218816401005428890) (lf 2023635) (lf 1130496974353940492) (lf 9224218816401005428890))) (node (node (lf 14026940553) (lf 5033730061) (lf 3178801) (lf 138002266783818)) (node (lf 4228128799) (lf 136903762026697) (lf 123155772080156) (lf 4228128799)) (node (lf 8707709974640019669132) (lf 1876069) (lf 119859653066816) (lf 8707709974640019669132)) (node (lf 105565935583390) (lf 136904835801273) (lf 137998775877654) (lf 105565935583390))))))
set_option maxRecDepth 524288 in
private def p14390 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3ae205840d01d51d5e205840d002a005c2f285f501d7024407580dc8eab07ec0eb4753852e0f423a8c4f509e610b23a2c61b076e18921aac3550b711bf615083d08bdf0a2c3a245ed83560f422e9c0910e3103a602b86fc81cf039c07485d301c6175a074c0e901ca17b2073c5ef0c2a039c2ec474f840a06ac3a6c05f07a11d2631b80fd0c151bbe07c862f01f603f430d87090c05176e1db863682d305a42ed85de88730094377418b88161b4c334416d8316015422b843908fe10343a4416982da05a4321474b89aa113a058c157031605ac20687470e9a1d2c08787090c3207f4316820701f602c42f880e30e3d1d36038862c8e9705ac30081570e8e062c206862d00e203f402a8457087211fc3a4c1fd040e06ca3a3c40b051a1d16369865a8e8701d402a449789ea125a3a0c07100da16ea2edc1670bb51cfe00b80388e0b1c140d846bd87ae103c35e84cc88931124216404d805e013239ec0af0e711cee14e872c8e73009402640af882e105405780f081eb105c20a8025004e03d239bc2910e651cd6094814c8e67102c139472d88160d62393c00b02c517860d181628403102c14686d30ce505ae0ab820102d514163698624834f0554296402980521b2a0b5c7270e22069c20b8415081a102c102814f00be03e4089810b001e04ac07982770e5a1ccc318861d0bc2191433186790ce60394187816b0a091cce39983b7031618dc2f386250d3601c4072828f0e391cce20b841501e6102c2ef86430c3618bc334866d02da039418785048e5b043c388872d0c0508060d386f304011cc620b8411081a085c0fe4587878a161a397c01900d61c0e01c80550e06112a100c201034e053a233c4c908cd1cb6007840b00be043c13b8717876e182a100c007082e104c0d3820102f61bd40284201881a1cb20abc417082610340ab82010d0e069c38b817b0e5b04cc0b1470f881a083c0fe425984b20102343c70f0d0d1cae0d182048d0f1a1c33d8717881a1c5c0fe4729833a1c6a343c2010cc2055c0b28417082606b40bd87290d0e01c431f472983461bd414386fb00c6044c3514687830e103439442018402055c0b2840d02ea05dc337867b030a1a1c07c81130d4618fc37d80710e531c1c386c20703f91a1e100868701c200bc37a804e8d0f18fc38d80610402055c0bb867b00e21c340ba866f030a103420581fd040e046c234843908ae015437d870a840317ac0ab87270c7e019c0ce87290cde1a1c1008113021e042c35186130c56039437d870d087a01540c6814f0cc108060ab8727033a1034100468782ae1c9c0ce840d0d0e080638b82008d0f17ac0ab863f00161c6431580e50e5219bc20b841302fe04ac330818d001e019c386840b00be044c08782770d46184c34e86fb01160c3c34347298bd6055c393863f00ce1c340ce8165081a102c0b881630c9e002c007801d0e3218ac072804708a210e423187290402017c089810f04ee1a8c309869d01160c3c066472982ae1c5c393c417082610340be818103461c8a392c1810e4704b40b14687819a015423284e308b1055e0ab86868e4310e4234811c887b022c21e471f8236015438184688887103420580da82af103422181570cf6083c1008057036d055e388866f02ae059c32781690bd600bc221863f0e3e038437a804c8e3f01c438681850e36044c087810b0d46184c31586fb0e3b022c02a843d88ae116421c843d08d2119408e834701991c6e20682048e33042c375444382ae1c44337840d00b2060c0ce867b02ce05a432785eb005e013407081fd040e18fc038870d023611bc221848303651c5e10786868e2b01cc350451f861e1c520abc40d02ae07f2261c4f709d2130a0abc687040e103428f87110cde055c20585250e1e083c31f867b00e21c1c143826f0e2b09cc34e444588ee0154222845e8e2710340fe4709881a102c3844711881a068c0af470f8c7e1c3607c840d081603ec07e862b0e12184a385c3590d451c2604980de8e0f06bc382c05508fe1c0e27084568e0303cc078802d00a11bfe07080e301ca17ec2f586fd805a013237dc40b05161be6369869c8def1bcc32746f5881a015c02c82048de704ac0a746f180560972377c0770081112627984490ddb139420746eb881a102c06f41ff853a0d620fec1ff00ba07f2372c6e5092d121e2748486825f04bc008449189ea1242374c11704191b9e27984f5090912260e18131881e04c424444d189a20f5a256c4f509591b9627a84d6888f111c24a81ca895313d425446e3881a076c0ee81bd02b91b8626e84888dbf07a421242b183420572154c2a900b60ac236ec3f1071a107c16b46db83ee072236cc2eb056a0b4a36bc1db0da204b436ac1a302b91b4e14c822504ed1026217840883bf10340f181de8da310340ef46cf83ce109225fc11101590fb620784bf02631374275412f825e04c41f646cd88621022203c3f5080d1b2e13180408d9301f402046c784c201021aac5c9061e17321a9c35500be0d4a157c293055d097603f825d00811b161498257048d1b0e149825704890abe12b82ae8d830ca413686bf8626103c25686bd89ea139235dc4d9097b13a425e46b989ea13ca06cc09701b11ade0d4814e8d6b0bc4359c2ed0b350b0e16082c300211ac60f781d48d5f0c941a382b9062515c617882f30ae1) (q (ReplayFast.packedGroup 6 0x5de017805f00ba1dc401787a30e2d02a601781110226181c0fb802f022218040d981130c0e064c2ff806b01f2017c02e840b035e05341cb817707a6181430986d30c160a3402a845709c2114405481f9876e180a0bbc0f90d12184c1e381768367017420681210252058c30141af822200bc2ff806b0c02044c303819301f211dc25a845f00aa017c02e83c90ee102a60a881110bfa17fc035805d081a057c0b98165073a1752017c0a9038e00ba0b3c40b051a1dca017c02f02ce18d20bbc19500da015422b84e108fe06ca0b3c02f02ce18f438980f900be0174319820f0c6201b43c58631051e05b20b3c1130c6900f6123824d007902c627484cf07ad02a6017862c807f102c20681fb0ac100be12880a9005e00fc3878654807f02a4128802f00be0174329873107a202c2017c17702ce00bc236846f09aa13242278475090601ac02f805d007e09340d78645031a1cd41cb8248835f01ac0c381b2805f03e4035811b01c2047c0b3811302a2015c0d780e5069617a4326802f009d06be1a5862882cf10340bb806b02a203e402e8175089e13542368481023e046c0fc861d030e06bc0b2816702be186a0fcc0e10226038c072834b0cf217a42fc8187035e05940744177822601ac0a880f900be1c3c30f8685011605dc3238019024605d4225844f09c2135421b846d0006047c10c82e306be1a0c3408255048905de0a8861f00d603e402f81710bc6199421e818d00aa0a2c399867e82eb006401c40a98152054408a825100d601740bb86190cae11542ee81f901c2038c2f880e902ea11ac32b8651031e059407c86530d1219843a387068d13017c320c05d07a105d60b2817302ea194c3208189003206bc01c874b090107e622a85dd02a21864128806b01f20174206811b06ca11bc0fc81d309921944241815f02e605940d7865288ab054430c825100d603e402e840d01ca046c1b2846f03a61324328845502be059400a804688d703e402f805d02e601343288641031e074c092836501c617c4074816502b20f4423c866109c61d1c3c84365811611ac065417782a201ac07c805f082e105420881c70c42093c045817701c203cc3c1811b042a11b426a843f089e0d94324c03b0006093410c824486cb015c02e80190f0219220bbc1c702ed0946206820703fa1cbc0e3878302ef05dc0a880a9022a102c1b2835306b609421b2c0570026005402785e484a30544310806b01f200ec22784d508da1ea408e424f80ba103409081290ed105de0548151022a102c126824f0d1a05dc34482510d1e0d941a947a980ae113607180e50bea11342f2417780be05da3c1c151081a07f40e380a9022a01ac07c805f081603843c1811d08da135422787a9049a0d4c127868d06ca1a3c12887aa849f093402f824f0f5705dc344478382a210340fe80a9022a102c3c147a980d600fa235c40b08ca138c23587a78f060472397c207081a07f40fb8656889b00b4027439d802a03940234185831e06143384151889a043408580f90816054432f86910c7a1e14336818f073a1934397878f88a61bde369869a88a7017c02e828d0f3e1a8a0f9c3b70d350546226810b01f20174205840d02a21e3c32b862d0bde03ac37b86510eb2058c0b2800b01ba03840f984e308a6011c2ee81730ca608240c4870683e71164235805503e6046a37bc44d00be01743d1865b076e0f4433040eb802a005c2ee80eb0be117be20585ee82a3017c02e8151051e0f4437d46f3832e19ba0a8c05d02a21bdc37987a588161b4c32546f782a21e1408580f900be0174205814f001e09dc31b868b0f4a19a20a8c785021603e40a883b70cce18bc0cb839d0c871cbc321439d80ba1bca0a8c7a702a20e7402e86f682a3017c02e815107a604ac32747a78f0a042c07c805f00ba1e7c34a863f0cde1e960c7872e8f47102c36947a180be01743cfc39d07a51e7614786fa8ee71b4c31b444d889a1dca3cdc3b70da61a2a3b9c7090216181c02e87728f3305cc2ea475788160a2c369860a889b042c02e840b081a071c3ab863500d600e4225844d09c2138c22b84530f32061c0c686710cce1d640b9816302ca1794005804701c203723ccc10b0c6a01ac086869101f2102c369868b0f2f0a2c02a475b8ce2071c3024723881a06743ad4645881a191439186628f2b1e543154171825a05c23cac1d30cdd05ce206817302bd1e4e0cf83d08f23116402a478f80d618b22f1c0e101ca01342f14171881a05c40b0476787c60f6c3b341b7864a0ae41a3831481b7105c20a840b081a066c0db805700f2036c375809101ed1e360cc81628f0b10343c2478b87a218fa24cc4e909311e2620a840b08220d4c1ac82a706dd1e1e1498177843e0912026c07902ee01323c2c1330342058a3c1c35b06a51dce38487728f0305dc0dc477f8336053a3bec3fb0ef7103c26c84e909cd1de6002802501ee03723bbc417082202d41094775833e1d4a3b9c05f021a1844213877187a2184a3b7c1cd04251db60cd86f2828b102c20680df01b6105c20a800b000a02440a2817701ed12be27484ae89b7137426d476b8c421c2430344a589d212923b4c1630ccd1d9e1cf8765853e0f423b1c7350ec30e5c1e6475f8e661a2a3aec68b051a1a523acc40d0eb11d6e08582048eb305840af800b00ba1baa384c1090e11) (ReplayFast.packedGroup 6 0x66c1e84197854206260d483d083070a843c94015802a000439d41738312064c329412185420d6200ac40b0da6060c00a806b0c7901be0cc8172802b01bc0c186a30d36005434880c700021034395401580de060c35180150f0a031a00ac06f03061a8c00a80c7876e19b200ac1830cbe01bc351828d0202065c02a830d0622005433c8197081a1c140b28161024206bc1cd86bc802b1164271843b08ae13842288183081a06640b9815f02c617a40b28121002a011c13580c70005060e3d1818283230a4404080628317055c34a4183861e01bc3ce81030d3a060c133868b033a06440c54267861e01bc0b5419180d618da0c5c16d0ce5060e0378001081a060c102845483070c3c0b5c4270d3901be20586d302d61a6c037818b0306067c0d481ab034a19e432f86910cda01b4094810104de0a5c0a8418b8ea601be0b5869b0d3e01bc144876500c2060c0d481ab034a197c348866d025204040a8417780021c6a0b5c76500c20c3c081840b04e606940d4819f0306018433486730cb601b409483cd072e0d440d741518ec206ba074c1ab0409014e1cb81ae809b0a5c017c1a507a10006000806b00de18e439b8637005e1e14317868900330edc31f4001805e017c02e840b00021b4c3cf828e8003006401780f900be0174205816b02260444074868900021b4c029815108ca138c22c804d00a9054606680cf0116074c303405380ba017c017811301d21e1407c818b00a60152000c68900020f24134845e800303840a8868900ba017c017816b022603a4088801901f2015c205805508b2138c232847900021b4c38b808b01a2074c0bb41518d12017402f802f02d6044c0748785031605420b5c02f0f0a099c344805d00be03a40ab819102d61c3c33242678d1200bc0b5847700321e1407c805504ce1c3c0ab836508161b4c1db867e86cb00bc3c2866484cf1164271847908ca03e42058267019e09240e9879b0d29099e07c805701c2092400081f3089a18d20f9c40b0da6109c0f940018c7e1a5437f81d302ca034400081588493199c3368167884e19ba08ac611061e182a071c6a3061e117a00cc02f01f2017c02e840b022a044c088801901d2038c0b386d30f3e01363ae81d3048e0d9402642478c260a3430541678f0a1e7c0c540e981d2063c0c8879f0d2903a63c286670f3e0862071c019022a044401780f900be0174205805508b2138c23286d30f3e014c07180cb01161c5c30940e3822a0064029845709c211a408980f90816074c3d3863480a7115c2708469022600bc3c28667049218ba00cc2470d120064026c1670c7d006601787850316014c06380c901c205ac02f80e301ca099c14687330bee179c02680e90c96059400c812502b211ec26a843f089e1922133c26708bd062e0c5828d0cdd091e08a8113005e1e14240824704a3086421e4247822a044c24080e102a20cac15c8247076a1af2123c45f07721af20a8c02f0f0a03e402a845709c211a40b586670c5e19bc128804d0c8504560a8802f0f0a03e4206844508ee11ac08a848102ae064402a845709c211a412383d3086e18f21e9c247005e1e14222815108d604542408157032211dc07c840b061e1b4c31b871d0c15091e0a8802f0f0a111423581150902055c2058247019203840a8802f0f0a05ac23b80f9088a11ac08a848102ae064402a845909c611e4205830f0da618dc07180e50bee179c02680e902ca0f4a240c7a1005d11de02f805d08160f443ce878e88d700bc3c28445021e102c344846b048e1a8a235c455061e109c22fc40b0df1115620586910da60c3c345444583160c3c336443d8cce064434a44378e1a046a1e9c159024a193c1db87a4878f18bc07185f2873b015c02e81b8851f00bc3c2815104ab1d14315424982a200bc3c2861b01f20922128c02f0f0a18bc0a8861b01f2177c07284270cda0926088860306ca07bc08d4219831e1bca0b5c02f0f0a05ac331805f00ba102c36986730f3e069e1db867a82d7017c02e83d102d618fc017816b0f0a18bc1db840b0ee505ae2088417005e017c02e83d102d608543c2840d0432069c2b1815503f6199a0d3c785081a08240d38666843300bc3c2805f00ba0f440b580a90822105c10a815101f2086420687070ac60f243ca86948433017c104869504320a343af421981f21c120cac20903a61532054c1850312199a017c05f00ba0f44017403d88160a2c282402f805e043c01e806580ca06540cb865680cb19840c98694807b0194017810f015203e402e840d007a198431f86950d461bec02a845709c2112c10c866f02c604b40ba864e8433054431580f90df6015422c84e308f2119402f80570816074c094815902ca1bfc28f80ce807b019405482190cbe00f4336840b048f0edc37b403d81f2017c02e840b081a058c0078121025a09dc326869b00320a3401e421980ca00bc0878219048e09240878427049d092614780f9021e06bc213839700be0174206866702c6003c125403d80aa06bc22b839709c2112c01e4247884e195a10cc02f021e017c20582730367109c0bbc3b70d15019602e806b00da0194037863f0c62176431c81730e6e176c317402f815200bc07c805d081a180430881b30eae05dc3018163001e1a243098195043206bc03680650f32181210cc05f072e092a0d7c4450299))) (q (ReplayFast.packedGroup 6 0xe643468069035d03a6081818901d1040e081865b032617c2081c189002601741f183db081a064c0f98163001e040c0d38176820707cc03781530326040c0e3865d04fa0d420f9c193031206c62f183b70bcd069e0c8839f0d89038e1db80e28327004c088818900ae017420b8411031e02cc10981ba80d70c3c213806a831f00042e884270b9906263448012830702e4083c36f06a502be335827d0bbd020e2f4827d0d3d00ee208841506d60004205840d06aa17342e585bb06be15a2009c001002601bc0cc803b0c4a16e42eb807d00c609f42ed403b820e1034009819902c6001c000803b0b8e062c03e80630e76063c22a843c8077041c20680130332058c003806f02a61cec0c1803b00fa02bc031818f010606240c2843c832301f40038258831f01f4121804083131a8413e82688077000401d85c883070204149806282a3020414740af881a004c0cc80af02c5041e009829f03320f42081c60d04fa1752057c00b015900ee00085cb04fa16d2009c0130076095439d8102807700ec3108183020d00ee0c181028027004c057803b01d217e40a883b70bc906161878115038e197a0bbc0010b7e071c2db403b802600ea0bac025008105b6188830d07661af2057c013053e067c057807d00c502be00085bf0b6e071c2e3403b8bc6199a009c0130a3e00ec05780e980da1a2a057c73b04aa07cc057403d84ae00f2057c1d30e76102c206863f01c601ac12b80af007a141c07285ea80d71a8c20a841106d601ac350408382d61a6a036c3b7031501ae205840d03a6109c2b4835f0c7d00ee00085c9002f0edc2e840138076186c0098016807b0094364401788160d6412440138c5e19a4337828d002e004c02a8073086d004e14e845909c6119400986668077067c00085c100fa006e14f8062802f005c0c7818d0cad005e0c98666802b0c3c3424013861e020a000c40b0da6004c000840b081a005c06f800b0bc2005c3848013003600540ab40398992118200ac0150dde0edc3a4401b82ee004a00bc0130002103439580130002103400d40158f46004c00b80150e46120a00ac06b002a185200bc017002600e41e481568073005c14385ed0025005e00b80130072068c0d580eb02da055a01cc40d00020814009401b81d2141200bc3cd00270054000840b081a004c31080df001a005c13a868a802f005400986210816103400080df0016005c32b87850cce0edc35b818a802f0054009876b002e03f431a40178322004c33880150c42102c206800101be02442fa84830e7e112c2708457030e0154143828b08f5004e20586d3007a004c3c285050e1214c401e80130f0a1414205840d0002037c048800d001606442418219003617dc00b803900aa0a1c3ce83590d3500e622b84e1089600e200dc03d00261e14282840b081a000406f8091001a002c0c884830432006c02a828705160a34385401b8f0a115c270844b00360edc2f98017007300ec126814f00c2091200dc45709c2112c39f85fa80270054000840b002607fc0834013832200f403280130e1217e401e80650322004c00d803904020a34137846a80731d64241870900a618140e386528037181c3014013802a000431585050c3a189414680130e76041a009c06d00aa115c270844b08fe01b42068013001605840b281b0802700540ba80390c2e004c00d812d0022087c311415183f2184a075c673034e198a029c1650e0900f614f8189053e061414f800108160d640c8829f007a120c0b9805301d6197c2f7870280a7064414f803d0e120004241840b081a037c1e881a5001a05cc2ee824b0be204a4029828b038e184201ec173002a0004205861906b20054017861b0252187403681070c5200f40a84185802a00042058359020d02a60c280a90cc50646205851f0322062c3cd8191096a066433341918a3e0004205819108ee1e140cd84cf04e6141223bc51f032200042058601099e0d640cc86030c0e109c23b46078e120edc2f146038e12179a300c015000218ac39d84270c5115361db866a899f105c20a840b081a133a282c01504a90646282860100c2147c3c2854d002a0004313862b03221d12300c0150a0a018428f80010816103430085db8526189a282c51f0002102c20686030a0a176a301c51f00c20004205840d0bb6180638480df0016058c36985fd8bc6179c1db85f98cb617c60e3860a8bcf184c2f2c1c70cc1178e32885dd838e180a2edc015081618ac36987450c4a01bc13e85d68a9b102c20680010a0914c6082861303f2182a0c9c1930ca1133e22180df0122133c031451f833e1d92282c0df00161dfa267c07901ed12d600a80010816103431086670e4e037a083c105020e18443848628890701b40358630890308242b0447b86b21a4201fc1f7007d11de20586f688d7105c20584110316085431f82090a610806100867a88bf0a1c0174177835605da227c417082207dc10a803e889b096c1554015802a102c2a04445853e062221ec40b078a16a221bc2930cd50a7614e866c82070404081869087a70d7c2d243cd80021ca21e3c19900c50ed61db8666873709ec35e43658062013a1a8c65100de1772068c5e500de199a041c0ad02020184206800b0106023c0b180d1019a074c1e3428f852a018a13bc40b04ed09ae1e2854884d319bc03785ea84cf) (q (ReplayFast.packedGroup 6 0x14e171869a803303840cd878504ce09440dd8207003201ac029871e802f006c3c280010b921704222801680330064317405380da01cc2a6400d801a0902026c40d0f1900ee00085c48037004c00d868b0002171c20b84150816103401d806f0332058c00580dd01ee02d433e403b818a1dac33383b70772062c3ba868d0cfa00042e380b90d1e0b841cd402984da00fa00dc013003601f420b841508161034014806f0332058c00580dd01ee1ddc0dd4029802600a401d403d804e105c20a840b081a1de201dc7090bf900a60cf80130036105c20a840b081a00a403781630016037407b8777016a00fc136867e8053004c01487090bf2006c01d807d004a01043ba819f0e120f3c3b38261007a071c32e82790cb100f630682790c1100ee00d807d033e105c209803a8053004c0a2805f0f25006e38481768027006c0098785088a095200dc01b0d16004c3c280288037104420b801b042a004c3c2840d007a19cc31b86690412045201ec0130036104420b8215007a0134032807503a6014c063803d03a6014c03f8785082e0f641f1841304ba0104131838d019e05ec02840cf82560522063c4170f0a104c0be807f07b20f8c12e804104c60e3406383b7082e104c0be840d0cf618fc0b48194818f04ac0a3407580fe104420b82150f0a198c337862f0412095c0ba862f082e105420580f3025a177a035c289051a1a82032c0130036104420b8215007a1e14026806b03a6014c0328075081602be02b805b06b101d63c28411082e0854032841508160104083840b060a0d4a035c40b0cc619bc317820902da15fa032c0af00d6074c33c863d0412033a029c40b081a009c01280f501ce09b4283404d888a004a01ec78500ea065c074401b8026000402685c9007a006c02680010b920194009404d809a006c009805300ca00f603e819b0f0a105c20981b90eda00f40bf406d8e2a18fa032c07d0336105c20a840b082206ec0c1821280a700042e880010f0a0192026c01b0026066c37e401b80261e1400d868b0053199c222806c8037004c3c2801b0d3619a40e9816b0d3618dc20a840b082210343ba836b0d2e0d7c1a785688037004c00d818f00fa066c3c2841708261db4014803d007705fc0dc40298052031c351402980d6059a00dc01303361e143ba801b00fa06ec20b876d00fa066c3c28415082606e40bf80250eee03c4027401b800217040e9803a8027006c00986210c3a105c20882150c2a082406886208037006c009868b0c6a03ec026875d005219c431a80710cae061c0c5840d076a038c029815e81c70174030872c80531a2c00085c70d220c3c07181010052062c1f183db073e10f2014c07f082e104c206826300520104003802503020582080c691031606cc33340e38d2218d420a840b08221a341b583d2809b195c02682a10c821cb2026c63501f61a4414580e3009a19c4038818700aa116c26a84750cce0a5c33881870ec5038e1e1868d085613cc27a84e504f6103a068c40d016707ec2b1408386220c3435e401b803602cc041865b02d61a6c08885f0810702cc02e8411082e004c10a801b081a020c08881b102be03440b2803f02e60404071820900e209bc38340e38eb6194a068c62d038e17fa041c411082e004c10a808301a1033e205840d01c61582059c013003605cc080840b019e19cc31b820900e205640b5869b06b20a1c05941598ce618dc1048411082e08542068669022b074c2b140cf8026045439d808281671034030815f02ca1c1a041c0130036033c0c78077004a02cc1f183db0106048612c839e819f104420b8215082a03cc067863f084e18f2067c40b0412048406785e9025b03940b6850a8243102c35185eb061e039428540838822105c10a841506d6020c31f863d061e10f2041c2090b0e102c35080830d4504562088417042a102c06781ff0cf1040e20b8413081a1c940af40e980021744032c3b70b81006e032840d034a057c0b2801302e6040400d86730c6e0824038845f0e0d006e0098065034a1d342098417034a10340af8163025a06040b281730202000422f801b0542018c03b81030b85006e2088417042a05cc08080e9020601dc00d4103800216ec3a082090e0d03a600084150816104420685c30c6219e403b830f00c60a5c1b5867506be15ec0f8856880cb1a2403240b384ae0102032c01300ca19a40e98673082e102c20882150c6e0824090840b081a15841a7869a80cb019414b840b06b2104420b8013042a01d4227830f030a02cc34240d18cf2033e187803e80eb0004205840d0b82170c2dd835503a61202032c0650ca2074c0098653082e102c208840d042a18b41048561061e048432f406985121d0a032c01300ca05cc20b840b08220854034812100ee040405781d3025201d422c84e308ca11e40ac81650e72034407080cf0196022c08a407580ea19d431c869f00e21e5a03ac28900aa01d4039863081a301dc39e40af882210541b5840b0cc618bc336866b0412020e187835f0af501a620884170026085420a840b01e6048420b841302fa10542058411081a0dac05781d301060c3c28385690ac2153c02281170bb1019600085c103a6102c090803a8027004c07c805d00020f8c1ed840d0206171c32b824f031201940c5875d01d2199c0688163001e06441cf86930d8a) (ReplayFast.packedGroup 6 0x7dc21542d986ea02c412142d7878a1682167c2b704710ac60f68200836b06d40c042ad873e0eb4122424389b20fea103c2f10311011619b8044840b0a541024199864a06620aec33f0485025e19d82ac808f0734023407b83ee10b2030c07b040d01660868096801301640288007001205740308270855f0354054c0a907d61b4202cc05900b60574007827082df04fc0b742ad81aa0a5a150c17301850a76116810884d30cfc05c4097812e09a214bc2bf01510a4e09982b0851f13f409f8500830f048c0c3414d88e60532073c12901cd0a2e0aa86b0840308041fd42118422070a00ac015000106be1bc80ce823304640d7427b83ca09ea144c2b505c90a1e1df842482cf059c0e0428583ee10b4105827d828e13ea13dc33d04f303540784187830e06ba09bc3e707d604da139c1e3019909be178851884d30c6406f4095812a02b2133c23b0066019a130c1070961097620681e10849096621986ce847f0b0411f425586e60e12115c22b074e0e120ddc421083e1c0201bc0cf00da00dc0dd4045808a03d4082828484730c941a48312846308c411c8010801b0014006420d83ee0832128c2fd0365093e15986bc809b10c4026404788620c0c023424d86ea1af2125c3330311092613686ae848f070c0a284df07f9090e17d805484830404245413182620702111c4d9090e070210fc373070d086622384f88423051410841b983720b4a108c4df07f508260188050840f058c0f5804e840b0d5c02b82ac84031d4426b416d8d760fea084c37307110086010816c8127042404980ac82f305e403c805082a3054410b40e5860e03920a8c15106dd07fe18381f986820da20f9c09101ad077602a81db87ce01b20ecc1a30405074e15f8054838f073402341bb844208f20dcc11b01f506ce19d82bf017106c611a806483530f9c067806d006e088c11e419d867a06720d3c4a5034b0d2c25b8362833f089c02a419d81aa02a20cdc2350db906661a48316832f13641fe419586fa0dec0084193857e01ba0c8c0a30171063e1768188816f02dc07841898ef60ff20c2c3730779060e1a080f682fb0db420d836680fb01f4015c02b0d8d05de0dc8061055505d61a1842482a30674089815082e7023c056417180fe1b2a0b6c2cf013905ae04e81698072000a0b3c0eb0909059603d804e82c701ec028416181fe051c106415f87fe0ec20acc40d0dad055e26e84d08293137424a40f989d203e2074c4d501d1051e24f849c828b127c247412d893e11f2090c4bb0971047e25d84b2823712ec25341158976128a083c4cb0989041626584a08203132c26040eb89ea03aa073c4e301cd03fe278840e81f713bc20740f989ce103a07ac4ed081d03be275840e81db134c1eb40eb899a0f5a001c441000503a621f800281cf10ec00140e587de1022071c3ef080d036e1f786cc81a301fc15740cf87e20e3a066c40d03b5031e1f7840081730fcc16c40a988160c7203ac40b063d01ce205832080df102c18d406d87e20e32035c3f1072901a61f8839080cf0fc41c9406587e60b7a031c3f305b501561f982d680a70fcc16e404d87de100a023c3ef080900fe20681dc807b10340ec401584ca0052000c0010b9100a600085c2803b00042de401b800216ea00cc0010b9d005e077842301d90056009872300261bd40ce840d040a017c00c871107a2013400380f9021e044c0b8806f02ca005c00d8157002a10f200bc001002e16da00ac013033a103410281130e1e005200dc3e307b6048200cc0130e1e0674206820500be19941db83d10d0d005600a861e802f00042dc85bb06aa16f42da808b003a03940338047019a114427084628027004c33f80170026104420b8211005219f2009c013018a000400d80190ed6171c05a80b90d1e01b400980c50ed618d400b86710d1600042e3803d01fa1e140548417082a0194221401980261c2400080190b92182c05a80b90d3200fc0868052807f1a64384860b0002172401e8417082a110c07b807700820b8c3c4869a8033005c00d87850152104420b8215002600fc05a80b90032015402e810d00d6018c31d82e30c79018e082806900e20824031406b8516114a031c40b081a018c06e80e10e3d01a633b82e30cf1018e005814e80ab004c00b8411082e08543c280a9007e006401e8415088603dc03b804100c6015431d82e30f1218f2031c28700c606a412b806a80ab004c22180e1002e1e140548019020a015403882090e3d0156009840b081a037c00580170f0a1adc0754019802e1e1405480130e1200642228246807f1c2400085c30e8216dc2dd8105041201a408685cd0516015422b84e108d2047c1a3803e80d30004205844301c2046c23784c908ba0154143828b06b2173200dc01700260314000801b0ed6171c3458671007a02d405c868f00d2110c036c10d05c61a42034c4150d1e18d432b81870002171c07e841700cb038407b80770082019412b868c80cb01c403483610e42115a00dc0130e1217e400b8411082e085401440198e1217fc30280ff00e2082402a845709c211a408f811b0c1e0d740708611021a110a00bc01b03361e1400984170822104c00b821301b61db40bf80790375005e00d877f001e005c361801300361dfc00586eb021a1c2400b8057017203e402f840d0816037400c860b0d32)))) (q (q (ReplayFast.packedGroup 6 0xbf4134407785fa0da2024c04903690026196800880a301dc02841bb86f608cc03641b983d2060a0a1c37d0286033a0d4c0a305fa0da400b80590171069e1a2836882330bb408c4041808202f20cfc0a304a1061611982c100a505be19783290ad1037e0f881d6801703cc07b800b0122174c01a801304420042007c27506f60884033400b801e002c20580df0e32017c13b801282cf0bf40324159873601ca0abc03102c502ce0fb80b281430d0c1618011014202e20a4c14909f104b61a180f6823f0bb4125411985e615ba066c0cd06b1044e04980bc82130dcc1154101827e088a06dc3a70a6d034e1948596819b07940698112806f10bc18381c6800f00dc08c832f040e001a041c0830311001e00380370211020e17380b900eb0264244403786e600dc08f8075010500de066803700ea1aca066c0db006e01d429d8189064e033206dc0db056604b401b40cd8b26155409f80cc80eb0e5403a8157023e14941b983430201055e03a815705e20624196853882af01d417880db056604b61b98196820304fc0b382b3027e070424581450202137c1c4819f07f901d603a832506e60c4203ac03700ea16ac08fc2bf01b500de03a80070b6201d42d780750abe047c196813f006d047e03a85a28233001c2d6410980ea16c2066c2d105960b3408440a987f21aec10f40838152156a03ac083000e16b40418075019a156a083c34f00f503361b980a98b4a04fc15c816680eb0cf41f7800700ea10c40ac407581aa079406d83eb019a1b440d1820301aa079406d83eb0da20a4c0a980cd03da0cf416283e707be020c02f8113023e03cc03a804304ca0614263812d02de0c6c2ac4083800e046404181a7008e0d2c0f280a9086206a2041c119034e0cbc02380ef06e607940ab8083020d055e1b981570b2d011e1a18046835311240f6876e834f046400383ef08620cf40acc3c104b9011e02383df02b104660038119065e16140d2c34b03ee112208cc3950231020e19286ed095a020c0db4119823215fc1a58557027e067603d86e70381056605183030171047e01782ac823303540f280db07d61b4408c8113023d046619e80d5063201d206dc33d01aa079414c819c81970cb42cf40a9865a0c942ca409784c20eea026c26d050100de1f6829c80130bd40d386d8800f025c0f280a9006e002406580d5009a016c003404d87c20132065c097019615140f286ed0952046417482b505c9016e18481cd01b501360e6804c801302a42a28097075e0ea402d81a9068a0cbc07c84f702b20ba400482a50642163a0acc3210b41016e04b80cb075e079408c805b0726163202dc2f500b504661c9859680b70a9407c81a4806f025c0f281bb02320cf406a81a900b600da08cc545012e06e41cb80cb072a03e427b849b0926155c2bf81190261001e1cc836d02b2001c007823d00d104ee118806c82330b6c03d86db041a04ec1e583c9069a04620ddc1e503760cf406a81a90226047c1f5839100e506ee05483a90373151404b80cb01f213dc0dc8541056e0d2436041b985ae0b6c2bc411f8da207640664037873206fc01b405b83ca044c0dd805b06ad02a604b811f03ca03541cc82f7076206e42d1400981f212dc06a833d03ca0d8c1a280f30152002403a41b9865a0ba415a80ef049a06e437085b3044e08a40e0859102720eac034420384061b8a1d8c2f70b5d0e6e14d827085ef025c17b86b507190bde04b83b106660b3e35a8188855f08a436c42398666166a0d4c0d5067a0abc03a4037806e06a403941bf873608e40de81bf0461047e17b85ab0766025c06580fb023e16bc13682ce8767025c06580fb023e09242ce42f78766025c06583b5076e0bdc0c443b7812e165a1dac097031e164a1d9c3b3012e032c0c743b3872a0ec2001c08700050ec604b859a81970ccc1d840038196119c00143b1865e0ca42c9439b87320564067439987d20df41b640bb887202ea1c8c29b06ad048607b80770179025e1a181e502420afc04b80d5053301cc14d811306ad0916110827082430a641228395046a0484177858c82430cbc07d8121046a0e441a5836287230a942c6429987320e4412285ab065e03fc37681450d720d2c19085a906f20ea414c8068873309141cac1e5072709b40834391848a0dae1978206863f0d0c051830100c90c3e05180f6853f0acc1c842458b4a09b419486ed095a0c3a11cc06d063e01aa0ccc39f053e0912089c05d02261b8a083c3250dda12b407a81070692066411c80c507aa0ef4224815306d50e4616f8052861f0ae418740e38612038a157c33d06320aba111c22307f50e3e18181b2871b0cbc0c44387827e149a1c2c13f02610db636886d501990dae0f6803e838b1aec1fc4109838a04221b3c3010171061e038818686ab0cbc1aa4361865e0cdc286435f866e13fa1aac3370a310c6e1e2831b098610aa0b6c16d04a90d4609f852086430f1421441978162065a120c2f10b31071612081c485cb0d2c172431f87d2056218ec22307f90b461fe84d9097a121c08482d103890abe19e81e5055d0c6e1ba83c507750c6600481e501aa03ca18bc2f70136091a0d6c1ad02f50a6609c81c0844b089414c827086230ae435e430f869e0c4a186c34f0891067e173819e85c301fc02042df8132070a0abc2b502ad0b760f681c885b7) (q (ReplayFast.packedGroup 6 0x2e20a800a811b0234118406f8652025a02fc06f04e2017c0f9809081070dcc0b682c901d501a62cf82650a39018e2bc855302aa159a02ac2fb008a0c7a026c24b0b3d0036006803386d61512006c033060a0fdc006834100d20c7c0518237008a04ec049809503ba04440be4045814610cc09486f1017900be0508202801b0034031803300d60cfc1d0802f0106151a017c33f05f607e40ed400d801a00cc017804d008a0b2a026c281005f0034017818e808b08d415f811d02ba0812017c033046a0e8407f8189028a0b9c02a81c0801b00cc059808f001a027c153802e801b003407f814501f6045404782a30066062424481c105ce02640d98045044e0e0c12e805c808b01141c2804d0aad0116022851c8167023c059832301060292059c2c5011e003429a82a301fe12240a2809903820a3c059812b035902ce019833f04ba020c1138045808a1572047c00d014e0a041c28528801b00cc047806307420efc0ed800d0866079c0c783230596102c07640a78b3e09dc28e408f80c601ac01982a7001a00be1fb8261067e0e84041802f068a01da041c50306e60cdc047402f8a3a0cdc224808303da07ec1f5802f045a15b2052c3370a39023e127808280d701ac036c2810311018e05c82f10a89017617885ac806b0bb42cf400d801a00cc1fb806904c20efc031402f87ce0f7c017822a801b00341fb81cf006600d402e81fd01660914112825d0d4e1aa40b2810e80bb0c041d0825700b900d6006803306020fdc0e783a1040a027c01a81fd016603fc35581470a6a08f43748544806b034402e400d80660ab41fb81cf07420c140068379077e029403686f10186023c060400d855a00cc18280a7001a00d43788134814f00cc156825700660c141fb81cf044a04d40b280a703fa02cc35386a9021f09fc35240a78742017606082a10126043c02e8689014e050a09ac3f7039e030a05cc09f0311004618080b90602071c00840a78266053c09a80a68287050c13941578666055a065c2ed048101ce065807282af0cdc2884033832a00cc29b412b8dda1ae403d81f706ba0582019c2f300660e8415b8379052e09d2019c2f30065028619585a680670b0403482b7058a0de419f83a105fa055c0c981bb035e00cc1ef80a102560662165c3370652145a162c503066e06220abc2fd0146055c14842c18a8a0be41c642b7874e151a101c3290a29055e210820302ae060a158c0070b06156c2b5815582aa09f2140c3330501063e0c7853e80ab04e402a42af868210cc36f406980d201ae176853e80d3092c29f405580d201ac1f38054855b14fc2a283170a05065629b83a50a9100ce002823b032a0e840dd83f100da0f9c1f183dd00650a7e11a831e84730cbc11c4063846a0c04031429b85e21592031c3a1037601b41f3837d00c506561d0806b019e08ec0ca42698672109205fc1e9061d02460db829b00dd01ce1998598804f02fc060802705c101be15f833b00de0244039405384d202e2019c03300a5015620f8054853b0bb42c441d783f61ae424b842d068a075c06281b6845704cc1cf415182a206a2097c2b30455016614f819680630d0c097819301460bf4148836f06d200c402c81dc84cf08ec133805285330264108429782720c72149c3450561085e21981e9042d07760788061002d036615f80d8818f0ebc11a82ff018e106420d81dc85230d0c032419b87ba0f7c17f819a850f0bc4176855081b7152c06d854683c7078c01e4281866e144a12ec2fb067e019211ec34b0a35018e0088062845f0d04140422d83c200f2101c41f03f310641b7414387c20fa41cf411d8602047209dc1cf017d02960a1813a813f0cbc1af406f80de01ca008c09f014a004208ec33b023901260f48048801710340054077886601da086c431021906a621981f88017105c005412f868206a2019c033025d06c618081b082e70afc1014117822e083204ac09502e602e20a8c433068207a40a8822c838f08bc02a419385fa0642094c34106dd04760e9823d032504361fa81c681db0fc41434077867e01da071c3ad01c5039e09480e681bb03f408e40d786e203b2037c0d701ba043403740f388660972016c0f3005a03c20b2c02d02c90a060f580f0845b10cc0f4821283bf0efc03341d582aa07520bac2ed056a08b419982d28217079420683f302e9029e0f1810a807300e42384035806a029a085c1df021600f213bc09b04ed09f61fe86e50d61076e11a81db02b90836106807a812f09b404b8312807f078401f417f866e03e203cc1c504a9013e0bf8079009d082e1588214835b0e1c2a1415383de1ac41058153035909de19a848884eb0efc0674051883e10840794025804a0142134c03500a907560fd81d4841b09f41064265866a03e2130c54b0a8e0e8c2a4425f86de02041b482950555094e060811105410916129878680af015c02f82aa817b10cc19f82fd06d202f405c8111012908f61488244831b10cc19f82fd06dd039e0c680e683431bc41b7415f885e0dba099c1330342053a0a6c25f02bd039e073814c84630aec074422b813209a210cc219085906de19d8296816f0cf406a81e5016d06461a18190819303240db42218136070a101c34301460d9a0ffc1ef039107c621781fe82870efc0a141d38676074a0ecc32901dd06fe19982ae836b) (ReplayFast.packedGroup 6 0x2f2007c001002214a40078013000e0e12009c3f701b60e1419983370a7e0154281400f8032006c00e8013068607a417380a30046003a009c38d0025007600c80730196062200dc01906aa03fc0a28207003500661fb80db0032015408f853c80330fdc06d8019067e0bec05284890132063405e86f100c900660ab80350311004600880010032040404b8526803706b40e04013835a0c72008c001003a004c1fd80110036136426b8227097a1df4017838b066e0a3a00ec3fb09b200740808523004b0ccc07c401d8a7a0ccc3be401b867e0bf414c806480230bf403b82930021004e17e80128033025c2a140158de202d40324011802601dc0c68295067e10cc0f0821504be02041ce83c7007e00f406c81bd0021004e0518151017a009405a81b8801f0d0c05f4001800200ca005c77d000f0cbc2a24001802a0fc41a0800105ce001c1df801704b201240d4809107c60a540ef844d04e9001e00a8001001a001c1fd877d0062084426c82cd0932018a003c01500020b9c00b81a901220a540668015001a005c0058007002e07a41a083fb033e0132000c015068200341f883f909ae124402783bf005a005c0078259009203cc1f1801303be09d40f68061031600ac00c81c90076000400e801b0396083c0a6828d01fa00a41cb8186805b00b4027c015006200341fc84db009e0164077404f801a0fe400a801703d2002c0038341009b136424c84870386026407880c50eaa01a43be4019868210cc15781a90122068414a82ab04b60062016c015067a102c1df83f104b2005a003c007068207a406a8051005a05e40b18217016e0242005c1e907e20abc02683e3001e019c009800b0dea082200ac01500d500e6281800d07f605fc26c4015801a0054010c09f0ef900560068015046a0bec0e98020802b0cfc00b843307e2015c0f383bf01da01341f283e3001e099c0ef80cf0026013c01c86f50266068c1b280150205015e00b805700ba063202bc2fd002e063403b82950556015c0e980ae80af003400b8433031a01dc14a82ab00fe02f402b834504660d6402f81e10415018e29181d50a5501362198062805f00bc02681d702ad01a61998566809f013c0bd4063881609a2030c1ab0e9d0176040817680b30ccc069404d866e1422025c0a30095008e07880250225005e00b802300d50106140877c80470034011801707f6136424381c301320b9c0d9802185961df200bc041001a0fec26c848703860264011802107ee013401880170efa0b34179858a809b0b9c00683fb09b2126402680070efa0ccc02c828705160a6a02cc3fb09b2121c0e180990446007c26b8491093206440d982b302de0b6405880df0d6207fc1bb808701cd013600682e70d6a0fec26c8499044604e41df84df028e07ac0a984870386026426b849103220a440d9823b012a05bc3be4023809a008c036404d809a008c00683fb09b2121c0e1809900b206241998063065209ec2cb405987ee0fec26c84870386026400b8060809b008c11c8188807310e403e81808047008400683fb09b2121c0e18099004600c412882cb0311008e05c80210082008c1b582b0804700341fd84d9090e070c04c837f058e0384011818907ee0efc01c816f086a042a01cc343030a02cc06a836b0ad5008e11183fb09b2121c0e1801f09ae124424c815503de037c13e81cb011604940a0803901390086006805900460fec26c848707ee00840e180cb0132013400b83fb00d21362026c2f30539008e02c8023001a0174053402381c201640068023009901860f5822f0306024c030405d87f613640bf8023815201e401183fb09b20dcc24381c3027a065c04182bb057a05aa02cc05900ba0224050800d07f6136424381c301320944017877c81430034010805881130fdc051801701410176006808905ce0034051834300ca089c0b6805c80b300341fd84d9090e0164056877d017602b402c8041033e00341fd84d70d72041c2d340bb83860264128802e815b016417e800d07f613642438373015901660068059017502ae0fa80ab039502ee0c4832f0b5901661fd84d9090e016403c40ad838604bc0cb408987f61364010817f04dd0106020800d015a0224020800d07f6136c26c80bb057e05fc0ec850a8177121c16f81b4815b0fec26c84870a1e08842bc4089808200341b0877c80c3073c05d40418112018408f852f0063010420e81e500610186030800d011202b41fb8017058e04641fc84d9094a0b1c0ba80c2815b0264006821080c30034044829907ee005c03080a185e614da030c29907ee005c03083f909b212f40504061809604640e2806080970d040f580f70096064c17e823f052101860608576802f0d04182813b012603c400b841d06d20dbc0888061000a02b2020c34101460bf40d880f10522024c11d812100810226044836b023e15d2061c577037e15ca060c1090add022600680c10ae2022412140c1871a160a059c2bf02b206da044c31f044e05cc25e84af04aa0a7c2c082490af900861fd84d9090e070c111817f003e0fec26c837302da04f40588089043605a4010409585860fac04a815b02960b740f140a18a660d4410f408387fa135c0418188812f0cbc3be40598efa0c8c02c40958586056c09b4059863a089c1c08058808b0bf40224091886604a2047c3af0335))) (q (ReplayFast.packedGroup 4 0xd2c1b880b109560a22007c535000a08e40d28544801314fc29b800500121512002c0050a6a00442a0800f0a060cac0fb830c801308a400440118672003c28180050a6a005429f82210136121400886b90a9601ec2178307034d005619c80050a6a094417e809903860044242854b0d7210bc0d3807a8023091c0e184850d72124403d81f705c6072a007c0050a6a07dc070835b002e152c0f88345033a01ec14280150432083427b812300e2121c06e81c308da021400f808d01d20ddc0584005800a006429f8341008a0042002c433003a073401b8307021a03941ef8549004214fc15a8005067215041a7826b001d0016072830702be0da4129826302e2009c00284be80430cfc0c6807700a605c4129401d8072152a00cc11f0a960ad400c850301360cd411081cd060e0434246814501ca152408d80d705aa151c175801c8033047c00c854a803b0ebc29b40038d7a03fc37684890d7e08740a284ad03820c54093801f0005006e0e680e2803307341838150802b07240a4842c8027000400b40118146059a007c37500dd003609f852880130a940044001801a000409c82228017023c0634001801a002c008800f0002004c02a804a80270fec26c80250a7d00460108433001e079c020833f00ee063417e8345040207b410980150532) (q (ReplayFast.packedGroup 3 0x2c0068535001e150419280e103a20ae41a3800301f2124c055400f83ca0d0c13c400d801a004c2a5400d8a060034002854506620024181810d036615242a082b90499003628180050a8a002429a8303036615041a3811680170024009854b00160e3c2a0400b800a151400480130a960d1c185800d0606002c29b82a9054a0d4c356400d85ce003c29b800b8026152c004800b0a8e06cc2a08005000e04c407a800d020a004428181eb052204b4113804304da0a0a008c005000e14b42a286ed095a0322007c00505de1512004c00504720024167854a8013001429f85450012003c02d801b075e15242a382b505d2) (ReplayFast.packedGroup 0 0x2800700ea000c004800d0002011c2a540018002000e00285450012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14390 : (runProg 5 (evenMask 217) (s14390,get4 s14390 0) p14390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s14390 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1603 u127 127),Z3118,Z6184⟩,⟨(R u71 Z370 71),(R (R u38 Z1945 38) u54 54),Z3547,(R Z6552 u28 28)⟩,⟨(R u7 Z719 7),(R u76 Z2283 76),(R (R Z4915 u20 20) u84 84),(R u7 Z719 7)⟩,⟨Z1128,Z2570,Z5632,Z1128⟩⟩,⟨⟨(R u1 Z44 1),(R u65 Z1692 65),(R u126 Z3208 126),Z6260⟩,⟨Z473,(R u71 Z2023 71),Z3675,Z6688⟩,⟨Z811,Z2346,(R (R Z5060 u20 20) u84 84),Z811⟩,⟨(R u71 Z1167 71),Z2666,(R (R Z5780 u56 56) u120 120),(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R Z1763 u102 102),Z3323,Z6352⟩,⟨(R (R u76 Z597 76) u80 80),(R u121 Z2117 121),Z3780,(R (R u76 Z597 76) u80 80)⟩,⟨(R Z887 u20 20),(R u126 Z2390 126),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),(R Z887 u20 20)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R Z2821 u102 102) u117 117) u120 120),Z5984,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z1860,Z3417,Z6448⟩,⟨Z652,(R u43 Z2193 43),Z3866,Z652⟩,⟨(R (R Z1074 u69 69) u117 117),Z2472,Z5513,(R (R Z1074 u69 69) u117 117)⟩,⟨(R u126 Z1530 126),(R u121 Z2957 121),Z6060,(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1614,Z3123,Z6204⟩,⟨(R u1 Z396 1),(R u7 Z1981 7),Z3566,Z6572⟩,⟨(R u71 Z742 71),(R u76 Z2288 76),Z4973,(R u71 Z742 71)⟩,⟨(R u7 Z1137 7),(R (R Z2585 u54 54) u58 58),Z5666,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z64 65),(R u38 Z1723 38),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6284⟩,⟨Z493,(R (R Z2077 u102 102) u120 120),Z3716,(R Z7735 u28 28)⟩,⟨(R u1 Z823 1),(R u62 (R u38 Z2356 38) 62),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),Z2694,(R (R Z5829 u56 56) u120 120),(R u71 Z1174 71)⟩⟩,⟨⟨Z287,(R (R u99 (R Z1816 u67 67) 99) u107 107),Z3341,Z6368⟩,⟨Z609,Z2141,Z3823,Z609⟩,⟨(R (R Z914 u84 84) u90 90),(R u63 Z2404 63),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u63 (R u53 Z2839 53) 63),Z6008,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z338 7),(R u53 (R u38 Z1874 38) 53),Z3469,Z6472⟩,⟨Z663,(R u43 Z2243 43),Z3875,Z663⟩,⟨Z1079,(R Z2503 u80 80),Z5559,Z1079⟩,⟨(R u126 Z1542 126),(R u121 Z2962 121),Z6092,(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1654,(R u126 Z3195 126),Z6224⟩,⟨(R u65 Z418 65),(R u71 Z2007 71),Z3572,Z6592⟩,⟨(R u71 Z749 71),Z2313,Z5015,(R u71 Z749 71)⟩,⟨(R u7 Z1145 7),Z2610,(R (R Z5705 u56 56) u120 120),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z68 65),Z1741,(R u126 Z3303 126),(R Z6308 u80 80)⟩,⟨(R u76 Z575 76),(R (R Z2082 u102 102) u120 120),Z3738,(R u76 Z575 76)⟩,⟨(R u65 Z847 65),(R u62 Z2364 62),(R (R Z5119 u20 20) u84 84),(R u65 Z847 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z2717 u84 84) u120 120),(R (R Z5860 u56 56) u120 120),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1833,Z3372,Z6404⟩,⟨(R Z625 u5 5),Z2154,Z3837,(R Z625 u5 5)⟩,⟨(R (R Z969 u67 67) u91 91),(R u63 Z2415 63),Z5270,(R (R Z969 u67 67) u91 91)⟩,⟨Z1447,(R (R (R Z2875 u117 117) u120 120) u127 127),Z6028,Z1447⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3493,Z6500⟩,⟨(R Z701 u80 80),(R u43 Z2248 43),Z3879,(R Z701 u80 80)⟩,⟨Z1103,(R u57 Z2509 57),Z5591,Z1103⟩,⟨(R u63 Z1557 63),(R u126 (R u121 Z2996 121) 126),Z6120,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1659,(R u126 Z3201 126),Z6244⟩,⟨Z440,(R u99 (R u71 Z2016 71) 99),Z3591,Z6660⟩,⟨Z778,Z2334,Z5036,Z778⟩,⟨(R u71 Z1158 71),Z2620,Z5768,(R u71 Z1158 71)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z1754,Z3318,(R Z6332 u80 80)⟩,⟨(R u76 Z592 76),(R u57 (R u43 Z2095 43) 57),Z3762,(R u76 Z592 76)⟩,⟨Z864,(R u126 Z2377 126),(R (R Z5149 u20 20) u84 84),Z864⟩,⟨(R (R Z1231 u84 84) u120 120),(R u53 Z2738 53),Z5968,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u99 Z1854 99),Z3384,Z6420⟩,⟨(R Z647 u69 69),Z2185,Z3859,(R Z647 u69 69)⟩,⟨(R Z1044 u5 5),(R (R Z2453 u107 107) u127 127),Z5293,(R Z1044 u5 5)⟩,⟨Z1495,(R u121 Z2950 121),(R Z6044 u80 80),Z1495⟩⟩,⟨⟨(R u71 Z363 71),(R u38 Z1925 38),Z3519,Z6524⟩,⟨Z705,Z2259,Z3883,Z705⟩,⟨Z1118,(R u121 Z2535 121),(R (R Z5614 u56 56) u120 120),Z1118⟩,⟨(R u27 Z1564 27),(R (R (R Z3092 u58 58) u59 59) u64 64),Z6160,(R u27 Z1564 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1604 u91 91) u127 127),Z3119,Z6188⟩,⟨Z387,(R (R u38 Z1949 38) u54 54),Z3548,(R Z6556 u28 28)⟩,⟨(R u7 Z720 7),(R u76 Z2284 76),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R u7 Z720 7)⟩,⟨Z1129,Z2576,(R (R Z5635 u56 56) u120 120),Z1129⟩⟩,⟨⟨(R u1 Z45 1),(R u65 Z1694 65),(R u126 Z3209 126),Z6264⟩,⟨(R u76 Z479 76),Z2030,Z3677,Z6708⟩,⟨(R u1 Z814 1),Z2348,(R (R Z5063 u20 20) u84 84),(R u1 Z814 1)⟩,⟨(R u71 Z1169 71),Z2668,(R (R Z5786 u56 56) u120 120),(R u71 Z1169 71)⟩⟩,⟨⟨Z247,(R u99 Z1797 99),Z3324,Z6356⟩,⟨(R (R u76 Z598 76) u80 80),(R u121 Z2119 121),Z3803,(R (R u76 Z598 76) u80 80)⟩,⟨Z897,(R u126 Z2393 126),(R (R Z5172 u20 20) u84 84),Z897⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2825,Z5988,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1863,Z3441,Z6452⟩,⟨Z653,(R u43 Z2196 43),Z3868,Z653⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z2475 u64 64),(R (R Z5518 u56 56) u120 120),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u126 Z1535 126),(R u121 Z2958 121),(R Z6064 u28 28),(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 (R u121 Z3156 121) 126),Z6212⟩,⟨(R u1 Z398 1),(R u7 Z1992 7),Z3568,Z6580⟩,⟨(R u71 Z745 71),Z2295,Z4983,(R u71 Z745 71)⟩,⟨(R u7 Z1139 7),(R (R Z2586 u54 54) u58 58),(R (R Z5669 u56 56) u120 120),(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z65 65),(R u38 Z1724 38),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6292⟩,⟨(R u43 (R u27 Z512 27) 43),(R (R Z2079 u102 102) u120 120),Z3718,(R Z7738 u28 28)⟩,⟨(R u65 Z840 65),(R u62 Z2358 62),(R (R Z5105 u20 20) u84 84),(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),Z2695,(R (R Z5835 u56 56) u120 120),(R u71 Z1175 71)⟩⟩,⟨⟨Z290,(R (R u99 (R Z1817 u67 67) 99) u107 107),Z3351,Z6380⟩,⟨(R Z620 u5 5),Z2147,Z3830,(R Z620 u5 5)⟩,⟨Z917,(R u63 (R u43 Z2407 43) 63),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),Z917⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R u63 (R u53 Z2840 53) 63),Z6012,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z339 7),(R u38 Z1876 38),Z3470,Z6476⟩,⟨Z683,(R u43 Z2244 43),Z3876,Z683⟩,⟨Z1082,(R Z2504 u80 80),(R (R Z5569 u56 56) u120 120),Z1082⟩,⟨(R u126 Z1546 126),(R u121 Z2963 121),Z6100,(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨Z35,(R Z1655 u80 80),(R u126 Z3197 126),Z6232⟩,⟨(R u65 Z424 65),(R u99 (R u71 Z2010 71) 99),Z3574,Z6596⟩,⟨(R u71 Z751 71),(R Z2316 u61 61),(R (R Z5018 u56 56) u120 120),(R u71 Z751 71)⟩,⟨(R u7 Z1146 7),Z2611,Z5761,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z69 65),Z1746,(R u126 Z3306 126),(R (R Z6312 u28 28) u80 80)⟩,⟨(R u76 Z580 76),Z2083,Z3739,(R u76 Z580 76)⟩,⟨(R u65 Z849 65),(R u62 (R u38 Z2365 38) 62),(R (R Z5121 u20 20) u84 84),(R u65 Z849 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R u53 Z2731 53),(R (R Z5866 u56 56) u120 120),(R (R Z1207 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R u99 Z1845 99),Z3373,Z6408⟩,⟨Z628,(R Z2157 u58 58),Z3841,Z628⟩,⟨Z1023,(R (R Z2448 u107 107) u127 127),(R (R Z5274 u56 56) u120 120),Z1023⟩,⟨Z1461,(R (R Z2877 u117 117) u127 127),Z6032,Z1461⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3500,Z6512⟩,⟨(R Z702 u80 80),(R u43 Z2250 43),Z3880,(R Z702 u80 80)⟩,⟨Z1105,(R u57 (R u53 Z2512 53) 57),Z5592,Z1105⟩,⟨(R u27 Z1558 27),(R u126 (R u121 Z2997 121) 126),Z6124,(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u1 Z1668 1),(R u126 Z3202 126),Z6248⟩,⟨(R u26 Z459 26),(R u71 Z2018 71),Z3615,Z6664⟩,⟨(R Z779 u12 12),Z2342,(R (R Z5039 u56 56) u120 120),(R Z779 u12 12)⟩,⟨(R u71 Z1161 71),Z2626,(R (R Z5771 u56 56) u120 120),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z1758,Z3319,(R Z6336 u80 80)⟩,⟨(R (R u76 Z593 76) u80 80),(R u57 (R u43 Z2097 43) 57),Z3763,(R (R u76 Z593 76) u80 80)⟩,⟨(R u26 Z869 26),(R u126 Z2380 126),(R (R Z5150 u20 20) u84 84),(R u26 Z869 26)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R u53 Z2740 53) u54 54) u61 61),(R Z5972 u80 80),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z1856,Z3385,Z6428⟩,⟨(R Z649 u69 69),Z2186,Z3860,(R Z649 u69 69)⟩,⟨Z1054,Z2454,(R (R Z5295 u56 56) u120 120),Z1054⟩,⟨Z1496,(R u121 Z2954 121),Z6048,Z1496⟩⟩,⟨⟨(R u71 Z364 71),(R u38 Z1926 38),Z3521,Z6532⟩,⟨(R u7 Z707 7),Z2279,Z3886,(R u7 Z707 7)⟩,⟨Z1124,(R u121 Z2541 121),Z5625,Z1124⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6168,(R u63 (R u27 Z1566 27) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1605 u91 91) u127 127),Z3120,Z6192⟩,⟨(R u1 Z389 1),(R (R u38 Z1950 38) u54 54),Z3563,(R Z6560 u28 28)⟩,⟨(R u7 Z722 7),(R u76 Z2286 76),Z4929,(R u7 Z722 7)⟩,⟨(R u7 Z1132 7),(R (R Z2581 u54 54) u58 58),(R (R Z5640 u56 56) u120 120),(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z62 65),(R u99 (R u65 Z1698 65) 99),(R u126 Z3210 126),Z6272⟩,⟨(R u76 Z481 76),(R u38 Z2041 38),Z3708,(R Z6992 u28 28)⟩,⟨(R u1 Z817 1),(R u62 Z2351 62),(R (R Z5065 u20 20) u84 84),(R u1 Z817 1)⟩,⟨(R u71 Z1171 71),Z2674,(R (R Z5820 u56 56) u120 120),(R u71 Z1171 71)⟩⟩,⟨⟨(R u38 Z267 38),(R (R u99 (R Z1813 u67 67) 99) u107 107),Z3326,Z6360⟩,⟨Z599,(R u121 Z2126 121),Z3806,Z599⟩,⟨(R (R Z911 u84 84) u90 90),Z2401,(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u63 (R u53 Z2836 53) 63),(R Z5992 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z1871,Z3443,(R Z6456 u28 28)⟩,⟨Z654,(R (R u43 (R Z2210 u35 35) 43) u59 59),Z3873,Z654⟩,⟨Z1076,Z2485,Z5544,Z1076⟩,⟨(R u126 Z1536 126),(R u121 Z2959 121),Z6068,(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 (R u121 Z3157 121) 126),Z6216⟩,⟨(R u1 Z402 1),(R u7 Z1993 7),Z3569,Z6584⟩,⟨(R u71 Z746 71),Z2304,Z4984,(R u71 Z746 71)⟩,⟨(R u7 Z1141 7),Z2607,(R (R Z5684 u56 56) u120 120),(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z66 65),(R u38 Z1729 38),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z6300 u80 80)⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z2080 u102 102) u120 120),Z3733,Z7843⟩,⟨(R u65 Z843 65),(R u62 Z2360 62),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R u65 Z843 65)⟩,⟨Z1182,Z2700,(R (R Z5840 u56 56) u120 120),Z1182⟩⟩,⟨⟨(R Z294 u69 69),Z1818,Z3352,Z6392⟩,⟨(R Z621 u5 5),Z2149,Z3833,(R Z621 u5 5)⟩,⟨(R (R Z940 u3 3) u20 20),(R u63 Z2411 63),Z5222,(R (R Z940 u3 3) u20 20)⟩,⟨(R u76 Z1439 76),(R (R (R Z2872 u117 117) u120 120) u127 127),Z6020,(R u76 Z1439 76)⟩⟩,⟨⟨(R u7 Z340 7),(R u53 (R u38 Z1879 38) 53),Z3471,Z6484⟩,⟨(R Z699 u80 80),(R u43 Z2245 43),Z3877,(R Z699 u80 80)⟩,⟨Z1088,(R Z2505 u80 80),(R (R Z5574 u56 56) u120 120),Z1088⟩,⟨Z1553,(R u121 Z2964 121),Z6108,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1656 u80 80),(R u126 Z3198 126),(R Z6236 u80 80)⟩,⟨(R u65 Z428 65),(R u71 Z2012 71),Z3575,Z6600⟩,⟨(R Z754 u80 80),(R Z2318 u61 61),Z5030,(R Z754 u80 80)⟩,⟨(R u7 Z1148 7),Z2612,Z5762,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z70 65),Z1752,(R (R Z3315 u120 120) u127 127),(R Z6316 u80 80)⟩,⟨(R u76 Z586 76),(R u57 (R u43 Z2086 43) 57),Z3756,(R u76 Z586 76)⟩,⟨(R u65 Z851 65),(R u62 Z2367 62),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u65 Z851 65)⟩,⟨Z1222,(R u53 Z2732 53),Z5956,Z1222⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u99 Z1849 99),Z3376,(R Z6412 u28 28)⟩,⟨Z635,(R Z2159 u58 58),Z3854,Z635⟩,⟨(R u53 Z1032 53),(R (R Z2450 u107 107) u127 127),Z5285,(R u53 Z1032 53)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u57 Z2945 57),Z6036,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3501,Z6516⟩,⟨Z703,Z2253,Z3881,Z703⟩,⟨Z1108,(R u57 (R u53 Z2518 53) 57),Z5610,Z1108⟩,⟨(R u27 Z1559 27),(R u121 Z3046 121),Z6136,(R u27 Z1559 27)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u1 Z1678 1),(R u126 Z3203 126),Z6252⟩,⟨(R Z462 u12 12),(R u99 (R u71 Z2021 71) 99),Z3619,Z6672⟩,⟨(R Z780 u12 12),Z2344,(R (R Z5044 u56 56) u120 120),(R Z780 u12 12)⟩,⟨(R u71 Z1163 71),(R u99 Z2658 99),Z5772,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1760 u102 102),Z3320,(R Z6340 u80 80)⟩,⟨(R (R u76 Z594 76) u80 80),(R u57 (R u43 Z2099 43) 57),Z3776,(R (R u76 Z594 76) u80 80)⟩,⟨(R u26 Z873 26),(R u126 Z2384 126),(R (R Z5151 u20 20) u84 84),(R u26 Z873 26)⟩,⟨(R u121 Z1279 121),(R (R (R u53 Z2744 53) u54 54) u61 61),Z5976,(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1857,Z3386,Z6432⟩,⟨(R Z650 u69 69),Z2187,Z3861,(R Z650 u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2461,(R (R Z5300 u56 56) u120 120),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1497,(R u121 Z2955 121),Z6052,Z1497⟩⟩,⟨⟨(R u71 Z366 71),(R u38 Z1928 38),Z3534,(R Z6536 u28 28)⟩,⟨(R u7 Z710 7),(R u76 Z2281 76),(R (R Z4904 u20 20) u84 84),(R u7 Z710 7)⟩,⟨Z1126,(R u121 Z2542 121),Z5626,Z1126⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6172,(R (R Z1601 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1606,Z3121,Z6200⟩,⟨(R u1 Z392 1),Z1977,Z3564,(R Z6568 u28 28)⟩,⟨(R u7 Z725 7),(R u76 Z2287 76),Z4971,(R u7 Z725 7)⟩,⟨(R u7 Z1135 7),(R (R Z2582 u54 54) u58 58),(R (R Z5644 u56 56) u120 120),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z63 65),Z1712,(R u63 Z3231 63),Z6276⟩,⟨(R Z491 u90 90),Z2061,Z3713,(R Z7733 u28 28)⟩,⟨(R u1 Z821 1),(R u62 Z2354 62),(R (R Z5066 u20 20) u84 84),(R u1 Z821 1)⟩,⟨(R u71 Z1172 71),Z2680,(R (R Z5825 u56 56) u120 120),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z268 u5 5),(R u99 (R Z1814 u67 67) 99),Z3333,(R Z6364 u28 28)⟩,⟨Z606,Z2136,Z3809,Z606⟩,⟨(R Z913 u84 84),(R u43 Z2402 43),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),(R Z913 u84 84)⟩,⟨(R u27 Z1358 27),(R u53 Z2837 53),Z5996,(R u27 Z1358 27)⟩⟩,⟨⟨(R u7 Z336 7),(R u38 Z1873 38),Z3446,Z6460⟩,⟨Z657,Z2242,Z3874,Z657⟩,⟨Z1077,(R Z2502 u80 80),(R (R Z5548 u56 56) u120 120),Z1077⟩,⟨(R u126 Z1541 126),(R u121 Z2961 121),Z6080,(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1637,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6220⟩,⟨(R u65 Z415 65),(R u7 Z1997 7),Z3570,Z6588⟩,⟨(R u71 Z748 71),Z2310,(R (R Z4988 u56 56) u120 120),(R u71 Z748 71)⟩,⟨(R u7 Z1143 7),Z2608,(R (R Z5699 u56 56) u120 120),(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z67 65),Z1740,(R u126 Z3302 126),(R Z6304 u80 80)⟩,⟨(R u76 Z574 76),(R Z2081 u120 120),Z3735,(R u76 Z574 76)⟩,⟨(R u65 Z845 65),(R u62 (R u38 Z2362 38) 62),(R (R Z5117 u20 20) u84 84),(R u65 Z845 65)⟩,⟨(R Z1203 u20 20),Z2706,(R (R Z5850 u56 56) u120 120),(R Z1203 u20 20)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z1831,Z3353,Z6400⟩,⟨(R Z623 u5 5),Z2151,Z3835,(R Z623 u5 5)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u63 (R u43 Z2413 43) 63),Z5227,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z2873 u117 117) u120 120) u127 127),Z6024,(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u7 Z341 7),(R u53 Z1885 53),Z3472,Z6492⟩,⟨(R Z700 u80 80),(R u43 Z2247 43),Z3878,(R Z700 u80 80)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z2506 u80 80),Z5588,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u27 Z1554 27),(R u126 (R u121 Z2992 121) 126),(R Z6112 u80 80),(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1658 u80 80),(R u126 Z3199 126),Z6240⟩,⟨(R u65 Z431 65),(R u71 Z2013 71),Z3589,Z6656⟩,⟨Z774,(R Z2319 u61 61),(R (R Z5033 u56 56) u120 120),Z774⟩,⟨(R u7 Z1149 7),Z2613,(R (R Z5765 u56 56) u120 120),(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z71 65),Z1753,Z3317,(R Z6328 u80 80)⟩,⟨(R u76 Z588 76),(R u57 Z2089 57),Z3759,(R u76 Z588 76)⟩,⟨Z859,(R u62 (R u38 Z2368 38) 62),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),Z859⟩,⟨(R Z1229 u84 84),(R u53 Z2735 53),Z5964,(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u99 Z1851 99),Z3382,Z6416⟩,⟨(R Z646 u69 69),Z2183,Z3858,(R Z646 u69 69)⟩,⟨(R u53 Z1038 53),(R (R Z2452 u107 107) u127 127),(R (R Z5289 u56 56) u120 120),(R u53 Z1038 53)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z6040,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1923 u69 69) u117 117),Z3505,Z6520⟩,⟨(R Z704 u80 80),Z2254,Z3882,(R Z704 u80 80)⟩,⟨Z1114,(R u57 (R u53 Z2524 53) 57),Z5611,Z1114⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3071,Z6148,(R u63 (R u27 Z1560 27) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u99 (R u65 Z1689 65) 99),(R u126 Z3207 126),(R Z6256 u28 28)⟩,⟨(R u76 Z470 76),(R u99 (R u71 Z2022 71) 99),Z3620,Z6680⟩,⟨(R Z783 u12 12),Z2345,(R (R Z5059 u20 20) u84 84),(R Z783 u12 12)⟩,⟨(R u71 Z1165 71),Z2661,(R (R Z5776 u56 56) u120 120),(R u71 Z1165 71)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z1761 u102 102),Z3321,(R Z6348 u80 80)⟩,⟨(R (R u76 Z595 76) u80 80),(R u121 Z2115 121),Z3778,(R (R u76 Z595 76) u80 80)⟩,⟨(R u26 Z882 26),(R u126 Z2386 126),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),(R u26 Z882 26)⟩,⟨(R u121 Z1280 121),(R u126 Z2816 126),Z5980,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z331 71),Z1858,Z3388,Z6440⟩,⟨(R Z651 u69 69),Z2188,Z3864,(R Z651 u69 69)⟩,⟨(R (R Z1073 u69 69) u117 117),Z2463,(R (R Z5310 u56 56) u120 120),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1498,(R u121 Z2956 121),Z6056,Z1498⟩⟩,⟨⟨(R u71 Z367 71),(R u38 Z1931 38),Z3545,(R Z6548 u28 28)⟩,⟨(R u7 Z713 7),Z2282,(R (R Z4914 u20 20) u84 84),(R u7 Z713 7)⟩,⟨Z1127,Z2560,(R (R Z5629 u56 56) u120 120),Z1127⟩,⟨(R (R Z1602 u91 91) u127 127),Z3117,(R Z6176 u80 80),(R (R Z1602 u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p14390 ok14390)
