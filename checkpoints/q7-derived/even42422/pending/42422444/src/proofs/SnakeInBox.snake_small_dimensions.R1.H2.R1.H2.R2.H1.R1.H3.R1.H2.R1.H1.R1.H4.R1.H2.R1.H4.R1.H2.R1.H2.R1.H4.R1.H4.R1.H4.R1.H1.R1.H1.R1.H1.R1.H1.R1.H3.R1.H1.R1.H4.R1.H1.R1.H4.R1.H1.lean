import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s33443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244383) (lf 7969786155846221561878) (lf 57349)) (node (lf 15235080355) (lf 1026943867054456856) (lf 15235080355) (lf 15235080355)) (node (lf 14564335817) (lf 8043681236124437119030) (lf 14564335817) (lf 14564335817)) (node (lf 1876169) (lf 1103469879702585366) (lf 1876169) (lf 1876169))) (node (node (lf 95118293082253) (lf 109960491499544) (lf 972878685588357156) (lf 95118293082253)) (node (lf 95119232770189) (lf 10469851164) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 5704425477) (lf 1144019866924613643) (lf 972885284000301124) (lf 5704425477)) (node (lf 101717107957911) (lf 105558888153128) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 136353669906516) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 828744804203675660) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 139646432772120) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194036617376) (lf 864785692227010604) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738600517664) (lf 1144039658134208598) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391797) (lf 6051225691885624573972) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3359079) (lf 8191327228716233981974) (lf 1204363)) (node (lf 125355869642914) (lf 981870486713860124) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 8486457137089800208438) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 1130493676758532122) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 10469212171) (lf 8191291207615796346916) (lf 1695889)) (node (lf 7449485359) (lf 8265123215508996046876) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1144019866924957760) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 138001461477438) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546404981246148614) (lf 16643981319) (lf 7969876249829001691198) (lf 84023517546404981246148614)) (node (lf 12886417590) (lf 14630469672) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675162) (lf 126458870415456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 6051252709085342334988) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 100062672109592) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 9371846803936382615596) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 9150621008329054142554) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375425) (lf 6125057704176870785044) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1351813) (lf 3391859) (lf 7969732118148251156512) (lf 1351813)) (node (lf 126456052375714) (lf 9150359765465805717532) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966972615) (lf 8486511180285328752694) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 1130500274231050272) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805715085) (lf 5771689995) (lf 7969876236634862157862) (lf 10805715085)) (node (lf 16040583343) (lf 9371981903129110954012) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 9150539933640156676168) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 1103500669115629636) (lf 2056413) (lf 2056413))) (node (node (lf 6107144219) (lf 1144034160575987723) (lf 6107144219) (lf 6107144219)) (node (lf 4362592311) (lf 136347495612456) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1026937269984608340) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 8191093036038052151308) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777241) (lf 1008916274136809496) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687948871) (lf 981879282807259180) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568224772871192612) (lf 1144040757645885542) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3441021) (lf 7969885240535582031904) (lf 1138699)) (node (lf 95669055742090) (lf 9150449837458353291292) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027399313) (lf 8412616123096857378880) (lf 14027399313) (lf 14027399313)) (node (lf 2023669) (lf 1130517866685792292) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 981879286095626284) (lf 972878686393663536) (lf 12013707411)) (node (lf 12953460881) (lf 1144008871808172072) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865689) (lf 9150593976835685220424) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388959) (lf 5903624713299868942348) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888187405) (lf 981870486713761816) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019320927797406) (lf 136347495776296) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 9371981933915436531796) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 936849886958714892) (lf 3326247) (lf 3326247))) (node (node (lf 1008894837821505680) (lf 1008922871206674456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455614661) (lf 9150611975841031946284) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1130534357749841932) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 8191327227616722354196) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 891813891356016662) (lf 548871)) (node (lf 1351717) (lf 1144037459110920216) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 9371846809433940754486) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 1130494776001740822) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 774698310208405636) (lf 119852807421963) (lf 7305766427282834440228) (lf 774698310208405636)) (node (lf 103915460010125) (lf 8043735265026314502172) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 1144019866924793920) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 1130522265135022122) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 1117002668079775816) (lf 936857586492899398) (lf 85771907383428)) (node (lf 135802102669479) (lf 1035933474257109032) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 15301640278) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 6051225687487578062860) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 954857684640038936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 8486367059599694495788) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 136347495776342) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522869) (lf 7231817312605183361044) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3539303) (lf 7010483408616565243930) (lf 1597587)) (node (lf 125355869642884) (lf 85769020833820) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 1026920777310191670) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 138001058578458) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 1008892084880637959) (lf 828759099599880230) (lf 1433759)) (node (lf 4228243495) (lf 9150566931048665137180) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 119860189937736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 138002669437008) (lf 2039929) (lf 2039929))) (node (node (lf 10604437650) (lf 1117009263874179083) (lf 7969930293024530235454) (lf 10604437650)) (node (lf 136352328261814) (lf 868392) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 126459138850916) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7010483400919983849484) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 954868679756480536) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 123156845821996) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 1026943867457142880) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 7010501419716539875348) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 828759099197227040) (lf 13221601413)) (node (lf 1333091880732508196) (lf 819740899860201500) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1712209) (lf 1026920777712959542) (lf 1712209) (lf 1712209)) (node (lf 1958097) (lf 1130514567882424352) (lf 1958097) (lf 1958097))) (node (node (lf 1450129) (lf 9329000488) (lf 8191327237512327004198) (lf 1450129)) (node (lf 35737416605737) (lf 819749693805658152) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603545) (lf 1035937872303800392) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007229) (lf 1130517869235929162) (lf 2007229) (lf 2007229))) (node (node (lf 120407194837147) (lf 136347495776263) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 119853881704488) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701915) (lf 8412697198885266473044) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 7453232280287582666764) (lf 3490077) (lf 3490077))) (node (node (lf 87045020344130017658339344) (lf 1144024264971190296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 1116987273641639980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 1130484879725854732) (lf 15906676901) (lf 15906676901)) (node (lf 3195211) (lf 882806691967041556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 3359103) (lf 7969930276531855818784) (lf 614411)) (node (lf 26941055131685) (lf 900805693153017884) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 12885606464) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1130496976098770982) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 7969885249331675054128) (lf 14161207443)) (node (lf 100067571941522) (lf 954863182198259752) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426767385) (lf 1035937872572366920) (lf 66526426767385) (lf 66526426767385)) (node (lf 1148555360443678942) (lf 6493920523659648335884) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164980977407000588) (lf 85769020735512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028256) (lf 7379517379178834346028) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479582) (lf 1008926169741606998) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195179) (lf 7969849200743446724620) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453062800) (lf 1117009263874179096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119311039013063) (lf 1116987273641803820) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 1103472078591655956) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 6125039690877872898070) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 1071957876451164182) (lf 286739)) (node (lf 3020234789) (lf 126450951569432) (lf 3020234789) (lf 3020234789)) (node (lf 120410416439491) (lf 123157516910646) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 138001058545686) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 7113736199) (lf 7674728330355460833316) (lf 253963)) (node (lf 8707655931444491223180) (lf 9150539909450900865052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995510293) (lf 8412724209487914467392) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 138001058758704) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848892909928580) (lf 14630469643) (lf 972888582535184458) (lf 954848892909928580)) (node (lf 135802505322647) (lf 109956934729768) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955624935450) (lf 17046683734) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293453) (lf 7010456379322219577356) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 1035922479140667416) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 7822320301741961707564) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1008926170412744794) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 6051252713483388846100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 7969714100451206758426) (lf 1409392645)) (node (lf 56628003282983) (lf 7379472334386467536924) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449862223) (lf 1144014369366655030) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 1130517866014703642) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 1144000075715018763) (lf 909828290939273254) (lf 1187857)) (node (lf 11879702695) (lf 1008892085552283676) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 13422641224) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924184) (lf 138003608961118) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143619768341) (lf 125353654517846) (lf 8781623065464292442182) (lf 18143619768341)) (node (lf 21072691226) (lf 1008922871206674472) (lf 21072691226) (lf 21072691226)) (node (lf 6510321749) (lf 15435907174) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 7969714092754625363980) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 1026926274868150296) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404162) (lf 136350985551916) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15504007363) (lf 9150621011627589025888) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 7674584206371291693076) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 3473785) (lf 7969786161343779700768) (lf 188423)) (node (lf 3154485291) (lf 7379562406379015110684) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791076880) (lf 9150620988537844842550) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1941681) (lf 1130525562998865952) (lf 1941681) (lf 1941681))) (node (node (lf 14027202705) (lf 900814488306286603) (lf 891813892698193962) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 954857684640038952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 8265123239698251857992) (lf 66526426882121) (lf 66526426882121)) (node (lf 1126034063100707004) (lf 1103500669920936016) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 981871590655615114) (lf 1144050653250650123) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200686117023) (lf 123152416636968) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658228184424664121374) (lf 8412724220483030745172) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 7453250294686092181516) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 15033171992) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457663258823) (lf 8486484153190006341676) (lf 126457663258823) (lf 126457663258823)) (node (lf 65428391780423) (lf 1103472078054785036) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178833) (lf 7231979442191768993812) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1663115) (lf 3473791) (lf 7969759141945038684196) (lf 1663115)) (node (lf 59926672416805) (lf 900805694495195164) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839151123) (lf 126456722931776) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 12885426183) (lf 8781623053369664536624) (lf 1220629)) (node (lf 20669825044) (lf 1026920777309929512) (lf 20669825044) (lf 20669825044)) (node (lf 136903762026697) (lf 1144024264971468872) (lf 136903762026697) (lf 136903762026697)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 105557411561496) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389105) (lf 8412535047308448284716) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1117012562409111638) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7969903243938975268876) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 125351037157400) (lf 2886000675) (lf 2886000675)) (node (lf 1646791) (lf 105565330604086) (lf 1646791) (lf 1646791)) (node (lf 9076870067985174806694) (lf 134702523645972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 7969732112650693017622) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 7969849206241004863510) (lf 1138821)) (node (lf 6778363941) (lf 900805692213231644) (lf 6778363941) (lf 6778363941)) (node (lf 119860392116362) (lf 136351656640566) (lf 119860392116362) (lf 119860392116362)) (node (lf 13355929156955920744490) (lf 1130522263792844822) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81605370723245044590002182) (lf 139646432641035) (lf 7969885242734605287460) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1026906483659030556) (lf 1433647) (lf 1433647)) (node (lf 12544200348022960848916) (lf 1026926275271098432) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986798647) (lf 1130517867491098672) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836387863) (lf 15301640203) (lf 1071975470918910040) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 109958276907048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 14630600794) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 7674539165976971395084) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 900819985864507416) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8412616112101741101100) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 1026940568922259546) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 7231844334202947633172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 999900282681540634) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 8043555121041219354652) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040730831) (lf 981884781439172662) (lf 16040730831) (lf 16040730831)) (node (lf 17114718439) (lf 1103472079396962336) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 105557411561479) (lf 1071957877524906022) (lf 3288604689)) (node (lf 12819226795) (lf 1026906484061798428) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 8265096218100487585864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056411) (lf 1130517868430622782) (lf 2056411) (lf 2056411))) (node (node (lf 10330573015638421454868) (lf 1026940571136852058) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953559197) (lf 119852807929896) (lf 12953559197) (lf 12953559197)) (node (lf 15101305051) (lf 17046683754) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 7010501415318493364236) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 1144019866924613656) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 8412670155297269645356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930162274341) (lf 9371981942711529554020) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 7010510426915794632724) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13422952580) (lf 3219847) (lf 936849888300892192) (lf 13422952580)) (node (lf 7181000739) (lf 8043645193033766928412) (lf 7181000739) (lf 7181000739)) (node (lf 14027448521) (lf 109964048269376) (lf 14027448521) (lf 14027448521)) (node (lf 974947) (lf 1130507971080994852) (lf 974947) (lf 974947))) (node (node (lf 5570207763) (lf 954857684640038923) (lf 8781623050071129653290) (lf 5570207763)) (node (lf 12953460911) (lf 1026915279751708712) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 9150566955237920948296) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 1103503968992739416) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236565) (lf 900805692213133336) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287656622) (lf 125351439925288) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862875) (lf 9371954912317672259668) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 828759097855049740) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938193) (lf 16643981336) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 9150593961442522431532) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 134702523580428) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293521) (lf 7969876226739257507860) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9887652990688889487364) (lf 85763786211339) (lf 855785095276511268) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 119857237147676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 954868679890862144) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795))) (node (node (lf 1946361877) (lf 981890277923356683) (lf 972881985465417790) (lf 1946361877)) (node (lf 1396180759832092710) (lf 1144014369366392872) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 136354476007636) (lf 123159530176596) (lf 136354476007636) (lf 136354476007636)) (node (lf 3252619) (lf 8191020978444014092300) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 5771690008) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 9371765739143089799212) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 1144037459110920278) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 6051207677487115059220) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 139646433148952) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 864791191127326774) (lf 14564270277) (lf 14564270277)) (node (lf 2040039) (lf 1103500665894404116) (lf 2040039) (lf 2040039)) (node (lf 3490139) (lf 7010555464011580047382) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 8781442895090918227990) (lf 155653)) (node (lf 12013887651) (lf 1035951066443415576) (lf 12013887651) (lf 12013887651)) (node (lf 1712329) (lf 8412616117599299239990) (lf 1712329) (lf 1712329)) (node (lf 16711983305) (lf 1130491477466808342) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293049477) (lf 196619) (lf 999900283352629284) (lf 95118293049477)) (node (lf 103915460059277) (lf 136349911810076) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 1008911876090413120) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 13422362631) (lf 999906881764573252) (lf 83418980732527781374738436)) (node (lf 105015777091751) (lf 981890277923356712) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 139652204838996) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 7010438364923710062604) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682637) (lf 864785690750451736) (lf 121506840682637) (lf 121506840682637)) (node (lf 869298094524989600) (lf 8043645201829859950636) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 12986944727638820388896) (lf 126450951569494) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424565) (lf 6125012668180596998164) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3408231) (lf 6051252716781923729434) (lf 1335435)) (node (lf 1026915284114751620) (lf 1008892084880736284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 954863183674900534) (lf 6376005711) (lf 6376005711)) (node (lf 1941733) (lf 1130494776270176282) (lf 1941733) (lf 1941733))) (node (node (lf 1302667) (lf 954848888546885643) (lf 8191327236412815376420) (lf 1302667)) (node (lf 3154468903) (lf 8412697168098940895260) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 9372062987713613070400) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783975) (lf 134703329247300) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546408279848181766) (lf 16643981323) (lf 7674737351848366751806) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 15033172008) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 15033253984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 6125039685380314759180) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1144014369366392856) (lf 6375596055) (lf 6375596055)) (node (lf 11953868501719538221060) (lf 116559775957036) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859683) (lf 9371981937213971415130) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 6272631656766815633428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1613957) (lf 3506547) (lf 8191093047033168429088) (lf 1613957)) (node (lf 126456052433063) (lf 7084369465202851627036) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714439) (lf 1008906379203444790) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712428351662) (lf 134702523744288) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11879456909) (lf 123151745089547) (lf 7969885243834116915238) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1116978477548781596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 9371900862525073948744) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056381) (lf 1130514570432561222) (lf 2056381) (lf 2056381))) (node (node (lf 6107160603) (lf 1117015860944044043) (lf 6107160603) (lf 6107160603)) (node (lf 8523358271) (lf 1008926169741606952) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 116555346788436) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 8781388846397831544844) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293661) (lf 1026930672914726936) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 1008900880974135340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603340847750348836) (lf 9372063008604333998182) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3457353) (lf 7010555462912068419604) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106507) (lf 3473789) (lf 8781541979780278698016) (lf 106507)) (node (lf 94569476931722) (lf 9371810766343270563868) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206673) (lf 9150485886046581620800) (lf 15101206673) (lf 15101206673)) (node (lf 2056437) (lf 1103500666968145956) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 999900284157935664) (lf 14161191059)) (node (lf 864788446912544912) (lf 864791188308672552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 9371954905720602493000) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 6051198665889813790732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10477894764999764770828) (lf 1008892084880637976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 139646433312808) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 1117009263874359380) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375401) (lf 972878683977744396) (lf 3375401) (lf 3375401))) (node (node (lf 1008911880453079196) (lf 1026937269984591896) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119310502125765) (lf 9371972904725949218860) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 1130485979774369812) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 6125012669280108625942) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 936849887629803542) (lf 155659)) (node (lf 2751766563) (lf 1035953265466703896) (lf 2751766563) (lf 2751766563)) (node (lf 12175256455500754599946) (lf 116560447045686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 59930565173291) (lf 1130496975025029142) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 774704907278172292) (lf 123151744958475) (lf 7674701308757696561188) (lf 774704907278172292)) (node (lf 130303739076749) (lf 8412670146501176623132) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076869) (lf 8265123235300205346880) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 972886383511928902) (lf 954848892909928580)) (node (lf 135802102669463) (lf 105560230330408) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 15435874390) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 6125012663782550487052) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 94563771711512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5570601027) (lf 864785693569187884) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179345) (lf 139646433312854) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 7305604288900155785236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3359083) (lf 7231844337501482516506) (lf 1597603)) (node (lf 30239321546787) (lf 1116978477548240924) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 1035927976699150390) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 1130507970409906202) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 1008892084880637963) (lf 855785095410728998) (lf 1695903)) (node (lf 7449468967) (lf 9371927859933582409756) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 123158724870216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 134704671424600) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12215050386) (lf 1144030862041055243) (lf 8191327250706466537534) (lf 12215050386)) (node (lf 16644571321) (lf 16643981352) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 15301689444) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 7231844329804901122060) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 105558888153112) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 125355869110316) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 9150612004428334268512) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 7231916398394055458848) (lf 11074183301)) (node (lf 162730472685604) (lf 8264961085922410414108) (lf 162730472685604) (lf 162730472685604)) (node (lf 53331750412361) (lf 9150611981338590085174) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958065) (lf 1103496268653133856) (lf 1958065) (lf 1958065))) (node (node (lf 1712273) (lf 136348770959400) (lf 828759099868315690) (lf 1712273)) (node (lf 26941055115281) (lf 864785690750451752) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287348809) (lf 109958277021768) (lf 53332287348809) (lf 53332287348809)) (node (lf 1941725) (lf 1130522267282505802) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 136347495776267) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 1117012562409111592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701911) (lf 981901274113589332) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 828755799320117260) (lf 3522845) (lf 3522845))) (node (node (lf 87046200935750735069642768) (lf 14227767320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113263121064130) (lf 1144008871808516140) (lf 113263121064130) (lf 113263121064130)) (node (lf 15369543845) (lf 1130485979237498892) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 891813891221798932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155211) (lf 3383707) (lf 8191327234213792120864) (lf 1155211)) (node (lf 26941055131661) (lf 8043681221830785957916) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 119859653066816) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1130500274633703462) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1144008871808172043) (lf 8781541988576371720240) (lf 12013756563)) (node (lf 2523172) (lf 100061329932328) (lf 2523172) (lf 2523172)) (node (lf 103971162662587912732344344) (lf 9150620998433449492552) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1148555360443678910) (lf 828743704692031500) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10478164982626875768844) (lf 1116978477548142616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926222913568) (lf 100067101294636) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 1026940568519524438) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 7453376395475658784780) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 1144030862041055256) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1144008871808679980) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526599) (lf 1130493676355878932) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 828750302432985110) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548883) (lf 3539297) (lf 7231979443291280621590) (lf 548883)) (node (lf 55528357437477) (lf 139646433312792) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 125356540198966) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 1130507970141470742) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385035) (lf 7113736203) (lf 7969876235535350530084) (lf 385035)) (node (lf 8707709976289488486540) (lf 9371900838335818137628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200349672429731908) (lf 8486511185782886891584) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523800663) (lf 1130507971886301232) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558702747780) (lf 14630871130) (lf 972891881070067792) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 1008916274136809512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765561280206010400794) (lf 123159932829786) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326221) (lf 7231817308207136849932) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 94565113888792) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 900814489246040108) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 9150593986731289870426) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 6125039689778361270292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 7969732114849716273178) (lf 2483134469)) (node (lf 56628540153895) (lf 94568469331996) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 8265123229802647207990) (lf 14027448523) (lf 14027448523)) (node (lf 13503516619794991923246) (lf 1130522264061280282) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731789) (lf 94560953106439) (lf 936849888703545382) (lf 2214731789)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 136352864600136) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711884985) (lf 138004682702958) (lf 16711884985) (lf 16711884985))) (node (node (lf 48929945346069) (lf 136347495612427) (lf 7969930299621600002122) (lf 48929945346069)) (node (lf 172627486654490) (lf 116555346772008) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510321693) (lf 136354877866086) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 6125057699778824273932) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 1035933474257109016) (lf 14966579355) (lf 14966579355)) (node (lf 954873085387358340) (lf 139649520484396) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007331) (lf 9371981940512506298464) (lf 15504007331) (lf 15504007331)) (node (lf 3260741) (lf 7969732111551181389844) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 3506553) (lf 855785095008075808) (lf 319495)) (node (lf 58826892337187) (lf 105563585773596) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396644407632502259728) (lf 9371981917422762115126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906513073) (lf 1130534359092019232) (lf 15906513073) (lf 15906513073))) (node (node (lf 1204243) (lf 900814492802809900) (lf 972878685991010346) (lf 1204243)) (node (lf 11215908654132681310224) (lf 94563771711528) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106505241) (lf 8412697192288196706376) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 1103503968455868496) (lf 2089087) (lf 2089087))) (node (node (lf 981870491076804746) (lf 85764591550488) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200551833775) (lf 1117015860944044072) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424395685918) (lf 8486511196778003169364) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 7969759128750899150860) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 15301640216) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457663250626) (lf 981879283881033772) (lf 126457663250626) (lf 126457663250626)) (node (lf 61029808136231) (lf 1130493675819008012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 7305766418486741418004) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 3506559) (lf 828759099465662500) (lf 1155085)) (node (lf 59926672416781) (lf 9150485866255372320796) (lf 59926672416781) (lf 59926672416781)) (node (lf 102157552558725185994768402) (lf 12885770304) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056419) (lf 1130512369261789222) (lf 2056419) (lf 2056419))) (node (node (lf 46730922074131) (lf 12885426187) (lf 882809992917844030) (lf 46730922074131)) (node (lf 1499191) (lf 1035927976698888232) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 9372062992111659581512) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 109955994943512) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389089) (lf 8486322023603420708908) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690051161) (lf 1026943867054456918) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522861) (lf 8191264172823892541452) (lf 3522861) (lf 3522861))) (node (node (lf 6644097059) (lf 126450683002904) (lf 6644097059) (lf 6644097059)) (node (lf 119311039013061) (lf 8043645207327418089526) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892581) (lf 138001058529300) (lf 1892581) (lf 1892581)) (node (lf 3359067) (lf 8191093041535610290198) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 7969876227838769135638) (lf 1204357)) (node (lf 125905692565667) (lf 10469310492) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 139650191573046) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1130525562327777302) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 85764591550475) (lf 8191246171619522560036) (lf 1187979)) (node (lf 3288719403) (lf 85769021210652) (lf 3288719403) (lf 3288719403)) (node (lf 12544200349672429617172) (lf 9371972915721065496640) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 7986667575) (lf 1103500667773452336) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 15435874315) (lf 1071978769453793374) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1117002666804314152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 136354072559706) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 7969687071156861091852) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 12214255640) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8486403088396713525292) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 9150612001129799385178) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522875) (lf 7305631310497920057364) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 8781541976481743814682) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8264916049926136627228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 9150566945342316298294) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 1130493677161185312) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 105557411561483) (lf 7305766428382346068006) (lf 5436088337)) (node (lf 16040452267) (lf 9150611967044938924060) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 8412670170690432434248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 893021) (lf 1130522266477199422) (lf 893021) (lf 893021))) (node (node (lf 1261056275853262868) (lf 1035947770391609434) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12684992669) (lf 123151745466408) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 139654620758136) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 7305649320498383061004) (lf 3162395) (lf 3162395))) (node (node (lf 8191210140627843104918) (lf 13422362648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276696404100) (lf 954857686116761644) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1603340847750594628) (lf 1117018059967381604) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3227975) (lf 7231871355800711905300) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13422952580) (lf 3375485) (lf 972878685319921696) (lf 13422952580)) (node (lf 90068884478223274941366282) (lf 8412580074508629049372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 7822320312737077985344) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 1103489671851704356) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 94563771711499) (lf 855785096081817648) (lf 1812127763)) (node (lf 106114751766673) (lf 1035922479140667432) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 8412724213885960978504) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563640382) (lf 1130534363252768862) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236557) (lf 10469212184) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287656606) (lf 1117018059967332392) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025195679) (lf 1026937270387376212) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 7969786150348663422988) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 17046683672) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852103) (lf 9371954890327439704108) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911075) (lf 1130507969470382092) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 7969885233938512265236) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9887652997286160605194) (lf 2684551179) (lf 882806693040783396) (lf 9887652997286160605194)) (node (lf 97318390292645) (lf 123155772080156) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 8265096213702441074752) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 1008911876090232843) (lf 1071961177267748926) (lf 46731190542357)) (node (lf 1396180759832092694) (lf 900825483422728232) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 136354006204616) (lf 125358553464916) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260675) (lf 8781316788803793485836) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 123151745089560) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118384) (lf 7379562415175108132908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332689952801) (lf 1035953265466703958) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 7010438369321756573716) (lf 3260721) (lf 3260721))) (node (node (lf 15235063971) (lf 1008926169741606936) (lf 15235063971) (lf 15235063971)) (node (lf 14564270277) (lf 9371810780636921724982) (lf 14564270277) (lf 14564270277)) (node (lf 1892553) (lf 1130525562193559572) (lf 1892553) (lf 1892553)) (node (lf 3539291) (lf 7231916392896497319958) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 855785094336987158) (lf 548869)) (node (lf 15235113123) (lf 123152416636952) (lf 15235113123) (lf 15235113123)) (node (lf 1777865) (lf 8486403093894271664182) (lf 1777865) (lf 1777865)) (node (lf 2040009) (lf 1103472078725873686) (lf 2040009) (lf 2040009))) (node (node (lf 6346382602072256233604) (lf 116553869885451) (lf 1071957877390688292) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 139648446742556) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 1026926274868330560) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 13422911560) (lf 1071964475802632260) (lf 117108525670547)) (node (lf 105015777091735) (lf 1008911876090232872) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278171) (lf 14630469718) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 7453160222693544607756) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 900814488306286616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 1117019159478976598) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473717) (lf 828747003763834900) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3424615) (lf 6125039693076896153626) (lf 1597579)) (node (lf 125355399856260) (lf 1026906483658653724) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 9150539923744552026166) (lf 7449747535) (lf 7449747535)) (node (lf 1941677) (lf 1130496975293464602) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 85767678558219) (lf 8781623046772594769956) (lf 1433739)) (node (lf 4228243499) (lf 8486484144393913319452) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 116561655005256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 134703463465030) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279781031942) (lf 116554004594699) (lf 7969885257028256448574) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 15301640232) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 136354475212896) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 6493974566855176880140) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 900825483422728216) (lf 6375858207) (lf 6375858207)) (node (lf 11953940559313576148996) (lf 11543429164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040483) (lf 1117012562409242714) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 6493992585651732906004) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 828753601639006240) (lf 10000375941)) (node (lf 1035927981531652258) (lf 7379517370382741323804) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040845519) (lf 9150593966940080570422) (lf 16040845519) (lf 16040845519)) (node (lf 1958125) (lf 138001058627616) (lf 1958125) (lf 1958125))) (node (node (lf 14026940557) (lf 125351036780551) (lf 8781541983078813581350) (lf 14026940557)) (node (lf 1450033) (lf 1144000075715657756) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 1008916274136924232) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007277) (lf 1130525565549002822) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 1144037459110920203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 1026940568519524392) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 1117009263874195540) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 828753600296828940) (lf 3375389) (lf 3375389))) (node (node (lf 35736342700049) (lf 109958276907032) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217785703672605851654) (lf 1026915279752052780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 1144050653250650218) (lf 15369789637) (lf 15369789637)) (node (lf 3490121) (lf 7969786154746709934100) (lf 3490121) (lf 3490121)))) (node (node (node (lf 221195) (lf 3506557) (lf 7969903254934091546656) (lf 221195)) (node (lf 95668988559498) (lf 109961632350236) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322158224) (lf 9371846814931498893376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007267) (lf 1130525563267301412) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1026915279751708679) (lf 1071957878195994672) (lf 10403111059)) (node (lf 12282388643) (lf 900819985864507432) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 1026930673317609544) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310257855) (lf 6124985642184786214924) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10478164982626875818004) (lf 1026906483658555416) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356162593) (lf 1144050653250650152) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479630) (lf 1144030862041235540) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408169) (lf 1071957875780075532) (lf 3408169) (lf 3408169))) (node (node (lf 8265006124671624773776) (lf 1035944469373550616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512069) (lf 9150620983040286703660) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 1130488178797658132) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 828747003898052630) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 972878684648833046) (lf 286731)) (node (lf 3020202019) (lf 125351439925272) (lf 3020202019) (lf 3020202019)) (node (lf 12175328513094792527882) (lf 12214517814) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 59930564976683) (lf 1130500273559961622) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 253969) (lf 125351036649483) (lf 7969849213937586257956) (lf 253969)) (node (lf 6936768500368374268044) (lf 8486457122796149047324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133264076821) (lf 8412697187890150195264) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1130534359763107882) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747794) (lf 704523) (lf 999907981276201030) (lf 116558702747794)) (node (lf 105015642841239) (lf 13422362664) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955625001034) (lf 868438) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1008900880973791256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 9150449846254446313516) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 1144050653250650198) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408183) (lf 7674539170375017906196) (lf 3408183) (lf 3408183)))) (node (node (node (lf 873787397950750852) (lf 3391851) (lf 7305631313796454940698) (lf 873787397950750852)) (node (lf 56627600613411) (lf 1144000075715117084) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989319) (lf 100062672371766) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833871) (lf 1130512368456482842) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695919) (lf 1026906486276390940) (lf 882806693175001126) (lf 1695919)) (node (lf 7449600047) (lf 8412724189696705167388) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 125357748158536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924214) (lf 138003206307928) (lf 25233924214) (lf 25233924214))) (node (node (lf 12215107735) (lf 123151745466379) (lf 8781560015069509140550) (lf 12215107735)) (node (lf 4228210715) (lf 17046683688) (lf 4228210715) (lf 4228210715)) (node (lf 6241869909) (lf 136354743648356) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 7305631306099873546252) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 981890277923356696) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 126455380754476) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 9371972933313251541088) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 7305649324896429572116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 7305703374689027883040) (lf 13221666949)) (node (lf 162730942472228) (lf 8412535038512355262492) (lf 162730942472228) (lf 162730942472228)) (node (lf 12396644407632502259728) (lf 9371972910223507357750) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040730801) (lf 1103500666699710496) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879587985) (lf 139646432772107) (lf 7969786166841337839658) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 900814488306286632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 1117002666804428872) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941693) (lf 1130525565817438282) (lf 1941693) (lf 1941693))) (node (node (lf 711654513434574986) (lf 136348770959466) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200686117047) (lf 1026943867054456872) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451415) (lf 9150566961834990714964) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 7010528436916257636364) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 704536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177416278210) (lf 8265123224305089069100) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9003074083391570215076) (lf 1130488178260787212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260747) (lf 936849887495585812) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1269899) (lf 3408255) (lf 828753601907441700) (lf 1269899)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 123158187999296) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 134702523793446) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 7969930285327948841008) (lf 14161240211)) (node (lf 2523156) (lf 981884780365135912) (lf 2523156) (lf 2523156)) (node (lf 123709622493385) (lf 9371981927318366765128) (lf 123709622493385) (lf 123709622493385)) (node (lf 1148555360443547838) (lf 7010429357724455305228) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88521223397525) (lf 1144000075715018776) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421881) (lf 7822239236948668891180) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144037465621381278) (lf 1035947767908483158) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309867) (lf 7674737324360576057356) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 119852807929880) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 9372062976718496792620) (lf 14564270279) (lf 14564270279)) (node (lf 135805726941383) (lf 1130494775867523092) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 828752501456273430) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 7305766419586253045782) (lf 548899)) (node (lf 6778331173) (lf 774704900767809564) (lf 6778331173) (lf 6778331173)) (node (lf 113263322349706) (lf 126456051843126) (lf 113263322349706) (lf 113263322349706)) (node (lf 13355938164705535475786) (lf 1130512368188047382) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385055) (lf 9329000472) (lf 8191237164420267802660) (lf 385055)) (node (lf 8707709974640019669132) (lf 981870486714236956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200349672429731860) (lf 1008911876761583680) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523800631) (lf 1130512369932877872) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 15033171979) (lf 999913478834339920) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1026930672914726952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 125358956118106) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 1116987273641295896) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 8043681230626878980140) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 9371954915616207143002) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 828750302298767380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 828753601236353050) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 7822194192156302082076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448519) (lf 8412697182392592056374) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538449985582) (lf 1130525562596212762) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288473613) (lf 94560953106443) (lf 972878685722574886) (lf 3288473613)) (node (lf 16040468655) (lf 9371954881531346681884) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 139651399532616) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521802424) (lf 1130512370872401982) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233367) (lf 139646433148939) (lf 8191327257303536304202) (lf 48930482233367)) (node (lf 21072527386) (lf 1117009263874179112) (lf 21072527386) (lf 21072527386)) (node (lf 6241820701) (lf 139653412798566) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 6272631652368769122316) (lf 3408153) (lf 3408153))) (node (node (lf 12819095703) (lf 105560230330392) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 954857684774584364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1035953273856082082) (lf 1117015860944126048) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342661) (lf 8191093040436098662420) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3539321) (lf 882806692772347936) (lf 581639)) (node (lf 7181017131) (lf 7822284264148849655836) (lf 7181017131) (lf 7181017131)) (node (lf 1513262256791027728) (lf 1116992771199942710) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1712305) (lf 1130496975964553252) (lf 1712305) (lf 1712305))) (node (node (lf 1543675923) (lf 11543085067) (lf 1071957877793341482) (lf 1543675923)) (node (lf 106114751783085) (lf 981879282806915112) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 8486484168583169130568) (lf 66526426882073) (lf 66526426882073)) (node (lf 69826975227967) (lf 1130525566220091472) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 981871590588432522) (lf 774704900767711256) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833759) (lf 1144037459110920232) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658223678075989245982) (lf 1008922871877861460) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326241) (lf 8191120057635816423436) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454623) (lf 15435874328) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 8412724198492798189612) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 1130494775330652172) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 7674701299961603538964) (lf 3244369) (lf 3244369)))) (node (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 7305703376888051138596) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 116558702215196) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 136352327729216) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 1130514568285077542) (lf 2056403) (lf 2056403))) (node (node (lf 1946329107) (lf 954868679756480523) (lf 891817192172601406) (lf 1946329107)) (node (lf 34638307581975) (lf 100062672109608) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 14227783764) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3219847) (lf 7674512144379207122956) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 327704) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 819749697295401004) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 123152416637014) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178801) (lf 8781559983183671934988) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 7114244120) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 8412580088802280210486) (lf 14027399365) (lf 14027399365)) (node (lf 16711999717) (lf 1130507970007253012) (lf 16711999717) (lf 16711999717)) (node (lf 3391835) (lf 828753600967917590) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 7969885235038023893014) (lf 1335429)) (node (lf 125905692565637) (lf 954848888546983964) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 8043735279319965663286) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 1130534358420930582) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 774704900767711243) (lf 7969903257133114802212) (lf 1302673)) (node (lf 3288719399) (lf 1116978477548617756) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 1035933474525855808) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114800375) (lf 1130525564072607792) (lf 17114800375) (lf 17114800375))) (node (node (lf 84022336846697872777953286) (lf 868363) (lf 7305793463174249873470) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 14227767336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 139652607492186) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 8191048000041778364428) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 100061329932312) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 900814490588217388) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 9371972930014716657754) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309887) (lf 7674566191972782178324) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1155205) (lf 3482023) (lf 828752502127362080) (lf 1155205)) (node (lf 100067236438178) (lf 8412490002516081475612) (lf 100067236438178) (lf 100067236438178)) (node (lf 14966972619) (lf 9371927874227233570870) (lf 14966972619) (lf 14966972619)) (node (lf 17114718383) (lf 1130494776672829472) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 109955994943499) (lf 7674701309857208188966) (lf 5436219409)) (node (lf 12819226791) (lf 9371972895929856196636) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 8486457146985404858440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 25502253148) (lf 1130525565012131902) (lf 25502253148) (lf 25502253148))) (node (node (lf 1261056276323049492) (lf 119853881704455) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105565801250972) (lf 125351037157416) (lf 105565801250972) (lf 105565801250972)) (node (lf 14832853149) (lf 981901273039814740) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 954873077803057176) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9150539918246993887276) (lf 1630279) (lf 1630279)) (node (lf 1603340847750594596) (lf 1144039658134257764) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260743) (lf 7674593213570546450452) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1638532) (lf 3391869) (lf 999900283084193824) (lf 1638532)) (node (lf 783720904639398026) (lf 8486367050803601473564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206729) (lf 900825484362317888) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 1103490771363348516) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 981879282806915079) (lf 891813893100847152) (lf 10134659219)) (node (lf 12953460909) (lf 94565113888808) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 8486511190180933402696) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563509310) (lf 5534689831825006821388) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 51129505521691) (lf 954848888546885656) (lf 51129505521691) (lf 51129505521691)) (node (lf 1144019871287591070) (lf 1144039658134208552) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862863) (lf 9150611997831264501844) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 855785093665898508) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 116554004594712) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 8486529189186280128556) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007367) (lf 1130514566540247052) (lf 15504007367) (lf 15504007367)) (node (lf 3277139) (lf 8191246162823429537812) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9887652997285959254020) (lf 94560952975371) (lf 891813892295540772) (lf 9887652997285959254020)) (node (lf 103915728511147) (lf 125354795368476) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569875) (lf 8412670166292385923136) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 134702523826218) (lf 1728691) (lf 1728691))) (node (node (lf 5704458261) (lf 1116998270033264704) (lf 891820490707484740) (lf 5704458261)) (node (lf 1396180759362191382) (lf 12885426216) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 136354476007624) (lf 126458065109076) (lf 136354476007624) (lf 136354476007624)) (node (lf 3285391) (lf 6272568601973985820684) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 125351036780568) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 105564659515436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332287299617) (lf 125351439925334) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 1026940568519524376) (lf 11476983971) (lf 11476983971)) (node (lf 1646789) (lf 109963377180726) (lf 1646789) (lf 1646789)) (node (lf 16711999689) (lf 1130534358286712852) (lf 16711999689) (lf 16711999689)) (node (lf 3178845) (lf 7305703369191469744150) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155655) (lf 3342687) (lf 882806692101259286) (lf 155655)) (node (lf 8338730055520019054755) (lf 1117015860944044056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 136354878750920) (lf 1130493676490096662) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 702640716170477700) (lf 9328836632) (lf 7231979450987862016036) (lf 702640716170477700)) (node (lf 97318390243469) (lf 954848888681562140) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995624981) (lf 1116998268757917760) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1130517867088445482) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 109960491614280) (lf 909835988728627270) (lf 117108525670533)) (node (lf 101717107859607) (lf 1026926274868150312) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 15033172054) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 7969669056758351577100) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 11543085080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 8412580083304722071596) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 1144040757645852758) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506485) (lf 7010456383720266088468) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3457383) (lf 828750302701420570) (lf 1335443)) (node (lf 1026915284114751620) (lf 1035913683047612444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1008906378532274230) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 1130500273828397082) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 981870486713761803) (lf 828755801064947750) (lf 1695883)) (node (lf 7449468971) (lf 981870487788011548) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 13422477384) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 134704134553680) (lf 16577781943) (lf 16577781943))) (node (node (lf 100066162565266) (lf 981901273039798283) (lf 8781541996272953114686) (lf 100066162565266)) (node (lf 16644513974) (lf 15435874344) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 139653010145376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 828750301761896460) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 12885426200) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 119858310889516) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 8486529217773582450784) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 828752501322055700) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 828755800662294560) (lf 11074117765)) (node (lf 26940786663461) (lf 100066027552796) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 8486529194683838267446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960177) (lf 1130507970812559392) (lf 16040960177) (lf 16040960177))) (node (node (lf 1319057) (lf 125351036780555) (lf 7969930279830390702118) (lf 1319057)) (node (lf 35737416622125) (lf 9372062967922403770396) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882133) (lf 1026930672914841672) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007261) (lf 1130534361642156102) (lf 2007261) (lf 2007261))) (node (node (lf 87421711769747) (lf 1117018059967332363) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341879) (lf 1035947767908483112) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034775) (lf 1144030862041071700) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 7010510422517748121612) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 1117002666804314136) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768226848774) (lf 1035922479141011500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789605) (lf 1103463281961631756) (lf 15369789605) (lf 15369789605)) (node (lf 3162443) (lf 855785094202769428) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 3539325) (lf 8191264183819008819232) (lf 352267)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 116561118134336) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1130534359360454692) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 1026915279751708683) (lf 7969849220534656024624) (lf 12013723795)) (node (lf 12282388627) (lf 12214255656) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 9150611991234194735176) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773386943) (lf 6272559594774731063308) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10478164982626875817996) (lf 1035913683047514136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 7084369473998944649260) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 9372062998708729348180) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 7453340366678639755276) (lf 3457321) (lf 3457321))) (node (node (lf 1008911880453079184) (lf 116555346771992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512069) (lf 9371981911925203976236) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 1130491477332590612) (lf 16577781959) (lf 16577781959)) (node (lf 3539285) (lf 6051252714582900473878) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 999900282413105174) (lf 548875)) (node (lf 6778298403) (lf 1144039658134208536) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385788735498) (lf 119858981978166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 134702523662358) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647185) (lf 125353654517784) (lf 7305793448880598712356) (lf 647185)) (node (lf 8707709976289488486564) (lf 954848890023739420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 9371927879724791709760) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 134702523875376) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 1138774) (lf 1071965575314260038) (lf 116558232961156)) (node (lf 105015642742935) (lf 954873077803057192) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 16643981398) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260685) (lf 828747003226963980) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615890572) (lf 1026915279751708696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 109962706092076) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 8412724223781565628506) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424567) (lf 7969687075554907602964) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3441003) (lf 7674566195271317061658) (lf 1089541)) (node (lf 30239724216359) (lf 7084324429206577840156) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 1116992771199778870) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 1130514567479771162) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 927837191354318986) (lf 1116978477548142603) (lf 891813892429758502) (lf 927837191354318986)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 126457259802696) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 134705074077790) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100066162565266) (lf 125351037157387) (lf 8781587036667273412678) (lf 100066162565266)) (node (lf 21072691242) (lf 116554004594728) (lf 21072691242) (lf 21072691242)) (node (lf 6241869853) (lf 139653278580836) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 7674566187574735667212) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 1008911876090232856) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 11543593004) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 1035951066711900256) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7453223277486374420500) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 7674638256163890004000) (lf 13221798021)) (node (lf 1400875) (lf 819740901202378780) (lf 1400875) (lf 1400875)) (node (lf 1513254010252492816) (lf 1035927976967716918) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941713) (lf 1103503965234642976) (lf 1941713) (lf 1941713))) (node (node (lf 14027071633) (lf 864785690750451723) (lf 855785095679164458) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 11543085096) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348761) (lf 1144024264971305032) (lf 53332287348761) (lf 53332287348761)) (node (lf 1810621) (lf 1130534361910591562) (lf 1810621) (lf 1810621))) (node (node (lf 8043492070650799079562) (lf 139647305891946) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 1035951066443415592) (lf 140200686117039) (lf 140200686117039)) (node (lf 105784551419033653416149022) (lf 9371927890719907987540) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 7305676342096147333132) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 14630469656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 126457260597442) (lf 8412697176895033917484) (lf 126457260597442) (lf 126457260597442)) (node (lf 1892455) (lf 1130491476795719692) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 972878684514615316) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1400971) (lf 3441023) (lf 828755800930730020) (lf 1400971)) (node (lf 26941055082509) (lf 8412616103305648078876) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 125357211287616) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 138001058676774) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 100064887128118) (lf 8191327243009885143088) (lf 7748434236364146507923)) (node (lf 20669825044) (lf 1008906378532012072) (lf 20669825044) (lf 20669825044)) (node (lf 136904298930389) (lf 1117002666804592712) (lf 136904298930389) (lf 136904298930389)) (node (lf 1148555359906676926) (lf 7231790286609372577804) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88521223397517) (lf 94560953106456) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 819749695953223724) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144036915530023070) (lf 119853881704534) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375405) (lf 7969885229540465754124) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 123151745466392) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 7379562420672666271798) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 1130496974890811412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178841) (lf 7010501420816051503126) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 7674701301061115166742) (lf 77978150488493595035746308)) (node (lf 3020201989) (lf 864776894657396764) (lf 3020201989) (lf 3020201989)) (node (lf 119860593516682) (lf 12214681654) (lf 119860593516682) (lf 119860593516682)) (node (lf 13355938164705535475754) (lf 1130514567211335702) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647199) (lf 136347495104523) (lf 7674737337554715590692) (lf 647199)) (node (lf 8707709976289488437388) (lf 1008892084881113116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544182333624451366932) (lf 9150593972437638709312) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798679) (lf 1130514568956166192) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830433718291) (lf 15033524320) (lf 999917876880851032) (lf 47830433718291)) (node (lf 9076653869361651925142) (lf 1035937872303685672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 126458467762266) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 864791188308672536) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 8265042159511796252716) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 8486529214475047567450) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 7010483405318030360596) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7453250302382673575962) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 774704903586414620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 8486484158687564480566) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 1130534358689366042) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 94567328481320) (lf 999900283486847014) (lf 5435957261)) (node (lf 11745452199) (lf 8486529180390187106332) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 954873077937373256) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 1130514569895690302) (lf 2089211) (lf 2089211))) (node (node (lf 48930482233365) (lf 1008926169741606923) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559213) (lf 1144030862041055272) (lf 12953559213) (lf 12953559213)) (node (lf 12839366271999406669852) (lf 16643981418) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3424537) (lf 828752500785184780) (lf 3424537) (lf 3424537))) (node (node (lf 14966579351) (lf 1116998268757737496) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9372063005305799114848) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1179780) (lf 3187075) (lf 891813892027105312) (lf 1179780)) (node (lf 7181033515) (lf 864776896133988380) (lf 7181033515) (lf 7181033515)) (node (lf 123709085573321) (lf 1144014369366818870) (lf 123709085573321) (lf 123709085573321)) (node (lf 130857723101360) (lf 134702523777060) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1812111379) (lf 11543863340) (lf 8191327239711350259754) (lf 1812111379)) (node (lf 11879702701) (lf 1008900880973791272) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 981894677043822664) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 1130534362313244752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 819740897712504856) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 1035953265466703912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 9150593983432754987092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 8781415867995595816972) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 868376) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 8486511174787770613804) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 1130496974353940492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 7969849205141493235732) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9887580933094851559428) (lf 85771235328007) (lf 7969786163542802956324) (lf 9887580933094851559428)) (node (lf 11068532859376786292772) (lf 10469687324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 139650862661696) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 1130525563401519142) (lf 2056371) (lf 2056371))) (node (node (lf 5704425491) (lf 105558888153099) (lf 936853188446388286) (lf 5704425491)) (node (lf 65425170161687) (lf 1116992771199516712) (lf 65425170161687) (lf 65425170161687)) (node (lf 123159866671304) (lf 119860995244116) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227907) (lf 7969660049559096819724) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186381) (lf 116553870016536) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171361) (lf 9150404810258172526636) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690018385) (lf 1117015860944044118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 7969930265536739541004) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 136347495612440) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 8486367065097252634678) (lf 14027399365) (lf 14027399365)) (node (lf 15504023753) (lf 1103489670777962516) (lf 15504023753) (lf 15504023753)) (node (lf 3440987) (lf 7010510428015306260502) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 8781541974282720559126) (lf 1597573)) (node (lf 94569074278532) (lf 85767678656540) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 8412670160794827784246) (lf 5436465227) (lf 5436465227)) (node (lf 7315742765) (lf 1130491477735243802) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 864776894657298443) (lf 7969930278730879074340) (lf 1433745)) (node (lf 4228259887) (lf 1144000075715493916) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785989) (lf 1116998268758081600) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 1130534360165761072) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 1138794) (lf 7674728344649111994430) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 704552) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 125359358771296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 8781343810401557757964) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1026920777309929496) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 9150485875051465343020) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013431976446263456) (lf 1035947768177016922) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 7969714097152671875092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3359091) (lf 7453223284083444187168) (lf 1220741)) (node (lf 126455515504802) (lf 774704904928591900) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040714443) (lf 8412724203990356328502) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 1130496975696117792) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187981) (lf 116553870016523) (lf 7969849215037097885734) (lf 1187981)) (node (lf 16040452263) (lf 1035913683316555804) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 954873079279550536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056429) (lf 1130534361105285182) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7114244136) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1008922871206690900) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 7969732107153134878732) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732825) (lf 109956934729752) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 9371900847131911159852) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 1117019159479009382) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 7969741118750436147220) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1638544) (lf 3416479) (lf 7969849211738563002400) (lf 1638544)) (node (lf 783720904639398026) (lf 864776897476165660) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085524113) (lf 8265042170506912530496) (lf 123709085524113) (lf 123709085524113)) (node (lf 203417570787410) (lf 1103496268921569316) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 936849889374634032) (lf 10403094675)) (node (lf 11879686289) (lf 1116987273641295912) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 1008916274808094792) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884026638398) (lf 5682263784414951669772) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15944730714125) (lf 85767678558232) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588483047582) (lf 126450951569448) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862815) (lf 9150621005030519259220) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 891813890684928012) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745649808) (lf 981901273039798296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1477229061188665412) (lf 1026915280154820652) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15504007335) (lf 1130525561656688652) (lf 15504007335) (lf 15504007335)) (node (lf 3375445) (lf 7969930269934786052116) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9887652997286160605188) (lf 105557411430411) (lf 936849888569327652) (lf 9887652997286160605188)) (node (lf 97318390292621) (lf 126454307012636) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 954868681233039424) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9224480056518695862450) (lf 1130507971483648042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704491029) (lf 1144019866924613639) (lf 936856486981271620) (lf 5704491029)) (node (lf 105015777091763) (lf 954868679756480552) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454554312) (lf 14227947604) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 7113867288) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305052832) (lf 7822284272944942678060) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944728738600517712) (lf 1117018059967332438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375413) (lf 8191029990041315360788) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 1144034160575987736) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 900819986804178998) (lf 14564335817) (lf 14564335817)) (node (lf 2040037) (lf 1130488178931875862) (lf 2040037) (lf 2040037)) (node (lf 3211615) (lf 7674638250666331865110) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p33443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc437a874d0e7a072c0a2854904ae2b12459c09124560acc35b88b29bfb37f402591948f9b024491582b30d6e1f34459c8b306b91f366f0809124563acc7298027178238dc0ad922d1d1a1b0c35f829503ea39e41518053005602cc90d80630d7202ac0dc81b508363b6c70e8ecf2412036c28487cca45f216439e522d9bc202449158eb31ca602cc90d82b300c6099c35c86b704f609947338027005600cc5e08e3702b601d438486f10e7648b41ae80ab037206d420d8edb1c3a3b3c06d8509028948b604888b324571b0c35f8293052e01bc15c9224a453024436186bf0d6e026c04e809f06ba0b6c05f8293244f0a5c912c1f704c91ede42b87b68f9b051404c873d0dfb216438b4009828a1cf43a086f50dfa1c5c3e680990012102a759c1ab0d6e0acc1ba835c8123024475952238e9a072a37cc0db00a21be2906c099241a1d32910c6b911c301b40a840918d6e23840488e9f06e20d7490fc09d05c5487635b81ab06e60d72048c2231d1a02441348e6704d6482c6f046f98e2a1c5c38c86f10dea1be43a6873d0e5a072c0a28547023d482e02391fd817e015a5e0c1b123d5238604f82231d1a02441598e9f04d2399c1358de1008e015a3aec72f106e1d72391c74f04b32164391409191c23acc1b88e9f04b202448fe86b70442399c1238e7917820c0c1b048e184b21adc5e0835c84b309644704bc1812247f415e82b31cf23a7c12382211ccd238635c88e1013a06e40da81b103563b6c70e920b1d9e464476384b51781481e435883e91670dc4759422380de088a30ac6ff0ebd096635c80a3015606e40d88edb1c6e142490e40918d721adc5708ad5012206e49038eda81232b7445b82231d1a095c12c91fd175618742d388b3116a1ae456a86b715c2024419f921f06b20d74179809f057a0acc73c8e9f046a1d6c37c87190c2a026405a8de10dbf00f402b4615a412102436f861510da20b642f882ca43f3acc1b18add116e088c7468257116622d435c8ad501220dcc1b88e531d3e02e4908841d0812487620b8ecea4271d7c04c86ff0e3908a635c921284470ae41304091a436394c0488e370336387404a8eb28443088400e8228812b1adc182837306b1024690d8e530322024404691fd17561ae4036815102aa05b40ab816f0036009c6fe8de1006201d438586f50eee025411182151ccd48561fd805c812b486c7298191012a023435b921506ba0d8c1ba82cd1d3d486e0c886b90326065471b8e1d243301b4909521783e208d290ac1910d721adc05280ad242a15bc76d52158d72068c0cf8e1d1c6e484e0728154a4230b34907c0990eea483642b8714a41738dc729920b0d861b0435c85091472062c0c480450111482e0ab815902b637f46f080450109482635c842d08523b1c8c88ecea40f153456952058d6e480e04e809f06c148060fa823ca3fb18048fe51ff8a8a16728fec05d23f71afc33986630082010c2e651f9819247de021805aa3eb1a2436d9141a2821aaa8f9c38f079d47c600f802b043d45560219154a3df1a4436d870790d21c1c8f6c85b0d7947ae35c91e980da05528a1c4410add2f2e2688bca86b71a248a1435986b602a41ac51e78c721baa8f2c3310f221c1c42486aca38347043c841ff83fe080433f4705892a1f94357870510a5478e34586aaa3c305040b251df8d121b728d7d1af0f21477617691db9096476642f8780901b2034381c703109a1aaa8ebc84d0e061e941b351d590921aba8e9c6f10fa2113a8e8c697077e12e28e7c6a10d020c7c35a51cd83f200b28e5c7070f41472634a86dca38f071c1b4478b90d61e2a8e2c1c306d11e0e3c183690e061e928e1c869238321ac3bf41fb85da1af40fd8782a37f046c17d51bd84660be28ddc7470fc7213c3f147f38fe621ac3a251b98d6e1a7437551b78f0e04f439cc7050e7146d61b883730cae1b2c35985a0a3671fe44088798a36321ac3f951af90d621228d6c7030f1e0bea3f4c86b0fd146ae2da867ea3531d1c8d3c84f0f05469617082d9015d468e32286d08b6b009c01485b4a343046c25d519f86721b4212ec2b904b9467634a834505f1466e262919988d2124a8cbc44122d946560648056a327101402e519180e210ec1c9841aa31f0374084518d8212009c112518b859e46263ab88570ee9461e04e80a10acd461635b9183866e1b428c0c0a1015607828bfc0c700b145f63de917b906e1cba2eec3cd0bba179c33f5179814e00b28bbc6bd103207ee427886083f307e40fd867ea2eb10ec1e551738d3a15928b8c0cf22df100402c4fdd888a02ba7bfcfe11efe12cc7ee516d835a159a8b5c41f08a145a606381a903c1459e063805683d3031c1fd805883c707a404e81e2a2cb100c02d51638d021a7435a51618192016a8afc3fd00b5457642b87d0a2b7165436851598b0e1b422b4c1ad03c21624368441380e20e4420945658ad202ac2b25157835a163c21b856aa2ab032c1fb8058882710cc2095153886a0fac1e551518d7a0d9c42e885f0f45453e34784e70d5d453678181351ed1452e435885aa2930aec13051478d5a16f48a2c84b102f217c40b445788ae117c05751438d5a1b6c8a0c849227f21ac434513d8d1a1354357513b81da053a89cc68f0d5d11de23b8479005944de1a0832e848b07f415b82448a1b14ac2a3846d0a19) (ReplayFast.packedGroup 6 0x27491b487381ba04aa426c1b70259203636186c106fe19342ce47918562480237ac6f5041249e237ac6f50d6e21cc4bf8791101a06c41b082b917f20dc404a86c30d7e0a3c5ba821124f120365fc8371101a0b04946480d8d7230e435b8c5706c206e44068e348f231bd4439897f17f21adc4d08e111c524ad40d8884d1c8a0d840568eb08deb3a8437a897f0d6e315c198879110d61dfc42482ed240a315435989a102663aea902c6890d59472e03686b902aa054436186c1004e006c06f821f050e063a5b1c86d0feb217c3fa497f96c61a5404a91cb06621e443ca879b10d6213c3d5877f0f1e21d417582f9042a08cc902897f0db948168e492050bea1ae46cf854d1b05481635c8d990a9a35f28e5c69523c92d8e35b8b631b8a1a3c8f2519d8036015a748cde506e6387c0988dff008248125b1c6b7012a0cc43c8886b0efe2d8c7508e2903620d8415e82b31cde48ec7484b638d82198c35b867514260bb407880fd1aca1acc2534873812a1adc43983310f221e6c43587ab0efe212443a88c916c6467417582150bfe36f28cec3310f2a213c3c7879110d61dfc04a91cb233a48ee12382ea96c71adc6e291c912ff1adc6e286b91b4a15346c448c98d1e1ab2439c6b706c60d64715806d0dea1ae44d0884d1d7a06cc0aa801b01be37d409891671c8d213635c8c390d6e315c406c54d1859025695c809516161adc5b18343037a0da495b87a2812b4ae404a880d1c560dcc714480da5721ae446481a702aa0eb691d8150812b025408a92b9037a1ae45a486b716c6232433b866b067e0d1c57a8317063e0de44bf8b610d120eb40d3815103b62d442a4852b09ce20342c04781909e21321d6c6b716c61a2436186bf1c4e0eb4357884b10be1e043c982eb066a0824134824f051e2b721d6c97f25721b043318675098213842748b33163212941d691668e3b1c7404c46f59c5608a47094095a5721ae45a486b716c64a8470882ed0dea08a404a897f1c5603e41a18a291616076c9518b508deb4a8470882ed01e20bac10492b90d861b0433186bf0cea37fc0d386f51b9625fc07e8b33094e21cc1bc8e0d052e09bc56e487389821ae45a486b716c62c2c1a18873167d4a869508e10a547159495152a18d6e2d8c3bf886b0f220cc41a18b0b25422bd43c487ab10aa4ae446486c10cc61ae433a831f16c225fc34486af0982138427384e916662d4458c84a7094a07540ed83ad02a2463c6ff52b98d6e2d8c36186c125720cfc1a1834716162bd41bf837d063e2d844bf868925760bb43c487ab10aa1abc26084e709d22d4458c92bd88ba168295dc97f0d861b04331867501e203f407c8b33145212ac0c780490186015a708ce11045238a2439c69308da153425d86dd0fda204443952b98d722d2435b8b63167e1a4c2a686dd256e21b23f0c85f0fc14ade42f879306614ad60988e29178237ca959c2651cfd4ac635b8beb068e2dd2650c6b725620d041a38ca0a5631adc62b834317f1472e950836723961e42957c1db06fd4ab6349854b0db94aae75b842b1d7d4a9e03692a6a55306c41b052a784c6098401380a923d54a960d386f4a547152471a4229835e08a2950c34706614a7e435886923bd4a7671286111c5d4a4e0209292a53710e40575299807e4a4a94bc54d1c35379e05f925c9783037c5e04dcf9b9e379c6e481591b99379e0b0815b1bc9373e6f38e1f02be373a94acdeb0262381a949c6b700ae017405085fb0c8548f635b923d0c854816182920500ad4a4608e80db01aa3792947c25b01321bf43b44dd39caa374c6eb528d8d7e4a2e9438656a51301048c9528781964a16201805ea5071ae474291911d054a060f885d304751d6e423875a9cab09bc1358e54a4ff00fc8c9527d803a47f293dc051013248a4092527985d64704198527790d61e4293ac0ab06c1105e0388416a4e70bac938d1db0d5949be2b78e8a8eef01ac044470b8eee1c2a924c7690eef1ddc1674eb18d721adc71492491d61374e1348dd2a4db00fc8bf5249a4924882761ce750ba63b0a935c8590e15483e90782cea297197c35e914b107d1c1e38386dca4d316f4903c65f240e205290dd21b0eb5499e0ed8382a4a3014c92852658882492a931c19302b6498604c807724bf1c5442b8708a4bb01ac01e8084a4b7016492cc6c30d8200f401f818ca49f10cc9275257885610bc76152558e320262929c8470f751d7e3af88050f7d39ce02980551ce549460f88236a49f01ac35c8416a49b0e3425a83c8a4971ae435b856ea493076c2b552478d7210ac2178e9723223a52114c06d0451491671691911c5d490e06d8eb2a48301048b2523f817a10943be523d883a1df291dc01b03ae015a91cc075059a1c2c3bbc8590eed48de01f8056a46b01c4919c433015d48c600e8056a45b48a404c4eb39d660262396c8470e5948a6396921b908e1c62759c71b22f604723bec0990e3a0b4437fc6ff0ef937f68ab8656916701940338e248e53215c3944741906e1d023e6c2151ae5024604892290dbd1be603580868deb05bc91046f18bee0892048c091014622ca048cde1012248ac7598e5301660acc03186c30d821afc9168e8d052a1f3445981b9036a06c476d8e1d1c6e062c0ad86f1026237f2378c0db00a2482490d86b70df202641518e79047a0bcc08e87290e56)) (q (ReplayFast.packedGroup 6 0x486c04c52178546485a49dc0911ce21ae4339866b077a174c2f8893b1b3e02bc1578e7f05ae09545e8531385ba0982988ced51d160344984530f8fa2114a986c7b9261721643e4530980de0abc057530785be02ba982ce6904fe3752981cddb04fe39fa980c57125ff028433b866b025a079c1bc8314a5b304a40ce80ad014e019401380d301ba09940a2832d25b148a604c9229023d4bf635c841b80e2106a97dc2b1015d4be6746827f1bc117be15f85eea4bf1adc92f52eb833a019497552f78daa452a92fc2bf24bd4bd6056856ea5e710dc2b752f1853e0aa473552ef8d721adc976c4450add4bae06d92e985ea49ea13fc2af04fd4b9e307914a9d7f0bcc1b0409181223afa972c6bf0cad474e04c91d30e294b8e03782bb04ca00ac35c843f08354b8638d8837100639fc7418e3f1d163a3436b85510ae215ec2bc8e871d120fa4232471f8e3e026296fce1b0a12385a96dc8470ded4a8695092daa5bb1ae475a8ebd2322142475b5283a506142474552db9cfe0a9c75f52d99c7e05646f7529da53a38da96bc611081d4b5604e80a3010d4b4e35c86b70dae142455552a1854a4a826e5c57b1b954b069608ebd03563942968c79108a517be35b85ee85ef0bdc8a55257a4ae3b1c2138ecea59f3af40db8e12a59b1c5404c52cba5460a7c73f52458d7210a42169244a593192c71352c7a58e0aac1568e70a58f39e41548ebea58b1ae435b8e7f1d0a1b5c2848da2a427484c11b52c384ce098211cc0ab01521adc32185cf0472462416952c1835a06e472352bf90be210432f4af98d6e0d0c57c52bb9c6a06b470f5225868248925f9c6b90d6e2fcc1a38c8ea5730de473752b585ba0dfa959c0a9014607ac0f892b2a5633a3461c8e66a49f1b04033806300d238fc6eb8e852506493c25a859d1d0e15ec49652a3854a0a6c74945ef8bde190a950c2ad1d194a661b282d2a52315ec229525f8bca190a904c4312411486e90d8238a44b1ae435b83431879383674982f51c191bf600b80990dfa1bca906c06f244947ee06e91ca987307dc61c51cb836e04a28aec32d1d191ec642387b09d2307dc1494e45835204a23e0c79f0f8109fe035827f04c138461fc84fa9c0f48146fdd1db05d5379692f80989bc71c5c04c4dcb8132114c8ae871498af39ec1968e928deb01bc37a4c3980de09ec1314c238d520c9a5fcc1b5024d2fae2a38dac96eb3ac404c4ac585920daa527c34306cd284e36186bf052e0a541578264929f217c3c948938be60892044c8930112379435f803f00ae027c06592990cad225601f9166912702246f28891807e46523b6c2ed0f121eac42a92048ed71f6c3cf87128e5f0e3c1e546638eda201438840958f021e92044c0891c520cac07886c10cc619d404a8151094e12ac27882878086017204ac6c30d82063492c91fc811338a40788089012a1b0c39780f9050e388410a876b1c4e091c7118307060637fc1bf8133018e38cc406c40500bd1dae36186c106f203240c4805723f62ae2143ce2901e23a44143472f8e5e388c3b58e2124f20cfc143476b812a08541238a0d1c4e47ec8ca472f9126225444886b7142638a404480f105e6025418383031bfe38ac0d0929106921cbc41b876b050e3884105821104b6389437ac1fd056e0992143c6c3050e38421d6c84b24090a1e07886c30d82198c33a804f008e12ac0c6815182a203e407e8a8e82a3279c07f896881131b0c36086b70dea39141d681bd011237940c48151068e2b1407c8bf882a31b0c37a8ca1067e0eb40de837f011239143608189149e373c0618c230129022636186f519420cfc1d681bd06fe391404a86c10d7201b40448287036605440c780c318451e462b88564850f025437a8e45075a0a1c04487911bf604c44d047918d7230e435b8c570a9a4832143c6b70112315c35c8c39045206f4650833f050e1e440d98e1b0dae15244068e1c8f231b0c650833f037a472c1bf428784521b0c650833f06fe381c10882dd16e9022611486c319420cfc0de837f0d6e0d1c5f580891c121e444a78e06811308a45f592a3013a0d1c03686c319420cfc0de837f0d821ae435b82331b82372c0a9818f011200f4950408980da1b0c650833f037a0dfc02382870111372e04e82291bc601b435b801b028e4a8456281611b960a1c04252a384522fac1a3806d0d86328419f81bd06fe1b0435c86b702a247ac0c780270036030c94a8e09046637048e592a18d6e381c10a8dbd0bee016a94ac2b1047937b63568deb8d7a212c42f885c97d708a417a86b7068e2fac6f6813114252fae1a386c319420cfc0de837f0d6e1e445f592b104224a545094beb85ba3282477c7850ecf20f43b343ad8dea328419f80950d861adc4778347075a0dfc70f82291c060bd471e87911c76253e10882dd17d50eb635b86f5068e253c65086b91bd6069c1d691ea9bd71bd45fc920d1bd6046c0d48dfe9bd71bd45fc812d241a046c6ff48ef91de391437a8095018e308e36086630cea2fe402b8041008647ec2558c491846085407e8dea91df23bc72286f519420cfc36186c10d720dfc70f80c900ae4a3600d803d031e054a91dc0df12fe47aa406c80d1885483635b8c2d068e362a900d20d03993ac641b871a9c8b1bd4650833f0d8600fc708c0570192031c1bf4bf98d6e26841a38a1292ff) (ReplayFast.packedGroup 6 0xdfc35c86b725da0cb4360859d1cf638fc7458e8706ca06ee2bd8c6c80b319dc33586b700b2028c0548191037638ac7178e2300d2014c1548dd5253a38dc61c827f04c209942158e211b9a099c00e8033088e02dc0598e312576387c36b81a922e20c746ff8e3305ea12c46184dd5858a4b22629c6c30d82376c0c5815b150130f60209194982b02cc93141bb80b206ec04e8c14986f1b5c2bd8d94982b0fc402f4bf7813a1b7a553c6c30d82062c1968e3f1cd2375c705815b05ea291a0ddc06500b20644739864b24ae4b1c0dd8eb71ce2024475a92b3071a174c5538e1301b62fdc3088e7f260630e472c8033002e1bcc42c87170f72026492680b325812fde3358e710c96024475a85d30ce617c436186c1244a14240a08ebd157e06b44bf8188954f39c432580911d6a174c33586730be21b0c36086b9022a06a49678e470a1248943088e7f260609fc0ad818b154906ee32a866b00b2192c33985f10152028c33b86b7037639d47678ec3154e0c7470b82f518a60cb41a18e8526262fda553cec90d821adc0d481b71c921674766857b0dae36ca0ddc0590c964b1c33586771d8a0c740dd81ad154e01cc13f8c15186e0cb49824c3785ea0cb47054c15865a30da553c66b0ce617c492b8e730d861b0435b818b154e30546ea8e3d02b6291c1a38a84982b385460a4aa7865a3b5a0ddc6770cd63b1418e80590c9619cc2f88e7300ca02a4051832d0376496c61c827f04c20994553826703d6036c61e8e65182a142470a92b917e53b1602c864b0152028c0db832d1d8a496e9628e8a9daf019476b92f92562394c05b803324c53b1e064801d1c3b0fc402d4e158d6e0bd470a85d3068e34d260ac6b7182a305c3158c1a987b019470e8ed725f24ac476380db1879016602c806f055e3b167628264a287034476ac437015d3b1606492309ccb3b547628e651bbe30f61c68033016e01e400b92db0e192a9e35c86b725be34741a38c0e888f379403c405980b2192c94e819d06923adc73f809124ca18440a1922480b31ae435b864b253a016461e832d1d6e024406486111d42450c223856f077b0ef435c92dd1b220fac02d803f007a49646e78aa6888f1104223514381920de498d81de987b0164325929d0cd619cc2f88c3d1d6e39c475a80910192174c308931d244930f6325931f00b3192c94e86770cd6016418e86b90d6e39fc7428e691c163a3417a8c37077a450c61e4c4f807a016a61ec6b90d6e3a2c94186d7187930de74686b90ce619ac35b8e830be24ca461b8c53189e24ee28585070daa183c304914a80b349bc02c864b253a4c4449d9265077a032435c931f1d6e391c96e80910c2236441f5925b25b22a9c0ad8dda9b233af472386c10d72167475c857b1b214c7e196929c927719ac33985f101920cb475b8e711d6a024449d85d30c224c760a08abf2637496402b529da53a0222988d26f00b24c74335864b0ce622cc02c844724ca17c47398437083a0284988832d1ce23ad439e8091071a174c04c86110e32489442381410f762afc1e283d524b5111e22383bd086a4c6c98ec32d1d6d4c6e360859d26360cb475e531b8d72142498f832d1c8e02442bd86111b214c566d18126a5ff49648b3526f8252368e00d91668e7b3ae405d8e4680b34c4445986b90d6e3a147128e690192014c98d8e8d08561cf402c8da301324bfc0648e250d823a2c962916700be49641f583ef0b3245a26d1c6b90d6e1c6c41b880324de3a14746842b1c4a39fc35c86b70dae142496285510aaa27fc2b884cf22d23a241f7925a80b33a14746842b1cd2014c98886b90d6e368c04c805925ff455c99b8e8680b303243608e8b258a0ef421a931f016e375c01e805907de166497f52c59d1a19cc3358e830be24ca49624da39d1a10ac7348053019239fc38c871b108e20dc3dd88031b464c541c69329078a0f5402c9301803604a26d1c42b0dae142498085508e7b3a1498d8e8d085639a402980c91c4a4c444598e3f0e7a368c04c92e181661b7c6eb52d9807a45826d1c6b90d6e15bc38d8837100638fc746842b019239a473f8e8b0dae14242a8857b1b464b8239ece3f1d0a3a342158e6900a64c44339866b0e7a026405d8e87263a10dc21a93291d1617c4962473d9d1a10ac734805301921c6442387bb0e7a3a2c98a8437071a4ca474383c51d030f541eb91f71d011cf638b88590e7a4b6473f531b81920ad498d9339815e0084094531b9d0a1934743841f1cd2014c98888b3088a110c98d8099266f02dc6eb9335807a47f298dce851d060e347128e8b0a12107c459931aa6234c4415282a31ce14c469888e7ea5b3142496c4727906e1c9a999c41d084e17bc75a533186ca0722995d32b1c394cbe565834315c14b2e2f2823ea5474a8c9658e7aa65b019c93d44478caa111a995c6111c154ca674685d31cd14c461548e689c3706840d28e1b045238d2912ce7101221ae4339866b0be23ad42e98d9e9b471ae4339866b0d6e0ef42e985f11b461b5c9884bf3a44a2fca993c36517e5491e9238e9ea64b098473f532382ae021a990c099071a4c6a98fd31d065a3ae421a8eb4a63b3a1c21a8e82a6371c5c42c87c908154c661968e8aa62f0e3496b53159d1611047414349833a067c75e425788921b040de857b0b3a1ae435b8d951b22095c1a48e7ea437))) (q (q (ReplayFast.packedGroup 6 0x10a472386f50c9a01fc75c873d1d6a095c02a93208113016437a8e6500b2192c37a865501120cb47434089a6321b042ce86b90d6e14241968e8d186e38fa03fc4430bdd016603f808900b209fc17b929c80b3022403f8e2f00d201647158e2325e2057471386c30d6e1afc70a82f71c423894147824704d24cba0aece2b1c36389c0298e35248a0d8c70a8e21048e183c99a8dcc811301fc71180531c5e01a402c8e2b25e2389c361837f1c3e065c05c815d011238dc21580990e2a215c3ba81c525c9022605c8e2b06ca388c02980890a6e109c20f84091c5a38c499381bb05e608e4932453780d202e40cb805306ca1df413385371c4a184e03791488a6f0954044415d80b201fc71586c306fe388c9788e271c3e02e47178069032e014c71a924501321c5442b877506ca05740e2d2990377032c12392411c41057671a8e1f0d8238c42ce81ba80ff016435c86b70d7e071475b807f0a6e37f40ae453782ba09fe0d692ee82bb39c475e85091d26385472c824705ee3a4c72c86c30d721afc73f828f04d22b5203fc1c500b23adc0328e47032601fc9558e931c8e02e47388053053a026438b88590ed2024497280cb080609fc02d8e7f0032057213fc29d03e2184412d826904d639649058dda82bb032c36186bf0806490402d801d007a0a5c131407f9d26391c05c8e71053a014c35b815d088a01fc065853704fe0a0472c81ed2496028c05486430b9e08dc3ab88570eea0b3c1338269264914de35c86b708ba1592140c04100b509fe123805b0082396203fc4451d26391c05c81931ce20a7402980650d6e3ae4709871510ae1c2492580a9013a190c76b8e891bb600bc020815b00fe2fdc72a415d8c92391c0c980651d2602e4029829d1d7a10a404c871b106e200c38a88570ffa142431486c10d721adc75c859d1b2215ec6ca854f0d261b6c434886d10d6217c42d879310820cbc30686130d7a197c0ae84690a6d071613f80590d7e1ae435b81c51bfa0a02285c50b0a0e452a140c1c505020bdc7324281838a0bdc140460f84de02d490842f780de031c70a8057003a00f450982628503071402c8e72838b09fc02c92f1033a019436186770cd61adc1bf86d5014602a40e28e751d2e3b3c724805306ca02e438c8ecd036e0c7470b8ca105ea2fec19686311d0a4b0c3be41c58daa02a405186c300b20dfc13f86770cd607140db831d0f7609845fb828105ee38f47208e531c0638ec17a824715f2298a17bc2670cee19ac18e8bf30a0e142c978819d00ca315c1b280b919421024647860f0c12377c70482f714c5377e029877c991f39e47338053048e484262bc6770cd60c747358e9f1c1a298c35b83431835298e5f985070a161adc7198ca08f7719dc335831d0d860dfc9788c570f760cb471f47bb97e6141c28586b706ca02e4650840926564574308860f0c1239a417a92eb17f61a4c8a541c58d8601641bf827f1d861eec7358e41248e3a7c74e805303891b56361805906fe09fc978819d00ca1ae435b86d51cea3a5c7678e4900a60d9405c8e650e323b34531856f083a377a531ce971c9202e403286c30d821ae435b8ddd03162fdc0ad80ad14c6297c2b586310ae2480238cce491d9e067403286c30d821ae435b92090dae026464787150282215c531874d24b2062c0e680bf0af615e4764916f1d951b5602c827f0daa1c646f087ba9c67183c30492f717f5378635c86b70ade1afc5534ddf80a601bc056843704c2099c140923f2422091c7304a598ae202fc01e932303991eee02c827f266a1eea47fc6d7191d1eee361837f0d821adc0c58bf7013e377c1b28a590f76014c47f86d71ced377e36186c10316394c72892d3246e373a52cc6b90d6e0d943dd842b038a377c49dc15b14b2298c49d8a5e8f771ae476d8de10a12056c52c47198d860dfc978819d00ca1ae435b8e6b1c82491c74f8053038a3a74719803d017e15bc029843708823a6474a8e13071a174c38c88470f76016c1ea83c49c671ae435b92f517ef01bc36186bf244e09820e2d2f1033a019435c86b70a121b5c64789ff038e07142a880991d62200a36ac05904fe1afc1618ec30daa01ac05f80af154f10dc32b46d580b209fc361837f18ae1b040c5832d0d861afc14992f10d721adc7468e691c7e375c029836502b62dd452c8a2f14c6297c295850b0c3e1b54973427f80b209fc35f86c300de0aec130826503ee49f414b427f9cca1adc13f80ab0152190c55381ad17ee027476b4bf780b238ca553c27f17ee2a9a76bc03d1d112a9e33b866b04fe3b0c0db831d154d3a262fd805a84ff09fc732c32d1d0909fe02c827f1dae0cb435c86b722ae4bc40ce8e7b1cd23a2c02984290a12399435c86b722ae3a2c06780651bae02d404c871b106e200c97f81e10ae2165c2a78e89096212bc7058e83025200a48a94ed784fe10e435c86b70ade3b0a5bac19d00ca1ae473d8dd71c7e056c05a8365039a297c52c875308122dd2762c71b01313b0e361805906fe4cd436186c103160cb435c8e7b1bae38fc745815b06ca142452c427f80b209fc9778e739c66399601e91669c670cb436186bf05261ae473d8e8b0a122e9c6e98e158082459a61cc32d1871384e20f8099017a02ec7204dd581ba04a261cc6c10b3a1ae473d8e3f1d163a1c1b285090af6322a13fc6c300b2) (ReplayFast.packedGroup 6 0xcba12dc26b04b5328621a83ca991f15f40e54c578182077a629c43508c90a2e32786d085130a2c14486d0989f17fc1104c398d021b4261bc4b502492fde3e3922297e7123c08148ff91fe0d5a5bac7270df52be6373835894c71b9c1b04a59808e1be2113c1f9044d284e380877e927b010402b493b8dce0d7247fc2c10dd122ce1c383c4852300f437c428d85221b34146418183020212435c0c10eed21a616083568ee31fb43b84867836a04b2432c0c50df1198e062877684b701d4331825a90af0a6c42b48638d7a1ea41b448618302060c368485f833e1f1a42ec2f910b71e2c3bf4859853609a442bc1ef2492096a427c79d101e15fa423c29d048e2102422c0dd12fe04a2420c0b5006609bc4204843819e119218dc77d02f7469c1754087808a05ec0434313862619c418d475f8ebe0f12004c069001121060319238907f014c909483d80a6486a41dc423252120e62a2924e906f0a7c94c483180d24b5a415c069262d209e02a9280904b10a49264821809646321dec1950779206e025821e846b014c11a407980c601e203ec06300f9096e033825a828b01940a243c580aa0f1203ac06300e91036034840c878701541e143c980aa0f221e3c055078d08ee029823a846f014c11b412580a2049208fc051023d0486028812082470144091411d80a20472205c069081501de031807680f7018c03d440f80d2103a40cc84f10491e3e427878e8e6f213c39b4811909e20623c9c85f0f251bde42386f68fe3211c3f84725908e1c923e3c85725991eae42b87c68f531eac3d4479b8f561e6a3c4c7ab0f111dce3d587728e971eac3a5480f9022203a3fcc8110ff11fb640887ec8fcb20443f247c590221f123a4c8110e91201e41e8830900b20f441347c3907a1f0a401c83d10351c0643587008ffb21ac41547dd90d620823cfc79f10751f6e3cf88068f9f1e7c3ed47b58f3e1ed23e4c805107111ce41b84728f7720dc4014753906e1d4a379c8590de51ebe42c87ae8d7b219c35e479d90ca1af23c9c85d0d791e4643186bc8efb218435e465f908a197a3b8c8430cbd1c0641f865e88e71f7423940178e02005a37dc6fb002d1bde37b80168de71bcc00b476980a6485a3abc6b723cd0976037825c811701ac045441580e2105220cc07108310996037826484bf01bc12f426180de0982131c06f04c51bbe35b86ee8dd71adc37546e98d6e1ba2376c6b70dd9129e34284a68a431ae429045238d72148a292c6b90a49147e35c851e810b01ac04245cd8d061732256c685095912a634284a8894b1a1425244ab8d0a12aa35ac6810d691cf6036913a829f01b40a7414d80da05320a9c06d02a5149e35c85268e770e4c8ba471b8082458238cc0cb248107a602181e88e2f1e1438ac83d0ee1061e19b828e824f06a40934185830e1b3c0c246df83524c5236ac247059d0b461b282d0810f01ac06080868c631f44228460f8b2e078a2f7c1ad0b1a078229bc29f05a1111e402879c88131b3c1bd41558f3e1f3a044c8570e7501fe03180b504de00cc03a405980b201b435c807f034e368c0aa407f80b248ec04486c30d82015c8fe809d00fd0ef606a813102390d2601391eb04af00740e2c09d00ad024601483b8811300fc03686c30d821ae4946407f831e488202cc0590dea0224717929d00fe38b402a8427012207147138e2b1c52031c37a8e25054a22cc70a80571c42006c017803d04d20d246e68dff016a068422341c58dea38ac70f81971c4a0a9471380b906ca0afc9498e2700fe38b402a82bf0dea38944598e2104d2179491e40918112016437a864b253902260e280590112024474980c70dea39fc36186bf1c2a015c72c828f007e00f492c82691bea095c6ed41c5865a07121a4c1a9060e049a13fc0c700ae007415f92ca838b022402c86f5038a031c73d86c30d7e385402b828f007e00f492c8def1bae374c12bc15f146507160448059012303341588091003a08fc2fd805e813306a40574091819a015a044c0590dea22cc36186bf0112071475b8e931cfe0264048861104ae032c201805b007e010401e9259051e374c6e78a3e84af071475b80590dea22cc04492e501334ccc72381931d2602e437a92a300fe3ad402a80990e2e21643e4838d24be111475e85090815071602c86f51cca016404481c504ae0cb413f42f78196459213fc0cb0d860dfc37a92a31cf63a3471f836504fe0fac6278e3f0d861b0435c86b7031624ec6eb427f8dea39ec71f836504fe3a2c05c842b033a22cc35c86b71d06015404c871510ae1d3417b806b14b2159217bce7b1c7e01541b2827f1d161b0c36086b90d6e062c3c88b7484ff1ae435b850911fd095e04481c525c908e604e80a10add0716324805901121b0c1bf86f524be111461c415d87aa016a044c65501123adc02c86f51cfe192c04886110192391c3608eb918a600f402d84051d7616842be8d228113022402c86f51cc9022602c8089065a032437a92e11c7d022632a80590dea22cc044864b033a0cb40ae41bb803a4a520aec6f525420ac47468e87085605747418ec70bd208fa0aec0c90d721adc02a80990e2a215c3e892d10dea3a02044c0590dea22cc35c834901123adc73f8e471d7a0324214850902ba02449508611127a0ef475a93170f92216438b809901661b7c6ed415d9d7a)) (q (ReplayFast.packedGroup 6 0x4e062ff8224a6ff0a7441f42078cf219f4103537d835e04a29bdc38707b20f0a9bcc2ab046d4dde2a184a4a6eb00f49b05215808648529b9c01f004a00ac23b84a8a6e3107c20583a30f621f2a9b7c44307994db6050809f0dce190a9b5c39108354da635286ea8a3314648f45367873619fa9b2c51b23214d8e151823aa6c302fc02d535f875e012c2e6535d82ea044a9adc33b031639ac06f91e8a6b310fc1cd8414a6af074c99d53558ffa1dfa9a9d35312ca03f4545535381f203fc4f14f799f5a3ecc2598f78a6a308fc01180aea69f212c40b85baa69b143c3f9c7f302cd4d2e32291b8a69318e435186e8a68f00fc02e534587424d0424b865d0b824d0e97782eca6831f9c99fc78905dd4cf62d385baa5a3196c968533b8a82167299bc6a5069a1bb2957c6cd255d4cce0d5924ea65f197424485c09c5738ac0c4409180360242995c34506d14ca6024808aa64f429c858861121714c9604d93238032016a07dc53501f64b4a98fc33f0eaf1a8c3ab531d84de3d2a98dc07100da14f4291531180d6008400c806d259214f49885319a4ae160298bc60509ed3ad63468eb4a62b1af43c4930ca62701ac010801900da4c46087818ca61b086417553078ace1bba982c629067e1baa7c2cf951f0a056c77552df8a724b7a981d1d905d94bfe176878910aa1aba97cc6290dd54bde035801900de008c1128294a5eb13b425252f18b7a4bbe4018784a58f0cdc035806f05ba4b1a975c0f905d94b7619c806b00da4b72973cf9102b63b8a972c53903c14b868ec82eaa5bf01c403685590a454b762a081db0315247e30f891ea5b7136c96cc46b09294b26038806d0a764b2296bc0190136015a8dfc69b237d4b4e23484c909294b4624a92cf85da4b363c487e69c7f01ac010801900da38fc0c252c988ea14922edc5db0cfd4b1e3128292a577187c12a83350c2e201c3cb51ad8f22200c2dd4f97852a3e1e00c802304493ca67c392bb1f2e057c794478d929e1e32814d1ad10dd3e1e7c39028a58b1524287485b90b60bea78cc16102b23c627eecfdd0ef94b0e8fe8492a5831b3c1c14f879f0e058478852bb82b2056c7764f3182be3cc295cc2b703fa08fa959c2b125414ac632c865d097109d68ec879304ea0bc28f7c61f0c5647ba955c61f04aa47b493b832e840b080c102867ea5531fd44058580a547019c14d871ca54307d411f529f8cc60cec37c440f884e0e341e4930d081d44d6215838d0ba60f22833c06908521f1a832d067226a15ec83250678aee15f4833529d8d221b6a94cc0cd252b06ac0575293819a4a460d680aea51b110c1e8528383560acc940c37506ad49f694f8848a28b4514356526f8b4e1702934cdeb22712d8e5b1850ea4cb0c8435a52638a12102a92fc04b021d1c2e019870aa4b70acc1ab5257901e1e725f9c03917e518d63088634a49f01bc15c80aea49b035406d8edea49718943bb524981d647a2914c0512451491e2d886a70cfd1c2e137870b00f1491605680a1047e490600e805aa47f06bc072812ea41710ec905522d832a48b4091523d83620ae41ab47a5a34e1e9291cd239070548ee89f86d8a47338342d052278b4a16f2912c46909861252911c5a524d1488629f86d0a43714fc252411381be0532086c1130036043290bc4750949484e2779194a4170e4c1e652098c461b42900c68107770cec31286d087630ec400f83baa3fb1f943ce51e78a9214ac2c051958a7611d4253518d8c3a3a5a8bac54d0a2945c623a84aa86670d0c199516f84120baa8b2c3ab09591dbe3fe876ea2c345748afc795234e0bb2382c4c70e09457603280670669452e0ed837ca2930e74252513b8a9214423fbc06500d23a1c23587f71fbb1f8c24a4edb8d121aba76bc2b906b93b3e3d787d29d9b16bc2d6802c9d2714cc7494ecb88ea147a764c66f0a3d3b1e16b93069d0f14b47434ec38c7a18ec05781d308c6167275ec63d015d3aee04a836883a707640e980ae9d7311b428a4eb781fe05a275ac4c71d293ac619f83689d3f49dc3a24e9d85ba195a74cc1f704bd3a5e03480671d113a566f586ae9d27019403181c302cd3a3621b8463015d3a262d386189d0f11ac2894e8385724aa2740c0530f7e494c30a9255001a08da73fc06b018202ba73dc01b043d002628480089cf30e3c1f183ca9cef012437c4e75a4d61ee2412c051096a20948be8124877b00c402880b31ce60ef439487089ce7058403a4e718d060892735c541031d39a67ba85d31ed5399e00d86f89ccb06bc072814c9bc301d46f081ca9cc3032472cc04322bd395606f81a702da0532729c0b7006a01e2728c14d11c203b428f4e4980921dda723c40100bd191e32386d08bdb14042b345eb8bd617b433f4e418a861b421cbc397072a19fa71fc10f0a86062a71ed16703524c0271dc63b0dd11d063a0870f00ed38d638b82769c67108c3e34e318bfe0caa715c0450eed38a60da82b306e20c141ab4e278152077a710c5a50b81387e05684649c3706e41ab4e17808a1be2709c33b0c4a0a52706c2b30372450a704c1b91bb5380e2be844c9bff0e1c1e14dfd8b9e0f326fac12900520f2a6f7c1cb00ee3786935874e86230c44186867e9bbf11041e94ddb85823f726e9c44107a1373e392870c9b9b0e3c6d1c4410795096e05c81610062096a6c8c2eb2382) (q (ReplayFast.packedGroup 6 0x22a9b3c39926cd4cfe99f86bca94b529420a54a98c3a52a29ecc02b003e4f62a52c0ad01425292a55cd2b0c422ebaa54c61f1755529e3378520a94b0b8ca2053d987360e449ec54a38b9a18041d954a189b2527e07f92d0a93b526c53a853319f1526e298853514f552660e18862a92f0b14147549588661662968d2d125fd512ea258a5ca927091c1b354918c3a347aa47c61d1a59523634586aca88310cca20548b842a489aa44c4330829521e35286eca90b03fc17653998a964e6471251fda3fa126aa41c4691fb935fe6bf8daaa903152c98c547fa25244941eb9120a8fb11ac2348d6aa8f70854a3cc5a70c3a45dc2de54778582195a74fce9f22b951d60e181bf1401508ea118a5aa8e7138c27389c2a8e3070c4b4546f8a9635aa381c7950d121c0aa36c337187145262609148a8d739542cd542f868250baa34c14106694f3634693cca8cf009c0148265015a106aa2dc0a90156516aa32d25f23d20632a31c0f105d9518607e82ec9d1318747444d7f898635fa9d4c5ab0d164ea2a2fc343240a46bc19751b3a3663a1aa2ec43f0576516e132802b083550b6a16886ea8b3131c26e8ccaa8af131c6ba5455a3861b6aa29c1af01ca053aa28c4d91d29513e6fd86b0a89b070c0b550e38efe0baa824d0df209215ec871544b84660bf24b6c0ff01fa25b2a09c4db282540b6816884aa89315249d75447842a2d82a22c36b012a1ab2a19c4692865510e00f8224a88310fc32b470588d21c12a1fc2db052d50f605481e6a8770cd48e082eaa4fb49f43575439877e1752a1bc1f70b9950d61d0919aa86703fc3825431877e3f6a382c68d0e0950be75d9138a85b1e04902542b834e02ba1d6c793075948b6028922ca8531e6c19a542789ae136467754258d12451aa11c1c11361508607f941fa682126aa0ec69d0dd9506e26b84d909863332a09c4d7098626fa727d4130aee15f472754198d123a52a0bcdeb0d6150563468e94a82739342bd8ed8a7db0c8c75553cd899a3a529a6c52f26994d6e2a0935a9bc302cc6f053c981724f326f7c0b31bdd4efe063805ea6e30e249b848258346209212dc29b04b5376e0358ddaa5cb069c972537d80664efa96dc52d25b5492e062924aa5eb02dc03b529985664a62739c0311ce545d62369174a27714ac89d483b817620ea41bc0b9106d20c621588309057109c4154827854e209a971c53f25e94a7e20f93eca4df06cc9ed522580624f2271bc61d24dd38be072937c9c5b0d148e44e258a624892711c0c5253d1fde29687f69c3b032470e45f180ca1ae40348e2f232238b40338e250dea388c9718e370ce619ac2f854118d72054c01488e10156106c0d880588a3306cc28c46658bbe1992a07c417082a11d41c884aaa81b02b4130540b888a0aec05745f18ba617c448d5409888239e274bd1a905d909e610c8278923313b42cc48d583b64cea3b7c6231232189430d806300ce235410c891d04f21dbc74b52d381fa4b4a45ac2151169501e1a69368a80b084c3109226a8070ac412154018496489c40b8764a7ff009c00d8224830303040c053fd83ea09029fdc0c524b915ae22281b90dce15aa9b1c1f126c540c6296853514f13cc64ae895909ba25aa78dcf1b1e6240c29fcc53f094d4fde65d80ff14dd4fd61d08b0c8a3303b428c4ddb817e376a9b0c03d08064d829f9c40126e90a4605f8290a7e311d429051e18a5e47829f7c5b3005945063449140a7db0e24205536f8bc64dba9f5c0c7101928965128211042a28f2512ca1504322892972c17325ca053a767c0cd03be079c17183bb8a820eea332c66d0cca19cc33c81ff056208fa3d7c3dd006a02dc21083871d9e4dec3dc92530f5e1f541d184db08993b3e1ee8035016e132426783a31d9e11329f4c06501b6066c37e53e78992133c26a8d56a7cb032440653e380be017405093e1803e0f2a9a7c68b0b4a4d3c35653df8b4a4ea69d486aca6f3174c9bc53cd82c24f329eec52d08d6124a9eac52d08d64f528a0d1410db137be0188deea6ff07b49bf5257a3ae1ac22c1d2570b054f6e28d814ea7b3087c2e653d78d0a1a0427a53c78c6e0dc49e3517da2fa0f229eac7e109253c6e0b081591e354f4e0d193d1896a047a9e7d3c508254f361378074823b068c08e53cb86864eba9e4c161016601da9e3c6d306bd4f168ca83b2a7871c9439f4def82c237ba6e7c0310166373a9e0c67909551f1635587c507bd4efe1378078a77b214435853bb83da08d29dcc16f0df14ede12a9136a76b1a34357521da43a01629d9c1f1107d4ec697785c2a4a30a8c92853afa4fa48129bfc24726fd4eb693882ec8c631f1c31852b1a562175296cc52d25b107ce0f98700a7571aac9d4c70110914e9e3de925322f64954005811ea74b1e143b3824aa747169c30e85bc8f8b1f144294c1580ca30529d0c5a50b7540b68ec82f09e5b06548124dcf82c2373a78acf15205a057c7964f1582c2056478a52098d0648229cfc6890db1477e1a191dea73b0e34205539b842a0baa8eed1dd0d61373e03b8dcf02051e0e3c182eca7331f8440585310b014e5e19b82dd07054e563139184a727189c368539186e2192c8dc538f94260baa9c6d2ef05d54e2e11d875d024948ee91d8808a7130d148e48367270f1ea443a53858ace1bb29c1c53d0da11dc634b877123a1) (ReplayFast.packedGroup 6 0x554a640d44f1a75316e62d8c631902135c64b4c5b98b6137426c8c5e9b6f33cc6b384d71b6d338e26e84d919c5566e1a1832eaaeb566c4fd854d13dd504ea09957493ff27fcafec54713f11e3e3c7886eabf70384071867eabf303f49cc55f785ce0c52afac53d0a3d36c65a982331b6157ce3468d10abe3074c057808126b5552e195954aabdf0d0c1ad542d8a821b429cfd42d273d57a619d808105b60a4aaf2d5e92bca137c26289f8abd3351c4f584d319852f2e5e58c80935326a426389a909c226aaaf2cccf09922722af1c47b0829322663284d1191131e6af484c709c227d24d4cc7909aa26a26c5d5e5190f578c26f84c919992f2e64384c9136d2e865e58ba099e333c42688d8aabdb137427489dc931757b45c984e9131557b626884d5130945263479148abd757ac26384e1131557ae5da84d5131157a66a184d513cd5166a2c84dd098e2e4aa2ccbb509a22e4265fd459197e13446a155e7874245daaf2cd4513d2134c66055e3938e13144fb4995977a2f242648994a7634ec417555e18432381aaefc219042a2b3aaeed071213a184485255db8b3216842ae81d2a34315348d055d98a5a33faaebc52d1a31468623691a08a1f143c8f64b638d2615342368b630db1575668d852d1a01574e1d08cb2aba31acc80355cf8aba1bba761c5411d861ba2a6ec46b29b957362a184a6ab97280426a8d72ab9315242c055c5899a5712ae3c53119f5571627389f0ab7756ec93455c381e2129a464c78910aa2322ae0c4d919fd56fe19f837aab7b46941c155bb898253e425354af84324fbe30e94ae8b6316c49f75529873a54a2adcc4d514114ef63e78754a4fb1a2493e45bda77a16f28a4c2190c424e3c23382190d1e0bac3c28789100621542e091490d5d38de9c68e36ab6f188430e8be8ab6b1dac22655b3817a113aad8c7ab0e114ef640193bcab5f02f4150920ea7571a3c9d555ad8fd22122ad5c50f0efd56a631e91a52a5a02baad3c3a11955546617695190975365676287bb0a9d35666ca8d58ab4b5074ac58566a9ef0854a7b55a38a6214ac6a755a18a8a1c1aacfc13f03114aa629584cf25521432acec0fd03f548ee91d8580a38738b48e182eaab3715242a589ecab3318ac5c455978b4e185aacac215295d564ea9292beab23031c0c747a58f4a0bb2ac7c2f12b1b476439a558ba3721114a0e5589887a159a978d2f105d5561e9868ba29d631514758941cab0b1f6c00b54aba95252aaabbc39707a555d6aba8cb7099e26f24e0d577198a13244e0558389ca3302ac0c0ab08c955fe05682bb260d55f6074812aaaf710f420b425984b21ee2287d1b10a1d55e60e39318aaef131426f89eeaaeb132c27289dc90d721ac024818caae7009c015847ea96703f4a595571814215b2ab7c79310da1b62ab6c43d08294b6e07e92daaad7556ca0c556989c25322a6dc5450dd9532ea6594daaacf15149a455658d1e37b2ab1cc172ac3187c5b5555f99fe187c5d1486b831221ac0c6555d89b2349a9ead3d52ab7346430f8ba6a58b11ac96255599a46187c5d455578a922e0aaaad5552a9952e626c94b8aaab136c26f8ce0aaa735642718cc2aaa3356427389ea98f71a3c17c4c5b98b631eaaa7c2c906cd316e2718c5aaa9b281c4e384d713d1506eaa6941b2a8227a49f38d44aa9b553ca5c954caa9f34fc6ab84d11971553667084c51aed552e0948312aa93105caa3c43d087e52c2aa2c4fd0949550e222916caa83139c26684e3137d54fea9f84d509d23312a9fc9c109a227ba82fd05f225215ec895553d855e097aa9dc68d0d1e309aa9cc0ad0acd54de0818723039554d61c88414aa6734e430f8bb2aa6313342718ccea4870144921552f9a6e187c5d8552d83ae0dfaa95c4c1095954962339524aa53119c25255278a9a4e7aa92d4630955548e1049272aa430844175551f8f460daaa87c1c32a1e05aa9ccc4c32731547613782f0aa3714cc5405519a3b21faaa8bc3910831545681686b0aa2707040b25511899a3432a87c74b0d7954369779226aa17188498a546f8a9251baa84c52b1a29541e10c8bb2aa0b0d149564ad78432085456b55038c0213f2a80c2e30cad53fe0618656a9fb086410a8adea9f753ec6c9852f156553ee2958533155153e607881faa9ef086456a544583865112a7ac0f902d33a5c0b454a58c465292a79cbdb04222d52a78c6890d1634d2a61c5ab298553be1088b4ca98f1874a6354eda5e20bc2a75ca830a663492a74cd1f0a6629f2a73c0f12329539629d8475009e012c25553d98c464f62a6dd4db19ed50dea1b825e9d3b188c20b8419086610fc74e93d8a9c7189474e51d7a3ae1ab2a70c629058a195aa6fc2151cad451630e9145267953762368d44a9b714ac67c54d988d235c2a6bc219042a2b2aa6ac52d1a2945de8bb933ca86f16bca1b54d38d163a52a68c62b0d221b62a67c46b258553362a68d72a99714b42988d129b2b14b42988d94a99303f49684c3f89b230faa63c61f170d126e967849aa98b4dfc77254c3877e13443578851100a1752a60c5a50d16451aa5fc6990e0150e62d5862b287152f697782f0a9774b3c71254b9898e137466254b7843252d66fd9138a9674b3c96954b18d3a1ba2a57d4af0f0a0baaa57c5a7100616f2a56c6991bd952969ec94a4a84b169ca12408b808e))))) (q (q (q (ReplayFast.packedGroup 6 0x27ca1e4c81834e47a20bad4b902e9316e17391e897b7105c02c4ba18b5e441243ac623052a0a5c2e682d70b5e0992427c295052e0b5c13245d78a96213a004c5f3001105f61a1945505d505d64e584e719f1002600481752a5e175c62d41758012320443a84c117b6188c34190db243652940be8475232a05d4292417d90ea38d486d86830c463204260921b19e22e840be93f908ce4ea467684d11b0d2e8600488751c6a32245ed84c1190233c45d085a10b36116c19582550ade02a416581b904c2432c8678365208d436e71a95e510e938d60048bdb10ea13046408e3521b509de12a8276a43750b414386752435436e5be8afd0422381a71ad20510aa1ea49e58db38a8a166c0de961c9947575c67f4c8190ea320469d95311b66436c3459270990300242eb953f10eb21d46404c5b99462fb45b28c5b0592084471a9520a63b11d42928175095541c612a952117cb4d5430b487580124dd4a328edb109621544a787a920e22f9443a5071a0e22df22ebd31d0bad553e09f9156a9e70b24108824ca0e31db4b0e907122ad524e1df8d8c87bf0efc1ef5465a63a2ec2a06c2c904994c7663a834316560844b0c52f584d20d9a640cc8117654aae1a1925f86ce0bac134832e97cb3b6c42591d9068657fc1754adf875e017243ad6071db521be127832e90330d0cb0c45d7971a2b7c5f28be906861a442d5862b0db621b4437887523b220643d482eb2926175a915c3432a9d487e104831aa3df34042988d24a20b188cb1550cd82fe195a838c13f01e241c2837d0cb263a41ba83bd0d321c209ac7b14f5ba1e6440c36b910482e701c40b94f539ea643347ad826d20ed41c60de81849ea741c4134826f1ea541c679f826b20e1455e1a18330a283188ca208e9ca1b753cc17550d780820172852c53118cd029604d80a505c542761578260a0bf08247034e9da7b210520bfc0ad02fd2f6e2a1854128362f6a73dc255065d2f6e2a080090a8614f429485f317b5356604e958097b735645ed83432555338e8408f6304de438240dd0db1eba09bc83c42cb8152487a0bfc0a105c500269ba86230d060ce4004854103b650b40c5818f02fe2f0495a400986724dd4311800905960874b1242cb8c46150c165817e8feb00d497a417f8d060ce4368867302fe206c2e6400986724dd4311868300121fd436886b919c60b74915829300b2516ca33946499c7385440d4cbf83ee098a40dc3390316063c1a4881a8feb1fd470a80088feb00243fa821d843a01725f3c09f015a58025ecc1b123d11fd600482d924be002416c853d26ea06148f4809d0501160e12a943a85b3009c73d400986724dd4311868300121b4433985cd02fe0b2e0eb805e82ff062c0c7806d0692037c5e0804d00b205ce1c8802c8013338c0b9817f03ae14f4294862326ea0ce4b128157197e188cb12961f0c46589400485f30596192cadf8be685973a7427f81bd0be62f9c19f837b05b2098416585832a5e2ec45958211214a1b5c98c45839db6214c407956b0b010b2eaac941917b1002631185f306f23a7465f84ff037a587c2c186292c2e4aac3fa952f17622cac1089077213a40cc7d9931905960a7c21480d7033a00223fad1410a92556c1d64583837a195c224915708ca5034955961721ae1fd4a9785829b7f10642d683910b99338e29e85290c464dd419c96250be6417c1be833f17cf58b467196312c5e2f9c6df91ef1a9958b6b0f92abac2e58b49558bb0a0bf506c82f5631aab20eb4692562f89b2557c1d6505fa6ea417c31183392c4a14a4b0f505f8be6417cb02805ea0bf188c9ba83392c4a14f4294961709fe417ca978bb11656084418d505fac5a0cfc1bf856520bd58b69d7956b8a9255aa82fc2d906e21954130905f0fea435ab15c01d0056528ab0bd6171a494aae6df92ab1b4958a608f800b0f8d589e06a811eac4b0b7414b5623864e4e5ab10c6490b4136fea978bb10a921c1c34892ab1b7d2f666da8bd92bb9516616e828f06fe4b1615c8264997f338ca2c8cbf2a991fd6b0b920510961fd43448e952abe556c19692c497b32f641088b52ac2f5564a0c55458a865512b0ac6750da1580e27d859aabff481442a87a906ce09a4a2f5557857a08fa86cc2c10c85435e86c86d721ad051e0a38189035203ba62dd5ff17d92f6e62d96172aae580c5ed5557ac2a0844aab8b849ab3338c6ac961faa66505c69d561d86860da2b0cd6192a9d32fe65f861f0759052e29e814aa2f343e488b86d72231052e23e814b22f25376ab68524a2f314f4afa8521082a052c8bc54d9a9ba53646a6561b82921482b0cd2e10f45585e7038c74ac2b2c142a48b02ac271a9caccd5990cfd58461a191f4aa830844a1d553faa8254fa640cb2d04223202ad1c211049147be26b942723de33aa6acd5a31ab1583e18c960d81d219fab05c09f013a0d72b04d6050cad581e42591d905d6580e1088afcabff09546e2559985ca580aa69c0490cc52f9e5cf8bd909ae2ef25d0cba117d92f6e5ed8be729a64f2c5f4862b17c9534eacc8b8a97cf45045d84bdb97b62fb45f395332bfe534ab02c09f0142190aa2cd4592a99580e173802cab0710dc2325555857e08faaa6d5552a9a560c6ab560188ca195aaffc5311a052f2e4d48bcaaaa711b42a691d09b6f150c23b802d020a129a671cdb719c6) (ReplayFast.packedGroup 6 0x854816920485d300ac01482e8ad9f1874aca5343a6864cf2b61c6bb2d6158fe35b86d0aa9b0a54a77c0c30df103d607a82eca9bf031c14053df8a3645b2090c0d50241397e0f682ea9c73357410a8b349c031a3c9394ad795ae53bc5ea47cd8f9a2cea6e8c7b70fdd27ce26086c70d921a044f98133026e397c27084e71ba2390c700832b064e0c141bf8c3d019238e402f92bd1cb537464f98e5f09c2139c09b80f11ba2396cb1f80c700be4cd434081db27be0cac6ec840307e2411e75387af1d49396e34186851aa208545984dd1818e017c6e88e5a9cbf04dc09980f10d061a0434296c3208e03f4aa68b351aba0854a6f96cf03ae397c72dc0571c2a010c72d56cf8d8e1b2499a818e9cbf1a1434086831aba2cd410a8dd1a66a38546e8840307e2397c3d78e5ca9bf1a041958e0f03ce390a823c0f10d061a04342904727be0cac2478e43166a357470a94dead8703f4b6153df8d02411c1958ea31c86076472c5047a66a39aa4f9c68113ee1a144ee96cf0906411c2fd93df13e55b3e34189f0ad9b37aca4656cb8c425acab62c1db0b354f7e34593dea40f481c2dd563f8d0a58fcb6284e101f22a1a11bc29d046d3b4e93592249c9713047278ed31c955b263db87ac9da715e42be8ed2ad8f0684b1351778c3a45dab62c6810d0a351407f8a9c9d771a3c75d4d57956603fc6ab4d539aa6139c4f256c38d021a144f480f915215b0626c84e114055afe07e8a90ad7b13844f856bb81fe2862b1fc68512be03fc4ee5575807258fa4ffd57513fe282219ac25506695ae610a8e06ab4723bcad15497868244dc1b3824f292d5ade0408296ad6b14d40fd4e418d0a145e19d8e4087330e6428b841aac1f0c5418c81b52c1e04a2b59c2192cc15ac610a9660ad5f031c0f05293888a4a4ab56c57b03995aae34286b90a761b42b54d4b11c1a46e2a9bc0d5032a54dab53c5390a82053ab52c6cb0d9e0a4ab2bc5432cad436e01e90daad3f1a248a25027809a1292787d69f204e3c3a8c5c26f016a462ab51c0df01c61482b50c54309555a7e0b08f0e9e1705840ac8f0aad3b12cca8e569b832e02ec38f569985760992af2c69904665792995c43507a140aea1e86ec9f374e1c9954f2b8a6a1e4a789cf1302be05647954f139e2605848154f8b9f163bc27cccf831dc93e4e00f805a9f1f3bdc7c7815b1f3d3e267c4815b1f313e2e7cd815b1f153e0e7c1815b1f253c3e79381591e1d409e0af9026ad2f08541088b708ef71d4c3bd4309848608fc18481fead2b036c08f55fbabf60422b49c33903155a46102825ea3b7476ca9041fd83fa4b2ab47c501029d5a3674a968b8d1e1a345ff5689886654d2b43c14d2cff006cb3f56858c363a52b41c1b3029959e60de853f008659e406585a109da0172b40c06700ca3c327b6c425085e3db2b3fc029076959f60988eeaa423019c14d8269242159e60de853f2cf159ee85782f521e959e6021915500b60fec2d04e478f6a1c4a557c0cb1c8d29765578967038e29720f3c0c70352079a647c0bb191d59de9ff812e9497292c5118233155d59d60fe82b70479463e01f918eace700fc0875671818e079ab37c01b00b559b621d839307a520fe0078015107d59aeb3581c70386257ab35c9ab0382295a332c66525661732701c3db1c0559a61c8956caccf014402982fc830f18940c356658a7215642905663857e090a981c0fd260552562ab94950a3d5986939865925e1597e07f853525a1597620f844e923314fc22e8918acb703c49fc46d98d1618ac36c439b8cf21484292839b2ad958ce35c9632abd710f420d4995abd62652b2cc54f028a48bc3ff565788ee1292438c80510e1595610b82eaa56b0cdc95a5233834e01b40679232aca7069c0a65651885a4deab27c42109664deab26c0cb1dab06e476a564b818e1682b24c06f056e02bab23c427071a0f0a1f0c3e11b99591606b81930289590e072926eac830dbc3684c37834630dab1fc38707b258f624783a2ac77100406596398b16560ab1bc0c508661be400f841aa7e314ec9f85635869a0c9ab19c53d18714b369668e24ac6318948c254db867e536ab17c68d25fd40a63499029255958b69c3961cac570d04198561f89ce52e2b0cc0fd1ef9585e2a1919eac0f0ce40a655ffa3b21c043c985292a4957961a082f8a7834f042e653c980624f22a8ec1312a39565e30e9596aa3f1adc904533d8c3a4cf26edc1b91bb54df605a937c9ce702cc73952178a76485a759c0511d654e9e02893a6aa3b0654b1351cd8082473213ad51d04e709cc13a951eaa3b1e4c3be87a3234e54741b542db85b60b5405753cb8a724f2aadfc69d0dd20b04a0e5581807e016a320c6a30c821baaab5c24f0519556e8d295bd0d9a195aa98c55f0b39478674b91e0a99f0774a1e4ebb9d761ab2a5cc0f925fd3af631d8ebca8ef18ec0575465856651daa2ac63d0ddd50fe2ae8e3aa5270ad4949543d86a20d3c05753d583ba0dfa9e5c5590b391e963d2961ca6ab070c2998580a4e30204a1f521b8a124e7286dc0bf0eed433e6c68cf3098a359a865c52d299d241e26a84e9120d411e27084dd137d39ae19c81db1cd538d623584989b0f212c9ea955e99e332942988caa843b11d423c91e88013002419d937519e2087443a4cf180120cec9ba86230b9633b673082969913)) (q (ReplayFast.packedGroup 6 0xadc773806705623ba415f8efb00a20a6495187c70f921d3431b80ad01521b4c36b8ef90ada15c42c7858b1dc23bdc1b28135039d462615b8ee700ce0ac477482bf1df6014414c80ad015202f4212871f0f3e18cc31b86110da61b5c7798ef90ade146c1968ede801b068402882f50016495493d875b002208ea005c00b001a4e2a413c0bd05320af415c8ee51dce209c8828ee324a2462436a430f832a065c76e830f1dd95836073960c9b97108c6e556298faa1f443969628ae170064038809b1de6016c2018ef507e2380c7785709819202bab83c15702995c160cb829f0f8d5c0e03382a524a95c0620f84251de23bcc77d85e32cd94fa61c991529c074a1470193e91dd1380eb808ef91cc23bbc06480bb083e4f9402b8ef70036380c3ea92532c9e472c76e57018176107c2bd844d0faa494cb2384af27ca3bda9f4c41f0176015403481fd27d23be40cc8dcaa7d34fa4b68c19503263b747178edea7d307f402a8069083e02ec6f1930b0f8e1f449f480bb2df63bda9f4c41f00d210149448ee3298a3bc49f48571242a017c777809d014217b494f54c59ba6173c2f494c4a7d3107c3e892151dde0f5c22641fd85320a6c14e82a11dce3b940fe8efaa50b0f5c777804307aa01728b3c3cb0142016a7c2c42d1f0a3be2767c27f1dca0a74063805527d6396477b8eef070e38548b3805f1dc600bc20181ed048e3bd421080bd2c9e4fa43df8615046a0bd42f0427f8ebe09fc77d475f8c521d7c76e8ecf250a3ba2767ce611dde10bcb8093eb1dee4dec3df8615018e30f402f80571dc6007476782b10bf608fa767cdc91b8e3b9415585d303da08ec77582f506f23bb415981ab1d9d4a160638e591dde5c0421793eb00be3bdc1ea840326f65c0c77a475f818e1d7c9428ef48ebf3bec06381a91b92371cb688ee922ce00643af80ad1d9e0de4775475fa5f64c24772875f1dcd5b4677d842f2e02031c72c8eef070e5b441e19703a4a61f54ad95701a7d63bdc2599702adfb5bf4b8097039c7a3b72b80c0c7096612d477b8ef903d210142c685ef22da13dc2a19170adfb02ac2228ef9095e12d477b8edd080a04a4b7bc01b22fd5b461ed83d71dee07a477746d584d21b52b3bc3071dd506ee0dd805aac3710f41cc430386063baa9d9c38d07123bc477792bd87ce47da8afc067276544161238f979dc6209c38c8ef4904f174c21780bd2512385477b8ee12df60f6c3ea9253078a0f1c1c2838d095e209a7c2c42708423bcc77a80712c993db639d8ef2904f3bccab68ef88ebf5b7c1ea8e611dde0fc42018ef11eda174c1c3875f1cc23bbc06480670556014c2e98827085e0e1c17986df1dc23bac7148eed00be0f5420183c52da23bd2757c5d3070e10bc1e445e1a2be0cc22edc5e10bb50f961f2936e9cbb0cec040818e954f02bc75e8aa71c75396e27484e313c1390e2be8577208538e64ae896309b225aa707c6211765354627084e71aa138167878f849b5731341a08c9a93730d0c1a38bf49347265c1a089b8932f265c4d14b5392da27aa4c4c98901f203f451a4989931203fc4aa48598a7a586a1dcc0b910b108060158201220a0ee21dec3bd0d020b746d583231c862d4c9f593ec96a70b743408dab06460ef472186df1c1e2d4c6f889f3096612c47528eaf035a38126d5c68105ba0cac1de8e431b564fac7554dab96a637c41de8e431b5627cc72283bd1c8619843348e0f062e12cc25881ab1d4a3abc702c4411f2d37667318e051cba5bdc6f44b539b565bf21decdab0d0a59cc32a82dd0d020ef417983231be2099c99a8dd91ce61c3c3a98161037a36ac36386831d4e2d4c707970127da168409b8e39191e0644b3b4b539ce61c4c3e7870f0ea6058401880b30d020c8c342819502623784647857127da13d41f783d51d4a113e210844e877b0ef40de8dab05be0b7491b97010d8e1a04195805f187a396c75592bd16a6395ab80c1bd0d8e1b248e59701155e4cd472d8eaf0b3a3764753818f02c215ec53d57018d020caab7fc1950966048ab7ec6852ce55bee2108e02877b4cd434082dd065636ac34282671bb2383c1de96731be15be606a8eb2adef12cc4f956f38d025bcab7ac68106563762b79c32b1d4504460228110acbb597430887d326161032b78c04d02213e5e34186c905be1894763930900d63e5a9f6c68127d9396e340832b1be1254e4bb80ff12a538e672b8df116a72d4c4f94dab80360b7c02b4b538d061a0471c8e5b098e36ac10a8b529c731a0c34086850986133471c56ef88860f4ab76c76b089d5bae3418685076118d61538634add348a49d396e780260f0a546c96701fa2a324cbc343132d5b96b728b05960a071c0e08a16960b2c140df8a22adcb25ec4b881c312a503ae075814cadc708fc18e558181965602533ca67150e137c5344a6789a6132453356e1a9ae2c1a5b1c14116c55b7e064805eadbb14d467e56b58b4e1a3c9c751af81fe5ad27c7d139235e44da78dcf1b1f1d5b6e27692bcadb31504b1f49178a7e13b48b24913922e14ac4894e1380d601bc7094f9b89da4fe2716cf9b1c595266136826b1f494b9e299949890b71a6c08d885a9f234b9c7c04f219e42408c0af8f909e47057c7914f8b91de0baa78acf151f155b5e29c8524adab056c0e556d3a4a60f12b68c7c12d354e969d282eea05b) (ReplayFast.packedGroup 6 0x17763ae9362860b0ac401387be85a749ec179824082bb057400d809f00ad07c695185d326fe3e5a0aec0e901ce00a46e48dc702ba17741698efb03e20084049815d015e02c49598eed1d9e3b940728edf0546174c217876885a70b4c0ae92b31dda03a407380291b92371c86c85cf0bd63bc418281f10042024c0ae80af01624acc7768ecf1dca039476f82a3084e1da63b4819324611da6032883d05e6219a169c1f10042024c0ae80af01624acc7768ecf1dca014c0728edf00ca0a8c01480270dce3be40cf84151de610a4833871d0eea18541328ee70ed20bcc1ab8363234a0b4c77441f182ba03a407380291b92371c0f885dd9de20fc42ee41f1a5663bb47678ee503e238a477d41f18052039407380e902ba008404980af1b92371c7678ee50bb64f4405892b31dda014c76f8065054607c43738ef9033e1c7c0aa921b060b105477941f181260d841828eea82bb4acc7768ecf1dca014c0728edf00ca0a8c20e922d02ba20c477881f11c53441471448319d9e3b94916924d1dce1074050805301ca3b7c03282a3088210ec2218ef91de63bec0cf85090e3e05549d988309c533bac7148ee882bb493477380e51dbe03a40ae8ef1088210ec2218ef90a4e3bcc77d85090c222d220aececf1dca48b49268ee7083a014c0728edf00ca0a8c0ae81f19df6111421f8ef91de6067c284932082bb07c420e80e51dbe0a8c00d93790ba61d848af87c1033e057477c838d087a3bca916d6ff1dea08d49168ee082bb1074050815d07894f469e88ef9085a5bbc77853d1adde3bc4ab684271de54e9e010809301625bfc05784391de94b2e1328ee6a567039476f929b804e09941968ee69d9f59dc013823c85470a8c14c8027047a0a8c94d8efb055a3b3a94dc2a30532009c96542a39dca0a8c7738299249b009c1324dcb8332372a908cee50bca4ae28c4c09302510c3e77883d52312173c2e98ee5080a4acc77b8ee3061e20ea8c4cef1070e10841ea83c524a61f5441d4f6d9dde3bc41c3842100aa01c41ea96ff012610f43258efb046a3b84064970925f64c241598ee51dce3bb42e981972da65c0a70ec44301260ad4b8480191c393ace0348f6c87335bfc02982351dc2101490a8eef07320f5c77c88bd1b951d7e16082351dc2024c06483712e1651dc1af4637856a4a6a1ccc2351dc2380c779843d00e2024c1cc8ee901924bec3258ee50ba63bea1ccc5cf07324a2477182471dca017c02e809f0c6d0e6611a8ee12da21d7c0fe85cf046a3b847018ef308425bfc02a8dc91b8e46247598ee707323bec2e992b91dc90e6604f843d2c0a0e64370938aa31310f403884212dfe015404980af23123b942e98efb1c120aec7768ee706ca48428c4c0932c920afc7738efb00ce09a4ad74eb380ce09a49074da3a74e0f0a481c0cb00bd1eee6d1801f05ee007c70e8ee903fa08d477080b907263bcc034838f1dde00a477a841f0f763bdc2be83dd089a240c3e987d126161f1cb82929f03263bb42808bd91dbd1eee11a8ee101725b44a62875fa5123b8a12bc61526c5024e04983d50ebe3bc4055809d04ad048e1f7873a81275bf477a80930ebe5c02049d6fd1dea06449e882351dc21eec77681b5036206e476e924d1df2024c8c48ef70962047cb8687328127024cb7e8ef52dfe1d7c77881231dca064404e81351dee0fbc14096df1dc64dfc77447bbadfa3bd4b7f93d1012608d477081231dca014c0c882a90f763b740db8dcb1df11eee0918ee500a65bf477a96ff0126064415492550eb61d7c77882f5047600443dd8eb3026a3bda049d6fd1dea5bfc3af8ef102463b94055806900ca024c7798edf072606bc0d881b31dba3bb477c800d09620f2c1f78ef6ae1b1f3c41d56ff817648c29e8c5cf0ebe3bc41f8875f1de202ac1e8475f8ebe4f429bdc3d71bfd1d7eb7e8ef50ebe3b740d78edf00ca06440918ee500a606a477080bb036a3bb415481b71df20f546e5475f8ebe3bdc8c4c09d10191d7e91896fd1dea02ec3af813502463b94b7f918926f55bf620193d1813a017a9c5c20504c94dee17a8eeca54702e4918c2351dc146260c881b5036206e476e924d27a23be2767c3031dd91eee055809d07de095e9f0805a8247048c76e809d0152015c00e96770479048e09180a904ae08f2091c7bb0b9e08d4770809d0bca17a477d8ef1024604d402f84051ded048e217809d1cb23bbc17982351dc2462477a840302463bb4767922d817219547745189885e0e1c05d83d71d9e0f1477687bd036206e48bd924d186e3be23ddc09d015248c411f4553895e59442a987bb0f7945f629f84aa87d30fa439d43c7896a0f1a767c191055a10bc76784b51df206cc76f924d00ca3aca767d3a7245a019c0078ee70792173c95c47bf85e608f23afd6fb0f9e1cca04cc0cd01310c3e01d83870176108402a87d50f9e494cb27937b078a3b7425785cf1df24ae40db8ee700ce07bc15386f70e3e034c187812e8c6f007411f4123857a032c11a8ee1032a5c2c8aa805b2c9a3bbc00e8ef9070e08fc25a85cf22fa048a11ac6371de21d7c77d91890ebe3bec9f58ef7046a09fe21086491de908d60638e591dde09fc772875f1df607f4b7e937b1d9e1efc76e86150dbe0bcc11a463787e24efa11ac63703da08d412391898c963ba231bce151dc5163e2e791891dea))) (q (q (ReplayFast.packedGroup 6 0x18c2092c3f10bd249141e84093846a3b84b85809302ba3bea049d2871dea08d477080931c3a04947788e031de50576b6f8e611dde4a1c77a82351dc20fc4778830f1c063be47b68ef2824b10fc15a970881df06542598da281db10841eb88b281a3101411a8ee11c063bcc02f805d0142007c20a40218842017c90a805d013e3bbc00e83d7070e08fc2e783c4802b0e3c1f2400b80164622006c0d10c6d002e01487691de2005476f800b083a10b42138ef903e23bca005d231001a08ec0058ef901de03b40ae8edd0546034c00d819503e5003607680211dca1da4778815d1dba0a8c0e7812503423bec2e9800d1dda0acc15c8ee91dce441441392511dea1d843e091351d5e3bcc2098eee824b02b407680211dca002c77c87691de2057476e80d3011a5bfc9518ef51dd217ac15a82af024a3bec77387310ba6095a0d0c0ed00423b940ae8edd0546034c16082bb1dda3b9c0d082f52659073e07680211dca002c77c80151dbe057476e82a301a6146c7798069039e0adc77d82c11dda068497442b7839e005476f800b1df2146c779850101da008477287691de2057476e82a30ba600342078eed0c220ae477341cf815a03b40058ef902ba3b74069808d2dfe4a8c77a8ee90bd60ad415781251df63b9c395930b060903b63b48ef102ba3b742598ef70036464a010c02101da0ac477492a302ba3b7415e8eed0342163a076c00b1df2008415b8ee7057e3bec03382a305623ba4951815d1dba014415e8eed03421c7c0aa83050f8e1d3438e8447015a034c013809301da3b841b282d30342159c2b785710da6073c08d834a860b005476f87691de2140428d882b1de503b601082b71dce019c15182b11dd24a8c0ae8edd00a20af477681a10e3e055415f8efb015a002c77c80151dbe1da477880ed09663bdc2c6830322da3bcc280882a81db00841588ee92546057476e82bd1dda068415b8ee700ce0a8c069802705a5008600a8edf01da00a400d8021004e37246e3823d047e177cb094303887a4f7a13fc43d03e3146c20d40ef8042024c05896ff015e10dc77a400b804e002c77280ef057a1efc0058ee501de0af40ae8edd03461da477884b50546034c0f8927b00ce38a20f8c02704fd03be0058ee5004e3bb407781f125463ba4158827f904a173c11f41f19dda1da477880d302ba3b740778c370e5a002c77281a3096a0144151927b2e063b9c15b823a81df002c77283051dd24a8c179815d1dba068c01382410b1e08f2005c15d1dba002c17a83031dd9002e0778ee90ed23bc40f88efb0ba609fc0ae8edd034612d415180d3104a002c93d430381de3ba43b48ef103e23bec2e9827f0a8a024c1798eeb06e20d7ca58832884ff1da4778815d1dba034c15782b31dce3bb417a85dd186d07c60778ee902ba3b740d187691de212d415180d301260ad49d3823b24f607c417982f51dc24a04776423b804e019c96541f181de3ba415a93a702ba3b740d187691de212d415180d3245249ecb3e82f305ea1d7c77640ef82ba3b740d187691de212d415180d300364a8c11a8ee101de3bec0f881f3a45204d48c98ef683e3009c0f840efa546057476e81a30ed23bc425a82a30ba6441407741f180ce5a6477340ef9d0220fc1e440158ed23bc40ae8edd00a20a8c032819b04763ba40f992a30b9e005477c84b5085a1c7c3e083c707920f541c382871ddd005600a8efb0ed23bc413f80151df607c477686e701de024c75f8302896f140411c430380ca0c0c772815d1dba066c11d8ee9254607cc2e7937f1dc61da477882a301a649ec25992891ded08ee00a8efb0042024c15a93a72e12005477d815d1dba066c03287691de20144151841d087e111421c871f1de63be477a87c1096d07ce00a8efb02ba3b740cd80650ed23bc402882a31dd24a8c11d871f0f8207cc21f844508723bcc77c8ef5096f0e3425a9285078507ce77492a302ba3b740cd82a300ca014411d871f0fb60c0c77281f305ea3bb417980ef002a3bec0498a631df20d843b48ef102ba3b7425a819b00521b4c2aa85010a12106c779423b82ba3b741818ee503e60bd477682f301de005477d87691de2024c2168a631df107ce07787691de207c47768f851dd207c477692a3002a3bec0ae8edd033601943b48ef10546034c010927b096a3be49b68e0883e34a6c077c0151df60b0415d8ece802b0c0c772815d1dba066c03287691de210bc0f88015055e0acc76740158ed23bc41818ee50ba6057476e809301de005495188251dd20bd477688311dd500563b48ef1085e0c0c772815d1dba066c032801503e307c4774401582ba3b741818ee5002a3bac17a8eed0ed23bc4217819b05460194028871d0f9203bc2e98093278d00563b48ef1085e057476e819b05460194028871f0f821c7430a83031dca174c41e823b220a00540f68ee9078a3b8c1ea871a81df1da4778842f06063b942e9815d027e3b740cd806500a20a8c06982f305ce03bc23388250e3a49ec41e8615096e441411d81ed03e61d8c12648258ed23bc40ae8edd01a6008404980b12dfe02bc77a843708663be44128ef29d9f3b9c1968eec8607009c76782bd060608f27cbc6e704713b3e776832d1c531bd4773483186e20d5a3b4c3f10052006c8b3475d81420f2a2f5c15d1dba00840498e0d01a23bb497d82f51dc9) (ReplayFast.packedGroup 6 0xd4c3204771899611b42a38770a70f4764996478dac561e34af2537f836623829bdc1c101f20bb4ac6937989ca04f2385c29f0e15269652880f913494dbe1a18094a65b202c3d181c7265a471a9b1d08121c2091c85a532da9b61602990c1ab104d4c76035828ca5f751941ae4b5385820d7204ac369012a48124b6c96d16a603e454942c3a7fa0b0a974c1412b560bb296cc40f01fe277a0b2c52f02c93a5e297814101f2059674b8164a59f4b3c96c49e993d203e4b5f49e993d203fc4b552e18386587294ed13f25394b2e33d8318a56703ac8d5814ca563278c30e89e6a5530e8415b52a38d9e1b341cd85cc9dc7319cb2f8a528e071c0c8ab4edb9dc63b6a94dcfc720a604c48024c9584ca0a32152c2a9054a429a52fca5f192a2ac40df8a04a52b256452881c714d949f69ac851ea1b30564b0e4dab868649f24dcc9b91b5519de33886690cee19f49c54bf981ce2fe20a9c1530a4912e6346846d0a8e1aacad684b89ddb064c86c40cf819e3bb231ac42b0c694a4605d96faa51f0ce4a9642778c3e09da942c53929294a0621295b28297009c0a55271867249c2908c0a924213ade29a8eb6a4f7109c9ce4ef18a7e3bc2931c42126f506ee06481ba830f0b740c35251895e5942922c1592c89462631291889d9714ec765523b8802560291cc0632d0148660d79218a463031473b522d8c4a5162910c625109d486e31194a28e1702d4385414b8036052a8d0c693234109e63108278a4230d3cabf518b8a7a4c728c4c3372c49459e4de8d8aa2bf14d4a50514b844208940fb96a4a26b030473b510581824ee21a5c51b0695436605996d4809b0424086804d242d43560cd9694a0f301241c883b4a0cf06c492745b1820e04142d85029857a090a52fd0290382071c52f5029a8e226d27f6c6251c813e161a091be9edb1a6c1df85a50466176277dc69923793be61f6936e9def18e4a034e3b8ac238ea77ac62505ba35b4b124ef3868e40a236ec6930686293c9c386dc9de313bc25343058a820ce491c83048a1f14bc0a0850e8dfb03c4acf41198a825b1208bc119022e1bf2777c68327253bb621c81fc9dd71bbc326837e9dd31acc9cb4ee78c4a460a772c68524413b8e04a961c844f539411342d3866e0b4a770d0d51eca09ac8724edf848e462a69fc61d0c422e2a65cce510a4516ce2d98264996f5a6414649bf9a8e13844fc49bd937a1344af649bd937a13542708cb6937b26f426389be9383504c4e08cb913c2134c69f4edd80ce4a3a767c59710853afe119811b05f93ace08d81389d5f0bc497793a286330c5c18c82bd01a13a06853832d21550df61be86ec9c8f085418d4e33806a0e8c72380769c53086497045758686506476d927d10aa15d43d4961c9c4f14c4a284e1d8a625672701c4cd276937461a192ac9b9308740c24dc7a34a073a6b6c221044a18947484bc1a0da41e417a8fec96730fec1d84a8d85821b9c54681b9167235b419c818f17821a14632c0df2ce52f0616081b90dce0d8416081b90dce2a3459c8d6d0672063c06f8bc100da111428c8d530d4e319433f82ff2b79368e276810e9adb0b040dc893a9aa71b9c22290d898cb00fc2d84c37832a072a59cd69306b92a3629e85410ad5298e09b8bf294ab03e407e8a5493cb169434b865e93471874af349978bca598a31fc6a30aba18fc37448ff8d1649ca45ec6970fd21f74958437d86fa0dec94986ea82a705340a981b30a3d20fe41f8b2480e701cc135906e872f0e5c1e548b3857a386a432c09f1c4d20fe9fa8b1c907b2a3407f80f913c920c6060925c8fe314d4a104097818e4cca047c4eb0fde1fc43db87510786025c04781ca905710b42bc84af07863744275482791fe1bb2412c341068e31923dfc43308351eee21485790a9d1c8e09b8c8f0e462fca3b4c42924c51d8e04d80a303c908d619b82348ec3037c0a7475f808a219209cc0f9027256341764741842a53b2398c549247518de2ad88588aab08542aa82f08c6300d4059815b0e82051230ac5650bd706e43ab45e9842a49ca2efc61d1a31111e346868b1ada111c2f98d6a888f1a3422396b10c3a35ba2eec65b0a6a3f722c7c33b0311155697785be888f1a3459c441d8052007c084440f81fa03e4544435fa7ce0d7c27084e71a7d0f96b608d52878f01c421e9290878b151c95443998d9a0dea1afd3e71aee4f9c26d8d44869706ccac443159396274426c89d8861f19bc33e8316860b0ce48a542d385ba0dea15bc53501fe126a157c6270b990a8e392810284af1ddc0c2423ba606212c89e42358c4a5aaa0ffc67b0cda0c520fec2c12529024e05c809283e7265c1a389a2839f0ce41bf41a1817638ca0aec58d060503be1ea873a81a307fc11f409385424952005c0d11df6002c77883f100434dbc007c01f00b9002e0688efb01263ba40fe92871dea5bfc11a8ee100163b740ca80510842003c77b8405050e4a247778ee307ae03bc92a9253004203b47728247073103be03388bd1dce091c908400f8842065409a83db096603bc00796e881a3024c77481fd250e3bd4b7f82351dc2002c76e819500a210940ae8ef101a23bdc09a96fb096658a2068cef1250e034477a40ef826a0f6c077415d87e23acc1f8815d0f763be20aed2871dea5bfc212800b1dba01440498ee903fa08d477081950af6)) (q (ReplayFast.packedGroup 6 0x1a1435b83bb195a5becb40968cadf71a1435b83bb2df613546318b9f261a1dfc3c58f84adf7542c5c9568d8d6e0eeca0ac2f3282a5a34666490994ca124434286b7077632b4b408909180e2ffc26a96e8921332b424886850d6e0eec35296fb0dda1bac2af863d12115bee1a9835512135bec26096fd120e2422b7ed4ad1d1a32f2b7dcec9282b4c54a0a8b9eadd35a346034eb38382133c7594a19ad862862a95c39d01e254aa40ace7f05191ff640a87fd2b2d5b6e2488a6f0a6614bc66d964919a526666038999227a2ffa23bc477094d033e06786e892b329cc4ac84e714d951ce673947319b551ae29f8475232a59942ac946aadab5a8c02656d384aa3a22b68ca650a6632aab64cc630682301a58ccb15295e2c62acaccad2b2a32c2b62d2d728795b065ec91e92d77157c3765625ac4a0632aa1c6ed2a861baab3ec1cf2c7f58d41c155e3a3d25a4aae9c55d0abe573e1a795f0ab4f339c4e184d5198d54961ce9525275554b626a8ca6aa330c6c90382191309481e3c9932c93cb2794903878929ff0e74a9682eca7f71a6ca8c53f78d3a033ca5853d584322e7a9e6c55f235e4f5475e53b58ac21bba8d7c2e1235d4d5e32686eea65f1d5c30351afa34a3af4ae7514383ba16827eec119197a157c8a14cbd8a82576a65dc68d1bd9030e061925c97234bbc2df4b13842a2c32587c77d234e52123b9d34125a512466528ca72cfa32b424885290a725b148fe87731c8e130c23496bb1fb91246b3e84910ee632b458796d12d8a329c8fe84c308d21df496191a7273620fa587c69d1c761a0435b85590dda4d2440881b1029a11f495948118ab25994af185228ee759f42488773197614f435b9201172217e45878cbc8ee759f43b9865319e25b223b9d67d092246bc29e8773162614c435b92010bf25a045c7877d102232bca02883f27412c4e2fc8cc508d22c4a3b9c6b72402318466d8b990a62339430f86bd0ee62c54164821104ed46be29e869d1c76156496f86ed1d8656fc0d8863726ae148c23d94889d934c545c94705a76a3312248cca5265e46bc248941b1d9232b465991fd0efa5a343c0834d0eae1c12997c4912cfa156496f85392d82118c22d943d0c921bba957d3fb29fe49728d7d67d0922194c67883390a7a506c65691af0d4a0d3499b94071c76158c98995a8a35f32cc8fe968c8ca70ce429e855925be23549e6963f0ca6118c22d943d255d1c168f18cae892312447648705235e47f630e8cb0a35f12448d78a648e0b339c66393f70e093b2629a8a648b733b24a094491892232b49978cf1283616e48fe532facfa1244656853d0d6e189419d86d10762506c27a85b91d811246b3e86b70ab24b7c9a48cad279a0eeca5694ab265e32cc6538cb10d1a1242a56c6a50dda0d5476153cda5be156433386610c6e3b0a997d32f23da49dc62c8cb104aa44dc5fe532f973e2e6ca568b68a3fb2e3c310877d258647f44088219265d16e6a0d8cf12ba6569c65385b927991e0e0df80f90f055b4629a853114d95b2665394b313755b16ad3917719bd5b062ac84fb0b315afe10a85a521c752fc8714b0fad7e2c3a589ccdd162633149cd878913c95afe9cd92ef2809559eab3850e8b7316e4a27569584ca5a6415c86eaad03188430e8b9ca487490c9d14491a28a12449d6567d995232946568cb1161a18742968e46a487490c40f5677866e0e0ab39c4c7199d574e66095d319cd594610c8a6eac931a7429d84ef2c8b156496f80cf2827156437453e7a8264f9ab14c5590b355896640818e9ceb12d473a560dac1a04a2b09c3870745499e19c9266abdb40f4841857b20fd579e07c93acab6f14fcb1f55ad89e6473aa8cc11b2a3145c629d917081b7036cad655b388420f0aad7c501083556b62808144ab57189c72052f586824bd489b41898312388c0c2559f86760a3a878d59f20f943ae34f86b4a007400c87584b321e1567e2e99084ab1b14fc2cc557f827e5992a96c0f1095950ae29f96da8e7b11d439e541f857219da7cec6bb283d3e462a184ac9e133c247c84f2f9e5e057c0ad8f9c9e5f002c0ac8f2e952f2a8454b854d15693c86036942a9e133c840b081591e1111fe29c853f08fd437e86f8f61017a3d6286fc0b5016e437a921c77304ed09a61348f3686c31ba41b0475d871e0f9c3ae4893806a0f5c1c380ed2d920e92378c0410de2016c04f92a103ea224a78bc06300d23c5a3b5c065248501e620f844d0ed601e21afc53f09590c561af8314805b11f423d802c8de3010402b809f254207d4378550d826204cc83054ed8dd615ba75aca75150629dc8188eb4a9cb131c26c8b3aa25b1084212841f225953362128452a98b010411254a38b4206b42cc40cf8dda166c0678598a94313548ee4fe388c6195a796cf2d0326066c7f44f2d9e5a3f8aa4cc43f082939d69318e751ca5502e037940a90bf019442f5495836203aa2dfc5a5042a16faa3bd4cd1b5951c66fd86aaa8cb472c18e54599a0214d45415451a932002aa10c6eb25261bb2a0cc185031e14f45ec5413aa7e338426789c6a7eb086447f4f4f80ce018c7a748ef91de09329f3d53f13ee33342728d76a5fb06cc21e91eb00524bf29efd5b717c2187c6dd53d1842a54349cd53c7883a503a9dcc33b15054ece2ac9348a74f028405581dea73b1a942ac86eca727) (q (ReplayFast.packedGroup 6 0x1672813d4950dd93e3e06282929deb5b040a48559104d3b2629c81529d130844a5a4e6584aa3e3a715c0a92a7137ee9d3859e9bbf19e42ac927d282535e619d8eee9a835bbc6ef86e89a430b6c0ee833706fd011e023804b031d0d4e1a9863d26d1336e2a0919e863357d473241ff805a147a0daccdb1a410376336867b0ce619e4341831901ba04a405481b503fd33a604f8e769633539458c4ce786da1b422adc55b0b392666717899883ff16bc11f81fe99cb556426c955e940729740df81c314052d4e0d88b5294b329641494ce18a964d520f2c0a10156079266fc6a506aa5aea518ca312d7a350266ec4672b85336e2988cfc99af18746984cd3a6aa536c8e24cd1940213644f14ccf874e36da666c5390da1332600d8776861f0c3c0684cc3a8ee363a65ed3f1087a2fba630c1d1067214f40a48c02981300ac12f4c05a2e25a1c9f84c039c565a4a5f7c4750a762e760a980df0a492e6e2988b2297330274ab84b97866e3bd25bdc6a909f92cc634286b908ea19fa230c03f0955116622c8461015d2c6659784cd166116c62a186790b62129a58bc3bd05952c568fe8cac9627409c2534b11a9561e4a572c4e9199d26fe4df84c709aa27aa566cacd1af2139c4fc4acd899a56e2113c475044d115e22b8cbc94e7115c8a180ae94e315348ef45578c7e4e4c0e9855694df4cdc222940694d711b429792e8948b14e4b224a3189aa131c4f14a198a6a50ca4e2c5350a5a2a8a2abc541197a166c2af84568823155c28f88d508225222113c6850d72089a4e1c5312ad1266606e8f1a930b11a407f9341092925ce0989536905f197c6594825909a40323b2d6731985197e32f8cad2d722c3232fc165196912462a48e2c866b076c0e7430583b64b74182811882f705ec4128bee82f70d041a18c0882cb1adc248868502f61a740b2882f066a0c7c1a69337280e562c3ab86450c9627941c08409035a45b423a92b30a4a101e9e3956c866b101c3b2849102f6059441783352d02197a417c6850a7e13bc8b1882f06da0ddcb1091b8905f458c35b8c39051619148da934a8ecb12440b286b7066e101c3128ee5066a47f432fccab14ca565457289731d662c42203c491195a1adc7f68b8f161a2ff4a9087850efe200c3c594052d9e271219acc03138629bc66d8eb3198d0596203816518b205ec2fc865f0eca084c1649243066a33a23b2d6cf1739197e58c8acc849b086471482c90eca0932203cc6102ca2e6458a82c9042254843c2871504ee33920b2c17b080e0592283c563283a06c49f844078bf20cd458b96cf19d10cd68fe85a516264bc20b2c6b709223fb40bd869d18c25b6c537816519b6331c4e180f9099e24220b2c6b709223fb4537817b2c92334c0a089c301f206fc0b2417b996632b48fe8999130a0cd4656850709222864518817b0a66101ca858b950a762912203d50b16d105ee5cb8cd10cbe086423a853b027e05ec292882f080e5b4c66f4a3189221a1411a9631180214a4ab24a198a0e261419a8cad09221adc50c8bfd14d628c4b68950a94d7150c5c78905196129165ca84752b75286611a8fed14d526164c2899994e6141a32fcb970432197c98f9278930b0cd44c2852b1955261619a8bfd0d1e4f9c74a465f972e4fd466e4335995a141c50c865f14e612444c2821905d623fc3bf9277066a1a8c31c875728260cfc73d8cd6866b33a466a833508ea55fa4c2d68b0d0a14fcb188a31172a51ac26094b91309197e2838a73195a286424886850a0e14fcb18968b1332291453881410cbe11b466582190b05197e0a095670cbe4fd46744a7194d25944538846d2d692916b458a4517fe08642369567244630124ccd68b14622e4c5b4846d2ace2e6c2d28999297e13048ea465f8b4e095432f4a73869a4cba50cc4910d0a141c29f9631195a286453949c5938a332c674931f237d29ce5c789bb194e2ff426a94b694330ce496e834d266e4f34a0349e58d0a585a4ccc68d0b4a27924acc4672cb5141e28389ba92134e1c17645079966141c65387f381f25282382c7f30a25197ea14865e8a0f242428396d10a0e24242488cad0e0a32ca469c2552b2d1c1635b8fed27ce13f44698e290f46212c89e91e30e0a33243ab833f238e3172469cb97172614acb1794e71729141e484850714e6286453745078a0e0bcc65684910d0a1adc1dd88d3173e5b24666885b2619234e2838cad09221a1435b83bb0a52234c26a8b93199624162d3914891a7141c65684910d0a1adc1dd9139109621244a7878b11a652dc5bd48d39f0a44dc5c982551995141e65684910d0a1adc1dd890512b252b42ac88d3173e4f546778cd905d609543c2943b100e141c74448d389221a1435b83bb1332234a528c62926d20cfc19749998d765aca469c8d317262e74a56868d227a169c2ac88490e0211b45ca495996d2266410c8dfa921324246708a6f14a225640f1929514da339c352832509fa416a673d2070c3a29c2670c4910d6e3fb46708ec919ce51cc3108b9f09ce2e5a673cce70c422dec5cf9415172d339e6308ce719b650560e3942e9d9333849f386b709223fb4a0a926919cd338635b84911fda3384b408b990c3e3392670d3e709225a3435b8fed0f26212cb7486a51d92318ca8c8ce09d9344f4764568d98c2300c66d86a5240d24264848a650922) (ReplayFast.packedGroup 6 0x2e2a194c03b0d1e1aac42591d90d520ca464c8a5b28c231fa194c03b16161a3c355884b23b24e6a01dc03b13360ca401d9561137226cc4e186b110a21d9ca79913916d9270e89c8ae8936726cc57386b11096476417586b11092212c10886010be62dcc5b4868b0b5657fc5b7839d0f8b0efc3e249b995c62d9c8ed86b0936726cc358884b10a2205c3b389b92d2e4e8ca068b7093732bc4b658ac893672b8c4d98bf4865300ec1948a4729424772194c9b900761aa41948a5514b63044ab48c0a937300ec5738c131367169c30e82150b7926960e08b8492b31a3c17591d7048e31ea316d52115fd141623392e288e3017c9ba93472b2100ee238803b282a18b434786ab10921e2c42585f312b2476428289a52bca52d24d2d5e512cd1416176868f0a0a04c4a174959a3b225d49758f85143d18b634786ab10922144402884b23b225642f9878b05da18b44d289b918fa26cc32e8233077e17624dcd2eb0236512a4c8c01d00b925c681e82c5048e0a3cb3a904492b325c49758a1688e31a3c355884b23b245bc01d89b90d520ca452a868f0d5621243c5884b129e47642f9860112b211c456584fb132242044e182c9216a500c8704acb9cca51849db8ad088e31aa401d83291372295430080090da617cc2b8847092b31aa401d83291372295430080090da617cc2b8868f0d5621243c5884b23b211c44ac9521132357944c88f85178d25664dc803b0d520ca452a85f30d1e1aac42591d9109245b42d582ed297e25642d585410d1e1aac4259215275522e6a0196630cad11c634786ab10921e2c42591d908e254845c089831d7e2e22238c68f0d5621243f4878b10a2201442591d912e222e445d8acb16122bec58082eb041a59542d594bf077e0f04237847094ab150419d8ead080a45224dcca5527da00ec5bd86010d520ca427f9081007617cc5d08241216a270c5cd92691372557a082c107020a3b325bdc03b0c021aa42a185f30c464fb41948b7b210233744e190b52867500c121966317cd337634786ab10964764424916d0b5652fc66e82ec96f700ec3008b7a9ccb39944b753ed8d5200ec52d93ed21ae5056300803aa7db0cec5d093352441296e19d85518a86154252ac2091c01270e12396df21c126e659189c312e9154630091488077154401d868f0d5621243c594330a0b0d0417d403b8aa226e434786ab1096205c9d1933d105a1874424878b129e476474a82150a0a00ec7c289768aa31a3c355884b23b2154452a8a5b1361295634786ab109647642a88817274626e410a82ed14aa25c29d5d1d92b2526e64dc852928ed26e630e94168aa31a3c355884b102e47642a889b89d5b4fb475683ba937326e493e8b069373535c9d145518d1e1aac424878b275632144d885510236051c4dc82faa7571aac425881727462bf610a8afc8aa31544642513981fa4772282c61d2272212434794151d2900ee01d918d0b4e1a3c176820f2756599c1c580d90df611cc282962a94b74bac52d54db8742125a432c8651cfd2ed69db8bb4a99b14d44ad4c7da99a26ca12bc12d247e21cc04e81a904ad154611d8c7c88e3046c8df84bd097e11c423681a52b0a1542a66c5ab297d18b64d592eb14ad175654c92eb13e10f062d5862d078217520a3c6b71fd9039e095812d01ce051aa5ad4db13a94aee95d8a78a8eb536c5405423a96a51d4a118c908ab714e42ad44b9817a5332100c4cd097107d60fa8200a96f02eca5b50278ce2409a78bc1b111c1052e014814a97f3019478b430d861a2fe292cd2590036504436186c10d7200f401f9624822f014408b4edf853a3b7aa8cc41f2cb9539e19c95a88e6314ac39854e5833e5962916c3372459536e34794b880e70b1403947bb83321eeaa63c0b92e0906860cc81a0840300741004553885a154a36ac29b0da952de0cc96aca96b296c4b281c71559528607c899aa8ef1ac442591d9102e169ca92933ca79b187499e93cd073a14a4256547389d213444fa4cbdaa12347a5f7cbef082a02ac0898cbca8df532ca0b50278cfa409cb32546b8742272a602c0ab180950ce6098d090236274aa14c39d267950562d39145090a1c023b2c76509a213746a353f58982168418a5321a6421bb29eaca810a5e34629e6d4171bda1a34347953b09ce26729e3d51b1a454e1e0ed85411cd6037cb49534bab8a572a630c09d18c12e6e5cd8b1ca683272c26a8cf4a50b13b490b8475250a44f41d384148a1f11b42a6850ea65f00a420a4aeb8d1e2baa98fd0311d6a4c362978cf6a57714ac53d505dadba29fa812ca810a6a33fa7f5c43708720d82614c68d0d1e30a2793d05d20b23c9c82a90571cea3faa661d46f1985311e347868b188d3e66aae95509e4716ac95d4f0b9f323c2c7919024a5e3535467d51d5a3aa33ea974c6e7279930ae3458c2a9aa3027410e4c41ab8e347a610cc4109b23082668cd5119a1467e3118683233d4a561a08c76a4fb54845c34c11982214c46055243864e0dea911ca850a6a340a8fecc670a6a294a8f1cb230a66286a8eac53514f9156e0ea855a9a7f34fca638c98a38b302c29a8a46a36b2c7429a8a1a98571a343478c2aa2db2d7c5798adb1cca2c226efc5391bbd296652c828e9bbf19b46ef5149aa3e00228a1c0c1052544f65f79194971f2e3c30f8cb0a04f156481351378472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51447d14f0b99be3af277ac68b14153bae3468ecd8d16342a707ce0f1a5d2b463548ad12b4d3afe1fe84a49d77071c75d4d7b8d1a1a2c6bd4e558cde3954b324c218d161a3c6104e39809238e275dc1bf14752ace0e381bf1565331e66389b7038e2aca530d6051fc5281ea478d36936f26dc6638a608c6f18dc057496b940e25aa756c6430cad3a8654c83bf156d39d676589fe88bf117c2d04bf1868e0d0c5f84e65a8fe399488f83db223939961ec83dd22453016a8b9669180a503a71cd6250eee02748f44d9d9ac6357c3158d669a871ae49c14cedaaca26aa66eccfb0c422e8a666d54d051d247e6668cdd1ab9235e48f88d699bb0e846964ccd87423402665c62113a5331e0e081bf192d331609a9004940f281c0e189b6990b1ae46664c838a5e31fe2998d1297d72fac6ce4c7d834640e2270c4e12681317626a84e71a0d315e31185cc987f4e2c1464bff874233e25fac6b917b52f2e2e58606978f08cc4b34bbb80520eda5dad41906fd2e4e22186e89713188c2d785cc970b50f47754b6396c633624fbd3e72a7e27da5c0c53f23052dfe86190c107ae431a5bdc01f079d2dd61198f0a96e7077475e45e7869e2a9a1cbc5e7072d2dc604f80a903c12db683b900d222e3d8c88591131cea44024fbcb6d09ca132c4fb4b6d940e134c6bb4b69896a443a5b3cdd3251a52c2574cae902362cba3eec7dd0fbd204629c8810920f27dc6bb81c115391e4605692748b771e4440183a10b76197496148878d7214f47774881920e221c268888094ab29546824b0198d23164a1c8c7095ff4c3453a4afba946315a571cd8109aa283a568c4e909a227c2565cd0909aa274a534ca330a5e2e9a52dc68d088e29562978a76947f337c35285390ab2504c65c843f082a204450bc029029927863529412938714bc53d49b98d1a530a2eec5dd1d2926ce8ab90d905d926be74e88112bea19bc77a49ab987e307a4d0c61d1825266e51f80ff177520be41792be92e333fc2988d2292b314e4b1449178cf212a2482c65d093120be2d185cc8f6b01bc03582948c5b187ca0b45f78c4a4bda282ce131d8e5adc057448d8d764c7a241c6712d32507c37544738d9e1b349e0438ba592244a1a0d37519d90ca623694be841f409c33f417b900a176206cc5a70b7654a4380403b88ea53749f840178076005c06c89a109aa30b206cc01713ae00ec27084e909aa005c3478d4319961ab442591d901b24bac54d40d989820bb407883fd1f21005e06c8017133503d63008bfe81b300ec00b84d51819005e34786ad1096476400b80d900761aa44ca861f2aca03d424682ec81eb005c01d80d90d52265407a868f0d5a212c8ec952112ed03d606c8017007603d427084d50d1e1ab4425894f176903d601d84e1002e03643478b7f0d5a212c8ec862c802f00ec07a817b002d07ce30f898682f7180417e417592b614bc4e7401781ea00ec00b89d281eb00ec1a080f50076139c27484d519061a3c62e891701e24eb207ac0f50a7e00ec27484d501b205d45c98905198d05d601d80f509aa3424347832881eb141401d40d982f600ec0f98175105e1a3c356884b23b20bb400b935301b252144e540d98d523cc44ae85f709064ea44b340178d1e1ab442591d905da380401b88490f16599c416861d0b4e46348a2820f01b23cacab292bf01ea14bc1c586fb002e11cc3da84d1074520be34786ad1096205c29f84c1275a03c4256839d267a274c48b82fd939a13444dd417583e61aa40bd868f00761ab442591d905fa05d471c948513c214ccab2860125610bf634781e30d520c944d382fd0d961b3c4ad89d11c02070ca228975041225c22eac61d13a507ce0bd803b03e61354270868f2bce2a1a0f9c1f3007613a426a817b0d1e1304356884b23b2175430092eb14d1175629f868f0d5a212c8ec85d529fe45120f9c03b09ce05ec34786ad109647649758a7a82f700ec0f9817b0d1e1ab442a87a910921e2c425894f23b20cec0ab82eb05da599c10480d913a6189ca4b40d9806e1ab4425882d0b4e46348a2820f257e03641c58b7517e50bf634786ad1096476440b84c105da03c4256953f279a0eac9a5417b807607cc0bd82fc86831a3c35688490f160d0417d81351d750bf627084d50d1e1ab442a87a910921e2c42591d905d60bb4099813705fa0dac1238b2e82f700ec274868f03e61ab442591d906761a142a1882f0c4e2564b6c89ab02f63aec09b82ec9357518c48b495989ce13a426a8cc50982518c8b2482f807613a43548505136620ba282c4e709aa1a3c356884b23b2205c2608d7305da03c49e641f38d5200ec2828bcb0d520c944ac8685028e0eec1ac81f31d4125664d784cd1355141601d86a9179600ec27384d50d5214146418543067626cc8a44505807613a426a868f0d5220bc282895893671a140a383bb12320d6435c957b00b1256601d84e709aa320a282cc8506531ab442585a7228a4afc1ce8504807700ec60b803b13ae0ca401d9474865326cc194868f0d5621543d488490f16212c4a791d900760bac4dc834112b126e697a8adc93671a3c355884b23b200ec35494611366296c67f49b38d1e1aac42591d90652518401d89b31ab64e6c59949b38d1e1aac42591d910921e2c0a38b2912b24e6c1a28dbc86531a3c355884b23b200ec58583292a42) (ReplayFast.packedGroup 6 0x29d46698cf8891b0abc67a8cf708da11ae67f93a919f90abe0a080f50d520abca4d83e5947e1232157c2af098e0f943c488551d9a1ab21f2d48514ed0abe1f286270d62212c42487e1055e1a3423542afa93e29da0a0c6a902824cbca7881f302821ab4429880f055e3b8c67a8d0319f2338453a42afa9e20504356884910961f84a4e83e50c4e0abc235c46923320e742e685a30e010abe683915f14ed0506a7881f302821ab4425884910aa253c89f87a9055e11ac5608cf70c1633d453889a88c1733dc57f8d471aca182c601446b898214e44df89a91b66477a157c141098e13743008ca682830f94a78862703e60abc2358cf71842050453a446b8d521234355884b0fc22c3c1ce85cd0b461aac424949f08d61c02157c3e517ce53c431381f3055e173495185a3027e2a7c610cee30e06340a54fc6ab10923b8c3818a9f092711a438042af97ce1b3c0f982af17ce1b3ca7886ab10aa1ea40f98ee31a060f946d58edb149e15140de82c50b3a48c4ab5945e855f53c415791fd204a4174911862b2c210abe1ce86ab10961f844a7849323323b8c2338a9f2a9e0aba5f3cbe707c9300e236870097cf2e841489220953f597c54f4b0fa7ba4664a4f8a9495ff353ca348a9287cb1aa4587949d062a2bfc1f24b0f8d52308431181f30d061aa4587848d067a3212587d41715ff1aecaaf94c9293e256a560caff0d121a2c9118ac1161e358257fcaff1bd9041633c81052d412e8e33c867325952e06354831483e718040f9488189821aa48b388810a7e2dcc74685a096e344f48ca921707222fba0f9c2fd03e529a63548008922f150c00d81072c49210e66490c685c3076c2a08339180507ce0f982e100bd0abeb6b96690a4107ce2f981f284c74b0c8b841f38d52098c5d1826301ea07cc3138337051e0a5c157834d280e4cdc537837f057606b473f42af855e189c19b8297108648b400e8b890df248c4b0442af8c4e0cdc14b86830a7e2e046428673055e48c473b9135226d07ce13181f325c5037662b80dd08e50c2648b8c5683e703d413186a922820c240f9933714d2461c02f41f38c460c245b8914104c61aa48a48a6903e52dc6130861317cd29a627e913c90872dc48c088431d5907ce27e94f11ea607ca184c62301ea098c34186a90a7e29a435b83532b6e0d34352940719be0ddc32485a11c220c241438c57095619ec8614a698c4633920f9ca691bda28cca5c81f2a2db187ca908b2884c7098c07a86a900120d34764d28f00bd098e76482630c4e0cdc8b6828ea30b57dc8e58312a2db2e849168b7104c913fe8aa916c84c71aa476484ff1742098c6f38f5313124772863c1db0a824e1caf14ec98c463b2400d805c9d930a1c07a85cd0cf616bc6728353069a08fc8634ce594c2017a17ec2fd09d254b2270d34109c2131c4e64c218c02459a608c0f913b50df61a686a506f91226300828681eb1aa407a8489002e2e8e19c85508913471407a801706721a0c35486231742350c2448ba3030d122624485f3238a3044ab18c20891303d435484890676154407a80170912189c3419211230a46245d081832459122607a801709120ce43548550905f409c6f644898be6188c96891c529961a3c3568c21275a212caaf8ce50fc23b241ce8489105d4b4607a853d002e1ae48cf52118d5246ea8e2c0f50d5226f419c8016974746ec9088264937b188c34196d9237503d697b80f5181618045d192f713792e8e00b8ba31d130a448c44ba3a5ee03d458e8e89174503d68e284c709ba4c3407a51c5a5ee4c348e292d101fe291a9abc45b17094c3634786ad109647649d680ff002e286ca908601261a28ca997c60128354c7e0648296a61b4dd48c452f78c025b7c97b51afa35e54c42af9356a5ef1aa419392e3002d2dce0ea8b72a5eb157453952e3850e017c9a380c708e60e0a961c41d17dd320e6418792a5630eac14352afa6ea398414652758d9e0a5a934c6012a7d475e8cc8ba49c2f333470b809f04c933a66748264a3771804004516d9cc258248fb5149a4ba58149574ec99d92557c9ee8ba683e707cc4c943df98e231a41ef8c5896d718845b551398c422b3a86cc5390a410f96a0b96cd07c9431e3529465290d430e6ea831c88bf117c9a35077a66a41da860c6cd0cae11743035077987a0a4a708c6790b9a12747085039887210dc37746478d6e469432393b48ffb1ff49d150318a622e8a282c6250a0903ce07986f6a04f409c5914c219842505a72ac6b7040a5a52320c34f0c8130866108dec950f2a0c2978d1a88d711ac543846d15112bae3468aea9b0b169c2d58b568353219c09681a9256935fe6bf8d5c88d711ac2348a9488b30d3c1a8845929c531466c28c2f0d2e31426c2c6990d3636126aad4571aa929166c48db50986358a4bdc9591caa29124bcc97b09ce13344bc497b967613544bd50278a562c82806c98f09aa2f1222fc89508be015a802c35102993e8e5b8837e9d93557c30f93dd1a3138e66ba84d5140921aeb128e3910d5364e2d3870081f746ec07d49c7877e271a6afd49319e535166b88e251b2533066a28d5f077e3302602cc052cfe3b227c4c43f0dd13e16352831723961bb2789cf131f12002a3afd32f2ca5021e043875f0b41088e30982230dd53d8e42686ec9e6323840d881b30dd92bfe8188afe9e57)) (q (ReplayFast.packedGroup 6 0x9406184ed0aa20d4496b83390d52191c3518e3b1059216eb5896cb159d20b6a1e87e1a34a1a3e0eb83270705191e3058c2b004a030c29e84ed0aa20d4419f92d70672479409f863f0ac250f40eb8c232b7918fea5386e88c6f4adc4254551a5ae52ac35484f50eae1bac33086870aa218dcb58882e8c6f52ac3f09509269616f656b94708aa30ce4630853d0c8d13b630580c325ba13b41a6940714de337ca7344ed804a182c06186a909da4b7419c92e90aa113b696e84ed06a2076c19c85510aba168e19395bc8aa34b740ed833911aa118c9ab44ed8eae22021efc5a70c6e4512100c4dd293d030e744860b004a168c06182011dee52ac15591e32d965b3456d42aba9565ac2100c60b0186168caef8ef7069a4e7499b854527de23fc6c18a11157e367c07c8a6a8187030c2d1802507be08048f182aa87bf16f4b5842abad96559456440c3a5ae182c354863f0186168c155833f07be0864a5788ff16bd0f7e5648ad30aa2216c4b742aba5ae223a061c5a3004a030c347969727de305a061d2d70c161aa431f86a9004a182c2d1821525ae223c1a8834f018638a442586ab09820aac416860685575b3c63c40c38c160d3c1a892d70d520094061832709da1304416898a81874b5c303845d01861b9c5b984050b3d030e22e83d520520d4496b83df01860dc494191a520da40f479b908520fe157402982ab00c602dc6e5908287bf4304193899507bd223e354860b004a22045b9864b110f0c9c1c048818dde15742af91a52182490a416c53f25ea24622ded39b11922daa2d1c60b004a16f42d18ef7164a53a4a558ded0d7a1a2c3c4952117b9168e01285bd29d2168c100956515e1168e0128c29004a168ca748dec8b471ab442591d92a42168c0da47e1988e37b22dec0250c161f8451f8ef7105a35ec592853f06a6337c5379337280e16f4108947109822204a158a73037a223c49c8e97115920b630587e11dee00949a98a311dd64bfa3f0c6a90c164b5c3f0863f8c8218fc3ab93490c720d44a678e8d064e556a3f0c025164a311c2de8211159651c22deca3d201a52e44c744d9965a08546938d031a7213642d3861d0b791f1642588490c6f0e74aff4411a5ba150420886368c1719dc30547c38c3a4e6c59447718a7e11d494292c3180a098a381d6b1236a0eb233bd335231119cea888e388c1b0c9c933460b804a182c3068e0f2d965ac4570460d8c165784b5c8ace8c17009469780251756481442591d9004a548459245a3a5d628f22a8c96f25d62852276d08109da181a27ac339248512369de883a88d75b0c62043df86f640a4202936287172ffc68f4261a6a608644c44201a2722c920ffc2e926cd07ce03680710a4506d6665898682e7085410c8ada828334543108ba6820b0ce46a140f58676221a012c5f3004903760b981fe804b180406e86b70282009419d8fed17424dd491040258c4600940a086a901ea15440da85cd08e60414078838b11ae07ea0dacadf01eb009431186a9283603d40da85cd0b4609820dac6a928360e7410040f58d52037431180f50d4a05040f986831a8606d42e6860b2545098635883df0d52506ca379559171e187c5d28bad0ee22e9a100c6b11b0e51ba0dac02502821aa406e80f50d4a38ec74e941b0d620e7442484f517420d4c130846b091a1b9c1008971036a2e6caee868b0b56084481891dd0e02121c5db4201873a0802246c53d0a3e4c6c021802c88d7037407a93690c520094354941b0d62212c41682010d7625c40da8cf10b5626e430b825520622f0a100c0250d52506c358884b0fc24764a0b955f22da475a06eca6902810096300814101ea1aa40f9802501ba26f2012c0f50402337c352814103e61a0c3548353287e13ec2468019004a026c90d933908d512362a08ec31d1a576a1efc84b23b22ebc8b6884b19461e4a03cc0b700f10806908814182820804934414187be050435486010402123427e8b70840303d40f9814104021804311867287bf0f7c358861b01ea080435286b7028207cc34186a90c020d4c38184fd09a20cac5b88dbf22221834869867704ca4ae42d7960e8e0708040a086010c3603d40f986738d061aa4adb80dd850e0372022c0451c2d12363589417091a212a268c8550f52214c4078d2318e6334c540420184020f7e30082fc8403050430086a907be19cc68884d1073a349c69a8cb5077e08044d48d1c89a353c4268467387be0504300862303e603d435487030b9a03743398ee48e0753c41ce84d19a2234d43e28cb487bf53c435588550f52212489f8851100a212c4a791d90c0207cc26887030ce6050431181f301ea1aa41ef8ee501bb0cac06e470383e653c43558849227e212c42a87a910a220144a791d90c02188c2e683df09a3134458089bf1ba226cc53d44d198e62a049708d2287bf53c40a083a9073a1aac42a87a910921fa489f8851100a1f0c425894f23b218040f9870307be13444df89c90c5650e4a938ca8939329c468b49bf936629da268c4d119611c0e29f86ab10a21f0c01d813f0e060f7a4d4c4fd242d182e717846a89a334c468c95531a19123664192ba88d70cac5d142af855e135426889c8855f2b944fc4141855e03d40a0848d19ea11ac266846d19ee28fc67c448d82820abc07a86a503e63b8c358885310aa203c3d4848d147e) (ReplayFast.packedGroup 6 0x19d41ce942d159a5a7c339485b8b6e52ac42d4b918bf64d1a5c7c1fd002d2dceb61902696d7368461d823316952bbe5778cc31b012c4e5c8939a961f08647104b01843238da449c09f013a0d5a3b2c765219d084e2ff816481db03b43dc926b1ca6084c449444f87ae113a57fc7290f6e12d421696e727a507e6ab981f895df330c5f541c5825604b400d81c495d706ac0d6941c95c32b847fe8fff1dfe1ebc7fd4ae5a14643bc12390c895c304d48278f2520961ebc8264adfacd627ba56ec58d2ca64362459d1b9116652c2533c1bf14cd2b6e32696a895a7461cac14957978e255a560cdd307a24cac6fd4ab38c4a29a254fc01b17752a069b3841a94e7027c04e83572b4929ae577811b167529a699a931f00bd296e02f8a538196592a528c09f1c3d28f67b7909904de43a251cc2b3237128c68149663237128660e081bf18bd285e1e883cf01423e4a50ac6a10d69280e218842f2219272e7178184938f374c94686e8920f27dc27e8907083a26de1e7910a920f27dc27e81e320b626dc4838ab3138e20ba173c2e723552726352834d230a4cda4e1c4051d7d26fe857842d216d26f67e68fc907ae3f2a230c05b1cb211824d4c4c1060a0c524cad32b07a24a34866496f89e2473a48ecf131e2a0f5c48bcf2f205e3cbc78c8f8c91ff555caaa91b890e33c4c78d83d91e2916be73f829689a31524268421b8c4e16bc10d85cc908710749b945c5a286296224ec6a50d6e1a0c2e2849c8adf0b2c0bf856e83eb188c33281f5047d20d634994d110e250e2068c23f2ae6034224ec3af093a0ea4acc47e1a4ee29420b5d1a902d51f0e56180ff1ac51bf65de80ff14810df619b837c85f7085437e42e58cfa0b941738b13094e0bec08446fd84322b72187c6a10d020c3c18946cd801651441378fc08c87086410a896e8c1b009c1728f848b6b58342da812888334d9c20c45c38d9a0e0a149ce7f052516a68188ba889b3357c6e1446b9c86428222cd2bb11fe31fa1fac083122d0f1e2358b9a86b70e846334335815202ac321406f80de4c7217dcccf2cad0bbeae08d5485c30f1c7c442d585aa31f47f242d58336067c807411982320b543f042ab8056510a08cc1db25ba046419a89592ba508be17686fd066108ae170884323d107f61ef86a90b6e07f406189851f0e0b7427a834f06a208ac35186e308b2181a115c62505ba2a9caf481f72d2907f61ef86a90b6e08ac2a180c3130a3e1c16e8fed09ea0aac33a860d0f2208bc0fe9622845f538c23283f507fe1292115c3df0d52265416e80c309ea082419f89a909b21a24902835b275e212c4248431102e47643c593a31652305c3e18c7b05de53048a385c32cce0bec117822b007203542d48633106a247437b49a98d52265416e860d07bd26562db89858442030a42bc32705a51fce3d5930e8f8b1f14295852f14751f165e6853314711c0e7028a2489a3152c54a44cd899a27321f2d523041d0f7e10782092cc218747008c16841f00941078a7d1a121fcc4e94045808a213a107c20f07ca0f7cb58870311fe4f1c4c284d08e0737b43468b1e89a331fc95d43df841e2654061861d07be34e43528d0d1a46380c26684d087bf188430e820f0186215c902884b23b221543d4894f0d1226cc636961f134d083e38183e50a7e265406189bf13521adc352820f137a296c3e286ad0a5e212c1ef884893532a14af989a8937f18746398a811a721adc352820f13ae177c0df8e96937b505c32c952b03f526a660893ac8e070f940619205109621548ec894f0f5226a490288550f52212c4a791d910921a2438183df87be2a024d4c61d18e626cc540470393661db407c89a687cb0f94a4e87030c3a45dca0b96b103f6123c58e4703950233fc8af8d2287cb2654354870313520f9491149a98e06265435489a9150a2a0451f861d1d6926a64d496b103f603fc58e49a98c3a33fc50c8d0c8e0726a435d87029353481442591d9075a187467f94851501215e90288550f52212c8ec8a53149e5874a2f96b905d602e442b498596e2130435891dd109603c440b89848f8b28fc22393d50d5a45142d387c4841f1a1423a8ddf041d265606180169317291c07f8c0a8cb337b432c91ac930b50a48b845dd81fe177248cd4cd13952056a3589ba8ee74ccc40a448381fa1dca101c203090500ee29d803a87831a5c1e049138d6e279247fc52b1385235ea0892b2880f10f420348c981363482382c52f0e0922de9539690915b02ec6e5488f87125462139c6bb04e5220631d94e6905f0d8c501482d8a6a26123f0d2dd1fb91dae0cd876a8d1f055c96c4631832618c2305c53b2daa46522a8ca17291113b60c780df17b10aae19c868e8187182c061833905560d34537835309da4ad40e8850489db009430580c3055629bca038ef7069a13b42a887e1105a539c0e8864b039d20b6a5589132d624c5445b47e1804a52ac68f9509282e37b42738ef48aa30ce4630853d29ce4b2498942ab804a182c06186a90556189416e92c724e213d41a8834f1d7a2a9c22c86a30c0d0aae27680250c16030c2a8882d0fc20aaa416c60b0aa2009406184ed295618e4623882d0fc34b5c31d83390d5231843f08ebc8aa313b4012855111020aaea5582ab15d620ba440c02509da1544a558c29105b347ca848dec8c8f33b4a0b45518c16))) (q (q (ReplayFast.packedGroup 6 0x42cc21080c7208a02fc7a28063176e1c24a6390ab0e261f3c3d580b1177642dc0f890b124f614042b5857122d507c606490a9018e411405f8f4500c6531c8558e6d1cde0e442ed90a703e22ea25ddc0c9215202fc7a280cb2166031c8228bb70e261f3c21080b10af611422edd41f2c36176c9b641f18066018c06590b301420a6c60a81a1206a07c485b4bb7a6fa2ea6944906c974b055c0ad903501be4f6a5d1c5b702c92e866ea8ff49737064c0ca8b73a06a2da67178ff4960b1a74a588e1b0dd52066108881892e308642d4d38d244d0f1e1e385a9160a2e6c16689708b5314a4a4e94cb0d72467c2d48c4096b709546c845a9878e08649f78970878f16a45ad83c710952d6e8f78b810d610f1e8ec91ef05d6082401283c6960b429463645a98b52527429492010d72532a103ca1d01f225da016c20700592b36927940b29d92a36a2d91ea920b2f6c368416b8a6603e497581c102d51bd63f2890484071bd41a9820314de4cdcb4a8223063a06dc0fb92b51cfe4622536d11b16d24042532c0fd1f3a4d1252ec5ff1959272e0ee805e8ffb2cac1088bb080af167c9df85990a72167cac6854113961ff4300810d041e1b3c365860513d2031c14880570c96006c00f829725ca106c3ac8f811f6a29747d747fd8c0204341078629274e1814148918913d2192c00587591a5a2ec469b8fa504d61ff252ec5091a35272e32585990a821b3c365859f0c0208842e281f7298926ce26991d0921356bc0a248b387aa285a448c6252b3d1b363668f2a905f376c546478f8a0215921b7c6cf06de16723bcd08521ca09bc7b2475b9b8e075c0574759a9fa2d6c1088be08d2b1a5417c878f23911c5e0e395f88ccf548416495a28cb314c407e84db1211113eb168dd087eb4764a42430b8c3e41c2183c20901850c0630f825517ca0bb2166c2c9042209dc38b9520853b031c72c42378f521e243cd89b2845b1804a6f411d81aa04720f6cf0105ea3d12092c6010c4603cc2e691551cc2195a079c7190e36195a03fcceb19e618ac677402fa66a113c5b9802f01e607b403f8405101a017404e801b045a04c409281291e05049699a844f16e600bc07981ed00fe101402e801b101a0274094844f005e03cc0f6933516e601fc406809d0142101402e801b003e08b40988125250e21ac05c8acd105e405480b8a5d27910496202812502520f34459882f0b9e08da116d335089e2dcc01780f303da01fc202805d003e006c40680a1013a4a1c43580b9058a002c7d48fd11faa09bc7298a5d1fa604941e685cf14da04a4459407f85e60fd432c830714ca0a7412393bb0eb21d6c935877900fe3da409b800a83db03cc5b9844f00824a2402b83f5013a02841858bf503da199c33c960c83db03cc944804100ae02845fa8b73089e0fd41858301013a04a40138e710cfe171c9ff40f3a50e21ac227822d266a06f49a3840507e207b407989ca83db4d1c202802f16e60bcc99a81ed053a091c9dd87590eb649ac3bc807f108a453203fc0b904de01fc0df82cc83db0fc4202928710d600bc5b9844f266a07b44488b05217a44a41838135202d2c1605c937d0e2629743e79291224122465d0914c83db42ec8928307026a4052079c32b256a1804110402f974600bc021805701922c12017cba3174a22440648c3d00be015c0178403225204dc7ea402f9752113c5b983f5060e299432c81ed00a600bc99a83f101e6002c7e987af1fad03ce22481371ed2018c079870d24492ea689081371fa12e965d18b05960a439c09b88451f852e8e20296df268e017c02e8fc3013a006c09881291ff12e861838f4696e7113c1168326960b439c09a8ff8889f4cd40de8f5d01662c14557921521ee43cc93f929b1f8e489438987cf089e017c02e809d2601113e1f7844f21e908b61168b73160b2c1487c8137108a3f1a5b9d27f045a2dcc0de809d253604a400d8b918c0a01725b9c22d00ae00fc7e38137101a43e2582ccc521f108b62fc822c959b404c0988fd094db002c7e182371f51299685f81371f7108de0f68edf048e08da116c6b30459297638987cf089d22ce7dc81311fed08b611686051165063e0c78c6503152866a6b96e104222e1a4e5d08b21123ce484387af211922ce99a81bd268e272c1fa422d8d6608b499a81bd250e21ac2d0859f0a7218149a383f528a6374c7948e6514c9196684681371f5108b6116831f0a2e1962417cfa902623fba32cc6b3038a0fd228bc605268d08b619086a1045a00fc91b918f0212027c01380e12dc508b635983210cb22c1499a83f5060e4a1c435822d1fae3f540058fd10afa1ebc1ee8fd307e2145a116c1371ed242fc0298231045a20ba435c3fd050d20be018816100c604dc89491210fea1c3438481a1225603cc1f88dd281e71ec48908e65224a584c1c380f28cb3297441781c11925145e50c8a6c87eb0fd409881351fad0fd67bd813720310ed64cb88b28557150c8ca95cd1f2211e4435404f8b6e2e841fa80c3009e0aac2fd83b487eb216c5c885170676189434283bb190a19d41fa8f9b00b9145e5c8885b159a2e841ce81470cb21ae428b46598d62212c40b933d10a6203c5b986590bbe31cc69189d71a72071cae445178d0a216c31285169743216c19d86251722150c342961509552b3619d81470c4a1a1426095cd1f22) (ReplayFast.packedGroup 6 0x1404928841321590e1e031842d00aa00cc7db80e100020664059816117ee072c14c8751246a1cb40d78ff5096a589a128c0331f6e00c4031842d00aa15c407080d7033e057c1c390b50b2e41140598eed1bc22fdc3a78267053248bc0a2850104a21efc60490a6870f00cc7db80d7085a038425794e50a02104c8568259a4a209645f9430d896a2da2163c00107de017a0f8c3ef1be906561fe8ca6823f065461b84b3023e1d320e6c3e71b9907268aa90ac834342e415090a8823f1edc39483c30026047a0adc57d0aee41148cb90b6827b193485440e181c242cc088c40300f1038e086810901c61292070d33501c242b40008e5882173b9c11040eb816e5bb403b40e19e8a000402f840507e242d43d790ae81a71cd409e40bf8002467490a90ad206a3edc0ac91cb216e01e41ea840107de42cc4df80bb0af6036c03dd3351e8901e6000805e8067000491b4003a7e20432000cba9000a42dc0639045019642cc2bd842303e202c4031844d0fa61f443eb926b0ea6000ca5b8077000200cc0d0906d187a42a4163807a800701e47db80c7208a000c04e815702b6034a03cc0cb2166001485b80c7208a15ec21181f1016200c40b095b500ed000e2808079017e40d40018f4502b61cba001c0050006140405f93f1206a01e40ab80c1208a05647db80e1022102fe03c81570006027407540798e5e02fc7a280cb2166001485b8423000607c4058857b033201e4855830d1fea036c856810b0a9e20043ed872d0eaa54740e58fb7026a0e5c85a410b800a42dc05084b509622e6c85740dbab6a1fd203cc005216e032c8598079296e0d945e14079800a42dc06590b303e21232002c005018e4114001809d017e3d140858079215a032c85980bf1e8a032485480050006031c822838703e21fd4384871301121f3c94090b903920c34a4a8f971fea036c81a41c9819642cc05f8f4500f242b43fa870f0ea6032485480050006031c82283870cf619c4058809d1cda39bc855838106ca295c0e4960d230a3fd408d8a42800b01e48568003018e41141c381f1019642cc0588157000a40d406480bf21523d1401a87f50e1e1c4c3a987cf250242e441790ab07020d9414f88f1039a316460a857d084242d41f790ae800b055c03c90ad018e41140f880cb216602c406480bf21523d143fa80050e221c4c37f87cf250242e441790ab06ca14da1cbc3fb268d01e603c9215216901e605f8f450006031c822809d00f2055c085c15b01d640d203cc0790006031c8228387019642cc64787550f9e0e5c085838f252242ba1cbc0cb216601e4063904500060e1c647874f24d602fc7a280b100ed0e1e0cb819521560c347fa410b817e3d1400186710cfa026c7368e6f006600c48368fb701c2473203cc0c7208a000c33d8671013a39b473781352c1a3fd2002c0030ce219f404f8e6d04ce09ac45b90a68007000c85a807903e2032c85980b1013a02fc0638f45208a15f400290ad0216055c0b0815b1f6e40d45d287612162140420f87f3253d042e05f8f45019642cc00290ad000642d406390450afa07c405887f50e261f3c22a4005800a1d748574005819642cc21080c7208a02fc7a28003216a01e40f8809d25221f543e99253261649ac9128fb7021600141e184b31741042e05f8f45018e41149128fb70162027403b83cb02ae056c28080d38ec240d2001c079072e42bc05f8f4507da42b420280cb2166032485481f1000642e494087d324d62eda001c055019642cc21080d32156000c7cb40d3818e411406490a900c607c406590b301620a7c0cb91d2800700d406590b3070e108402a81f10a02034c81a851b21624a7c3e587b100062e8c1d240d3806a031c82280c9215207c4058815b182a18c4719829f01a6035c24090ab1f6e20bc01f810a87db032485480bf1e8a032c8598397215e10840f880b107da41b4b76937c87db0fec05f8f45072e42bc03c81f10006172c0b24003818e411406590b3084207c4058809d173208e42b88501089a1f4c917930b24d60f2c93d9225000642c47db851b174a47ec81a8f2d02890f2e058809d244a01dc93d83ca872f01e40508e6d1cde0fb41cb8dd280f301e485b80cb216615ec3974079a16e01e485780bf1e8a1cbc0318055019642cc0f888ad0bb6032c8598423019242a414d90a717761f4c935937d20da07dcb4c45dba1722f0c0318055019642cc21181f101620a8425c87d10f8e217c0d18b7280f342dc03c85db21620e4c06490a90542526485c45db819642cc2118bbb0fa64c2c93585db1787032485445db819642cc14f82a1215642e405f8f450bb64a7c3fa85010a12055c78b9034977707c406590b30162113203cc079175302fc7a24b9b9cf242d203cc0790e5f031c82245db802a42b203cc063019642cc85b842303e2027c2ed81a100020324854872f216201e4133826f04d641b474c90a68e5f0fc439d45db83e2032c85980b1261d07c606590b301420f540f890b507ba0f6c856872f215d0f2e7db8ba5216107c60f883d5004242e406590b3084a07c41ea80b10142027439d90b1079601a4014801f22fe032405f8129208a42a47a28ff5176e0a8402881951bc907c606590b3016242bc06480bf018e015421083d721523d1482290ad00c62edc93581f121720a845cd8de283e3032485480550196)) (q (ReplayFast.packedGroup 6 0xe8a046c0331f6e01ec85a80b7215a123c85b80e10002023485c8ddb1c123d140368dcf01ae40d2046c0331f6e02dc8568039216e06e4000808d086e493c85381bd054e0394706806d00d640d40c28e051e8a21dc60a40e5809242c4853861100663edc0008e6d1cde42a4201871920da07bc12d8f4501ca119205bd155011b004c7a2807b216a42cc2be80bb216e00cc7db8093011a42bc05b90ad070a55d205bc3fd00e10236000806b1c1242e40dc80492162110404680af249e0a6415990a7215212e43ec888f0f9242b4319838f07ce37f2049d0b507aa0f741ed90ad1b9a42ba03dc40500f601c60098070811b01240008ddb0372493c9934089906e531c3ba407ba16e10140009638802700cc7db8161002501e60598071a6ea3d12024c0331f6e01e403d904500923d140b0801307d201247a2807b208a00cc7db8161002601c403c404980f641140708089216602ec046843d00910236049807b00f200cc14890db016e1614046858e816f436c148809300f600cc1a5858f0a7a105a049c07b208a022485980bb01c2012685b81990af6012405b81ca809301e4049874d01d6038402490ad0ea2494c85b807b208a01e40199263061a2bfc05fc0bf1fe903ae02490ad07aa0f5c39d90ae81cb0a441dd90da811301ec822807907d201c203dc07b006601e47db8089206a057c047caaf00250226031807900663edc070808f1fea03540ae90b703460224919829901ca42bc4df84b5245202d49f290a881cb0fa403c408980f2023c7fa815d216e00cc7db80d5009242b407090b30112024e09190ae81130f5c21093d3096a1ccc3e08dfe809301e40198fb700923d14044801302c207a4822408f81ca3912044c079074a10cc1f98250809301e41fc804900021be472483911cde0eccad5907880f300cc03c8f45007a03ac04490ad07ce03ba044c30302ae03ac1c9843b011e40d404990b7033e00cc7db80d7216a03845f9872101122422075c0791e8a00f400086f9012642dc85a90af095e00cc7db808f206a035c070815704b242b413590b301d60652049c0791e8a00f4b3490ad2c3610f40198fb7011e40d406b80791e8a42d407080011cda39bc37c815717e61c840448093208a060c20b814b073614040a2819b033a3fd48558311024d024e0198fb7216a023c81a80d701c22fcc39281930e4642cc04981b70349023e03c8f45000209fc85b808f02ae399c937408f811e42cc85a827f216e10f428d936b215a00cc7db80e103123fd406a8bf30e421edcb278396831309fc0c490b6870b1ec43ea929084ff023c85980791e8a42d4070857704fe0c0c0b79045033202ec0e587550f9e03ac41d430380f20a447a2427f80f202dc7a2408f80f23d1404780b782ae0a42047c0b70a3a01e47a2808d011e2164148408f800201e47a2808f0df2006c0a6408f80f23d1404690b7086642d40b79045082a15e40198fb701c20e141c88393215a42bc24783d9095e023a05bc0791e8a023485b8433216a00cc7db80e12c6e4dac8c8841b02de42b48578385208a123c1ec882a811b146c0d9827f005247a203cd0b500663edc0188079208a02cc0b0808d002642dc05b90350a36104c856848f03123fd44b985710695062628d9218816f01e4822808d216e00cc7db8161002642d40d281b701261c941c340938ea2024a03cc0790726454c03c843b216a00cc7db90b30026055c0af903507863fd405b9365216d02de05b84230962062203cc07907aa100c85790b500663edc07090b3002602dc0ab815f206a0f0c7fa83fb060642dc2bb83ec87f703842b883ed216e146c93780292bd50fb62108aff261d0f0e0d3964322d20394b538598811b00cc7db90b501c202cc0cc81610af2004c0e5826b0ea242b4929925101190a8e836826f2152195400940ef87224f148c840eb87b603bc8574013a16602dc0198fb7006203841e190b501d642b41ee848f0fea38cc3868013054503ae07583e380024af2075c3c3216a42cc0198fb7006242bc1ed842101d50f2e21083ca878742cc05b80331f6e00c41e190af07de1cec858841f00ee1c2438987ab0f9e11441f181e9281241142bd90b687c715c41f7873b216242cc07090ad253e14041f190b70a8e27321f1cdd3088218542b343c3a16600cc7db803108420f0c85683cb87ae03aa1e1c00107f647da1d2c3e30e7509460388ecf2089062603180331f6e038400080d5034648a4b1382990e563c849359225208901c68578433000239b47378189080258ec23290b700e23d1401e877707760a420c4d0af037a40d4219803300021004b1d8465216e16441288f45007a062437c438780663edc0ac80d701c242d45f9826b2159024e00092350866024c854930905663a02049c0331f6e035c0c9873f028a14040009235070e42e40498397a32242ba049c19300ca01542178092870f038415a82c1215201d4855426b8722010c1fb93ce834b00cc7fa8fb701ae03848aa90ad17e61c84394969d011b4fa4857407581724cc2038c4330ae201c40198fb7000200c41c390450b2e069c7908299072e02340d281a321563fd415c929901ca429c854826b074a5c1c03a43a5a16a1c34929925107490e5e85a8063086601c41cb80b52152003494c90b921561b5c2a983a5ad1242b21cbc4af085a015492a8d9524a6) (q (ReplayFast.packedGroup 6 0x3ae30089cb01d503be315877881d7188c94580250be603ac31d863d0d6e03bc2a081d31af223a44a688fd059a232a077c0c70be603ac31181df0abe06ac376866d1cb21732075c6010c460024530833503bd03a62ca858900ae195a073cbaf0c562eb2072cd3316820efc58d40e1ad2e2b2410c8af081af541c5ae821117c503565618abb2d9e28aa01ec643007902fe5128ad70386286205bc8671ec502ce439957d01cd024e349854b08d2130ca4094830bae1e74ab78707032e02ec3f68425055a5be425d408f86c208ac3378410811b4dd40c740858466001a03ecdc50dba327a03dc6dd18c501e61778a4480ef435c534407185ba189419b834d14de4cdc3528353256a06b4101829280a306acb5740499baa04a407484a8807b263c108897c806f074c019c55928260b043764031adde0ba4abb401393d21b345d8400780020f8c00083f100663edc85681112166001c85a848f07ba32948568049216204448598007216a0f740198fb70072123c9b8850100020d7c0ad8caa800f0b1c000c007208a38f48578007208a00047fa8013096a12cc85b90b50bde055c99a808f1e89004e0198fb71fea035402490b1215e0e342138055000e4114034803d2c8e004c395930b24d649ec2068501006e42dc284903500a2055c0b78f45006201dc05a807d0de642a413381eb04a654f48534051800e41140d383d52dee053a01bd0af009242c41c684271fea00f41e480130e564c2c93d850124d6173c0039045000206b401b940b214e01446a990ab065a4dfc81a4051800e41140d680012816429c0389035065a014485581db0ad501c60ab8007208a00cc7db806d02de4a4c7a290a9006202d403b4051800e41140d680012816429c19690ab058224ea01bd0af009242c41c684271fea00f41e480130e564c2c20685ab24f6591c85c85d10c1200dc2859034806f01248588007208a4c2c93d850107aa0004b378c808027012485890af1fea00f4b2383d5071a109c0198fb701aa0154003904500d203840008e6d1cde589c09093d321aa5b1c0c882f3216e40d4855828120da00dc009840d0f961bdc0f581ef214e146491e933305723a0c12e83750ac21b944708c3f050a2182009c00100da38240248e6d002500f60198fb701aa0124858838d084e03840008e6d0f721ef4985917b081a04849e990d52d8e0bcc85b9035215601b47048013a64e146474186e51ca9001e003801300e1001e0038013216615ec05d8049216210a40198fb707aa00f48578051215a00e41c4844d0faa0fbc3d8963d2169014601e83e7215d00f61ea804921620e340038013216615ec05d8429089a1f5404292532b65004e00984010026001c0cc80331f6e038401e807900f63d149128def0e1a49ac2a3872d00a254748578ff5086a06bc0f8407ba7e6004a03cc04921624554856838900663edc003842900f63d1403c90af016e014203cc0011cda39bc03c407b87124894ad8840a80f3328400f924b18a61be4711942c80a3014402490b1000e10a40cc806900aa01e46f1403d809242c48aa90ad0712001c0198fb7206a1424922874302aa1da2009d0b522aa42b402490b100663edc003808d206a024c009803d00f5024e02490b122aa42b400380331f6e123c1c480e107aa0fac41590ae80f745548568007216a00cc7db848f0af2038404987ef01660f5403d84ea816742d40198fb7009242c40039155215a023481a84290712004c05987bb0ffe02de985840a816706bc2a280491cda39bc257923f215e10d465083d1072a491c18c8c5a812701248589155215a001c21483890f56102a046c0d702b2142453193c3248902160038033095e0c3425a80bf216901ee1f58401215e12bc85a40518caa19240d0403d8a024862003c0492162001c21390af083e42cc21590b907d60082009c0331f6e42d424780e11fea03549ba8dcf1e89001e03d90b7000e004c04990b28027072405990b900f642d400383d507b200848574007816642e404690ab007a001c009829f215219540198fb7216e02cc85c8001011a42ac01e800700260a94a0581b3206a056406b81b71fea065c03d90b501c242cc2be8723023e42b40e690ae800f01ec85a90b700663edc028800700aa3fd485781cd215a123c075403d817602e405b4013a16e02cc85c8445011a42ac0cb807b216a0124858806900663edc000871d0f8e1bfc3a680131e8a01ac01e80e502ae0564042903504ce06cc05782b505a242a2072c197009242c403487c70e9a038403a8c8f016f42a432690b28027065c0198fb701c205840098075027902ce0728f45002600cc7db8161016602dc856808d21560ab40cb90b7009242c403483e1215e01546f1926b0e320a8c73940e5816e42b404690ab055a01ec85a90b7000239b473781cd215e015407290b3086e534c91883f7067618948ac846481cb065c02490b100d2038400080bb0afa2fdc0ab8e76816f01ec85a80331f6e038424780b700a2001c7fa8dcf1e8a0394075c04921620e240198fb7007203841d187ad0f661eac393840b020614040ab815928a640d205bc049216201a404690ab032e0ab40198fb7016e03947a280b31da6378a072c3d526e902de03d90b5011a42ac05b80bb016642cc9b08f44816f01248588069032e0ab41c480331f6e123c01c92550f62) (ReplayFast.packedGroup 6 0x56e6d88c4482b30f1c1008cf882ab0cdc300814ba1ae2aca0a1c31f06f902d6172867e807308642d3861f04aa0baca1d8e370f0a1dfc01c8715100e49dc13c82770c2e186419780b502be0ab4215819d24c104f612a82ed06021f843bf41138d064e5206dc8d3260a39ea047c21111de548201bc209041d00ce7e686b31fbd002619f885680074ecc00480030c924f2a004c5390ab2504c337851f2962000c9e58033001225641ff940f09f500ce2ac8539086610e42dc40098006256491d93ca80074b7c2ac8539011e000c0ec816d2cca148c337803305c200da001c5390ab2023cb51800900064c844bd866f15b9000e2ac808f19be044c001408f811e4b7c2ac94ad147d023e0048559011e1a745758826811f002400b80010ab214e42b886b91a6604f40d5814b2826050c33786610a3e5994b36889325060d5c05682bd03be023c192815702e2001c501828b0ba654d4a0790df22123d7c87e891f01b5052e09e81ab001221a20a1c1ab0012005c2ac85390d72504c33786610a3e5994b36923f247a224c9418357015a0c940ef808f077629b47708bc8827b4b7c2ac85390dda1bbc337863b0c7a147cb3281d30ebd049e4f483df26a5023e0b7886480134b7c2ac808f00120754a6781dd28aa02ba004c0010ca61dc429c865300124f2a047c1270ab24cdc29c80ad014202ac09e93cb086640e421c808f197104f605580a1015a156429c81db197210cc17085990cde2b7400d840522fd049e2ac85390d720cdc77781270ca604f428f8143015610cc21f814d27961bbc013801b220a0dd496293ff0519050e32992df0a721564093813d0a3e0cdc20a8029029a594c04e8b850ab504f6337847d200a1bb2093c5590a72599408fc5230c7e11eca4c41119b3608545a540f588822e4a075d16306e6507203dc3390555004e36f886706fd002622d845d0ab2204400481b1034e507427d895880131544728400181d6000403d85ff0c02004c4ac800909f501fe15f9350802701fc2ff85f3002634cc08880f500f62a0c08f8d371a7631d46879439046e20a208fc5ff00260004341807b0c022a0c29c86b91dce340464387fd105a343a07ac5ff0026180465940bb846e1af203fc5f30c02000403d862309fe098a03dc07b00fb17fc8dd407b8c4600040a58683190a0ce407a853901d64f2c2ac92df08b652b44d740138d06188c0008c8501d6004c19c801700f64f2c96f89e108c63c2a03dd211002718042f98013004a0824354800100f61564a7894711c0e1d9203dc0010a72004c30086a901d6580a009c00108ea004c961917c8027172c0124009800203ac9e585591d965a241314005804a0824a2740018c020004075862326ea17fc94396df00be017486b93470b3a4cec32b809f003a009429f8cb704be004a000c54501d6188c000807d0bfe18042f98dd3000a06e42af8335256a00242c58657058a0574699807b027a343a004c5ff000a157c8dd957b03720164075807d256a17cc19a81b7013a18046e980010c461a0c004865722b201fc140802480ff2a1c69993b918ea343c801807f09b20efc5b1407fa0c60d9489340098bfe00142af91bb01d601f40dc92b50be60cd40db81b3015218046e980012af619540ae8d3329462cac63a8d0f0a7e07d465983bf20c644bc86291312076407c533912d017608c4119876a800b0014976807d25e6538c2f9862300fe05742ff8d330c02047a002c5f30bfe01f400486230aba3b1c09386571d7a1b8437388c9000a0cac30695552309001600b83232cc600146998c1904662caa093c00900fa17fc35b85f30c02374c000868308c6161c09386491dce005c60c832302aa34cc88780070466039209ec3bf0656443a03fd2ed25e6195a03ec5ff00fa17cc6998001165634dc2d5830b176101f6004813d0be6050c03f815b00f9050e2f9813d0a5200042a28017273e050ca7895331bd9050e012813d0d82002434186a505b247c423f91cc827b01fc09e80170be6009435480090c4615742af812706a602bc950814326da057432b414385b2552a09ec5f3004a00240758cbf00fe15742af815b027a118c94485a0827b3af4b6280af280e0b0a03fc601004a08e4140407d81d6188c367858706fe354c32b40018002002630093248003064409e815d0bfe188c0c185f31a661804abd80eb1ba60024369855d0abe3b1c00085a100fa174c003866511720ac424e81f480fb18a4075910920ae441c89680bb00d2427486882a70c2218d44a48da516c22fa43cf82112d361c7c0a19278800317cc3008dd31a6614fc2c281890002174c6c5910a801317cc3008dd3032204f40ae800902b217fc699957b0a8a01fc68783bf0ade01f429f85851b3a1314885407d858a482413e90d1220e184403e419182b238c20c4c2b103e9060e32a813c82b317fc09e815d02b6188c2f98d330d06002466d82dd02b1002631486012af6188c35b80591c1a06e42ff92fb0be634cc00494e302b10576300871b0049056e2ae855f23490566a978d3b0c5636946c4850f158505562f9814fa482090209ec6290c464a2a093c55f06a63a32075c22d01d5048e2d5830a81d717fc07541218ffa43c208fc2c50a8a01ec03e8d0f106a34ea088c6910d2e363203ec07d1b1101ee653807b19e5040e2d685cc81d703ac066860100bd))))) (q (q (q (ReplayFast.packedGroup 6 0x285c48184a9013a031c39e891c84a7329c685800f239e094c1458233050e017c50b81c51206027c063824316fe04dc0998fe8851703e452442539a16473c1458ca72dbe0a1c9ba805f268e435c50b81c51206027c063824304a60a3c1198247184e13947d9428f9f7a3efc1ee8fba8517342c00791cf0516292411993a5042a084454c8a370c4e0cdc03b428b994e0a1c9ba805f268e017450b8903013a077400d891d2d4e296a13fc1c126f109f614393470959003e00785f91a1509be10a826e801f1814007415da66a24f414b400f801e0572103c5ff076105762e78ca7079e081c2a1854113820ce48e796df050e4dd40a5815d00be017486b80cb205200745bf823304ba3d4c5b74207867211c20c0c6c108e104be08d83bf09a622cc80e88731fb503be10386b50cde1814077812f03022702077c60501de4d1c7e74207a2c6473c730829d1cb2480c1c04181adbe12a4252926d258103a63408ee70c4a4e5c16e80e8825f1814b6f805f14b6077496040ef825e03bc8758cfd01fa2752097c6b501e219bc25384a90d9e0602077c27d21d6458c8e780ef025e081c6a38b2f0466001c14783390515081e35a80f10cde09fa0c0ce61053a0e0a097c6b501e219bc13f80ef04fa43ac8b191cf025e2cdc1198007048a40a49fe824128060a3c00e8381066e06045df906f04aa3592097c12f02ae03bc13e90eb239e0a2c0038233040d0a2e4cb902927fa0904a01828f003a0e0419b8181051618ac1a390fa8517266c1a3881a825f03bc35a80f10cde43ac8e7812f05160a4c4cb824520520904a01828f003a0e0420483370302129c51a8a8f0c563b82149c12f051609f4003823314350a2e077827d0d6a03c433790eb239e0ce418295cd19f2152c1478007046625dc57484cf051504be077827d0d6a03c4337916305260c14ae68cf9166e27ac267812e852703bc13e86b501e219bc8759163239e2a4c51684a704661b3c003828fa052500c1bd40efa2c6120407780fd05320a3c1494299a2c627e2149c0fd01de458c14984c314110a4e07e80ef04fa458c4c0812f8d6a19ac8759163239e08cc00382452052090c1209403013e02a4056801d004e00ac1c0839908120dec72c856d07a60bdc097946d03022db2147c30512d903be1478305090209f435a866b21d6473c34080ff01fa25d41198007132e40a49fe8241280600741c0839908120dec8c1818112d203bc4c4428f81fa03fc14784810c0a270413e8293053217fc54c4299a2c601f44f84293a1d6473c4ba8233042a001c9fe9080851f09f407e848121d6473c30289bb13820efc4ba8233000e442c4cb90291ba645e2145c825222d09f607886b50cde09f413fc86b095109f68e78c0b0bfe18148e780fd076226742ff8605239e2ff460984c50742440213bd33500822e5a138d299284109be1088bc482eb524469140b584de09dc000827102ea09bc05a8ae304fa0eb2138c26f04e209de934934a84e309bc13b826f02ea000413e80b504e200dc18d427d8baa1354684427184e2000435b826f09c202d426081191c82005c30d8cdf1bda32ec6bd8931051d09c6000817504de02d426094a9243e083c6f6868d185235ec498855682eb09bc339800102e909be137827109aa275a138cd0d04df09bc9f7821512f109be30e84e1016a13048bb839d29f20d7a0bacd7d09aa283205ac4e104de09c400184c1232a485c07880b50eda2b8c1d582ae816b13041389217073a465407886bb171e4d3c13e934302ea09bc138847525921ae426094731b06329c2d880b484fb1a349d6427184fa2e3c13884c104de05d435d82fd04fe13544878d0d0b4e0a2c1ce934f228a342c34485571a210a3e9c9845685173e440788741163d09fe4eb89cd0b4e1a348a2839d1f2203c43a0897484fb0bf413884c104de05d42948acb004a459410480f11c020bc43c48855240a1ab4346868b181a243c68885571a1509c6138826f00024bc2138c2712bb235bc2638d4a84e34d04245852d088e45120bac27114aa09c426a817484ef0004568427189822dc4137827100024752138c26f00061aec107902524460824a12426f84de31744e8426f89ce1332135c5471555098e75e80af0dd60acc32b425b856a28e212ccaeb2ce1094e5709051200204c47e24251941625945ba899e847308e44aa89830386263211ccebb134a28ba11bd1c3068a4e24123869480674d1c019423187422992116c625044108ae42e82ec8407551c20a40b58a7e1a1435380b481c7038c25642018402261a074c59301d10806100853f09de296a100c2010a820cec238420192ea26ec10a85b7076251ac086820121ae3eaa100c5f9137651ac589883c83eb085417885550dea1e1a0f9d15106361af416282090f3621bc14741f189ca137c67c41ef81fa081a0f5d35307aa0e840eac81501f229d20e6c35324c90726310831a835f181458641a3a97a068a0d6c6031619069e0e180ff1c4a1f9c3d4874b0f120dac1b4944d0e160bc203ac19700e9069635c8a8c83471884587416f815605ba0d0c0032d81067e2968e34833b30ac628419b8362492206cc61d01b1065601f845e83230ff41a0418986722ed206ec1f301b9060e1fe92ae82e30cec282416f815a3faa01ac035079505b6299826f04e2543a0afc0f90a66544a0aed6df1d91) (ReplayFast.packedGroup 6 0x1a0419c876f1a8505a63b78681020a05a444e83372d56228c43c81ada8c247048ae41698d7201940b4853b28da21f474f815e82d314cc032806302d203e407f88848353084446141898a7a1ae4900418191f2240400188fa8273071c8f3412f8aea15cc8ef412b80261d6a08ac35105ba18942f340f59c0a2a0a077ce91052d038e13d92c51f46099206fcd331656021460c40d98d9633343658ce9109d02de36582250f6902464f48f94810f331c4b5407b89ca4c6201ad0dd21ea0d9482b4033847e4a845c4402987b63c6a009c1d1039d003e6f88df30da1002e2fc85ff00264cd413b9189001e037c005802900f6473c0e2860500ba4d1cb6f93bf00360a640c4883c8027003c06f800b005201ec8e781c5266a004c302810f0bfe4d1c86b93bf042646241df82992a1a4072009c5ff001e037c005802900f6473c0e2933504ee4624009811b1fe22b5c77980d680274cd413b9189001e037c005802900f6473c0e280132d2e18140878ff1268e017c9df9099173212d404840298c0a473c00781c5266a002c06f801306c60a1c02e934721ae240c9f189c1137600741208b7f005246242ff81b5007a036484c90931e7e055c01a4029a77e240cb6f933500663ddc84f90ed20d20584423400b801621ac9bb8f910672150c014400b80164cd486b8041187a180c8a5886b01c5002e00580df0026003c8e780b710d6021c28b860b13fe12b425486cb0cf255f42e682531fe6428c259810f2135021e43580b70016182c8e78517095a12a436586cf0cf255f42e680df0026003c07791cf266a4a1c08780f5042a021c57782971efe0de407c8091099e2ab207acf7901f203d4850909b21463d043d79094821f0fc49f140f5952e152c13540eb8af211aa05bc86b016e1b2c256803f01c502de077800b283a0dc400791cf0d3a02dc00994b1132e1a0407a93350c163cc41b680eb052e181499a9347095219e42e6816510e228944ad84d315ca3fc425a909881eb1adc07a85e30061002e06f91cf021e14ec2b28e2b022a002c518823d0bfa264208ac0df021e14ec8c3893c80171a04077810f0d961b0400780df0a76461c1158e2b0aca45cc29486cf239e2134009812b06fe4b5c7988ed5287a110499a923700be39640ae85fd0c06002c08a803d04a23c240e48954822b021c08a8133026e3f9a08ac1151fe104ae06f810f0a7603bc9c88564821f037c0878475230e21ac91b84ac821f270c13e41078672150423840df8c0a240c3028a5b277e017cb6f86cb0d9e14e42cf837f1f2e3f8a06ccf79131620f49a98233280102467f09021026241aa043ca25007a5a5c7598ad680f713242678cf8809b043499a8895031d00a699a889512fe08740c54013a39e003c4ba801309a62c342fe80910c0600a4153804d143603e417687850efe200c03d8b57168e2d7c2368d9280f7003c4ba801309a62c3430185fd00f62d145ac8d85065101ee03d800f12ea00a400984cf09a62c3430185fd239e0244043853f0b4a0ca406c8b48810f288c5a18b4f169a03e4176846d0b4a284a026c07b001e25d400984d3161a00a490b9195074e013406f803a802700a4009807b025e180c410812b020e14fc0439188820f041c009810f01e225d400791cf15ce3acc1768b430efe11b43c587e927f646fc8d08545067e50745aa412fa68e004e0958337020e00a4009810712ea003c097810700f625d48e780f91efa04e47cf81c114d659e41af4139a39e01ec4ba810701f2465457681bd23c104ae083807b005225d400791cf0a2e04ac09c80f9053217d43018af3161a0a4ca184139a39e003c014807b020e145c0958975025f046c07c8f7c825755f409586df13324ca4254410f805210745f7807a820f00a450d40b3878e3acca598cf880f7003c8e7802900f602cc4ba91b525a61f9c3c481ef05d9004e8e7812b0dbe004c4cc40b392ea07bc0868a1d15d204e47be81bd025604b44cc801b25a901ee4ba807b001d00a60078975005201ee26981ae80530ce4014807b0a86180c0c0919e81231a5c34d8af280f700a42fa8975001e473c5738b27163a03f409781ac80530ce44ba800f239e00a4abe88730166573429494b3163900a615181071c3200a403d8fed0121041e5928221159e08647f8409192ea043cb0c8b1c80f717e459382a31c320a9c4ba800f239e01ec58e80fd025e06ba03dcfed020e01ea014d1cf03520a8c19c82a51c7e009c00d80291b6e024480d8605107d06a609581a904ad0a9e8e78ae684af006c12b42a392ea003c8e782a2822b046c08a80e1208248dc0988298854b03bc00791cf06c60dcc1bc82a51c2a19da152c6df02ae25d411082a31fe24064800829f10824cd478342a382362b9a14cc2211efa3ecc08d80e0801f003c58f428fa5de4e82007c5f9001d0a2e84c909307ae427a13bc2770441003e302800e802704ac009801b29dd094e10a89d28017002c129828b044228944b38fb31f5a3eac3d78fb08517088478a8f091e363c4c48b87af0079094e005822104a63e847d98fb11e123eac7d687af12ad094e512969704663e0a116c5c9045908ae1bb8568801f473c129899d1a161a64119800f04560a2c6538287268e240c147428b933a28c41a389f8801f094c007895f194e03c407f828b13b90a4e1e791f326e50a2e143937500be)) (q (ReplayFast.packedGroup 6 0x1640bc80611246018c4718e9303861d1c39b887d01f24de430288d080c70164030887d00b2018400088e702f2019403181bf01f2058c3a391a7116a0bc202cc9230bfe016410c8211118d016649180fb0bf20184110892300d2018c033891b00b23cd479e92b91e66184c7a185d31e761814905405980c201646f340fb8bfe248a030c0591142018407d816902be24dc0c088f882bf05a4030806500c6057c47d88f70a8e11b49a681c110fd057e0af806112460194034806302ce24b42368705037e222a0b3c52f00ca01a474981c30e8a1d248d887a71d621442030c0fb00b2059c0308177114e14b445141778a5e14d4493406180c2248c0af869d02ce14a427780cf0a8a03ec491805900ca01a48ae91610f3203c43fc8ef108ce14540bb88a682cf248c0af869d01f60164030806500d2059c29f84ef019e15140e787fb0a22229c8b0817781f222220b3ce9f01f60164032806302ee059c4538eb7124d05de02c816900ca018c44f8eb711e9059e02c806500c605dc0b381a9037e22120bbc8a310f203f43fb84c91149057e0bb8059116205a448080fb128201940348063126a11b438281bf113103ee02c80fb22c2057c45180fd10f1057e02c817702be03ec458916101e245744a780031156248c34e9195098221e40d7932c81f705dc491818901f606944a2921301e245820d2d161000603e444540fb8312019403181a5000603ec67c41a582ee019403180fb125506260bb815f03033a7c749415f8a0201640b480650302057c44f417782d605dc032806702f23a4c3a29277066505e602c88a082bf45743cc874902be21fa0bbc16911e60194033834306661e548d3805911421e0c0bb8001111505de446939b1186099c4918605040105ae0b488f280b3248c0b4816b031205dc02c806500ce05e41998343129e1e8c1b3961d034a0b2447181c710f9069646191c710f505e6032806702f223aa0c4c059119e019403381888337253c8ae4189a876084445d4179aa8223320bbc17700b205e499a923882f31a7411141778d3a0164111817902ee0d2caa3869d0d6e1a040318067283a56fc0d883571e960bfc9b3841482f3016434e806500d2019c0bc8223206d05e602c818902ef1adc340817702f21dbc36841898d3a01a4031806704463d4202cc06900c6019c02c81890372066c7a88bf9034a5074adf924d17b106960d2805903362fe4031806900ce3d440d68f672c16419a0d6c0690336018c02c81ad1eea06240dc81c91ee506b602c806300d2066c5fc8b531ece062490c8f0503723dcc0d684b509623dac7b885e307de4a320d2c18900b2066c5fc806900c6019c7a880ad015649348f4419b8312066c05680ab2a8e10fc1ae81a50451066e0dc818900b21a0403180670426375c91c822904561a74a0e819b150108ae91c806300ce2d4c7a6806700c648e490c8efd1eaa46447a784b5035908a602c923900c6019c6eb81b903121a04a58822906b2066c35084188453018c02c80671eae06e4a588f55031207247a6421383720624a2e94b104263b5c0d2c1a5037252c40c4805900ca018c78e8f1f03923c42109c18928b5072636b81ad128a151c4a041b983120164032806300ce07240d981b917f23c34a2e91b90ac907260c480592b1245cc340806900c637745fc91e924921464013867f0ace018c03480671ea202b422284410b66246c734823f1e9106b647b83431269016602c85f1035a14f490041ad835a01642f8806500d2019c0e48e41050a552481b41c9921624440328069039106b619d86252c6601642f88fed00ca01a40d68941125607261098e86835b0cec312963300b217c47f681ad12220194034823c835b0194034806711f624dc67c91b3066501660bc805882d715040b5805980b248020d2d45b28ce47a202cc06900c6019c35c85f100b2375c0d28ddc80b317c41a486b9254a06b4962826500b202b420b41ad8be208a403480671c163a1441c92fd1d1505ae0e481ad0a8205ac115806100ca01a446d915d22c21e6407887f924264fe446f866f1d7245d42a280cf11d508ae0328067287608641088001118d0726277816b035b06b4031806710fa45743cb871504f20004446416b80ca019c46c943b042222fa0b4c16902d6002c27984ef03920ce40ed854101190696a3381a4839307240328063114203ee441890d01f63ada0e4c16902d6002c2778885114603e48b041a980ca018c75b416b82d205ac4a5918d039e20ca0b5c001128d05a60b481a902d6225c0d4816902d624fc03280690ede0724494822b038222bc4898951047b084c89d422b82d206a40b5893f00d20f1449941c981fa136c3fb416b9222220c3b7800b042605ac27881c882d701a403282130a1a44ec005806309ee24d4489816b1149087619c854308e1072603280691d0e143449241a982d2250c49b892d00c20194034806703924574a1d879903521fe44719175028625120e4c88b126e087419c81c90a5e22aa10ec937125a222c476811b043a24b449b86b70be225142b29219252d087610e876f18710876496846d00ca01a4294851304271fec0e7c79b22b90726032806329ea22aa0dac64b070106be29988a082d324544918169035e06d4032806300ce45743cb87990e2a1d2413c815f0bfe22320dad15d0f2a469ca90889a835f) (q (ReplayFast.packedGroup 6 0x1482082c02504f5037e6d38bd51e4636a2018c475078e191a012c683004a00c42e48104806300c409080df0226009206fc0310242000c0aa80de8243000c5c041138412545206fc3c7131218b40a840318a76044c01840d9808a00ca04bc6970925018e53d84d115090116022860121ad011630080450676189c0c8937510e901162ff8025000234942ff80250c0232cc2ff802501be01140318d0f290e15149b48629000253ac2f98d3302aa0efc26588bd1012021c2c040638bfe009469d80010bfe009469285ff004a0554000808718ea113c6874045800205542ff802518ea021c00085ff004a0cfc02283691a4a343c3d0913f255a34ea022c5ff004a1804659804501be1a94031868301b2025c2508e550305025e2f985ff004a34cc9dc8d0f077e1b3c02286010c4e018c04583cf01be05540008097024a01b40904125875e127423b412180d61d8c78a40978be617fc0128d332772343c1df804501be0d54300862700c6022c1e781550002009c0a6818305063c540f2809681b30ebc35b86270d06547c06c8ccd093e0812022c6010c4e018c00085ff0436315c33c84fd094a12a4367804480c700042ff802502aa018a06fc5ff02aa0c8c31380010be61804a1980250bfe17cc06f410394b25a6400e86f901dd03d619b814a81e7051c01940e59f16092a01cc0390279029686b909880eb065c14f80750ea609da048c5ff01221804992860126ea02943528223000200cca0d862301a2032407285c71ea600945d840e58c460482068c3530d4a02bc5538a6f02fd029635286010be600cc1a986b70d0602741aa94870ac606dc068831d0cf60a048fb8c568123000401984f881170ea408140338c0200cc032c9910082087a019c6230be600c401985ff000200942e684fd0cf25514254832b120d00ce01885ff0066019486d85f30c4626545e58025000232cc6998bb11656022c64b8d77042208a2045cd0f077e132c51e40658bfe000427e40338bfe00cc01886230002180432594a5014a05fc16586eb0dd2159c159853b08ea5aac292833d26ba0d5caa2849d2b9900ce31186a3006218044ca86a5002e1a743378001294a00cc29d85251d9648fc3729433064634cc0328007011603941df8233180d022e804967b183100ce01886230d4619b430089950d4a1a74191801700020494351869d1a661a9437096631966019400383bf01224432018d2b10c46244c018853b08ea45c45ce93d917dd00c6079864900020a9c079863b0c4650dc96b803306a218048d286b7052617cc341834d0062354c48985ff011603d44188373025a27dc27e8b6c81eb0c9c960408b80660d342f986230bfe067435b82930d06244c798951f2c82339c15584730412022c93980f4855718049a3403381e60004153863b0526550c3768567036e17cc01982ab0bfe171c325837f0d9e0ab4a8184ac855b188c48982930d6e1a0c9af95fa8557188c2e6867b0bfe192c18e88868527188c33681218c020a4a079c62301e60484000866d0dd218048c3805a82430aac33686e90dd60d4400f92d70bfe000415385f30066188c6a09187154e0dc42e380251a66048400342ab8c4603ce30080f318ad0a9e05480ad069e18f498342a5804a0a8e104817885331a3425f4293a1ae0a1c2e642899bd60a1605a86b084f70884107408989ae16ea02cc0590111024e02c8092822f016408b427980b21bea13bc0591d8909b602c8de284d7016490742638512198a12bc0010c0d09462ae8acc847b08442c1423b9eda1f74a1a422b95b61a7432880c904c508a616483bf20e9084e2f5934883834fac00541b3836607040df8c8a836726b40e189fa836306c40d9941c8373337c19040e9837203a20d7c5f9164208549c681ae839f4e2cab9826483931924a5841b98d66002a0d7c5df244e345a0d6c00b24c9003600696a883530c7c1a68162834b13bc005410b85e21aec3c288032915002668e8009021605940c4c6051a35042e300810a82ef34cc5548d711a9a536434b80ff0e021f7c6a2410b8bfe3362004c6a902ee042c0c485f319aa1a2c0d28b0d291a21243c58071180208cc00482f8834b042c2f98cd50d162e5435691db161906260bb86010217042c0c48d1503fa01c4b6587c515aa51ec5e941898312066e0c080c283131adc0fe8c3513fa2d146c7914f1ad6212c11d91d91a9254847f68bce82171aa4000816508ba042c19c81db25ba150446a92e92a621574a0385a28217083c000810b03fa06060388220821708240008aa31ad6042c6a484c71059042e00086b70d0a14fc085417782ee060410480251a290606175878910aa111c3564179816a513a0bbc1772d96177cb308209041e2e9c0a383c7088e37b20bbd6cb088e1ab442591d905d608241078017174e1a941a98cdf1c2650fcaf8416b813e0284af84169869a0c7c2fe816282cf34144e794b319ed058e34e86ed0c1a23fc8c2415fa77e057a039d06f00e609b4839415fa66a0cdcb6f90d70b860a5a0adc2151b7503ee2b08563234902466998b6b02b6151c0324069a59a0bc2033c6a5183101966178085168100e602c803880c70cac08681e3010e0242030d2c30219016603080590336212c356868d00ca019c4608069125d0186030806300b101a610a943a80c717cca46891a80c3066c425405982d6) (ReplayFast.packedGroup 6 0x178c77c8dd3003e45fc2ce407f802a10140728ea70d061a141eb8b391d45005675386c70b42528c7558599018e1114a058e7d002a3a941ed80cd01ca001c2fd807e802b00541f88ea302270f7407240cd818e003c7478ea7017a15c421083db08a61f6437f893d0daa395a054c6850219026626389f2801f5b7c96b800e80d733446bf400f8d8e1a0c33086690d921a0434286c50152048408680cd01320de41ba8113001e0c5c4f4806b025103360668b1703bd048605486c70d921a043428c3d1cc24f941f88403112a4cd40c68e2f1bb20484093837913523aaa093c68106565bccb7a90471d550486341812081531b1c36486850152049699a818e82430ef401e40a98d0a043434080a90d8e1a0434280c9101a4a1c9fa8df8815327a461e820e813302ac05486610cd20de41ba809903a20c5c089c6c70d061b2434086850d8a0434089411f8eb237a2089c127001d039607285f9195e03942ff8cad161a044c58a8e46823303e43d24115903e1e24a904113961a039452e86bb27a10416359907a81cb32cc32f82a51965037e9b781bd068608ba059c10d20f607ac7d34079a62e002a034c07901be16dc034816501660f1c00584c107420adc514815103e902ce2db8165074201cc6da8ac3284e2d840ad87f080d301cc0598db501be01cc3e18d89288e01a2059c0df00f2002c260815102d203940598ab129762a6a059c3c7290a1e1c3f28495016611a44fa40b381663432072cc4315ea30b410a806880f301e406fc0731ac62a3c67c85b702a2279c599821505e21e1c39c827f0c0a059203cc07300da037c6da8c9f1586070c1fa87a310160da419f86ed0a8a01e49aa40df82a216dc1e3860502ca0e840fa8a2916a22c2c0d38b3e80e70a1442591d9008e01ca040c159155901ce01b82ea808f01cc02380450101020e26e8e5a808f011c1e3808306aa084ca43856301be33ec6948d2b28fa4ea206fc2851092212c3c9861d19ae33fc68685a5012d020e040833b0bee004c312835300da0a8c0b880a1016e2a9c19f82c5050a21543d48083016a05e492b8afc81070d9c6374081808e0f1c142884b01222c42023c0d500e60a14425808306a6337c036943f0002150435b833b02e20eec2fb83bd03a602bc02380811ad9020e06f88170002000ca5587932bae535404193a281bf00040018cdd0f26037c97840d58546083a041d2f10a5a53da036c1130d3a1a9403980e500da312c082821515ed01b603386b70cc20eec34e86a500e6000c3518d3301ca01b4a6c8083297e1dfca4280d482271a7435280730d4634cc072806d00ce000ca6c875921c6041634e86a500e6019c00195d5010630bc24189d881cb0004033408380ce000403380030d3a1a9435180831a6653646128d5d2d7e2cd206fd1d92b0d019e03380838d4a01ce009801680db16942d58dba80cf019c036869d0d4634cc3528c25166a08cc34380451ac62ef42d595210c021e14660817a80db019c34e86a31a6601b43528687008a18040398b2b0466020c5e4821101c9020e234823301062e7c5f483bf0b564afc41185d8810711a411982112a42199c41687850efe1d9c3c58701049246f42d582c5067e2b0c27a8c9e80e72bdc6178c55008a16ac5bb80970efe5482033c0670d3a34b2033c06700e61a7459540738d3a1a8c69996bf00e611a468040738d3a343a033c69d00cd01b634e8314806318149df40258bca501a00cd06f00e609a47ac4013854a00c400981d106a24ad44c24013930a01b4009819b0062009406f8105069e05bc00c81d7250650f47c38772803305bc1a78019015e020401186cb010649c2082d0392709037e05a8687060e51c2041c34f02de4834af4943c80db00c404181d725ae01b205bc6ed088a1baa041c0310032020c050806d9d7a538a035d3ff0185008e19c84ed2d25006619c806d0046006403580b70315020e16d80310d52044a009c0310672009496e81db130a004c04188d50aba0b6cae7837e810700c40cd89850026046496e80250b1605ac04186ed02de40aa041c031130a004c01281db26b6020c2a086b70cc2098c061401383b6150496e8351235e004a018c03101be07f462383e481f72b5c17540df8302083a018c75725ae18e432086a3041e261490683370c4a0b74a718f8f022900960128031020a037c11a80fb0dc2089c10740fb816a037c012940703fa30a411a80030b7a0094a0381fd020a000ca748031004a501c0fe8c290d56214c40780df259203ec2a2857f08925a1432b40df820a0094001820f0412037c03881fd18523344a384113867259f2082c3390d52041408981d72c7e4a3a089c10506724c4401885630ac21aa4a1e80af06a613d2082c339262203ec01840df804a2612018d33703fa00940018031027e4fc408983c7041e08247008c49149a26ac60f89a10bb900c60188025266e07f400180df0cc21a1c05a811f041e53a410481051d29047e29e963081bf00c499b81fd004a000c37686e9067e037c31d931b0a7a0cfca1e81d71cba03c42f040df841e53a406f8209020b38044d08c4881bf1af43cd8330806304140018025266e07f4a5580312bea4b5c0898149027e4d24623811f0c524d6421f888101be10543718e2705d22cc460f83c72ac9047e0828113027e1bbc05a833f0c6e1aaa089c53d023e)))) (q (q (ReplayFast.packedGroup 6 0x1814a1f93231d8d0036037800309e613bc00686cb0d9e096c34e86b726ea033414a400d815e1a7405380ab0aba02dc00680c50b3a0dbc19d93a6815f13cc992825b0d3a02bc1388adb2a61031635b8625006d01be03780c501e61a7414681170232033c27795bf0006044208cc0030abe094208bc0c501e6294c277809f018a0a34001869d02231adc06640c5818a150414840c5818a13cc9ba40c58d6e023403793f70aba157c0058111018a02bc005869d0399044657d85a081e71b2c93a40dd8432068a06cc0f32375003e00781fe819b003c0e740cb801e241205ec00f234502d600781f88163003c17340a5801e16d204cc00f1a85023600783ba8103003c46b4063801e2182026c00f22b1011e007915a806f003c368402fa086408c284903e802300bc8294009801217fc68a8b21006e004400b804701ca085417587851006489c2df861b02820e847208cf6808f00242fc8d16802f496402e401389ca0392008c605001300dc68d80111a3a002402380f3028e005c009868b009a24e461a8bcf050a0d4c425885110921e048ec88050fd205046cc877d0b5632f466f80b5295a15744fe8d6b0a8a02bc1df89b913660f0423780b10bb20a643178e5f05d6085c08b404d8022346c01b8d1d008e051cb658ba6802700dc0088d1d1a36011c0a38013009e5b2c5e84013806e004468e8d1b008e051c0798013191a2f3c6cb82850eae212c42a833f23b2253c3d4925e802f346c00982f3002d004668d804d2bc21b4c01b91bb009a004412a8d1b0026517c646404d809a00dc5d3833b0022346c142884b0c3a253c8ec80370f2614a406f80808023346c14288550f52212489f884b129e004c01b8157011a018c5c188dd26de293caf791df03320a8405c84312b3609b476e922f002205148ab40639a360a1404680370da646ecaf0884b23b2004c5e78c8d2a42018c175408d9a360a1442a87a91096253c8ec80370102293c162959b049e45bc448408198d6004e68d80131a3a417c06140798742039201bc037139d018e42a87a91096253cb0e8a4f0772566a01bca7900c60a1442591d901f200dc178406380c60624072406380c6346c27484472972288403c80631552111c27486af109647642f9939b154501e603183d504ae01e2031c099011a020404c8a9509a6018c03c83d50bf22b0455283bf144208540524099813201e41ea80810a7e09f204cc10d010201e41ea809909be33da04cd37500ba017c9df8a5b1e36006c04e96a6810301e403184c109de020405e81bf18ce2c0c04c85ff191902f603c84ef09822884544809901190206031807909de043420786b307aa3e549d3860f03d245fc9f089bc80f329e44e78063036601e468e8119010102a607c82152b1e09fa041c60501c901e603c85ff0da606bc0048aa31b1e4dec4fe407980f202060318c6a80f3344c040820902f201e2040c20f010201e6a7d80790636366c30e8da48103083c0888079955217cc69980791a3a36942d580d902ed01e60e1844f1ae1018e0318d1b0026347434483e480c7018c040807880d74dd486b93bf23121c0c7d34063810201ac18f896f0bfe00944e7806301ca03e49a3807480c715940318a211546085486b9082804b0c7c4e480250351020603595ad01ca002c27784c1063e17fc04089fd13be4aa44b04081821a103c03ac10f10d64a1c4de406b80ea01ac68d4075841e08247008c0e80d7002c04084ef00d603942608075152a34f42ff82b7074235aa03ac00b010201ac2608075010625842ff882d13fa0864100408380ea002c03580e50982020a04cc2150461020e2ff808280eb002c04084ef09822a2460e89df0d1e01d2041c0fd08d25184a598787138a1f94a6d4081801613040418081035e02642ff89fc813306bc04c85ff186902660d78eb3011b17fc551408380d603946b48a9526f627b2040caa1186627ec07c8075a5d6046c3c38739027501ae00584f109e60f1c0b3404d974e011468a40159a5e4e8c69c400fa50e005400786c50cad005634186c90d8a005402082211ce207dc83b401580ea1014026808101e201ac00a86810d0a27a418a8681266a39ac195408180d6003c34186c90d021b14731875900ff4cd414b404d8d8e1b24342804d0d8a003c3649335052e01ac3418681023d01d69df806b001e1b1c34186c90d021a1436290d726ea023414b89e90152047a035c01500d6031c00786830d921a04362815d130a0caa035c68500e618a4035854500fe4e7c03a896c80ff01fc36386c90d0a435c046820e80ff101403a80a91bf201ac2a2868500e618a4363939f080616847cc406b80d601d634286c70d920492035c081080601fc340868509f202a4040807f0d0a01cc314800f010601ac04c8e9b1c9a3b6476880bd0846393c67c80fd01fe22a455a807523e90266342848f1c9633e2035c0a90d0a01cc34186811bf22c64035902d1f31020e34280831c9633e41fe80991bed020e1fe8ec0810301fc34280730d8e1a0c072808301964f5c76c8ed10102393c7608cf900862a7c1db96f1005637e406e80ff00c5020634280830d063b447278cf907420202065c0cb0872119203fc6c70b3a2abc2cd4015802a01fc3408685080a0c54755407f8c9201fc0108ea480ff3a9c07296eb07ae3a8a00ac6490d8e0054202807f1d4a) (ReplayFast.packedGroup 6 0xb401991b925ae003c8d2925a801f021402680270d6600cc8dc802d0d3a003c2ff84750a761494040803b1126118201dc33903820e0a019c02d004e003c34e85ff009a1adc04284750a76149404080bd10d6462a016c04d004e1a740078b6701ca019c01d8e3b0bfe000c051809d15d6141c0d885631ab240ac1e383b10a4e148c29e83b504424974016803f123a00ca007c69d0d6e003c1014085800613da036c605004d019e013860521ae00ec9ba8187004e0a3416b864b160900ee013869d2d2a00745c8403394ea286c53e8a4714ee08ec53f402b84320bac3c2877f100e49dc06d4027809a05d406f8149004e02141918023028a54843c2877f10061e2ca028efb02f60cfc019809500da4be409140278292037c02681750006500cb318243048240a4013802b0dd61bbc04a8e2b00ce00ec09f9683047a1e340a384f516f902ae00186b7078e3fb40aa406394a25932026c5f30bf2011e0bd809500735b3c06f4003808e0034000817b012a169c0018009025e05140a0803908da08642d381490d364e3a023c6b7011a000c006816b025a00040bd80950c3a07ec07c8178806f11e4058402381ea008c20194e2804717ec19b82dd0c4a008c01b96772c6a58140ae40378046189416e8337258e05741608337014207740eb80c10166171407780e2804717ec16980232c0a01c4193402385a64ad431282dd066e008c05680ab2882487401b804703c20cdc01b80632d4a03bc1324023a56a0cdc96382dd0c4a040c02680230256018c06582bb2d49040e19b810280df070c0374005800a355a0bdc0051a590136002804c82f300144ec4087800a021a0bbc0050df905d60028d3282df00143ac416d800a1ff20b5c005150d05a6002945882cf00149ef4165800a27a20adc00527710566002952e82ab0014a754151800a34020a4c005183105160028bb082830014687413d800a31d209dc0051a4904be0028920825b00145414127800a2902092c00516c904860028bbc823f00145c6411b800a2fb208cc00511d1045e0028d3a822300146b34107800a2b1a06fc005165503560028bc8819f001454e40cd800a2cd2061c005152102d60028a06812b001469b4073800a02449ef403188ea002200acd2f175620646374005854a01cc0618005041e08240399205002a212a002c0b5010600c403980b5012a0014066833b050a212c4a791d90a8234bc06f8c6e819b00c4004828510aa1ea4424913f1096476408380d514e248ac5e240958062001403980b50d7202340678339020e0a14425854129561e4c14288550f52212489f884b129e476435480d52c3a477c04a81bd0a8a11742cd80cd09f5041e6de8be3059a326a067c0b50d720234142884b129e47642a08073000a00c44c280d5019e037c06ac03124f9030e0188d2e802b205c00a40b581aa0a8c05a8073018600c463780311a5e0a14425894f23b20cec1a19449001214f406f40d5854601cc0188dad240a212c424894f227e030c06a8c91019a0f1a06ac073006236b434481751bd900567038014816b2614142884b23b203ec424913f00e602d2067cdbd059a2f8a05ac03129561e4c697812f18dd01ce0398107016a0014142884b23b200c4a908baa816b00cc039400580622c9400280b509c6180407240b5816a00c459240b580022c8a04ac0cf0c360252027d171001100c608880b50062216c06a833b0c4a013c08b8c7718d231c49028849227e04647728c6d0a961b6463941198d7231cc004854d0db1045e0118fec822300c442d8107828e035205ac0b501aa041c688868d0bd22cb2083c85b028e00c205ad205109244fc4258817006202d4083861d0b4e4cf41ce86892bfd041e6868dd11a4502d63698111240a212c8ec88170062216c99e93a3073a0824107808d0cea518cb504031854600c40398285109647642db80b50c3a041c9cd8b2c822334e4083d6b9165100c642d820f067600c2067c28510aa1ea452794e12bdd03368ab91df027e151428193f1001102561a18095075a4ebc0de852923fd03161798bf1252902d6004828925e214b4b618b1c816706ac94c85ae813317fc6d3407fa0ca44ca011c0230d7e0ce416e807e804730f436086b9067238541bf93350045020e2a08107266a4e1c7358195007e368a03ac4f3001501be03782752a1d01360ab804c80df1aec139944d0e8e1d248d387a705e205b41b540478c4a1624023859300ae538a026d3b90063189404c400d80ea15742af803109e64c94115803109e64dd400686b32512043c026805f00ba006404f801d04bd013601886b3006213cc9ba806f00ea163402680e509de003402e9347137a006c4c480b5030901d601884f309de081c2ff8031009a13cc07284ef001a08843599347277e01d499d8261016501be01884f309de081a026c06f006100a648b80291e2900c6435810f0062002c00686b70106100c17b958126ea006c05a81850c92193ca58833d009902d634e81a0810716842a0859f0006020c00690db0c0a4d1c9bf80c48107003404185ff1449020e05a80b7010503164388082816f0a2c05b909107b2425a05bc3db07ba423a05ac00d189d02be0f78952801b003405780030d3a1adc70a80410e32168429f80b5270102be00684f321ad01be2c581c8801b01bc16f806f0d3a003400591630372)) (q (ReplayFast.packedGroup 6 0x28c00280250052003c054879310da00aa012c00f023605dc012939901a901be00792ab020d00ae70e802900de033c08395050055028e03a800102de00a40b280a9267d001601480a9000a07ea03ac029001e02a403a81110176030a03ac00f0c4a00a405480a300ea03fc1a1815b03e502a60568167005a02b40b38001027605440b280a8815b011405a406f81fe01ba04dc09b063502ae0ec8e5c815352ec0a0403180161acc0d28903266a057c9df934700be21ac9f290d700ba170c1c0809d01420e0c960801d00362794b0384ab04ba38140188019147628942f695ec80eb01d408840a794322b5c06b80e1017e1242052d29d0efd028e01481fa813320544e9407581fe041a030c083013201d4051806101060264000816500160984110935302ca0ec4082807903a9028e041809900ea018c36086b7250e4efc02f84b70b3901d603a81648137048410880cc813303c404c8e6b03b650ac9ba4099834a05e407c81a50259025e805813120b1024e2a5807326a902461eb80e4811f112c072408987b60392042c4df01c902061ec80e480fb134c072407b877e0392039c4cb01c90026290800880db14f4004406b8a760022034c5390011018e35c800880c303a4011403f837a03aa006c00d04b100ce2ff80d8805b003c03e402b8a62024a014c16b02d200a48b89215232900a6030816a804b049c0e1811e801f00cc012800f0bfe52aa012c0330c0a00a419d814a801f003c01985ff004a00a402680030d6e00b40158cf91fda2b5c07d8785100600fc5ea8b4d0592023a01fd22717ae09345a7402b805a00cc30285ff004a00a400186b7005648040a3852919f6039434e8e4712ea07c4903402b806618141438033005a17fc0158cfb0052150c302933500be4d1c063809d1b9212aa015c0330c0a000c01582151c8e4ec41e3852b073a00ee004934722e100ae56780330d3a00ac594402d80661814072803b09ae000c2ff8029005a189419d9633001212041e3877d2196469c3f1883f05d64b6c129403b800600cc2ff8605005200b4312833b2c66002424083c701ca0e2c865831b098a1f32016c025000612041e380330c0a039434e85ff009a00b404484d700761964179879303f61df43f5810101ee1f8c0318ad917ba23945e2820b007d018e07b8101041a08445ab88c5167a00fe34b8469077e474425e919b023a0e7c8bd82788077000c24083c7063500ce007803300c500e64b88144806700a40a38151008a05ec02681750b4a02ac05a91ed012e0502012c025027a00a4011800f0d4a0d4c048834d280e29bc019864b0255009601485ff004a0cec2fb80390286003a01cc029004a051c35b860501ca00dc1ad8c67240214a401c919b18d100e63f3878915fa0baa012c5ff001e009401c803f067e28640348a19007501a65c38b5b193100fe0078025007217fc9b48629007e2e1c5838123193100fe00785ff004a286401c803b9a7e16a201cc04d18e100de09e85ff18dd00a60078039009a02440348029004a181a014c0290d6e00dc05e8039067900de03480e500720244352804d00061adc37494ab006e00ec03582fb063500ee35b8003009a1a9401c809100d21ba49b49407006e52ac2a2833f00760394a118863192200fca11807a80771adc001804d0d4a00e404886e926d2501c01b94ab067e01b4a3c4037878e116401b803a80db2b5c50c92e7144901a6302803900c702440bd816f009a05d403985a8805300e4048852900521814013c095004e05ea014c6cb00720d4c352800300524da4a0386e906aa01a471d806d0136018c064865680db000c171960080d3000c2b39187014e0342014c0390d4a00a402680910c0e1acc1118221138e000c35b86490c9613dc0d481e302c6128c1aa86e7014a379c00c82391e4d00a6352804d138e00e4048800300d2192407282210c0e002c0f1886b1bce017c02e9347016e027400d8a25029a00a2034c5290d9600e404883530d4a000c9b494070dd20cfc2a280690a762b4c8c3950080d303944e0808100da01a2040c10d03c6508c9a98f9e80db18744d18c6719f24b9cabc895c807300e4352800e8073003c0368085008a00e40bd407182ea4f4406f406d810a000c03881e30c0a0394022804d138e01b44ba96cf01462804505808113e101b630280e5000601340228071138e026427281e3014601b405483bf18d202b430e96cf240e14cc50f40a989ca02a4056d37b1d4102a630e96cf144e2c2429992068133078c04c80a3015235ccb678b3a8147508cb6796e481332d3cb678098810b01c4022804d0006025430280e500d6271c0f18a5f010a028c6d78d750153134c1df806c8147025427280a300da0efc9bd8a9a81472d7c0548abe810b02545028a1113ea02061df84cb00db415c359906080d736a455c937b1419019e69f8b0b1716327408a948a807f25d44c782cd136100ee29d8475080e054a019c09502f600ac08c402d95ae0c6a013c16f28f1003e0018027001e00b45398033101a458a019c321005b009c34e802d0c0a4b5c00780030d6e00cc01d8351234a159c374864513ca3cc40e0800b0d6617fc77482210c264cd49a3806b1e1e0064519403b80161acc34e80032372550c0da403380160284406402d804e01b4042800a801f009c30280270d3a06b4013869d1c76) (q (ReplayFast.packedGroup 6 0x9aa000c007046600845e0801105ea07b400080ed20110066012800309ee0082001c04d004201140018027131620f403f8019000e08cc0574019a6ea091437881bb00320a344c4402780420114001810d00fe00e2008d0f3012243d2001c541004201fc00193bf26ea5b7c02f90d700ba4d1c04f92030156007412f8019012e00444c34021a50e0134002800d004a00a4025866f006601940248027006a008404580e101260d14021883f076243cc880879101120f4487e4027804a00a4006802500660194024803500420014070809304de009c11b4049a1020224089907d23e641ea013c5450a9a009a021c0092b1a129c25285a10a8a03c41ce81bd1c5a2b2457980dd15e100ce012804d250e003402180330135010e0028049008600a2024c04113220892021d37501e6296a010c0250086008402580770135010e01080430caa0032021c04d004200ce0898089019247e402d8b7b21f90086010807700950086002808b00422cb46dc96cf1b8100860458b2d004200cc04f8025009601f40a740338066090c01ac07d009500ce0458b2d0043001c119808b165a00140129287009600a403e8c31189a012403d8215049a2de431286570042015c83e808329be00d2014c033250e003443580890226012c03e808b21fa00a43c88098806701340458005004a012c03e809b21c200cc3248021132e0034885842100aa02448808e5900860a744c89203044a416c87c936300b1026e0128655001a03248fc805b2202007c04889b680674464012808b26ea4a1c32b8625045a338c0194099811243f4221844122063d6c2bb8d2681030204892912901224482040c0992246020488f40998226022488e40978132025c60d400b8016029a01bc00b006d019e00580668133002c06240158016005204bc00b17e10006ae88000812b4804000409380162862045d1630001021e005960a8107002c57c407f89e6000203ec6a1000101de34f800080eb13c400040738016319a038c00b18e101be005835c80d7002c0f140698016269a030c00b136901460058b0a809f1acc000404b8d6a0002024c00b17f5011e0058c9a808b13bc000403f8002018c2ff8a8b177201b4900403d805a2a2a009c0010c0a004a013c0690b31003600086050019008e0078b2c801b003488993e32212020414390fe801b00042ff802321fe003401e809880470004103800d801600049a38fcd007a13bc026803f221221ac027802326ea00347b0905902c2009cb50818503623722013c00b15be01ec4b34023807a009c011403f80021cec277803d1ba62d9c73a9114807b00f482c803f222604d409b900b108a3f3201fc405007a4d1c02e805f1f9a006c04e8129012d00f60008ea9007e4efc02284f3007901160058001277e3224b3881e7035617f4187403f912a1b7c9df8fcd201604cc2029112807b00048898a15007a3f34439900b026a225482c403d826e04cc82c86df201500ee47782f0805f0a1c01d402d963a000401e8cf90bfe33ec00580010c0a00bc01f8c67037e33d412680f9005900fe00085ff13c6542c100402d800208540168200807b002c67a8c670ae2070c0128073021a078c27b8f9f001e113c4b6402f9232002c000800519ea319c0df80f9236a47543028215005b01f48db82f08017000400586b3000200b4005802f00c24c5a017c001005a00bc086804d0016009401cc287155e017c02e8fc91f9a028400f8091079a3f2a018c07903e900be0008025005a002c04184f6805b000400584f1050e000400584f1005a1b0c01780308067039c5d9402f800200b4005928909e24d1c239402d8002002c9f286b3005a06941c1805106f500b600085430672002c2788470805703f498180d2804f009cafe8a08804f15340134029800217e41e840278a9227ba004c0010c0a00042ff9347021e000414384a90a86210c013800b0a7e078c035800f0f1e4a1c148805f013a028439e80492b5e002401482210f1e29dc512807d1ef200bc0988ff080130004110800b03c600f4784800912c500a67898f1b01023c52013c6cf0d9601da012c60500010026017803f00fe428c2849032800b17fc000c001008a011a000c009027a011c000800f022e051400280250012050409d8087025a024c40987a9158a037a012c601008d00160028033008d008e3c79114801300242fd8023043a0012011c0290046009c2f9800980460024002802500560b640258033021100ae00480050c02188c04583cf000205d40a0807b13ee05b427e9098804b0094004800500560c242448008805700240009502804b0024104802d0052056418d40098046059c0bd8023007205d2002c0050152008c00483c70136009407e8178804b00241e380a903f50026000817b000a0254011816f00c23aba002c0a9000a0f1c0a8959d02f100160a88005015200243c4800102f61af4014852d00c602340a28b0101290026000817b001e4e6c092813d000205ec9cd8571000a02a41a1802b00521e4c8f6879d0d7a56743d192770fca455c09f800901fe01bc01240098932067c233865b00d25684004402b800205ec9cd857102ae0bb417580fd0432009435e852d00c602340a240258f521e6cb0e8a4f22ae566c05c819305360b3c3bd81ca800b04f40a88005015200b40bd80790bf601c2002c07502a2) (ReplayFast.packedGroup 5 0x4a001402680030012000c4ea800b00f20004001808501fa003400382ed09361e143c386bb10061f9424b865d02e61702006c0fd010a4b3a005c0010006282c04280fd00164b3c003400b8006282c07e8b57001a08845ee821105924d1c0054009801233f2000c009001e0ec40868011005a14d407f8079006225d4004802d01fe021400040118006013453f400f8006003c0268ab6801f000c007804d1415003e004803d00320036001804d00e1000e0068003006d00060008fd88007002400f8015001a003c002801b002e00840088cfb1b5a136c00140118012099c3488011003a33e40e380130e6200fa00ec01d2606202c68f8139000d0086004801700360014007801f001a2ab401e8abd0e2e2a6200bc009000a003c00f8015001a005c9a98abd00220d0c05282ec802f023401280168037001400d401f8012007c007800502ae00b40068019141d007e0048157005a0fd4008869110da0d0c36d4019803a006200ac009001a0054011800f000a2f8c5078cfb008e035c07e82c9007500560068015000a2c9200ac0050029006e00689d2802b00343698014801b0024006807300360044348801f042a05f200fc009001a2c7200dc00d0012003c681400d8036003c07e89db00221a4400d80fd001a08540be80688037003400d80250061006e10a810a801b25d407e801d00361aec0128079274220743f2800c803b0094042401b92ea009407e8079010a126a006c079092e003424d400780c6001a00cc1bf0055002601280010011004601280110b9e006c31580190686014200cc005003e18ac00e85cf003200840334019844200040048018804309345d7401f8c56007403089751032264a00ec05d00be4cd486b96df003a027c64a401b80020a1c9438a1701010026004827c803300046ad8bdf010a03f410893471f6500463698087004a017a006c6bb090e121414782ec8003013c000400badbe3e92000c00f009a0094000805f00ba027c04e801d003608fc094806f062500060e28000800f01b404a4001809a0002001c1c700550006010927f000e000c0088005001e0084557800d266a48548c9801d003e0904012880d013e0274050920302e20f3400080e120fa024483d40078006002c0034011800a4cd40208221187a0cec6b6400b804a4efa003c00500424cd40c28007080a25d40109215007220fc803813120a9001e90a80752d42354402f40038006008400c807500d601349f19375268e5b7c02f921521ae0174557802f21be027c04e80a100360034b4785ed001e00141218e0505aa480c0038a4b0022014c04790492bda0aa4123800b04ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33443 : (runProg 6 (evenMask 217) (s33443,get4 s33443 0) p33443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h68 h76 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s33443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3753,Z7244,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z4883 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1862 68),Z5446,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6174,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z287,(R Z4004 u76 76),(R Z7527 u28 28),Z287⟩,⟨Z1108,(R (R (R Z5008 u38 38) u102 102) u117 117),Z1108,Z1108⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z460 26),Z4467,(R Z7744 u28 28),(R u26 Z460 26)⟩,⟨Z1370,(R (R Z5118 u84 84) u107 107),Z1370,Z1370⟩,⟨Z2295,(R (R Z5715 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3327,(R Z6907 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z692,(R (R Z4767 u76 76) u84 84),Z692,Z692⟩,⟨(R Z1657 u128 128),(R Z5238 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2477 u64 64),(R Z5806 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3564,Z7054,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7287,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4913 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z5468,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),Z6240,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4079 u38 38) u102 102),Z7558,(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5029,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R Z5649 u117 117),Z2171,Z2171⟩,⟨(R u121 Z3048 121),(R Z6536 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z517,(R (R Z4545 u38 38) u102 102),Z7772,Z517⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5140 u38 38) u84 84) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2344,(R (R Z5733 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3412,Z6932,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4809 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5257,Z1726,Z1726⟩,⟨(R Z2506 u128 128),Z5830,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3614,Z7082,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,Z7407,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z967 u67 67) u84 84),Z4935,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2021 71),Z5489,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,Z6308,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4155 u84 84) u107 107),Z7608,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5050,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z5670,Z2242,Z2242⟩,⟨(R u126 Z3198 126),Z6614,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u29 Z609 29),Z4647,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u29 Z1554 29),(R (R Z5163 u84 84) u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2390 126),(R Z5755 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6956,Z3446,Z3446⟩⟩,⟨⟨Z771,(R Z4842 u76 76),Z771,Z771⟩,⟨Z1782,(R Z5277 u107 107),Z1782,Z1782⟩,⟨(R Z2585 u58 58),(R Z5865 u117 117),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z7470,Z194⟩,⟨(R (R Z1073 u93 93) u117 117),Z4989,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 Z2075 120),Z5592,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2949 121),Z6384,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R Z7693 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1228 120),(R Z5072 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2258,Z5691,Z2258,Z2258⟩,⟨Z3254,Z6886,Z3254,Z3254⟩⟩,⟨⟨Z663,(R Z4743 u76 76),Z663,Z663⟩,⟨(R Z1605 u93 93),(R (R Z5188 u84 84) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,Z5782,Z2441,Z2441⟩,⟨Z3506,(R Z6996 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z806 u76 76),(R Z4861 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1845,Z5301,Z1845,Z1845⟩,⟨(R u116 Z2644 116),Z6100,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3708,Z7167,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R Z7250 u28 28),(R u1 Z11 1)⟩,⟨Z864,(R Z4888 u76 76),Z864,Z864⟩,⟨Z1885,Z5453,Z1885,Z1885⟩,⟨Z2722,Z6184,Z2722,Z2722⟩⟩,⟨⟨(R Z296 u102 102),(R Z4019 u76 76),Z7532,(R Z296 u102 102)⟩,⟨Z1119,Z5013,Z1119,Z1119⟩,⟨Z2145,(R Z5624 u107 107),Z2145,Z2145⟩,⟨(R u57 Z3019 57),Z6480,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4508,(R Z7749 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R Z5122 u84 84),Z1376,Z1376⟩,⟨Z2310,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2310,Z2310⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨Z701,(R Z4774 u76 76),Z701,Z701⟩,⟨(R u1 Z1666 1),Z5242,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,(R (R Z5812 u107 107) u117 117),Z2484,Z2484⟩,⟨Z3570,Z7060,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,Z7298,(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4917 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z5475 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,(R Z6256 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4093,(R Z7578 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5034,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,(R (R Z5655 u38 38) u102 102),Z2186,Z2186⟩,⟨Z3071,(R Z6552 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4583,Z7787,(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,(R (R Z5738 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3422,Z6937,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4828 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R (R Z5261 u38 38) u102 102),Z1746,Z1746⟩,⟨(R u57 Z2515 57),(R Z5839 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,Z7086,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7434 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4957 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2030,(R Z5495 u117 117),Z2030,Z2030⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6328,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4176 u84 84) u117 117),Z7627,(R u71 (R u68 Z366 68) 71)⟩,⟨Z1193,(R Z5058 u84 84),Z1193,Z1193⟩,⟨Z2246,(R Z5675 u107 107),Z2246,Z2246⟩,⟨(R u126 Z3206 126),Z6656,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z629,(R Z4713 u117 117),Z629,Z629⟩,⟨(R u29 Z1568 29),(R (R Z5168 u84 84) u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2404,Z5762,Z2404,Z2404⟩,⟨Z3456,Z6965,Z3456,Z3456⟩⟩,⟨⟨Z779,(R Z4848 u76 76),Z779,Z779⟩,⟨Z1791,(R Z5283 u107 107),Z1791,Z1791⟩,⟨(R u116 Z2599 116),Z6032,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3663,(R Z7129 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,Z7479,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z4993 u107 107),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z6404,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,Z7714,(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5092 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2262,(R Z5698 u117 117),Z2262,Z2262⟩,⟨(R Z3258 u128 128),Z6890,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4747 u76 76) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5210,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R Z5789 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3519,Z7005,Z3519,Z3519⟩⟩,⟨⟨(R Z810 u76 76),(R Z4866 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1849,(R Z5308 u117 117),Z1849,Z1849⟩,⟨(R u116 Z2649 116),Z6114,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3716,Z7189,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R Z7256 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z875 26),(R (R Z4894 u76 76) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1908,(R (R Z5457 u38 38) u102 102),Z1908,Z1908⟩,⟨Z2735,(R Z6196 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4033 u76 76) u117 117),Z7541,(R u7 Z308 7)⟩,⟨Z1125,Z5019,Z1125,Z1125⟩,⟨Z2154,Z5632,Z2154,Z2154⟩,⟨(R u57 Z3029 57),(R Z6496 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4523 u38 38) u102 102),(R Z7755 u28 28),(R Z491 u90 90)⟩,⟨Z1386,(R (R Z5129 u84 84) u107 107),Z1386,Z1386⟩,⟨(R Z2319 u61 61),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3378,Z6923,Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4779 u76 76),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5248,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,(R Z5819 u117 117),Z2491,Z2491⟩,⟨Z3589,Z7068,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,Z7303,(R u1 Z40 1)⟩,⟨Z924,Z4925,Z924,Z924⟩,⟨(R u7 Z1997 7),(R Z5480 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z6276,Z2839,Z2839⟩⟩,⟨⟨Z334,Z4119,(R Z7591 u28 28),Z334⟩,⟨(R u71 Z1161 71),(R Z5038 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2196,Z2196⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6560 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4600 u107 107),Z7829,Z547⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5150 u84 84),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2360 62),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,Z6942,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R Z4832 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u102 102),(R (R Z5266 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2547 121),Z5845,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z7090,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,Z7440,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u29 Z1025 29),Z4979,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5501,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6340,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4207,(R Z7645 u28 28),(R u71 Z370 71)⟩,⟨(R Z1206 u56 56),(R Z5063 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,Z5680,Z2250,Z2250⟩,⟨(R (R u126 Z3210 126) u128 128),Z6674,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z649 u93 93),Z4731,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1589,(R (R Z5174 u84 84) u117 117),Z1589,Z1589⟩,⟨Z2425,Z5768,Z2425,Z2425⟩,⟨Z3471,Z6976,Z3471,Z3471⟩⟩,⟨⟨Z787,(R (R (R Z4852 u38 38) u76 76) u102 102),Z787,Z787⟩,⟨(R (R Z1816 u67 67) u107 107),Z5287,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2630,Z6046,Z2630,Z2630⟩,⟨Z3689,Z7137,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,Z7508,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1089,(R Z4998 u117 117),Z1089,Z1089⟩,⟨(R u57 Z2099 57),(R (R Z5603 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R (R Z4425 u38 38) u102 102),Z7729,Z440⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5096 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,(R Z5704 u117 117),Z2282,Z2282⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨Z681,(R (R Z4755 u76 76) u84 84),Z681,Z681⟩,⟨Z1637,Z5216,Z1637,Z1637⟩,⟨Z2454,(R Z5794 u107 107),Z2454,Z2454⟩,⟨Z3531,Z7023,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4870 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z5432 u38 38) u102 102),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2665,(R Z6130 u28 28),Z2665,Z2665⟩,⟨Z3727,Z7211,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,Z7261,(R u65 Z20 65)⟩,⟨(R u26 Z882 26),(R Z4909 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5462 u38 38) u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z2744 u61 61),Z6220,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4047 u76 76),Z7548,(R u7 Z317 7)⟩,⟨Z1129,(R Z5023 u107 107),Z1129,Z1129⟩,⟨(R Z2161 u58 58),(R Z5639 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3033 57),Z6516,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z500,(R (R Z4531 u38 38) u102 102),(R Z7765 u28 28),Z500⟩,⟨Z1391,(R (R Z5134 u84 84) u117 117),Z1391,Z1391⟩,⟨Z2334,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2334,Z2334⟩,⟨Z3385,Z6927,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4801 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5252,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u128 128),(R Z5824 u117 117),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3595,Z7074,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7359 u28 28),(R u1 Z44 1)⟩,⟨Z942,Z4929,Z942,Z942⟩,⟨(R u71 Z2013 71),(R Z5484 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2856 120),Z6294,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4137 u84 84),(R Z7596 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5043 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z5665,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6584,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4628,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1542 126),(R (R Z5157 u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2377 126),(R (R (R Z5749 u38 38) u102 102) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,Z6950,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z751 71),(R Z4837 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u102 102),Z5271,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2579,Z5856,Z2579,Z2579⟩,⟨Z3644,Z7098,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3868,(R Z7448 u28 28),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u29 Z1041 29),Z4983,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u120 Z2062 120),(R (R Z5587 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2939 57),Z6368,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4215,Z7684,(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),(R Z5067 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,Z5685,Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),Z6690,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4739 u76 76),Z653,Z653⟩,⟨(R Z1601 u93 93),(R (R Z5179 u84 84) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2430,Z5773,Z2430,Z2430⟩,⟨Z3500,(R Z6982 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z799,(R (R (R Z4857 u38 38) u76 76) u102 102),Z799,Z799⟩,⟨Z1820,Z5296,Z1820,Z1820⟩,⟨(R Z2637 u52 52),(R Z6062 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3694,Z7148,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z3975 u76 76),(R Z7522 u28 28),(R Z270 u38 38)⟩,⟨(R Z1101 u30 30),(R (R Z5004 u38 38) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5608 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z452 26),Z4439,(R Z7737 u28 28),(R u26 Z452 26)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5101 u84 84),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5710 u38 38) u102 102),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3322,Z6898,Z3322,Z3322⟩⟩,⟨⟨Z687,(R (R (R Z4759 u76 76) u84 84) u107 107),Z687,Z687⟩,⟨Z1649,Z5221,Z1649,Z1649⟩,⟨Z2461,(R Z5801 u107 107),Z2461,Z2461⟩,⟨Z3547,Z7039,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4875 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1858 116),(R Z5439 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6154,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3739,Z7239,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,Z7247,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z4884 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5448,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2706 116),Z6176,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z290,(R (R (R Z4007 u38 38) u76 76) u102 102),(R Z7528 u28 28),Z290⟩,⟨Z1110,(R (R Z5010 u38 38) u102 102),Z1110,Z1110⟩,⟨Z2140,(R Z5618 u107 107),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,(R (R Z4469 u38 38) u102 102),(R Z7745 u28 28),Z462⟩,⟨Z1372,(R Z5119 u84 84),Z1372,Z1372⟩,⟨Z2299,(R (R Z5716 u38 38) u102 102),Z2299,Z2299⟩,⟨Z3333,Z6908,Z3333,Z3333⟩⟩,⟨⟨Z693,(R Z4771 u76 76),Z693,Z693⟩,⟨(R Z1658 u128 128),Z5239,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2480 u64 64),(R (R Z5807 u107 107) u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3566,Z7055,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z7293,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z4914 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5469 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6244,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4083,Z7561,(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z5652,Z2173,Z2173⟩,⟨(R u121 Z3055 121),(R Z6538 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z518,(R (R Z4547 u38 38) u102 102),Z7777,Z518⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5141 u38 38) u84 84) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2345,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2345,Z2345⟩,⟨Z3413,Z6933,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4812 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u38 38),(R (R Z5258 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2507,Z5831,Z2507,Z2507⟩,⟨Z3615,Z7083,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,Z7408,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z968 u67 67) u84 84),Z4953,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2022 71),(R Z5490 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u117 117),(R Z6310 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4163 u84 84),Z7614,(R u71 Z363 71)⟩,⟨Z1177,(R Z5052 u117 117),Z1177,Z1177⟩,⟨Z2243,Z5671,Z2243,Z2243⟩,⟨(R u126 Z3199 126),Z6632,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u29 Z615 29),Z4667,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u29 Z1557 29),(R Z5165 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 Z2393 126),(R (R Z5757 u107 107) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,Z6958,Z3449,Z3449⟩⟩,⟨⟨Z774,(R Z4843 u76 76),Z774,Z774⟩,⟨Z1787,(R Z5278 u107 107),Z1787,Z1787⟩,⟨(R (R Z2586 u52 52) u58 58),Z5868,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3656,Z7119,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,Z7473,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4990,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 Z2076 120),Z5596,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2950 121),Z6386,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R Z7694 u28 28),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R Z5089 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,Z5692,Z2259,Z2259⟩,⟨Z3255,Z6887,Z3255,Z3255⟩⟩,⟨⟨(R Z673 u30 30),(R Z4744 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,(R (R Z5189 u84 84) u117 117),Z1606,Z1606⟩,⟨Z2443,(R Z5784 u117 117),Z2443,Z2443⟩,⟨Z3508,(R Z6997 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R Z807 u76 76),(R Z4862 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1846,Z5302,Z1846,Z1846⟩,⟨(R u116 Z2645 116),Z6104,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3710,Z7175,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7252 u28 28),(R u1 Z12 1)⟩,⟨(R u26 Z866 26),(R Z4889 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1893 u38 38),(R (R Z5454 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2726,Z6188,Z2726,Z2726⟩⟩,⟨⟨(R Z298 u102 102),(R Z4023 u76 76),Z7534,(R Z298 u102 102)⟩,⟨Z1121,Z5015,Z1121,Z1121⟩,⟨Z2147,Z5625,Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4515 u38 38) u102 102),(R Z7750 u28 28),(R Z488 u76 76)⟩,⟨Z1377,(R (R Z5123 u84 84) u117 117),Z1377,Z1377⟩,⟨Z2313,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2313,Z2313⟩,⟨Z3373,Z6919,Z3373,Z3373⟩⟩,⟨⟨Z702,(R (R Z4775 u76 76) u107 107),Z702,Z702⟩,⟨(R u1 Z1668 1),(R Z5243 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2485,(R (R Z5813 u107 107) u117 117),Z2485,Z2485⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7299,(R u65 Z33 65)⟩,⟨Z919,(R Z4919 u84 84),Z919,Z919⟩,⟨(R u7 Z1993 7),(R Z5476 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,Z6260,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),Z4095,(R Z7588 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5035,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R (R Z5656 u38 38) u102 102),Z2187,Z2187⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6554 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4587,Z7791,(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5146 u38 38) u84 84) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,Z6938,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4829 u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,(R (R Z5262 u38 38) u102 102),Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z5841,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7087,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7436,(R u65 Z69 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z4959,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2035,Z5497,Z2035,Z2035⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6330,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4184 u84 84),(R Z7633 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1194,(R Z5060 u84 84),Z1194,Z1194⟩,⟨Z2247,(R (R Z5676 u107 107) u117 117),Z2247,Z2247⟩,⟨(R u126 Z3207 126),Z6660,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R Z4715 u117 117),Z632,Z632⟩,⟨Z1578,(R Z5170 u84 84),Z1578,Z1578⟩,⟨Z2407,(R Z5764 u117 117),Z2407,Z2407⟩,⟨Z3458,(R Z6972 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z780,(R (R (R Z4849 u38 38) u76 76) u102 102),Z780,Z780⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5284 u107 107),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u116 Z2602 116),Z6036,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3665,(R Z7130 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7483,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4994,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R (R Z5600 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6408,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4251,Z7717,(R u65 Z430 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5093 u84 84) u107 107),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2264,Z5700,Z2264,Z2264⟩,⟨(R Z3259 u128 128),(R Z6891 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4749 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5211 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z5790 u107 107),Z2451,Z2451⟩,⟨Z3522,Z7016,Z3522,Z3522⟩⟩,⟨⟨Z811,(R Z4867 u76 76),Z811,Z811⟩,⟨(R u68 Z1851 68),(R Z5309 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2651,Z6116,Z2651,Z2651⟩,⟨Z3718,(R Z7192 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,Z7257,(R u1 Z16 1)⟩,⟨Z877,(R (R Z4900 u76 76) u117 117),Z877,Z877⟩,⟨(R Z1919 u102 102),(R (R Z5458 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2738,Z6200,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4035 u76 76) u117 117),Z7542,(R u7 Z309 7)⟩,⟨Z1126,Z5020,Z1126,Z1126⟩,⟨(R Z2157 u58 58),Z5633,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3030 57),Z6500,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4524 u38 38) u102 102),(R Z7759 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,(R Z5131 u84 84),Z1388,Z1388⟩,⟨(R Z2320 u61 61),(R (R Z5725 u38 38) u102 102),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3380,Z6924,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4780 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5249 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z5821,Z2493,Z2493⟩,⟨Z3591,Z7069,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,Z7316,(R u1 Z41 1)⟩,⟨Z926,(R (R Z4926 u38 38) u102 102),Z926,Z926⟩,⟨(R u71 Z2007 71),Z5481,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2848 u56 56),Z6280,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4121 u84 84),(R Z7592 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R (R Z5661 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u116 Z3117 116),(R Z6568 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z550,(R Z4615 u107 107),Z7833,Z550⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5153 u84 84) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2364 62),(R (R Z5745 u38 38) u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,Z6946,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R Z4833 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u102 102),(R (R Z5267 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2548 121),Z5846,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3637,Z7091,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R Z7444 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,(R (R Z4980 u38 38) u102 102),Z1030,Z1030⟩,⟨(R Z2055 u56 56),Z5502,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2920 120),Z6348,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z387,Z4208,(R Z7648 u28 28),Z387⟩,⟨(R Z1207 u56 56),(R (R Z5064 u84 84) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2251,Z5681,Z2251,Z2251⟩,⟨Z3211,Z6678,Z3211,Z3211⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4733 u76 76) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1597,(R Z5176 u84 84),Z1597,Z1597⟩,⟨Z2426,Z5769,Z2426,Z2426⟩,⟨Z3472,Z6978,Z3472,Z3472⟩⟩,⟨⟨Z788,(R (R (R Z4853 u38 38) u76 76) u102 102),Z788,Z788⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5288 u117 117),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2632,Z6048,Z2632,Z2632⟩,⟨Z3690,Z7138,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,Z3885,(R Z7512 u28 28),Z247⟩,⟨Z1092,Z5000,Z1092,Z1092⟩,⟨Z2105,(R (R (R Z5604 u38 38) u102 102) u117 117),Z2105,Z2105⟩,⟨(R u121 Z2958 121),Z6424,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z444,(R (R Z4427 u38 38) u102 102),(R Z7733 u28 28),Z444⟩,⟨Z1341,(R Z5097 u84 84),Z1341,Z1341⟩,⟨Z2285,Z5707,Z2285,Z2285⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z682,(R (R Z4756 u76 76) u84 84),Z682,Z682⟩,⟨Z1638,Z5217,Z1638,Z1638⟩,⟨Z2455,(R Z5796 u107 107),Z2455,Z2455⟩,⟨Z3534,Z7024,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4871 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1855,Z5435,Z1855,Z1855⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6132 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3733,Z7212,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7268,(R u65 Z21 65)⟩,⟨Z897,(R (R (R Z4910 u38 38) u84 84) u102 102),Z897,Z897⟩,⟨(R Z1923 u117 117),(R (R Z5463 u38 38) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6224,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R Z4051 u84 84),Z7549,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5025 u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u58 58),Z5642,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3034 57),Z6518,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,(R (R Z4535 u38 38) u102 102),(R Z7767 u28 28),Z503⟩,⟨Z1392,(R Z5136 u84 84),Z1392,Z1392⟩,⟨Z2336,(R (R Z5730 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3386,Z6928,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5253,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u128 128),Z5826,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3596,Z7075,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z7382,(R u1 Z45 1)⟩,⟨Z943,Z4930,Z943,Z943⟩,⟨(R u71 Z2016 71),Z5486,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2859 120),Z6296,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4139 u84 84),Z7598,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5045,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,Z5666,Z2212,Z2212⟩,⟨(R u62 Z3191 62),Z6588,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4632,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u126 Z1546 126),(R (R Z5158 u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),(R (R Z5752 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z6952,Z3441,Z3441⟩⟩,⟨⟨Z754,(R (R (R Z4838 u38 38) u76 76) u102 102),Z754,Z754⟩,⟨(R Z1764 u102 102),(R Z5273 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5858 u117 117),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3645,Z7099,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3873,(R Z7449 u28 28),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1046,Z4985,Z1046,Z1046⟩,⟨(R u120 Z2064 120),Z5588,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2940 57),Z6370,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4219 u107 107),(R Z7688 u28 28),(R u1 Z398 1)⟩,⟨Z1222,(R Z5068 u84 84),Z1222,Z1222⟩,⟨Z2255,Z5687,Z2255,Z2255⟩,⟨(R (R Z3233 u61 61) u64 64),Z6708,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4740 u38 38) u76 76) u102 102),Z654,Z654⟩,⟨(R Z1602 u93 93),(R Z5181 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2431,(R Z5775 u117 117),Z2431,Z2431⟩,⟨Z3501,Z6988,Z3501,Z3501⟩⟩,⟨⟨Z800,(R (R (R Z4858 u38 38) u76 76) u102 102),Z800,Z800⟩,⟨Z1823,Z5297,Z1823,Z1823⟩,⟨(R u116 Z2640 116),Z6068,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3696,Z7154,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z3979 u76 76) u84 84),(R Z7523 u28 28),(R Z271 u38 38)⟩,⟨Z1103,(R (R Z5005 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z5610,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,Z4443,(R Z7740 u28 28),Z453⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5115 u84 84),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5711 u38 38) u102 102),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨Z689,(R (R Z4761 u76 76) u84 84),Z689,Z689⟩,⟨(R Z1654 u128 128),Z5235,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2463,(R Z5802 u107 107),Z2463,Z2463⟩,⟨Z3548,Z7044,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z847 65),(R Z4876 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1859 68),Z5442,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6160,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3741,Z7240,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7248 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4885 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5449,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6178,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z294,(R Z4011 u76 76),(R Z7530 u28 28),Z294⟩,⟨Z1112,(R (R Z5011 u38 38) u102 102),Z1112,Z1112⟩,⟨Z2141,(R Z5619 u107 107),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4472 u38 38) u102 102),(R Z7747 u28 28),Z473⟩,⟨Z1373,(R Z5120 u84 84),Z1373,Z1373⟩,⟨Z2302,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2302,Z2302⟩,⟨Z3337,Z6911,Z3337,Z3337⟩⟩,⟨⟨Z699,(R Z4772 u76 76),Z699,Z699⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨Z2481,(R Z5809 u107 107),Z2481,Z2481⟩,⟨Z3568,(R Z7058 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7294,(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4915 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5471,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6248,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4087 u107 107),Z7563,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5031,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R (R Z5653 u38 38) u102 102),Z2183,Z2183⟩,⟨(R u121 Z3057 121),(R Z6542 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z519,(R Z4555 u107 107),Z7778,Z519⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5142 u38 38) u84 84) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2346,(R (R Z5736 u38 38) u102 102),Z2346,Z2346⟩,⟨Z3415,Z6935,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4826 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u38 38),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2509 57),(R Z5833 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7084,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨(R Z969 u67 67),Z4954,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2023 71),Z5492,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6312 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4165 u84 84),Z7617,(R u71 Z364 71)⟩,⟨Z1182,(R Z5053 u117 117),Z1182,Z1182⟩,⟨Z2244,(R Z5673 u107 107),Z2244,Z2244⟩,⟨(R u126 Z3204 126),Z6644,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,Z4671,Z621,Z621⟩,⟨Z1560,(R Z5166 u84 84),Z1560,Z1560⟩,⟨Z2401,(R Z5759 u107 107),Z2401,Z2401⟩,⟨Z3451,(R Z6961 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z775,(R (R Z4845 u76 76) u117 117),Z775,Z775⟩,⟨Z1788,(R Z5279 u107 107),Z1788,Z1788⟩,⟨(R u116 Z2589 116),(R Z5871 u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3658,Z7124,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,Z7475,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4991 u38 38) u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2078 u102 102),Z5597,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2951 121),Z6392,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4229,(R Z7696 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5090 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,(R Z5694 u117 117),Z2260,Z2260⟩,⟨Z3256,Z6888,Z3256,Z3256⟩⟩,⟨⟨(R Z675 u30 30),(R Z4745 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1614,(R Z5192 u84 84),Z1614,Z1614⟩,⟨(R Z2448 u107 107),(R Z5785 u117 117),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3509,(R Z7000 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z808,(R Z4863 u76 76),Z808,Z808⟩,⟨(R u116 Z1847 116),Z5305,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2646 116),Z6108,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3713,(R Z7178 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R Z7253 u28 28),(R u1 Z13 1)⟩,⟨(R u26 Z869 26),(R (R Z4890 u76 76) u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1894 u38 38),(R (R (R Z5455 u38 38) u102 102) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2729,Z6192,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z304 7),(R Z4027 u76 76),Z7535,(R u7 Z304 7)⟩,⟨Z1123,Z5016,Z1123,Z1123⟩,⟨Z2149,Z5626,Z2149,Z2149⟩,⟨(R u57 Z3021 57),Z6492,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4519 u38 38) u102 102) u107 107),(R Z7751 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1379,Z1379⟩,⟨(R Z2316 u61 61),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨Z703,(R Z4777 u76 76),Z703,Z703⟩,⟨(R u1 Z1672 1),Z5245,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,(R Z5816 u107 107),Z2487,Z2487⟩,⟨Z3574,Z7063,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3803,Z7300,(R (R u65 Z34 65) u67 67)⟩,⟨Z921,(R Z4920 u84 84),Z921,Z921⟩,⟨(R u7 Z1995 7),(R (R Z5477 u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2837,Z6268,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),Z4100,(R Z7589 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R (R Z5657 u38 38) u102 102),Z2188,Z2188⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6556 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4595 u107 107),Z7822,(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u29 Z1461 29),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2354 62),(R (R Z5741 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R Z4830 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,(R (R Z5263 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z5842,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7088,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7437,(R u65 Z70 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z4960,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R Z2052 u38 38),Z5498,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u120 Z2914 120),Z6334,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4187 u84 84),Z7639,(R u71 Z368 71)⟩,⟨Z1203,(R Z5061 u84 84),Z1203,Z1203⟩,⟨Z2248,(R Z5678 u107 107),Z2248,Z2248⟩,⟨(R u126 Z3208 126),Z6664,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4716 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1586,(R Z5172 u84 84),Z1586,Z1586⟩,⟨Z2413,Z5766,Z2413,Z2413⟩,⟨Z3469,Z6973,Z3469,Z3469⟩⟩,⟨⟨Z782,(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),Z782,Z782⟩,⟨(R Z1814 u67 67),Z5285,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2611,Z6040,Z2611,Z2611⟩,⟨Z3666,(R Z7132 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R Z7491 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4995,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R (R Z5601 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z6410 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,Z7723,(R u65 Z431 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5094 u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2279,Z5701,Z2279,Z2279⟩,⟨(R Z3260 u128 128),Z6892,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z679,(R Z4750 u76 76),Z679,Z679⟩,⟨Z1633,Z5212,Z1633,Z1633⟩,⟨(R Z2452 u107 107),(R Z5791 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3524,Z7017,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4868 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1852 116),Z5312,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2656,Z6120,Z2656,Z2656⟩,⟨Z3722,(R Z7205 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z7258,(R u1 Z17 1)⟩,⟨(R u26 Z879 26),(R Z4904 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5459 u38 38) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z2740 u61 61),Z6208,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4036 u76 76) u117 117),Z7543,(R u7 Z314 7)⟩,⟨Z1127,(R Z5021 u107 107),Z1127,Z1127⟩,⟨(R Z2159 u58 58),(R Z5634 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3031 57),Z6508,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,(R (R Z4527 u38 38) u102 102),(R Z7760 u28 28),Z493⟩,⟨Z1389,(R Z5132 u84 84),Z1389,Z1389⟩,⟨(R Z2321 u61 61),(R (R Z5726 u38 38) u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4782 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5250,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z5822,Z2495,Z2495⟩,⟨Z3593,(R Z7072 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨Z938,Z4927,Z938,Z938⟩,⟨(R u71 Z2010 71),Z5482,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2849 u56 56),Z6284,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4123 u84 84),(R Z7593 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5041,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R (R Z5662 u38 38) u102 102),Z2207,Z2207⟩,⟨(R Z3120 u128 128),Z6576,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z553,(R Z4619 u107 107),Z7837,Z553⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5155 u84 84),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2367 62),(R (R Z5746 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3433,Z6947,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4834 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u102 102),(R Z5268 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2556 u117 117),(R Z5848 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3641,Z7092,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R Z7445 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1032 29),Z4981,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5504 u117 117),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6356,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4211 u38 38) u102 102),(R Z7651 u28 28),(R u1 Z389 1)⟩,⟨Z1210,(R Z5065 u84 84),Z1210,Z1210⟩,⟨Z2252,Z5682,Z2252,Z2252⟩,⟨Z3229,Z6680,Z3229,Z3229⟩⟩,⟨⟨(R Z651 u93 93),(R Z4734 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1598,(R Z5177 u84 84),Z1598,Z1598⟩,⟨Z2427,(R Z5770 u117 117),Z2427,Z2427⟩,⟨Z3475,Z6979,Z3475,Z3475⟩⟩,⟨⟨Z794,(R (R (R Z4854 u38 38) u76 76) u102 102),Z794,Z794⟩,⟨Z1818,Z5292,Z1818,Z1818⟩,⟨(R Z2634 u52 52),Z6052,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,Z7140,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z268,Z3886,Z7515,Z268⟩,⟨Z1095,(R (R Z5002 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u121 Z2115 121),(R (R Z5606 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),Z6428,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4431,(R Z7734 u28 28),(R u26 Z446 26)⟩,⟨Z1358,(R (R Z5098 u84 84) u117 117),Z1358,Z1358⟩,⟨(R Z2289 u107 107),(R (R (R Z5708 u38 38) u102 102) u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3320,Z6896,Z3320,Z3320⟩⟩,⟨⟨Z684,(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),Z684,Z684⟩,⟨Z1640,(R Z5218 u117 117),Z1640,Z1640⟩,⟨Z2458,(R (R Z5798 u107 107) u117 117),Z2458,Z2458⟩,⟨Z3545,Z7026,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1856 116),Z5437,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2694 116),Z6136,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3735,(R Z7217 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,Z7274,(R u65 Z22 65)⟩,⟨Z909,(R Z4911 u84 84),Z909,Z909⟩,⟨Z1977,Z5465,Z1977,Z1977⟩,⟨(R u62 Z2777 62),Z6232,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4055,Z7553,(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5027 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z5643 u117 117),Z2164,Z2164⟩,⟨(R u121 Z3045 121),Z6524,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z514,(R (R (R Z4539 u38 38) u102 102) u117 117),Z7769,Z514⟩,⟨Z1393,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1393,Z1393⟩,⟨Z2339,(R (R Z5731 u38 38) u102 102),Z2339,Z2339⟩,⟨Z3388,Z6929,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4804 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5254 u117 117),Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z5827,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3611,Z7077,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R Z7401 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z964 u67 67) u84 84),Z4931,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),Z5487,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2860 120),Z6300,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4143 u84 84),Z7600,(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5046,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,Z5667,Z2213,Z2213⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6592,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4633 u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5159 u84 84) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2384 126),(R Z5753 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨Z758,(R Z4839 u76 76),Z758,Z758⟩,⟨Z1765,Z5275,Z1765,Z1765⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z5859 u117 117),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3647,Z7102,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3874,(R Z7450 u28 28),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1070 u93 93),Z4986,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 Z2073 120),(R Z5589 u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2945 57),Z6374,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4221,(R Z7690 u28 28),(R u65 Z415 65)⟩,⟨(R u120 Z1223 120),(R (R Z5069 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,Z5688,Z2256,Z2256⟩,⟨(R (R Z3234 u61 61) u64 64),Z6884,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z656,(R Z4741 u76 76),Z656,Z656⟩,⟨(R Z1603 u93 93),(R Z5182 u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2435,Z5777,Z2435,Z2435⟩,⟨Z3503,(R Z6992 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z804,(R (R Z4859 u76 76) u107 107),Z804,Z804⟩,⟨Z1829,Z5298,Z1829,Z1829⟩,⟨(R u116 Z2642 116),Z6080,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3703,Z7155,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z3983 u76 76),(R Z7524 u28 28),(R Z272 u38 38)⟩,⟨Z1104,(R (R Z5006 u38 38) u102 102),Z1104,Z1104⟩,⟨(R u121 Z2128 121),Z5611,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z6454 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4464,(R Z7741 u28 28),(R u26 Z456 26)⟩,⟨(R (R Z1365 u25 25) u28 28),(R (R (R Z5116 u38 38) u84 84) u102 102),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5712 u38 38) u102 102),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3324,Z6905,Z3324,Z3324⟩⟩,⟨⟨Z690,(R (R Z4762 u76 76) u84 84),Z690,Z690⟩,⟨(R Z1655 u128 128),(R (R Z5236 u38 38) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2472,(R (R Z5803 u107 107) u117 117),Z2472,Z2472⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),(R Z4877 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5443 u38 38) u102 102),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2700 116),Z6168,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3742,Z7241,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R Z7249 u28 28),(R u1 Z9 1)⟩,⟨Z859,(R Z4887 u76 76),Z859,Z859⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6180,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4016 u76 76) u107 107),Z7531,(R Z295 u102 102)⟩,⟨Z1114,(R Z5012 u107 107),Z1114,Z1114⟩,⟨Z2143,(R Z5623 u107 107),Z2143,Z2143⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4480 u107 107),(R Z7748 u28 28),Z484⟩,⟨Z1375,(R Z5121 u84 84),Z1375,Z1375⟩,⟨Z2304,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2304,Z2304⟩,⟨Z3341,Z6913,Z3341,Z3341⟩⟩,⟨⟨Z700,(R (R (R Z4773 u38 38) u76 76) u102 102),Z700,Z700⟩,⟨(R u1 Z1663 1),Z5241,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z5810 u107 107),Z2482,Z2482⟩,⟨Z3569,Z7059,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7297 u28 28),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z4916 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),(R Z5474 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6252,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4091,(R Z7568 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5032 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2185,Z2185⟩,⟨(R u121 Z3059 121),(R Z6550 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4559,Z7781,(R (R Z540 u67 67) u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5143 u38 38) u84 84) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2347,(R (R Z5737 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3417,(R Z6936 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R (R Z5260 u38 38) u102 102),Z1740,Z1740⟩,⟨(R u57 Z2512 57),Z5838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,(R Z7085 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7424 u28 28),(R u65 Z67 65)⟩,⟨Z971,(R (R Z4955 u38 38) u102 102),Z971,Z971⟩,⟨Z2024,Z5494,Z2024,Z2024⟩,⟨(R u120 Z2908 120),Z6316,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4167 u84 84),Z7623,(R u71 (R u68 Z365 68) 71)⟩,⟨Z1184,Z5056,Z1184,Z1184⟩,⟨Z2245,(R Z5674 u107 107),Z2245,Z2245⟩,⟨(R u126 Z3205 126),Z6652,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z626,Z4687,Z626,Z626⟩,⟨(R u29 Z1566 29),(R Z5167 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2402,(R Z5760 u107 107),Z2402,Z2402⟩,⟨Z3454,Z6962,Z3454,Z3454⟩⟩,⟨⟨Z777,(R Z4847 u76 76),Z777,Z777⟩,⟨Z1790,(R Z5280 u107 107),Z1790,Z1790⟩,⟨(R u116 Z2590 116),Z6030,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3661,(R Z7128 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,Z7476,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4992,Z1076,Z1076⟩,⟨Z2083,(R (R Z5598 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6400,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4231,Z7701,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z5696,Z2261,Z2261⟩,⟨Z3257,Z6889,Z3257,Z3257⟩⟩,⟨⟨(R Z676 u30 30),(R Z4746 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5209,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z5788,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3512,Z7003,Z3512,Z3512⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4864 u76 76) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u68 Z1848 68),Z5306,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2647 116),Z6112,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3715,Z7188,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R Z7254 u28 28),(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R Z4893 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1897,(R (R Z5456 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2731,(R Z6194 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z306 7),(R Z4028 u76 76),Z7539,(R u7 Z306 7)⟩,⟨Z1124,(R Z5017 u117 117),Z1124,Z1124⟩,⟨Z2151,Z5631,Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z6494 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z7753 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,(R Z5128 u84 84),Z1384,Z1384⟩,⟨(R Z2318 u61 61),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3376,(R Z6922 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z704,(R Z4778 u76 76),Z704,Z704⟩,⟨(R u65 Z1689 65),(R (R Z5247 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z5817,Z2489,Z2489⟩,⟨Z3575,Z7064,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z7302,Z35⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨(R u7 Z1996 7),(R Z5479 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2838,Z6272,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4115,(R Z7590 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),Z5037,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R (R Z5658 u38 38) u102 102),Z2194,Z2194⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6558 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4599 u107 107),Z7826,(R (R Z545 u67 67) u107 107)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z5148 u84 84) u107 107),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2358 62),(R (R Z5742 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z6941,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R Z4831 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R Z5843 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7089,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z7439,(R u65 Z71 65)⟩,⟨Z1023,(R Z4962 u117 117),Z1023,Z1023⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5499 u117 117),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6338,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4203,(R Z7643 u28 28),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2249,(R Z5679 u107 107),Z2249,Z2249⟩,⟨(R u126 Z3209 126),Z6672,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z647,(R Z4720 u117 117),Z647,Z647⟩,⟨Z1588,(R Z5173 u84 84),Z1588,Z1588⟩,⟨Z2423,Z5767,Z2423,Z2423⟩,⟨Z3470,Z6975,Z3470,Z3470⟩⟩,⟨⟨Z783,(R (R (R Z4851 u38 38) u76 76) u102 102),Z783,Z783⟩,⟨(R (R Z1815 u67 67) u107 107),Z5286,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2613,Z6044,Z2613,Z2613⟩,⟨Z3670,(R Z7133 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R Z7502 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4996,Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R (R Z5602 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),(R Z6412 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4356 u117 117),Z7727,Z436⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5095 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2280,(R Z5703 u117 117),Z2280,Z2280⟩,⟨(R Z3261 u128 128),Z6893,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z680,(R (R Z4751 u76 76) u84 84),Z680,Z680⟩,⟨Z1635,(R Z5213 u107 107),Z1635,Z1635⟩,⟨(R Z2453 u107 107),(R (R Z5792 u107 107) u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3527,Z7018,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4869 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),Z5431,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6124,Z2658,Z2658⟩,⟨Z3725,Z7206,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z7260,(R u1 Z18 1)⟩,⟨(R u26 Z881 26),(R Z4908 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5460 u38 38) u102 102) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2741 u61 61),Z6212,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4043 u76 76),Z7547,(R u7 Z315 7)⟩,⟨Z1128,(R Z5022 u107 107),Z1128,Z1128⟩,⟨(R Z2160 u58 58),Z5636,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3032 57),Z6512,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z497,(R (R Z4528 u38 38) u102 102),(R Z7763 u28 28),Z497⟩,⟨Z1390,(R Z5133 u84 84),Z1390,Z1390⟩,⟨Z2332,(R (R Z5727 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4800 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z5251,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z5823,Z2498,Z2498⟩,⟨Z3594,Z7073,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7337,(R u1 Z43 1)⟩,⟨Z940,(R Z4928 u107 107),Z940,Z940⟩,⟨(R u71 Z2012 71),Z5483,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2850 u56 56),Z6292,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4124 u84 84),(R Z7594 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5042,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,(R Z5663 u107 107),Z2209,Z2209⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6580,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z559,Z4623,Z559,Z559⟩,⟨(R u126 Z1541 126),(R Z5156 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2370 u38 38),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3434,(R Z6949 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z749 71),(R Z4836 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z5270,Z1762,Z1762⟩,⟨Z2560,Z5852,Z2560,Z2560⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3866,(R Z7446 u28 28),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u29 Z1038 29),(R Z4982 u107 107),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2061,(R Z5505 u117 117),Z2061,Z2061⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6362 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4212 u38 38) u102 102),Z7682,(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R Z5066 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,(R Z5683 u117 117),Z2253,Z2253⟩,⟨Z3231,Z6688,Z3231,Z3231⟩⟩,⟨⟨Z652,(R Z4736 u76 76),Z652,Z652⟩,⟨(R Z1600 u93 93),(R Z5178 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2429,Z5772,Z2429,Z2429⟩,⟨Z3498,Z6981,Z3498,Z3498⟩⟩,⟨⟨Z798,(R (R (R (R Z4855 u38 38) u76 76) u102 102) u117 117),Z798,Z798⟩,⟨Z1819,Z5293,Z1819,Z1819⟩,⟨(R Z2635 u52 52),Z6056,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3692,Z7141,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3898,Z7518,(R Z269 u38 38)⟩,⟨(R Z1098 u30 30),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5607 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),Z6440,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4435 u107 107),(R Z7736 u28 28),(R u26 Z450 26)⟩,⟨Z1360,(R Z5100 u84 84),Z1360,Z1360⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5709 u38 38) u102 102),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩,⟨⟨Z686,(R (R Z4758 u76 76) u84 84),Z686,Z686⟩,⟨Z1644,Z5220,Z1644,Z1644⟩,⟨Z2459,(R Z5800 u107 107),Z2459,Z2459⟩,⟨Z3546,Z7027,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4874 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z5438,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2695 116),Z6138,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3737,Z7218,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,Z7277,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4912 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5467,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2781 62),Z6236,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4071,Z7557,(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5028 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2167,(R Z5648 u117 117),Z2167,Z2167⟩,⟨(R u121 Z3046 121),Z6532,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,(R (R (R Z4540 u38 38) u102 102) u117 117),Z7771,Z515⟩,⟨Z1427,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1427,Z1427⟩,⟨Z2342,(R (R Z5732 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3390,Z6931,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4807 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,Z5256,Z1714,Z1714⟩,⟨(R Z2505 u128 128),(R Z5828 u117 117),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3613,Z7078,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,Z7405,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4933 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),Z5488,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z6304,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4151 u84 84),Z7601,(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1174 71),(R Z5047 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2214,(R Z5668 u117 117),Z2214,Z2214⟩,⟨(R u126 Z3197 126),Z6600,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨Z1553,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z5754 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,Z6955,Z3445,Z3445⟩⟩,⟨⟨Z770,(R (R Z4840 u76 76) u107 107),Z770,Z770⟩,⟨Z1773,Z5276,Z1773,Z1773⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5864 u117 117),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3649,Z7103,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3875,Z7457,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R Z4987 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2074,Z5591,Z2074,Z2074⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6382,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R Z7692 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1224 120),(R Z5071 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2257,(R Z5689 u117 117),Z2257,Z2257⟩,⟨(R (R Z3235 u61 61) u64 64),Z6885,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4742 u76 76) u107 107),Z657,Z657⟩,⟨Z1604,(R (R Z5183 u84 84) u117 117),Z1604,Z1604⟩,⟨Z2437,Z5781,Z2437,Z2437⟩,⟨Z3505,(R Z6994 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z805 u76 76),(R Z4860 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5299 u117 117),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u116 Z2643 116),Z6092,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3707,Z7163,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z3999 u76 76),(R Z7526 u28 28),(R Z273 u38 38)⟩,⟨Z1105,(R (R Z5007 u38 38) u102 102),Z1105,Z1105⟩,⟨(R Z2131 u107 107),(R Z5613 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2964 121),Z6460,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4465,(R Z7743 u28 28),(R u26 Z459 26)⟩,⟨Z1368,(R Z5117 u84 84),Z1368,Z1368⟩,⟨(R Z2294 u76 76),(R (R (R Z5713 u38 38) u102 102) u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨Z691,(R (R (R Z4764 u76 76) u84 84) u117 117),Z691,Z691⟩,⟨(R Z1656 u128 128),Z5237,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2475 u64 64),(R Z5805 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3563,Z7050,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),(R Z4882 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1861 116),(R Z5445 u107 107),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6172,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3752,Z7243,Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33443 ok33443)
