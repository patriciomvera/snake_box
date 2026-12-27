import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s31513 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704906874748956) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 774704901438930972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8634058113476532584506) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 15570763880) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 954857688062918700) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622125) (lf 1053936877918584872) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217428) (lf 14630469708) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17249001663) (lf 972874285930905612) (lf 17249001663) (lf 17249001663))) (node (node (lf 47832446984211) (lf 1138742) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356244535) (lf 1116987273641558060) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034719) (lf 792710508485935116) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227941) (lf 909828290133966874) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 116554004594699) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 15704342580) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808365639) (lf 111060741341206) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 1044953874765250640) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 954848891969896476) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 85767007682588) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1053947873035124800) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 127556637229126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 105562176487476) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 12482723880) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 9150566961834990714964) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 972862191839690772) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1053944576715079738) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 136350985551916) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 101166881923120) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506477) (lf 972874287541518372) (lf 3506477) (lf 3506477))) (node (node (lf 2617548835) (lf 119852807929867) (lf 2617548835) (lf 2617548835)) (node (lf 12101532530700077023300) (lf 13422362678) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266394278) (lf 13153894432) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 8043681221830785957916) (lf 103915460059301) (lf 103915460059301)) (node (lf 123159329751184) (lf 136352327729216) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 128652189450292) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 704552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350171) (lf 1117019159478976598) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 828747003898052630) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 1116998270033264704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620096901296) (lf 105558217064500) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1859683) (lf 90169349013516) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 972891879862042662) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 1117012563415990362) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045382) (lf 119852807929910) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 59930565173323) (lf 12349390886) (lf 59930565173323) (lf 59930565173323)) (lf 3539315))) (node (node (node (lf 1155211) (lf 123154362794024) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 9150539909450900865052) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 123158724870216) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1153058410315055288) (lf 972862191302819852) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7748434236364146507923) (lf 116557292929078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 94563771793452) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 136355146301546) (lf 6510321749) (lf 6510321749)) (node (lf 3162395) (lf 7453223280784909303834) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 116553870311435) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1008922871206674484) (lf 1613893) (lf 1613893)) (node (lf 15906660549) (lf 96766955749396) (lf 15906660549) (lf 15906660549)) (node (lf 3260743) (lf 891820490707484740) (lf 3260743) (lf 3260743))) (node (node (lf 1035923583015338118) (lf 1117019160485757030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1117021358502264886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458493610) (lf 14496907306) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 85771235524636) (lf 548875) (lf 548875)) (node (lf 129204227498147) (lf 8486276978811053899804) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 126456320278586) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 114361960628286) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 139275) (lf 981879282806915083) (lf 139275) (lf 139275)) (node (lf 35737416572945) (lf 5771788328) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641470535) (lf 15033172044) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577847519) (lf 936849886958714892) (lf 16577847519) (lf 16577847519))) (node (node (lf 86871553228934) (lf 864793387331960843) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576148527) (lf 11543429164) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 101165137092630) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326247) (lf 7453376403172240179226) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 981901276328181844) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 954865381221548086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 12349292570) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 1335443) (lf 85767678558219) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 10469425180) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 8634031095177303195712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 122059347443786) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 109960491499572) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 12885426216) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 126458065109076) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 891794094777696276) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 1116994971498381370) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926222913568) (lf 116553870131252) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 122058139721822) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309873) (lf 828755801064947750) (lf 3309873) (lf 3309873))) (node (node (lf 3422871587) (lf 126452897726550) (lf 3422871587) (lf 3422871587)) (node (lf 114912455614661) (lf 119852807847990) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870067985174806694) (lf 1769504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003))) (node (node (node (lf 1105927) (lf 9060122664) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 9150485866255372320796) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1053952271081635912) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 7453151215494289850380) (lf 2023655) (lf 2023655))) (node (node (lf 5570207763) (lf 1138740) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 1035951066443415592) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 123159932829786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7305658333195195957270) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 109960491614280) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 954873077803057204) (lf 6644359235) (lf 6644359235)) (node (lf 13060772241828601151522) (lf 12349177868) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3211583) (lf 7453277332776530870314) (lf 3211583) (lf 3211583))) (node (node (lf 11611185315) (lf 1053965467436007520) (lf 11611185315) (lf 11611185315)) (node (lf 58829174317131) (lf 136347495612470) (lf 58829174317131) (lf 58829174317131)) (node (lf 109412288176133265261609002) (lf 111061815083046) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424633))) (node (node (node (lf 1155085) (lf 1105960) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 119857237147676) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509879364) (lf 9150639012831959007304) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007725) (lf 101164465258508) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122309) (lf 5771804683) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844221082) (lf 8633913990591875072044) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820701) (lf 10067337238) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 6494019610548032061466) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651873420) (lf 119852807847947) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 123151745466420) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709669) (lf 111060607123476) (lf 15906709669) (lf 15906709669)) (node (lf 3391821) (lf 936859785516154954) (lf 3391821) (lf 3391821))) (node (node (lf 26940786663461) (lf 1117021359777448042) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 981886979388571706) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 107763951239216) (lf 7315742797) (lf 7315742797)) (lf 9060122635)))) (node (node (node (node (lf 1106053) (lf 837755296490422283) (lf 1106053) (lf 1106053)) (node (lf 129205167022243) (lf 864776894657495068) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 8486403099391829803072) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 111063828348996) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 1035922481624170540) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 5771804712) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672326) (lf 15704342604) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753999085790) (lf 972886380558991372) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 14564139157) (lf 954865384644313146) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405487) (lf 9150566939844758159404) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 96765278027808) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 118758396182560) (lf 3244331) (lf 3244331))) (node (node (lf 53328528793629) (lf 1053958870366240852) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035937878814244998) (lf 1053944574500094006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777095) (lf 111061009776666) (lf 131407277777095) (lf 131407277777095)) (lf 3162463))) (node (node (node (lf 1409392645) (lf 981870490002604060) (lf 1409392645) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 864776895462899740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395977) (lf 8634058116775067467840) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 122059750096976) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 116553870114827) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 123151745384488) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909905947) (lf 136353669906516) (lf 52232909905947) (lf 52232909905947)) (node (lf 3285391) (lf 7453277320681902964756) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 105562176667712) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744817) (lf 128649974431796) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179345) (lf 118760812798026) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 891813892429758502) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 136348502523990) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 136347495530550) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273269289) (lf 96768029491236) (lf 57731273269289) (lf 57731273269289)) (lf 3309935))) (node (node (node (lf 1237127) (lf 5100601355) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 1008892084881031196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 9150539933640156676168) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 7453160222693544607756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 102258474139659) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1117021358502264872) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 9150639022727563657306) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 118759605059606) (lf 3178773) (lf 3178773))) (node (node (lf 10478164980977407000588) (lf 1008916277022687304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 1117002666804314164) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 111060070252556) (lf 1859747) (lf 1859747)) (node (lf 3408193) (lf 936849888971980842) (lf 3408193) (lf 3408193))) (node (node (lf 30239724216359) (lf 15033524320) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439491) (lf 1117012562409111606) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245291) (lf 127554489745446) (lf 131407546245291) (lf 131407546245291)) (lf 3539321))) (node (node (node (lf 81000833945388945089052676) (lf 94561490010123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8634112140179386712092) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 1035944469373550668) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105581) (lf 972867688861040652) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 119856096297014) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 105564659515436) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 1507451) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 7305676349792728727578) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 128651921014860) (lf 2214846487) (lf 2214846487)) (node (lf 13490495683) (lf 1035947767908483124) (lf 13490495683) (lf 13490495683)) (node (lf 129757943185572) (lf 127553281785876) (lf 129757943185572) (lf 129757943185572)) (node (lf 3375445) (lf 999917877283504190) (lf 3375445) (lf 3375445))) (node (node (lf 10920940892388331929636) (lf 16644137080) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388872717) (lf 954865381355978810) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941739) (lf 122057602613296) (lf 1941739) (lf 1941739)) (lf 9060401163)))) (node (node (node (node (lf 1597573) (lf 900805692213133323) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 1008892084880834588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 954868679756578880) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 111063962566726) (lf 1007667) (lf 1007667))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 442408) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904298930389) (lf 1117009263874195540) (lf 136904298930389) (lf 136904298930389)) (node (lf 135255903944894) (lf 6272586620770541846548) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14497022102) (lf 981886982408585274) (lf 14497022102) (lf 14497022102)) (node (lf 12953575583) (lf 9150593961442522431532) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 118758262661156) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 909831583300042784) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293649) (lf 1117009263874179079) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453701) (lf 109956934729782) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 11140382752) (lf 131407143526567) (lf 131407143526567)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 1053928081825431563) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 105563585773596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085524113) (lf 123158187999296) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 15571026024) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 119855827861556) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 1008922871206674472) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 1053965465221333078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 7674755343157132083220) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 1035933476472012864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445602264933595545776) (lf 102260353220660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942040) (lf 127557845344360) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 14630838362) (lf 15235080355) (lf 15235080355)) (node (lf 8560262142083443769540) (lf 1035944469373550646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 14496858148) (lf 136904835915977) (lf 136904835915977)) (lf 3391859))) (node (node (node (lf 106507) (lf 9060401192) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 8043735265026314502172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 8634058121173113978952) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185273) (lf 7010456379322219577356) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 109960223064118) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559987) (lf 1053936877918650412) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321755) (lf 9150639026026098540640) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 891797393312579610) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230805) (lf 1117002666804314119) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 128649974612020) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 84672327663636) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 999900284157935664) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 15436144742) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1053968763756265526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411962027) (lf 107763548586026) (lf 131407411962027) (lf 131407411962027)) (lf 3391869))) (node (node (node (lf 95117487743109) (lf 900814492534374444) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 94561490010152) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 704588) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941693) (lf 7453250294686092181516) (lf 1941693) (lf 1941693))) (node (node (lf 14295408773) (lf 128651921014838) (lf 14295408773) (lf 14295408773)) (node (lf 12953559197) (lf 981879282807177260) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197329564) (lf 13556998218) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211553) (lf 8781415875692177211418) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 622603) (lf 4228112411) (lf 4228112411)) (node (lf 13490495621) (lf 1053965465221333044) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 12349259798) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 972891882009526342) (lf 3490133) (lf 3490133))) (node (node (lf 58827831894059) (lf 1008892084880736284) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344237589254090412032012) (lf 1053944574500323386) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503516619794991923246) (lf 13557497930) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 136348502523915))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 774704902915325980) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 119859250413626) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 107764890763326) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 954857684640038923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 11543085096) (lf 35737416622121) (lf 35737416622121)) (node (lf 972894631594852500) (lf 1117012562409111628) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17248936159) (lf 882806691430170636) (lf 17248936159) (lf 17248936159))) (node (node (lf 47832447049751) (lf 136348502523958) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356244527) (lf 8634031084182186917932) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001999) (lf 936825696562053132) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260709) (lf 936849887898239002) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550798358) (lf 116557561380948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 56630687899719) (lf 1117021358502264884) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 114359276273686) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 8781695128555888640080) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 954848888546885643) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 954848888547098652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 12885524544) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 130855172161606) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 105557411659787) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1116994970222805032) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 8486511196778003169364) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 8559982885914686996500) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 102258474139700) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457348688) (lf 108864000188486) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522861) (lf 891813892295540772) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 119856096297046) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154308) (lf 1117002666804314166) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8781695141208057757862) (lf 13288128544) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195235))) (node (node (node (lf 11074183301) (lf 1116978478555529244) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8265042150715703230492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 954873077803089992) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986667575) (lf 828743704692031500) (lf 7986667575) (lf 7986667575))) (node (node (lf 114361021636748) (lf 425991) (lf 114361021636748) (lf 114361021636748)) (node (lf 11437512784544503578646) (lf 136347495612456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 15704342614) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 118757322391574) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 954873081225707592) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 954868679756480564) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 91268860657676) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 8560226090190170095654) (lf 3440955) (lf 3440955))) (node (node (lf 29140078338083) (lf 1117012562409111563) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044953874766045380) (lf 123151745466422) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 61030076604459) (lf 104464745218086) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 1269899) (lf 123151745089547) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1053928081825906716) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 9150593976835685220424) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 8559982881516640485388) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 116553870131211) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1008900880973873196) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 9396248588) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 6272640667264605274138) (lf 3195163) (lf 3195163))) (node (node (lf 846763051944411276) (lf 116557561364556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 42336097181763) (lf 14227767348) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906660517) (lf 104463537258516) (lf 15906660517) (lf 15906660517)) (node (lf 3408201) (lf 909834889216999492) (lf 3408201) (lf 3408201))) (node (node (lf 126455045701766) (lf 1117019160754192486) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 16643981366) (lf 44535388921925) (lf 44535388921925)) (node (lf 1062978719843958954) (lf 127554758180906) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 85770967105564) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 8633850931400998748188) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 128655343566906) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 14497071166) (lf 958563) (lf 958563))) (node (node (lf 385041) (lf 981879286095626284) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 119852807651368) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1117015860944044108) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847487) (lf 999900281742016524) (lf 16577847487) (lf 16577847487))) (node (node (lf 12416376981) (lf 900822189115768890) (lf 12416376981) (lf 12416376981)) (node (lf 34638576148511) (lf 1116987273641639980) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195727) (lf 118757323137046) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 972886381498515482) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 1008922874092453972) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 102260353220662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 104463939911706) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473755))) (node (node (node (lf 1597587) (lf 85771235803164) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1116978477548355612) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 116561118134336) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 127556905664586) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 5100699659) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 13422362664) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454554312) (lf 9150621005030519259220) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 936830091722489876) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 900825487650652224) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421873) (lf 5771804724) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401323032608) (lf 936853184352747582) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375413) (lf 972870989140803622) (lf 3375413) (lf 3375413))) (node (node (lf 6644097059) (lf 1106006) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 123151745384502) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 15570108448) (lf 1908841) (lf 1908841)) (lf 3457387))) (node (node (node (lf 188423) (lf 102263641554984) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 954848888547278876) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 13422395464) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 136348502523956) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 15033172008) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 9150593986731289870426) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 7453277321781414592534) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 981894678989979720) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 109956934729780) (lf 5570650179) (lf 5570650179)) (node (lf 1892579) (lf 104463000387596) (lf 1892579) (lf 1892579)) (node (lf 3309887) (lf 972874287944171562) (lf 3309887) (lf 3309887))) (node (node (lf 11611185285) (lf 15033171975) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 1008926169741606966) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261412394) (lf 114360350015526) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3449251))) (node (node (node (lf 42333143932933) (lf 327691) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702699) (lf 8634085118581622439964) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879316) (lf 136352864600136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007709) (lf 891789696731185164) (lf 1007709) (lf 1007709))) (node (node (lf 10182836931262867980292) (lf 9328836662) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855787295844155546) (lf 102266124582956) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241755165) (lf 1007648) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 828755800259641370) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 119856096297036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 42336097181701) (lf 704564) (lf 42336097181701) (lf 42336097181701)) (node (lf 15637979301) (lf 114359142055956) (lf 15637979301) (lf 15637979301)) (node (lf 3457357) (lf 118760813297738) (lf 3457357) (lf 3457357))) (node (node (lf 57727112241189) (lf 16643981319) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1008908577555447866) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 111062486171696) (lf 7315742765) (lf 7315742765)) (lf 9060139019)))) (node (node (node (node (lf 1138821) (lf 864776899422322716) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 900805692213329948) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 8633977051981774651456) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 114362363281476) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 1053936880133685292) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 123151745204264) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 1117021358502264908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999085758) (lf 8191264172823892541452) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 12349259924) (lf 954865381221548043) (lf 12349259924) (lf 12349259924)) (node (lf 106115691405471) (lf 8486511174787770613804) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 12349038624) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 909823886718533664) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293663) (lf 14228185172) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035941177416278150) (lf 12482723894) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777063) (lf 114359544709146) (lf 131407277777063) (lf 131407277777063)) (lf 3244383))) (node (node (node (lf 2483134469) (lf 1008892084880637963) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 8043645193033766928412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750363153) (lf 119859653066816) (lf 53331750363153) (lf 53331750363153)) (node (lf 958549) (lf 127557308317776) (lf 958549) (lf 958549))) (node (node (lf 3288473613) (lf 116557561364532) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 622632) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 1053962166686400598) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 936849887495585812) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 981890280943468608) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171377) (lf 442420) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 118761215451216) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 909828290939273254) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 1008926169741606923) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035269) (lf 116554004594742) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 12349374500) (lf 66527500509225) (lf 66527500509225)) (lf 3342703))) (node (node (node (lf 1368199) (lf 9328754728) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1053928081825824796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 1053952271081717832) (lf 5839151171) (lf 5839151171)) (node (lf 206716307144808) (lf 6125012663782550487052) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013707411) (lf 105562176487478) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 16643981352) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 990912328639266970) (lf 136354072559706) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 999917874599149590) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875768844) (lf 1035937874518523976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161584323) (lf 116553870311476) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 114358605185036) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 999900283755282474) (lf 3440961) (lf 3440961))) (node (node (lf 56628540153895) (lf 1117015860944044039) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461699) (lf 1053965465221333046) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900334283) (lf 130853024677926) (lf 130307900334283) (lf 130307900334283)) (lf 3187075))) (node (node (node (lf 81000834017446539126980612) (lf 94567328546860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 126454307012636) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 1053958868151468108) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105565) (lf 7453232280287582666764) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670547) (lf 123154362794038) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 109962706092076) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 13288513606) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 7453250302382673575962) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 128652189450316) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 1053962166686400564) (lf 14295802051) (lf 14295802051)) (node (lf 127558517031076) (lf 84672461881366) (lf 127558517031076) (lf 127558517031076)) (node (lf 3391829) (lf 972886384317087812) (lf 3391829) (lf 3391829))) (node (node (lf 1333122667058085924) (lf 85765531172892) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 59928820162573) (lf 8634031091878768312378) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 127555160834096) (lf 15906726061) (lf 15906726061)) (lf 123154362793995)))) (node (node (node (node (lf 1138823) (lf 900805696709787676) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 10469408796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 981890277923455040) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 114362497499206) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 9060139060) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 102260353220648) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 8265123246295321624660) (lf 15101272277) (lf 15101272277)) (node (lf 2105593) (lf 828747003763834900) (lf 2105593) (lf 2105593))) (node (node (lf 14497022100) (lf 981886979388424203) (lf 14497022100) (lf 14497022100)) (node (lf 12819325103) (lf 126455380754476) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 118758396878886) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 118760543928352) (lf 3391789) (lf 3391789))) (node (node (lf 10625612834976808796176) (lf 1117009264881107028) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259987013) (lf 981894675969933366) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 11408850976) (lf 135805726941383) (lf 135805726941383)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 1053928084040663068) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 900805692481929244) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751240) (lf 126456722931776) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147479) (lf 15973679214) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 119852807651339) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 1053958868151468072) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357895706) (lf 15033172054) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 8560199058696801173524) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 12885426187) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231151800) (lf 981886979388424244) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 81373255860236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 972885282792177702) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 14630469643) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211819716) (lf 1053958868151468086) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16712016073) (lf 127554355527716) (lf 16712016073) (lf 16712016073)) (lf 3424627))) (node (node (node (lf 221195) (lf 5771689995) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8265096193911231774748) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 119860189937736) (lf 14295916691) (lf 14295916691)) (node (lf 136904835801273) (lf 7305604284502109274124) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 109955995058187) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 11543150636) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869909) (lf 136354475212896) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 909811792090497050) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 1117002667811340360) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 622644) (lf 15235342531) (lf 15235342531)) (node (lf 15906709731) (lf 9932374036) (lf 15906709731) (lf 15906709731)) (node (lf 3178821) (lf 972891880533131312) (lf 3178821) (lf 3178821))) (node (node (lf 88859811084653856798556166) (lf 15435874315) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 15435874358) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411765419) (lf 108863060230186) (lf 131407411765419) (lf 131407411765419)) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 900814492802809900) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 94561624227880) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 136347495612492) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 7674611223571009454092) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670533) (lf 128652189450294) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 1008900880974053420) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 13959651408) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7453277323980437848090) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 1138764) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 15033172020) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 104463671476246) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 8560226107782356140102) (lf 3539285) (lf 3539285))) (node (node (lf 58827831861283) (lf 1053928081825529884) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939109294114947084) (lf 12482953274) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493358686254) (lf 13960151120) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 85770966990876))))) (node (node (node (node (node (lf 155659) (lf 85770967089180) (lf 155659) (lf 155659)) (node (lf 129204361732267) (lf 8043555121041219354652) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 8634085135074296856634) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 108864402407486) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523466) (lf 954857688331354156) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416605737) (lf 1116987273641295912) (lf 35737416605737) (lf 35737416605737)) (node (lf 990909030104334484) (lf 1035951066443415628) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248936127) (lf 891813890684928012) (lf 17248936127) (lf 17248936127))) (node (node (lf 10256632915856606773254) (lf 136348770959414) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 116559775957036) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 118756652048396) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 999900282681540634) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 981901276059746388) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 16643981364) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 14496743446) (lf 61029808136231) (lf 61029808136231)) (lf 3359067))) (node (node (node (lf 1335435) (lf 954848892238331932) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 981870486713974812) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 1116998268757835840) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 114362765934666) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 109960223064116) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 954868679756480552) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 123159530176596) (lf 15101272265) (lf 15101272265)) (node (lf 17248821441) (lf 765693303332274196) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 12483387450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 109955995058228) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348640) (lf 114361558327376) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211569) (lf 972886382169604132) (lf 3211569) (lf 3211569))) (node (node (lf 6644080675) (lf 123154362794070) (lf 6644080675) (lf 6644080675)) (node (lf 1477237857751474246) (lf 116553870311478) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 9076843046387410583718) (lf 13556596768) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 1116978478823964700) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 8633977032190565351452) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329702032) (lf 981894675969966152) (lf 123159329702032) (lf 123159329702032)) (node (lf 2040055) (lf 7231790286609372577804) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 1105972) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1053962166686400552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 16643981398) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 828753600967917590) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 954873081494143048) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 12885426228) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 93467883945996) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 8781587019075087368230) (lf 3506491) (lf 3506491))) (node (node (lf 29140078370853) (lf 1117012563684425818) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 126450683002934) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 107763280150566) (lf 58830516477995) (lf 58830516477995)) (lf 3375481))) (node (node (node (lf 1400971) (lf 126452897726504) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 10469687324) (lf 4228243499) (lf 4228243499)) (node (lf 51132995624981) (lf 126457259802696) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007707) (lf 8781343810401557757964) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122323) (lf 116557561364534) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816351084699) (lf 1053936877918666796) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 9933070356) (lf 6510321693) (lf 6510321693)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 990878240020267148) (lf 9328836684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692867) (lf 1117009263874179124) (lf 46734143692867) (lf 46734143692867)) (node (lf 15235326117) (lf 107762072190996) (lf 15235326117) (lf 15235326117)) (node (lf 3457353) (lf 936856486981271620) (lf 3457353) (lf 3457353))) (node (node (lf 126455515504774) (lf 15704342539) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928820162635) (lf 109963645616186) (lf 59928820162635) (lf 59928820162635)) (node (lf 1071985919098699946) (lf 12349472816) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 85765531074571) (lf 548883) (lf 548883)) (node (lf 129204361715875) (lf 94568469331996) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 9150639005135377612858) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 122058542137406) (lf 958547) (lf 958547))) (node (node (lf 385035) (lf 1008900880973791243) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 426024) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 15435874380) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577716415) (lf 972885281047347212) (lf 16577716415) (lf 16577716415))) (node (node (lf 14563860629) (lf 900822184887795723) (lf 14563860629) (lf 14563860629)) (node (lf 96111964126363120197550110) (lf 8634058105779951190060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 765696606900404250) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 972888580521803802) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 1035944471588290644) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 981886979388424246) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108203214782563847118569510) (lf 107762474844186) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490139))) (node (node (node (lf 1597603) (lf 981870489734168604) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 8633913981795782049820) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 12885606464) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 130855440597066) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 9328754740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102266595197074) (lf 116553870311464) (lf 102266595197074) (lf 102266595197074)) (node (lf 1794139) (lf 128657088397396) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 118757188173844) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 954868683179196480) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 119852807667764) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212121) (lf 118760007491646) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 7453277330577507614758) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 704523) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 128649974612022) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755017) (lf 91270471270436) (lf 66527500755017) (lf 66527500755017)) (lf 3178861))) (node (node (node (lf 319495) (lf 105557411561483) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 85767678951452) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 954873077937373256) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583272) (lf 972858892767887372) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570256915) (lf 136348770959412) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 15435874344) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 126458467762266) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 855785094336987158) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875818004) (lf 981894675969933323) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6644392003) (lf 1008916274136809524) (lf 6644392003) (lf 6644392003)) (node (lf 1925347) (lf 107761535320076) (lf 1925347) (lf 1925347)) (node (lf 3350935) (lf 855785095679164458) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 15033491552) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 1053962166686400566) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 14496874534) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 1138728) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 981901273039798348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 936825693675978764) (lf 893021) (lf 893021))) (node (node (lf 10182981046450943836164) (lf 119855827861558) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 846779546229620890) (lf 7822284272944942678060) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 11141029926) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 7010528444612839030810) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651824268) (lf 123151745384459) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 46734412128261) (lf 136347495612468) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906414757) (lf 14496727060) (lf 15906414757) (lf 15906414757)) (node (lf 3490125) (lf 127557845844072) (lf 3490125) (lf 3490125))) (node (node (lf 57727649128487) (lf 16644104312) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132727140421) (lf 1053944574500241466) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 114361021104176) (lf 7315497005) (lf 7315497005)) (lf 102263641554955)))) (node (node (node (node (lf 1204357) (lf 864776894657298443) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 85767007666204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 109964048269376) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 14497120324) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 11543085067) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 126450682740776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419007622332438) (lf 16643981388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753998954686) (lf 8781559983183671934988) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 14496743572) (lf 102263641784378) (lf 14496743572) (lf 14496743572)) (node (lf 12953575611) (lf 8634085127377715462188) (lf 12953575611) (lf 12953575611)) (node (lf 14967070927) (lf 14496522272) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 108863999754272) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777233) (lf 14227767307) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 1116994970222805046) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288199) (lf 14496776218) (lf 135805324288199) (lf 135805324288199)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 1008892087766876188) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 8265006121918684200988) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396576851988690042896) (lf 9150566950839874437184) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958517) (lf 130855843250256) (lf 958517) (lf 958517))) (node (node (lf 5435957261) (lf 9060401204) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 136347495530536) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 14630469718) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 7453367392674450538516) (lf 3449251) (lf 3449251))) (node (node (lf 120409073901723) (lf 981890277923356683) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197695665) (lf 136347495350324) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 1044949471014486096) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522869) (lf 936849888703545382) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906181) (lf 981901273039798326) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016103) (lf 107763145932836) (lf 16712016103) (lf 16712016103)) (lf 3482023))) (node (node (node (lf 1630343) (lf 116557292929064) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 10469605404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 13422477384) (lf 5839151123) (lf 5839151123)) (node (lf 136905775456473) (lf 6272586616372495335436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161191059) (lf 105557411676171) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 94561624293420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999919527894007962) (lf 126458870415456) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 765696601867157530) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 13422878792) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 119852807847988) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 14496661516) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 909828291610361904) (lf 3506497) (lf 3506497))) (node (node (lf 30239724199971) (lf 1117015861950873696) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314800843) (lf 15033172022) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900137643) (lf 96768432144426) (lf 130307900137643) (lf 130307900137643)) (lf 3219847))) (node (node (node (lf 81000834017453136398098442) (lf 94561624227851) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 128653330300956) (lf 12819226795) (lf 12819226795)) (node (lf 121510330785989) (lf 14227767372) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105533) (lf 828755799320117260) (lf 2105533) (lf 2105533))) (node (node (lf 10537312389) (lf 123151745204235) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 9150485875051465343020) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 13288562758) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 7674611231267590848538) (lf 3490079) (lf 3490079))) (node (node (lf 6375612447) (lf 622599) (lf 6375612447) (lf 6375612447)) (node (lf 14295834821) (lf 14630469684) (lf 14295834821) (lf 14295834821)) (node (lf 129757540286628) (lf 10066591766) (lf 129757540286628) (lf 129757540286628)) (node (lf 3424597) (lf 972891881875308612) (lf 3424597) (lf 3424597))) (node (node (lf 1400875) (lf 85767007567900) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 116560715481146) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941677) (lf 13154844740) (lf 1941677) (lf 1941677)) (lf 1105931)))) (node (node (node (node (lf 1204359) (lf 85767007469579) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 837755296490635292) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1008911876090331200) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 14497136710) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 3624304651) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 981886979388424232) (lf 105564995960976) (lf 105564995960976)) (node (lf 136903762026697) (lf 8634058127770183745620) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105569) (lf 7305604288900155785236) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 1035930177937129530) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 128654404042796) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051105) (lf 101166479269930) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440941) (lf 972870989006585892) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884652048) (lf 1117009263874179083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874311) (lf 1008916274136809526) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 11811553312) (lf 135805726941351) (lf 135805726941351)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 10470088732) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 7822320292945868685340) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 128655746220096) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 130856782774366) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 119856096297012) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 14227767336) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584816600607743361050) (lf 1117015860944044118) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 972891878654083092) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 12886040640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620231151792) (lf 1035930175722176564) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564909264) (lf 84671790792716) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522871) (lf 7674737338654227218470) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 14630871130) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747652) (lf 14227767350) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 93469628776486) (lf 136355080093896) (lf 136355080093896)) (lf 3473779))) (node (node (node (lf 352267) (lf 119855827861544) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8634031075386093895708) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 9150566955237920948296) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315186392) (lf 7453178237092054122508) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013756563) (lf 5100716039) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 900814488306368556) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 128658296356966) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 936833390257373210) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 1117002666804314123) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 136347495530548) (lf 14161633475) (lf 14161633475)) (node (lf 15638225093) (lf 90169885884436) (lf 15638225093) (lf 15638225093)) (node (lf 3211591) (lf 891817192172601406) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 15436177510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212746) (lf 1117019159478976566) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071986469458690250) (lf 111062083518506) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441021))) (node (node (node (lf 95118293049477) (lf 94567060308012) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 94563771711528) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 1008926169741606988) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753327849660) (lf 972870987395973132) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 954848892909928580) (lf 1105974) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 1053936877918847020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034775) (lf 747674512212148236) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 855785094605422618) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 136348502523980) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 1117015860944044084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616103) (lf 107762206408726) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 8781587036667273412678) (lf 3359063) (lf 3359063))) (node (node (lf 90067113590792198824411146) (lf 10469310492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 8265123232001670463546) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943847) (lf 1769656) (lf 16040943847) (lf 16040943847)) (lf 85764591550475))))) (node (node (node (node (node (lf 286731) (lf 85765396856843) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 8264916049926136627228) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 123157785346106) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 111063425695806) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 94567328825388) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055115281) (lf 102258474123304) (lf 26941055115281) (lf 26941055115281)) (node (lf 990910679573102740) (lf 1053965465221333068) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17248805055) (lf 909828289194442764) (lf 17248805055) (lf 17248805055))) (node (node (lf 10256777031044682629126) (lf 864793392096739386) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356211743) (lf 9150539918246993887276) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393488019486) (lf 118757188919316) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 7453340374375221149722) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 981901273039798283) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 102259682132022) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 10335027226) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835))) (node (node (node (lf 1597579) (lf 85770967367708) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 1008892084880850972) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 8043735284817523802176) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 14497169482) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 109955995041803) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1053947873035026472) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 9150593983432754987092) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 101165002129428) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1116994971229945914) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 5100716084) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600452128) (lf 14497022075) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 972891879727824932) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 123154631229526) (lf 2886000675) (lf 2886000675)) (node (lf 1477237857751474244) (lf 5771984950) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9076870068535266164902) (lf 13959299104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 94567328481320) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 109961632350236) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1008916274136842312) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 425995) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 14630469672) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066907) (lf 8634085152666482901082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 7010510428015306260502) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 109960223178824) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 109956263641140) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 96766418878476) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 999917875672891430) (lf 3522875) (lf 3522875))) (node (node (lf 10773096719422698307588) (lf 1035951068658057312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50033081294923) (lf 704566) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288176133265261609034) (lf 108862791794726) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408249))) (node (node (node (lf 1663115) (lf 327687) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 8634058096983858167836) (lf 4228243495) (lf 4228243495)) (node (lf 51132995510293) (lf 128656283091016) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007675) (lf 765688905285763084) (lf 1007675) (lf 1007675))) (node (node (lf 46732801187861) (lf 9060401206) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844221098) (lf 11543167020) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241820749) (lf 9933119508) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 7453232287984164061210) (lf 3277083) (lf 3277083))) (node (node (lf 990895282651873428) (lf 119855827861580) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412128323) (lf 119852807929908) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906709701) (lf 108861583835156) (lf 15906709701) (lf 15906709701)) (node (lf 3342667) (lf 936857586492899398) (lf 3342667) (lf 3342667))) (node (node (lf 1035923583015338118) (lf 15704612970) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 102260353368122) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 104465416306736) (lf 1941613) (lf 1941613)) (lf 85770966892555)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235541020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 85765531271196) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 136351925076026) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 108864805060676) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 1008900883859898412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 136347495333928) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 65426780905495) (lf 1117019159478976588) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040845503) (lf 7453376395475658784780) (lf 16040845503) (lf 16040845503))) (node (node (lf 14564139159) (lf 102259682131979) (lf 14564139159) (lf 14564139159)) (node (lf 11732412989545260630046) (lf 119858310889516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195679) (lf 118757591572506) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8560199061995336056858) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 1053958870097805396) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 1008908577555300406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643271) (lf 108861986488346) (lf 128108608643271) (lf 128108608643271)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 981870486713761803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 102265050841116) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 8265123235300205346880) (lf 53331750412361) (lf 53331750412361)) (node (lf 135255098540210) (lf 14497218640) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 116557292929076) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 5771984936) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52233044189259) (lf 9150639019429028773972) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260675) (lf 828759098391920660) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 954868679756480523) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744825) (lf 123151745204276) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212113) (lf 118760544362566) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 882806693175001126) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 1138774) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 622646) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500754985) (lf 93469494558756) (lf 66527500754985) (lf 66527500754985)) (lf 3285391))) (node (node (node (lf 581639) (lf 109960223064104) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 981870486714155036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933395) (lf 116561655005256) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988264583272) (lf 5682272791614206427148) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 102263641554998) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 15704342568) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 128657491050586) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875817996) (lf 1008916276754251848) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13356277955) (lf 13422362676) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 108861046964236) (lf 1859779) (lf 1859779)) (node (lf 3375425) (lf 909828291207708714) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 15033171979) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 14630469686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245323) (lf 122056931524646) (lf 131407546245323) (lf 131407546245323)) (lf 3506553))) (node (node (node (lf 80999653353768227677749252) (lf 136348502523944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509764628) (lf 1008922871206674508) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1711434936395595868) (lf 118756651302924) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10537312403) (lf 119852807667723) (lf 10537312403) (lf 10537312403)) (node (lf 855786745484361882) (lf 8633941012189639344172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 11141079078) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 7231889373497756303386) (lf 3440925) (lf 3440925))) (node (node (lf 2214846491) (lf 123154631229516) (lf 2214846491) (lf 2214846491)) (node (lf 11953832472922519257092) (lf 1008926169741606964) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757943185604) (lf 122055723565076) (lf 129757943185604) (lf 129757943185604)) (node (lf 3178833) (lf 8191291221909447508030) (lf 3178833) (lf 3178833))) (node (node (lf 57727649128485) (lf 16643981323) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 12482871354) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194860736556) (lf 14496956464) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 109960223064075)))) (node (node (node (node (lf 1335429) (lf 900805696441352220) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 954848888547082268) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 9150485886046581620800) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 127556503011396) (lf 1007699) (lf 1007699))) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 128649974431784) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709622493385) (lf 14227783764) (lf 123709622493385) (lf 123709622493385)) (node (lf 140753462083774) (lf 972891878117212172) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 118759605059732) (lf 102260353220619) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953575599) (lf 123156845821996) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 792723702625468452) (lf 14967070879) (lf 14967070879)) (node (lf 3326251) (lf 114361557975072) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293661) (lf 14228217940) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 12885426230) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 11006148640) (lf 128108608413863) (lf 128108608413863)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 1035913685262712860) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 8633941003393546321948) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573321) (lf 8634085138372831739968) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 14899937374) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 5771788299) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 116554004594728) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961290) (lf 1117012562409111638) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 1008911876090232843) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305118384) (lf 864793387331960884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714764496) (lf 122060287205470) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 118759605190694) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 1053962168901124186) (lf 12013854883) (lf 12013854883)) (node (lf 128107668971721) (lf 1008922871206674486) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 111061680865316) (lf 15638257865) (lf 15638257865)) (lf 3359091))) (node (node (node (lf 1138699) (lf 116553870016523) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1116978477548535836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 8265123239698251857992) (lf 14698586323) (lf 14698586323)) (node (lf 136905775456441) (lf 828747003226963980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 109955995058183) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 94563100688428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 128657893703776) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 101165404782618) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 13422911560) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 123151745384500) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 82473304375316) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 936849889374634032) (lf 3522881) (lf 3522881))) (node (node (lf 56628540137507) (lf 1117015860944044043) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 1117015860944044086) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 104465013653546) (lf 131407411962059) (lf 131407411962059)) (lf 3375485))) (node (node (node (lf 86321394720901) (lf 837764092583575563) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 136349911810076) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1117009263874179148) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 7231889365801174908940) (lf 1941725) (lf 1941725))) (node (node (lf 14295474325) (lf 126452897726518) (lf 14295474325) (lf 14295474325)) (node (lf 12953559213) (lf 94563771973676) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 13556949066) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 8191120065332397817882) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 1105996) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 1117012562409111604) (lf 117111478853765) (lf 117111478853765)) (node (lf 129757942939812) (lf 93468555034646) (lf 129757942939812) (lf 129757942939812)) (node (lf 3473749) (lf 1044953873959944260) (lf 3473749) (lf 3473749))) (node (node (lf 58827831877675) (lf 954848888546983964) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947140) (lf 1008908577555529786) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 13289062470) (lf 1957999) (lf 1957999)) (lf 136348770959367)))) (node (node (node (node (lf 1335431) (lf 85771235721244) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 900805692213346332) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1035933474257207360) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 122059079008326) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 102263641554996) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 1053944574500093992) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564368585) (lf 119860995244116) (lf 14564368585) (lf 14564368585)) (node (lf 2105537) (lf 7674539170375017906196) (lf 2105537) (lf 2105537))) (node (node (lf 50031738724379) (lf 1053944576446644282) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 9150638997438796218412) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332689952801) (lf 118758665314346) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 828759099465662500) (lf 3457325) (lf 3457325))) (node (node (lf 10625756967207516225552) (lf 119855827861590) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729796874309) (lf 1053952271081603126) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394310) (lf 1507360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 900805693153017884) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912791167120) (lf 9150639008433912496192) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798679) (lf 130857453863016) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 126452897726516) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 1117009263874179112) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610379350219) (lf 15435874390) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 8560289130689348747284) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 1116998269764829248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119024) (lf 12482723892) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214430691536) (lf 9395503116) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359035) (lf 972886382303821862) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 1117012562409111559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258756) (lf 1117009263874179126) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925227) (lf 96768163708966) (lf 1925227) (lf 1925227)) (lf 3506547))) (node (node (node (lf 614411) (lf 119856096297000) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 116558702215196) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 8634085142770878251080) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315186360) (lf 7674539165976971395084) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 5100716043) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 94563100704812) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 118757590827034) (lf 3293463) (lf 3293463))) (node (node (lf 103914386137229) (lf 116557292929100) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 116554004594740) (lf 15235375299) (lf 15235375299)) (node (lf 15638225061) (lf 91269397528596) (lf 15638225061) (lf 15638225061)) (node (lf 3227975) (lf 118760007991358) (lf 3227975) (lf 3227975))) (node (node (lf 95668720124038) (lf 1117019159478976519) (lf 95668720124038) (lf 95668720124038)) (node (lf 1053962173196812426) (lf 15704342582) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071986469458690218) (lf 114360618450986) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3473789))) (node (node (node (lf 6346382602072256233604) (lf 94567328743468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1035922479140667432) (lf 1450033) (lf 1450033)) (node (lf 990910679573217476) (lf 1053962166686400588) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17249001695) (lf 7453277316283856453644) (lf 17249001695) (lf 17249001695))) (node (node (lf 1237015) (lf 442379) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 11543347244) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 765688910319009804) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293473) (lf 891813891624452122) (lf 3293473) (lf 3293473))) (node (node (lf 6375596055) (lf 116557292945492) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 15435874356) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 108861718052886) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 1044953874094161990) (lf 3408215) (lf 3408215))) (node (node (lf 90068884478223274941366282) (lf 1116978477548240924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 8486484160886587736122) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411994831) (lf 14899675230) (lf 131407411994831) (lf 131407411994831)) (lf 85771235426332))))))
set_option maxRecDepth 524288 in
private def p31513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1947f94fbd80ca3fb27d0c0651fdd3e660328fda87b3019c1ec408780c2021a041c06101050f6e03383da87bf019c1ef41e380a6078a0f0c05303c1079602981e48437019410d421380ca084a10ac0650429085e03282169eab01947d0421980ca08622e8c0650ba10e3e02a838e82130144084407f80c201fa042c06101093d260318f988277018c09d413980c604e209fc063027d0e4602a8390872701541c94f1386ae3ef20f3c05303cd3ac634e867c8e2b09f4825430f861e381a374c6fb03350c3e187907f1df63cb47a4805b02f20b3c13381a704021c543ca86e91eaa3c4c84a810b1d61425602d80c7028a049283fd07f1bb9424e2ab802ea12308dc847c7310e3f1ed438f507f861e37246c8907f1ad242360858df8a0ff097c0d380c720d605960a28da482c7059433d81628d87017416782010e2a1e54361906b000601ba835c05d02f20b3c84781248dc7017437e86f90f5e1f5438986e320fd1d260bc804d057641aa387c061043a020a187ce07061e42346e4430f9b22381c1878dc8872b01541ca430f84ce05e402d8ddd059e069c100870f0faa1d24187508f8dce080282fc2f305d51b9e82f86e6a11b0aec6c0474b8f2a1d2a19fc6730cf60ce219bc33f0cea0cda3b3c74d0ecd1c1e35e86e18fa61b820eec70703b9422e0628104a11302f414e502580a640927d1c1ad04f640d2365c0651f45023e365808ea0eb013483a5087894a14fa842c0c1083202b281ed03d00e51b5e3d786d68d8b02fc0b64435811e10d43625083812e10fa394c08f0e52041a1f0c06707c1420604c80ab053141fe100800b024917ee2c285faa0fb026414e46cf8d9e023a83dc095014e0a6283cc6c5011d41de38381da8f731f6c3dc8620a0eb032c0bb805d059e0aec092906b0db61b92817c00f011e40bc35550738f2a1c52818c065206140f681e808ea0e300fc121906f835e0732363c6c7011d41b605e8294a0d7032c08241fd859e07f2834c4d908a213f425c5067814e4172832c05d03f9418e38587cca0c30a1419447418fb61d0282fc7af0e25417604a829c871b015420b834f0719416e38a87950d8541663e4875283bf09b40ef464f8c9e415e33787c70fb61f6282ac7310e171ed438546b78d6e1de2829c4450a491e1e3ed87868e7f1b6c38846bb8d761cfa3e4c7cb0f911b36366808e8ee71f6c3b950518c6a0a94158504f854a0aba826c631054a0b5439f87e50f8a193a825c41b0159411631a82a5208941260ff808f205e1c3a386c7d30e19411e0a2819a851f0c841475045855e402416a50438fca1cfa1eec06707b9410631a82af0e5a193a392c70f0e4a0a2a35fc7d50d7d3e96310866f1f4a1eda81fc7d50e1d40f636287d30d7940ee059822905151b26364808e8ebf1f0c3af50398d7e1c963ea87248d631ac404746db8f861b6a394c6db0f861b22358c6b10d950a3604786cd051a1ace35987288db31f4c36c503784f240d602981de8dbb1ebc37346b18d621b74082408180c20202382c7d30e0940ce3ea86e2a06306bc10d502f8faa1b1a816c6f7033904f6031813ca0571be4369c7d50da540a603290288e0f1c1c04786b30d9940a613a82168283018c06b8140a04f014c13c9025835a077a811c055069e0e42810c019005a07323ebc7d70cdd407e03181408e7b108c29a46b98d721cf2804d0090e7d06e60db81b90c5d40762dc865c8d6f1adc3e74ffb81c604523b7cffb0e7d1cb63e386b58fb61cb2354c7c90d6a1d4c19244358d521dbc21a501b8c7e0e0c24850198f3a1adc3aa83268e9f06cc01746bb8d761d3c1935017864e0b0c80ac74f0e6f1f9439b501383a63d02808c523201f1dcc3ed8798a01b065c193500b81ee059a397c72f064e1ad43a950098fca1caa803c2b11f7f19bc7df872e8ca318c432850058546074c16047bb8f7618823bac7cb0ee91e163c287e50dd5400e3228692a0031e343cf87449fff1dc47fec7e50f093fee3f287c48efb1f943be4ff985d20bac15482149fef1bbc7fac7cb0e5d3fce0de827704293fc617c867c9fdf09d41094fed84e608527f5c64d1fd3148c222c7c90f961e6a21dc43b013211127f3c56f0cee11fa7f2c69b0cbd3f8e319844908d13f8600a802b06f93f7e0d881af05d93f7617482ed00ca06bc13a82149fb706bc12082129fb30c541744fb186ae3ec27ebce2f073a38727eac2f305d93f4e04a8fd1813214627e7c423031a14627e6c69f1f970bdc33e4fc980aa0e327e3c7611f8b1ebc36e45958b1e16543174fc3831a04227e0c09f014a00ba7dfc7cb0fb906ce0d881b30c5d3ef602a841d07193eee02a865d0c8e0e527dccb2105e6303a7dbc42701593ed606a84608f231f4c3c84fb38c8a19827d8c067083a0f62299c5330a5e19f27d7c06706a210541ec4fad8cde0c943ec87db0ea13eae26e8665079a17a47d4c4b71f4f19bc3c28fa58fca1f5a2e8c5d11f4709dc10b4fa1836a084a2e5c6650bd20f342e5423384663e7e337871f0f6a1f7a7cec66509ba0f3425e4f9b886e10e40564f9981be04ea7cbc6290c4a16942cf827b03bd3e5631885b30ca53e4e318863d0ca13e4622c845b005d3e3e31886510c2a0aba7c6c667054e0c0416941e7836a09cc0f34f8b89b2199427e8451096d3e262188f849f0f074c0f8464d8c6219327c2c3830741) (ReplayFast.packedGroup 6 0xe0018ddc840309bc196871082cb1f8c1be408b882e0e3a001cd910006092c0458df904de0cb46d280b90e223892085c32b066219f2045cdc9000605946fc808b021608020b2cdc9034e059470387d31ad108060d38e071b020b3c3a4873f040105960b28d688e27112c25b46c3817a1b0a001c0031bb91c46060829c8dcf025418f46e380a2062c0564333866619f2361c24720ed10b680a8324801700f404140039b92092c001800b1b2104a630086908017098c0d38129012a02f46a88da5028e05bc2168d811bf2042c0058d69059a031c373442d82de09bc13181a701961b9c166831f065a37e2094d0971bf103362a6856e8017062c137832d063d000e6e48263034e0174026824b019a02f40608d911c0e36946a88f191c4a0b3c0a386e30dce0804005819d000640fc35e86c7085a01c2066cd911b92098c0d3805d009a1c4478c8e2d19ee33e47038da5059e1ef4361800b0dc6080400180cd044e1af40ce8713207e01c427186dd0d8e1f5c82681289f9f13643d64e2d828e369214ac271052938a613882988e23372413181a700ba013412587111e32381c6a88da5059e41d403086e3040236040ce8713207e014428d86dd0d8e04a420084ad09fe38a40c68fcf015a386413884131c591c466e48263034e381c6d282cf028a08046b487110db61d248468d809e3305e40b78f188e1b063c18f400b859e0994370870d2132002c1005099859e05e40925097865a09bc14e4313862602b284ac26f031e42126f5c18f1bd51f6e0d181ff0fb6071a067c0cf021141fe023837c8e2b062c0288714a0d7067403890458d7e1be27dbc423072937ae13e8fb69b6f108c1c9432f8a9a178a125c24b1bf10c3e2118fc8849737ac125830f1b9236941978d908e1f0a9416946ff9fde402416946fd87e201c2197c32f1bb910267fe87970a450cbe204832f1aa23604018810b1ad110260d3825d009a032c02d80b71aa208840a386fd03fd0cbe0d3825d1aa202dc0a382211f65092e1258dea851f105c7e4424d9f8a003a125cddd061e017412d8dc9009a069c20480bf051e07a40f68db71c5600fc6d280b70dfe4114126824b03fd093601f80bf0e1d092e6c8810b1b02032c01f832f049601fc0a186fc84970934125867ca08b02fc0b080808dff096c6c88d69028a031c05b8db7007e02fc02e907e8d67410c3eb44099b92069c026830f081202bc14781e91b6e36447128da502de00fc12d805d0dfe07fc10e904504b6017437f81ff050a066c37b86b30eb1411e1a78fc89c4f0d3c1be44099b92069c026825b00ba0184187828f1b2238946d2816f017610243ac86cd1c4e1bdc839811103fe35a41429046851f0a3c6c8502d8eb240b2147cda51b920c3c14781111c4d1c967ef81cc881310042038405081238a470c8e2d031e0154835428f82de069c12d87251ad205140639095051d1c9605b81a7009a096c02e8d69028a031c3928db7007e41fe83f86fd82de1c4c81f86dd0dfa1b1c093819d080212b427f851b1c52063c28c46ffa07e1b1c359c40708124262147c095012e02dc0b7831f0642066c04a809704b61bfc37b86b3051e425a83cd079063d426e36b800ea13338a43478e2ca12f069c3868201059a0c7a84ac2cd0dcf04943738200a11710941a7838ea0ff1c3c0ff507984fa1a42129c0ab063d093e1298679049d1c960d3825b043e1c9283bc03f010541ae13e80aca0d31cac7fe84b6a09f00fc32cc0bf01010cbe1978658a09b3ff427f84b6a08b050c043503d817e020a7e1c5f304a93ece037905b03fd1f963378757064d1f8e1aa83530c5d196632c82ca8fc31a6c7d947df85821f7639b872a8e4b1c940ff47db8e021c423ecc7bf0f3a148a3eac65b0b791f4e06387bc8d87099436147cb80b240f23e1c04d20ed1f0631e904c8f7b099483541fd80ba07f23ddc17121151ed633390448f67010c0e647b180a23f0a2e6c6630b99172633185c88b8f198c2e344bb8cca12ea25bc665096d049602d812480e7016403941ff80ba07fa093c05b024d0e2e027838a80df01640374389809e0e22094c05b0251076e02681da820f012c0834105809604121e7c05f079d01c602c807080eb016403a42b38c6a0aca158c63505610ad631a82b488df18cc237446d8c6611b2235c63308d50abe31a82ae8403017410042d38cce0b4a25ec665097912e633284b885af199c16b42d58cce0b52329c6310ca511a631984688f5f1f2c3dd47818f961e0239dc7cb0e751e7e3ed87bc8ed31f6c3b4471b8fb61c6a376c7db0dd91ab63e186ac8e031f0c38046d58f861b523acc7d320f11a9e3e986a68eaf1d643ab47478eb21d1a39ac7590e691c8e3ac87228de71d6437941838f3e060a3cec79f0f391e363cf878c8f071e7c3c147798f3e1de23b6c79f0ed91bc63cf86f08f571ed43d547a58f6a1e923b5c7b50ed51d963da87648d5f1f9435747a78fca1e9a3a6c74d0f651e563ca87b08dfb1ebc37e45498faa1522355c7d50d5519be3f1866e8f7f1f8433747bd8fb219ba3dbc7df0cdd1eb63ee866e8c431f0431047a38f7e188237ac7bd0c411abe3db86208bdf1eb42f745498f4615220c1c6f50305003e357800e8d5b1ab400746ab8d56003a353c6a7001d402e27b900a9fe705bc84a41df80a6077a7f7c635209d3fb633290689fb7)) (q (ReplayFast.packedGroup 6 0x12d44de513da27a258c7d2844b12d523ee3ff883512de01b4033806100ca39d40fb832f11f53d3e1e68f4e93a3019c032832e91d71e8c472c77908d122ce273909e90e7214c4e84225912e01840318873044a22cc17c88ea9167225c439822522de20c426c86310cce20243eb8ffd00ce0194197883b103e20ac407c3cd1f15202603380650bd60cbc41d4225901e22cc112422f865e2642112c7ff101e18f4318866700c2019441284e1101219443e386b50f3e3fbc11782251ce922ce15386310cce018403182f902d2058c26b84f101c622cc15887351c8619ba407c6310cce01840319147101e0be48bd88e509c21efc3bc816902c613c40719170a2f70be4478c06100c623ae27b816890e7225c318866709ca21cc8bd914711ca1f5c8b78ffd11e2047c7f688eaa2f745ec44b517d8a321a5a19fc33f00da09fc11a517b8c7a139431886671c86427a753c06d1cad390e2f6913c90e7225c3ff84e51d4e1de423181430cce0184011801310e6039c07e846b0c26194472191350f8d21ce0338065065e1394318866712023e4c3e388730f3d3a9e31886670f9e1efc7c991469d373a9c74d81471c85452e2768e669c831f1c35a90508fff0b244f887ff124a390444b489380ce01944494e9981ce39666bb82b0912717a419788929c830bdc0308065120218f42fa8257038223246decfef1aef1cd43e88650917b125c23f485f85460ac23ffc7ff1249214e17c914287971e5436643c7878e0f2c81747ff859227c48af806100ca018c45e917b1aee1ffc720914b22de217c429811f00da39526bbc025043a004c0e68d7700ca36ba6bbc09d004a40d40328e591b7a0184032917d1aee35141968dd71b360aec0a3880e9cb3087404e809100c201940318e991ca9393e7278e530576396247dc4d70cce18c447d863d12e617b484f517b83ee45ea8bec1e91ba945ee0338065065e279a8bccfbf1fdd45de8b789bca2ab207c08f896a9d4b1f1c35a8fee9d3308a414c8ee89ccf019c031850d09a139060328e991c82051c0a48ea49c833a6403080651c82051473349b7936e20ea85fc4e10c621efc3d68779217d44f603380650bd6455245ec2f900c2018c0b1816901c603dc26b84f11166414439987350ef222f44b1917312d522f6333863122ed22ce3338631115a22cc45e85ed227945de2f6866ea2eb0f3425b5173889611aa8b8c46b089623c28b7c06700c613bc8b1516d89c61eb28b5c3cd0b9945a623591678562459639a877aa2c7115c2695161802600940e6515f8136008c0844d0d81fe0b0a359c66700ca018c16b8d0d0d65457633d867306793a66030806500c6395476a814b1d31456e12a9159813a024414e50b1a16217228abd14d0c9945561978972936f047c4db48c18cce1e7a439c8730bd623028a9c9e70bd6225a899c6672265453e31e914ea2a31d0439c51398e6a44e28a7c2c30ca2453635c87d0a297008c00980fca2931f3c7c9514780ce01942f5832f11f545161529006a287018403184f502d1450635b846a9cbf052c0a28e5ea27f02740488298a27b112c861d0c30f5944ee86e8468a2731f443264e6f829239ba89bc041010544d631a86b50f3e08bc15a51338bd607dc3eb904305a544c60dd81bd0c5d44be02e825b0d9944b60d681e0a25740f417d8080a25303042205127809a06843535125816602dc69f5123830e0b8c09c5121884a0e4a88fc26b053144760d7821285a3199c16887b89c8b0f9c1f18e44a23718c488cd0571f250b1e1ec85e4857f0afc30a82c6a22f05dc0658124a22b09bc18f51138f3a1efa888c06504ea02b2887c0dd203d1ca60258728a21b1a74348510b830a442606b8108871f10741c75107830e0b8c13a831ea20b0b8c7d0429f849202f40414297853e025c14b51039fea1d4a880c5390a76129421f50ff9f160f8c29150fd889211aa87dc4a721f313d429c50f78d4619f287ac4f308fd43ce0688138a1e311fc877c6290add43b622b847ea1d709dc7cc50e9817e1102873c2c90cc10e3e1ab838ea1cb18d43db50e3808243861a8837ca1bf0a8c39a82aea1bb1de43df50db89b2149286cc4ef08ae120286bc45709094356099816aa1a70dd424350d18f6e1eac2e650cf8e863fd482850cd84163f52865d0c508d543262a685dca18f13c409984ce9fcf0dd47f350c58ef21f3c32850c38eea11aa860c7c70ca142fe3e4846b0c26194285ec5510a9e00ba84cc4e5213142ee22b84cca1730bcc33e508d89b6423285bd059064d42d607b8480a167039c0a850b18f561eda857d0430dd542b610585dea15704440b350a98cde183c32850a78fae0a9482182d6a14b082c17350a3854a0b5a850c6950d260b9c13b84270c11427e82b8650a13b1a34174509980b6016484bc197029d424e7f687890f921942846c44b097941de00a81cca0eb0d3c1d58fc88deb1e9437a504583364114037504d80820202186c25f06460c327d9c5530bb93d2605983eb006a1f2a78cc4f502d93a5674a85851d1d38b61388ddd883618226e4c18501ae04e26c0c4c71e9114f625285378a7a19cc29b4d6984de0a6267cc17d0576041267bc263034e3eca197c5f1065d1f4e09c813d01be13323dec299015610fa3a4c0c105311cfe2ac909286b712b428c43318b061ee2195c4f70cf9092e1ad83590c5d) (ReplayFast.packedGroup 6 0x24fa8c4c5bd0a9615d28c3c0a3012646162fa82988b4f1ad415a45a38b4e188c2d1518381da118c2554ed9812600440404e6ba3063b640a48e6aa307052c0a28e5aa30303f40894d598f8e1ad41574d3f9a7a356c69d81471ab134f669e8d3f0292361a69ec14b028a34f28bfc4e510791fc63f88728a2f301546b8839d1acd45de2708524a02f403c2374fe5a2e2273243cc6451fc921860e081c510c221e2794c2f51e511e5e3cb9017095227344aa9171886225da80dc4492035359602a8d67073235927a9cf5310a945562fa8fcca28f17d433e50178c8a1a6c32e886900a6405c6e6513d85921f8280bc5b511fa074c4ec47978c8a1e5c34d865d0b76405a875c1e91bdd405e05280931f97110c7174f53931a074c4704f4f9352239c0e988589e7317c41ed4f3383d237ca794c4f11e0b04cc0b348f3a24e23cc3ac4eeb8146024c14e4ee5862a3b06178833c9d4f0f341fd4e7b89e219f249cd16520a11e5e2548e7b094212a432280a50126014c32d82c90f2e110c6e548f3860a0b02430c5f50aed1e5e43088651272074c46c88f311ce1e5c4704939938e263447b8939117e138415185230f321e6c3d086b50f021d5c15781e9064a26a422486430576124a432c05500a63a2a430c05500a6218442c884f10aa138422485230f361e0480d88651d17152c2d24e7b814a024c73bc4431bf51e5e27084492036148c3be87968f8702940498442861b05cc186471784ba1f0a0bcc17702f2405a383c6290c5a06fa37ec2f305d102d605a817b029212cc37e87070e2d39d6278816c9ccf17fc2a9859e8e9b0d441ec4717818e052409344c7898e407a384c1b9206917e602e805b1bbe0b8c6c943cb86be18ba143c0db021107fe027858500be170c0d381ff03b60f2c38441ff850e07fc38b83cb8e9a17e2143c287079617e267fc37b008615d24e4c46b0eea1d4a4dbc2fb02d23c644d3c0d1203d268e21085d706be0f6a4c8c63b0c7a2f1a3c5c7ab0f15262e3d3872a9307014408a49738f0a053a4b7c2f10cf92596324869092a318e432649498bda0fda4a2c6a51f952406309861522d123ee27a853a915b19e4338833c801719e433b81690016059a454c54d065e43ac2ee48258a962092447c5710ade011c870488b86e20de4017488789364362442c041010d21fe31a917890e7027401290350ffe027c0338065065e1824480886d13ba279c0e98f291e66170c79c48358c8e1a8c32f48318f5a3fd415746618d46128433043bf86ea0efa001c0031249089e3be849280071ffc11386a5000620ae32284a70cc1000e00189f0904b16dc2b7481f8c8220262a18fa4845f0bfc3494227800627c4113880922f60be43338887134e260c721806100c6207c225822f1345207e27086331037018403187bf0ef2058c071846a9013207c11387ff101245bc40d882a9013089c41582271011206e04f809b00c6268c28c881a90131ffc0308027002619144438983101225244b2806d06d20df4741481f8ffe1a8c322865f09f6019c032832f0d46027c04e85b50c121a4225ac06700c613c42684227844e0be43ff86a3013e026c0488645096a14643488e29068112d617c806100c608be2788168844f191435187ff0cc212843ff809f0136089c28c8063096a20944c5822f1311206e08f8f04896b1ffc11384b510121a8c04f809b0a32112440f8831103620d2418c4fd1379207e0308e8b012201947a982211eb238a43484803804a40d225ac09f01361464031888f1006222c117c11f09fa3c12113c7ff00ce018c8b78645096a134c22388970d46198404f809100ce01840328809087a089c412898b12c625140368431045e39ea113ce430cce207c2708226903f20d4254881b92a213a431986671c8625bc1b4913a896b1ffc322916f00c2009c009806510120df425a8951111e20d44c5896f06d201b44e88e7703ee2722404c6a30952198225ac4d70ffe1a8c322866122de240433384b5110a21fc319844911261efc3bc846906d212a443d44b589ae19dc3ff86a30c8a19848b78643054e199c033806100ca390c25a88090c52178c1138825132201b40fb8e74844f18cc86e8226896b390c26b916f0cce258c31987bf0ef212d487e480980c6019c26a84fb1c86135c3ff86a30cc245bc333806100ca2024412806d103633fc117c1f7045d206e3df879d0a4610c425489449013390c26b8023004a18cc2248fa50a821ace156862e896b207c07388ac844f112487e84690952089c073881f06d2206a113c8ad06d222a2112d1130a49000e480915f0ffe225c1128873000621048bb8631013a0184032802500c6137c08f82a70cce3bac72b8ec1044e19bc3a382d5057640d47724003912e089443988410006265c2f584e90c62199c88c4003844a019c0328003065e2722001c897044a21cc001884112f61ffc030806300da395c08f8e6713790cfe071846c80071ffc44b822510e6019c03288fb09da000c0fb833f10623d3c40f433f854e18c40fb85eb09ae199c899866f0d660bfc391833f22a9000e44b82250ffe21cc47d84ed09ae19dc153863d0c62199c001806700ca202441288311076112c2f185411f49000e153866700c2018c0018973136e3a9a001c63d0c620274033806100ca009403185e30a82154c0f08003227a17b40368fa51cae))) (q (q (ReplayFast.packedGroup 6 0xe5c6d38d53033e37b43af8011053e464a0cfc39702e23894205805f00a6372c0628049016e09740cf86b1091a0aec7188e09138e1d7c05280a10126004428c879709561a1c23884d301060d948a342b980e204140ee80c5016a038c1cb80a50126014c0108011087a0df41ec846308f2126c7f28dcb1b4e05c415c8ded057a097405b8d530106020417d8167099238c4208848d0fe10ae6008839700e2008405283db0be204141be847905710af601884ad018a369c0b8814b01da1b4436c86e10ec2049c71884c91b250ae68c986aa848f132409d41a785b63e620cfc171016e1ca2038d179016a1fec123853504ba04143558da1016e37a432d817103ba03141cb804900e235340d382b9073245c40cf838100ba00046ec8db520e2462215cc7fb04ba368405b8171018a028400e82b919f20aec36f86db0e961bec186819b059a050c0a281391b250ae66f4865b1b4205c47e580c500920ae40cd83811c1233ec02d87f90bf21fac3f487c10fd9069e12380b50a6a368419181a7082610142088e351aae38220d3c247016a14d408286ab1b420c8c19080711a9a1fec12e80b702e2077405080930092007400882bd073245c47018343033a050c0a2807f1b1a087409c9123059a37640d3906520e644ba1a1c171018a01241c0805d00b637648838d8c857b368419187fb04ba02dc6f4865b02e203141cb80491c2638241a180390fea0e0436382bd1bbe37140ce851b1ad9371600e8143028a448c6c94d6d818a1d64368918280e302d43fd82470a6a09746d080b702e20774062804900b200c40a58381033a066c8b883231c2638241a18d6d0eb201c4368836901d935b620984111c6a355e3478e3087031bec37b86db0eb20e040834247820a1aac05a81dd072e45e46d08de902e2196c8c38e771dd6462410e8321048e3534018814b19eb02c482247fb80a6355c6e2443d814a024c01080110fe610f23c1c77308d11b0642a87fb01ce212235ec14b028a3982082c1dd01c6260a038c03100b203140b8807101621b0435e86db0d5a1d640ea81048ec305fc24681068d5707741d2c0e31ad90d960508093003a00440ad8fc500fd0ae60a18ed8816b01540ee8397016a368c70b82b90ec2386a15cc51b00aa01446bf8171018a041c36d86fb0126004405c82b9033901c60a58070857b01740d386aa80e302c403840b580aa02d470e42678062052407641ab81da1b5437240b580aa0e9470d8e1703ba0e5c05280a10126008400e80110936129c13381ab0a5a13b427a8e1f02760df41ec80811b1e383c70c8d4f007202d2133c69d1c2d06ae0ee80551c2e368c1d283970126004429d84fb1c42099c2d58e0f03560ae60a1814b0102353a0d5c1dd007201541d28e1b017201446bf81711c2e146c06280531b8e33d46798049033a1bec36a86db01da1eec224836505720af4248877f0f061ee43e781ab0ca61fe435643a59c2e077407183a51306129c710c0551c4227b42d98868874b077402880e3022a16ac02a842b1bee196c1d287650f9a194c4f64e17872e029404984431c2d38ce31484849c2f01547f28e1a9b4301546d08da70732368a6f4c0551acb35947078e1b073e38826b2cfcb1c2e0e647194d578732372a6a6cd530732353229acde9073237b20eecd57072e01540ee8df71bea0e643b08dfa83bb14d402a81dd0222359a0eecd5703ba35948cb4d7d80a235f41cc8d829f970e747e55197872e01446be83990ec2360a039c22900e546562a5856e9faf0e5c2de4d578a6a0e5c008802106fa11ec7eb81dd00a2355a8c9ceeb06670cd41994fd79fae01546b34fd79fae044429a519183ee3e328c7c397138e1f0a7ebc397004200441be853508f635b602881128ebf0084008847906f914d629a801d00221d7c27a84f301fa35b24d2c63b0ca11d7e3e181dd0ebe13ec29b89a48a6b077427d91790ebe269434e85349b0b1934396c72d0561355e6ab8d65891a26aa4d2c0511b5238bc6c2851f091a26923afc0551c39123e7eb8e3883bb123c3af81dd00aa45e470e83971c5e0e6470a869d1aca14fa8bcc3970ec13f1617981388e2f07a438b4e118c8a19726b7d13910bd3596010801108fa0df2247c75f03ba123c29881111bfd123e0ee875f1aca35bc088849b0732123c6fa4db5880a01247e28dd900ba098c3ac86bd0be202940498021002217d42b4808307b636d46a68e1104460f9c0394fc58146007c2fa85f1042939de0518093053135be6b781dc9aef17cc1ed4d6f822237ea6b2c1dd00aa04446fb4d6389b645ca6adcd7720a11d7e3af89cc99cf18541584ce58f8e275635a885e83bb01540ee8d66938f008400887f389360df23e1c3970f851d860528093087d06a60d581a90d5d07766ad8d6f00a204540ee8051022a14c46b58d650936123e1cb8267804200441be41dd80a2355c0b88ce700a6357c6b78ce50ebe0e5c05280a100aa01243cb87f3134a14644ea84ab0706122c247838108ae13bc4e384850c921f0c6b59179073a02e432687c70aba18bc2d482a10d1e1ee46b181ab04ce0aec0ee475f872e0294049851b22e239dc2218d6a800b1d843af8fc50d9200140834e778a3639da437c1d310dd3f2e1cd8e129cef45c41cb80a5012639dc08880a501260e5c8b88fcaa31b152c2b84f339e6637428c5c843032e) (ReplayFast.packedGroup 6 0x3dc243521981c6485e25090d8a42b18d437786f31fea19bc909c6190561484627191b09c271394709520f88a212da906d20d09ba1364645520d9996138c641520b81ee1212904c5550c5d481e5ab84dd16dd481617682e904ea085271ac6311c69480e1518e58a40318c484f4c2f8862148a60ed1ff183a137461751ff89b2138c60d464f8c62193a673c6310f5a3fd424280e319ce46c27edc1971fb547f631582e6a3f7414c3284b1381c6217a564cb13038a2b2271ad1b10f5a185471a4a6fa3f6295c2718a6ea3f713ac2728c8aa3f3127c2404a35a3f230742758a34a3f3138c2728a3093f313ac4fc51f7a3ee2d5c2758a18a3ef138c2728a14a3eb13bc22b8047008612127decfbd042947ce31385a48d531aa43264c999f1632628f8c451193132de2248cb6a3df057412b51a9a35219327dec5511f79478e39a91e2a3db40d42d251eb8c663e9a8f4c5eb0f7d479e08e81f505d94796225913aa1830a8c3dc90c0a3c718541574c7d89b6139c2708c7c906318d441851e1862a1fc28efd16708dd477630f82b2a3b7071455d4135826a0c7426786250d2947662249122a3af0a8c32086ae9dd73bac6ef51d5a246217a265c4cb0c5d44ee319913a9ab335647c951d385ea19f28e8c06902a5473e3228690a39b00fc04351cb85460aba6a6c4f105ea35321e5c35d07952b5e2f585e915ad0ff603683fca393437c33751c78c4a133a8e2cf9f046d470e073912e94b7470c8e28a4b09c6296a8e2c4e509d631ba8e1c4e709c213a452851c1807e02023f2c1970fc946fe13f82509e5f074c1b48f2ea25f240489751bd8cc618cc84f498b931617328d3c0e71202469a8ddc1c1055d46e622f8137099d46de3138dc4a36b10541ed51b38e661cd43bc866f0c2e11b276fc0e71dbd46c631a909ea00717a480150dda1ba11ba8d7c357083a0f6a3f8c7f10d2946b67ea82e7030e04ea4a7c031129d46ae16581129ab30a8c6ac51a98f8e1e1c7c551a78b4e19428d2c525088a193287bc2f721ed468e34d8e0892b700c44ad492b806224aa8d0d1890aed467e31886351195467631d909ea33709ac10d51999f16325a8cbc2ff05814656350867ca2f31a744b251718d3e1a428a2d08d22e212f270dc6630a8618e43dc8e1aa013112465a4e218c92152c2d44d57a0121c3a3c5c6670c6a4512306c42104ee45e2305cd570c1618342e6878b0979355e3eb8e211ffa355a8c7cfa72119461e32485a8a3070d7c1a8856ea2f3086c01683e0a2e3114464b40d7830a035c09d512f8ca237b63e386b50ee637b2895c61f08d5448e8b2846aa2270704868c3610ae9432e6ac86529c1f0c5470750c98f3e1eb43e38ff519ce1932822c5b50a964112853c19702a541ce2da9194a0b3196c6cf50458c8e167a801c5431c41169e2d387c69fff112c8468fff08d13f9642f910306513f6e19490590c993d562248f549fb33fd43c4474b8e9604627e5c29304b1383e34f8e0e9f8b428c8048fee9f7b06bc2ba4fa581ce377a7ccc5a90b4216e47e440ff81fe124a7aac0e70c76432a672cce51f253bae3bd8edf8e6a217a396c72d1f253b6685b8f929cdf072c2ba4e6194ee039c6584e359fea0ac2718c6310c662d92712cff510bd388633190d0914b00c44524e1b8f8e193270bc0e708de459415a4e13832e0532708c44902090ebe1db83ae9c1f1a5c34a86490e2d0ebe1d785a29c13191434a4e03832e31026f6c46b0c3e0ac26f4c667214d26de82b865283ff096c0ff48a989ea26da3ddc62b0f750fe62f983f884cf031c1334073806601ca132c679115107f613281fc917b13cc45e4d5389e2354a3f5c4ef0fd506de0db81e2848f06241234661859219826efc4e121f9376605f912a9b8b0bc47ec4db58be24322263c189098d069e13a81a69b4f1a6c70848938bda224a6c0c1891b0136862ec8fda9b271a6c8014d8d84e63d526c1c4d909c625a26b6c4eb12d9271e4e38d6d01051ede2f887b69afb0f741ed845706a212126b6c0170032085405583da9aaf186c25e4d53826613426a6c13319f3133c31682ec949f016c02e90a2938f025c04c8215005a0f6a3dbc9e50f6e231a3fdc42704ee02b23dbc6350bea198c2f388950f6e016402e871f046e071443547f585c60cf23f9c6350cce1eda3f8c62705cd1fae09986aa8fd33ff425e47c38b6a19742d0859f04f2108c83a90250ae51f0618a869284db09b40f247bb85d20bbc1798fda8f0706b40f147618a9a17c42b8475f855e187c234474b819e046a042c0bf01091c5e21082770bb61822370c69d0d291b7e02180fc8db7136c27484e7149d1af635e8e6f1dbd1ac62798480898f037c26346ab88ae133a2fcc62f0fc615540174535836a3ef221ec18722110fe6105825087030be41b2c69f06750d0e02d80cb02ee40ba186c4e307f104161518fa4816b11041dd4031820a00c402880b50f863f946c140b5a2f202d215cc0930022020a05ac397016a00c44e38d7c83ab075432941dd89b6112c23441d58f8e136c225878280e3068438b4031872e01c40108011020a1fcc018419f8d52194a018c0b503ba1aac082807105723f94062839700a601240108011033e0164018918f1c4a372c6d3840b068e05c40a580b106fa118c24d84a101da35b436886d90d4e07543dd42bda22614aa0cfc397087a)) (q (ReplayFast.packedGroup 6 0x134a064c07106f60dcc17a84f7044a03221a5c2e905d60194369423589f646da0edc06300ca0baa064c0c909ee01c407b8235187231040ed823585ea1a7c18a816d067a02f489b40c980e20dec1b984f705ea0324112c69b0c8a19f42b38da724a211ec92f84ae819313dc03880f701920bd40b68167226e04ac7e840c985ea13dc07b840d00e20dcc1ba837b034249cc097910b005e032408a41a180622552064c40100e211c417a84f706ea068407b92270552497c17482e70c6e047488581f50a6a03241a586630c6a0bd40b680690a0a483433787d70e463ff428382350646089466984fd1989141e5888fed1615141691f91b08697489c90e8ce1236209863328cce819310ec282866301ee489c31a84f708c6050c0b69137015e141c9068fad0cde1f5c3ab87351ffa1e9c1938be10326186c30f85cd0b9247fc157805f0696103c13080c9006e03b43688759224e012c7634507a44e49c48d88ed90a4214747b74505a44e487467091b10cca34ac92d8c7e880301c427b80f706f60dcc257840105c649ca257c2f5081a05b40b39137025e024c017440185fe01c4238863505ea13dc0d080f706e6489c1bd801f0552154492f92730c6e1a0408e867d0ada06fc0e784010e0a483433787d70d723ff45f0861f05822f8a200c4af24e10686038837b06ea0dcc28282f509ee03dc206894f0da6489c0d0866308c6050c20085068da70aa4155802e881b018c030816a8803489c0d086630da60f7c17a82e905ce442c29a9227028605b489b80bd015e10046cc82bb1ae91006191840d08023b2c15d8f2c8da72f5c91d872d2361141e66d872d0ca22f5493187c70fa2453c76c8e590d6a1d5c062817123960c9401b92688a0b01c41ba84f7129e03dc1bd837319b61cb45ea84af85460bfc17a86510f8e1f1435a873702da059c8e582c100c204bc17082e30382073c0178551037d10361918df0880310343318175033a1bdc3c885070a0a336c2579220834332e466c407189ee490c90d81a100e213dc673425d85d60ba403286271ff106860d084fb00e20bd427b844724460bfc0c78687062a146433e840104ba076c31a8c3f186a3eac612425d9b06489c93791ff0c6a118c0a19273023a31ec938863d1f26453c76c87c70f8a1f4402580c50332064c35a87370eae472c1608325006e097407686d30d8d360e6c187b6a4df489c31a86190546499493786d8834313dc0d0920aa00f18d48034ce7a44e339a8dbd1b724cd339e24280e319ce47fe31a82b123fe1cd47fa860f0fa21eb49068f9324c949d618a833a99cf18d430c861f0546499467386d8a3ff18d41588e591fea483438287ac83b7489c31a91ff172e18f40ed909e83431894933807108c6050c90d9273023a0682939c2f52015386e00b80828343489c2238635034231ee90687050fae3ff45f0cce119a63e747f68c7a8e0b19943318cd08db32f445e48bb117c213f47d541a1a44e18d4938863d0ca21f1c0d091ff0f3e076e33286631861068631e86510f8a1cdc3e387870d6a0a8c3148625088e18d472c91cb038200dc2ba85730ce216ac34a82ff229e1aa41608ed9018a09740f481a1032603b436886d90e0a041c0ed8fed1c36333a938d22724ca49ac937d1b10c762f1a935c6650cc62f32854c7d12151499627184d9175101c627b80712487115c905523784d60852564c189248501c627b8071090a038c913863519ae198c5ea82a305621cd491b866e80e318a42238071244e336c66b8bd5246e0a8c33186350cde207c39a82af038215cc2da8ac880e313dc17a807108ae1fac09984850a2a134c07183db005a4814150872d1cb13fe634f83151ff20bac5e1c2770d251cb631d863d178501c627b920b0e5a0bd42239223244e01c465c52238c5a189417382e90312146405584271f7a3076338869280e3198c31a82ff031e1a3c18a851917aa10042119263229e18f49328171213e194460e87c70f8a1f4435a87b90e6e1d5c157854305820c940e780b71c42276c038472d89ee489c9358cb90cc61214071922324c61cb491d526d85ce3684317526b8c4a499c314922708c6050c65c866317aa18f432887c70d6a0a8c31a8e59213e0abc60e81c1006e15d42b986710b561a5417f914f24ca1aa40b880c524d302dc815c0ed20560672933c69f062a1a52932c63d1db2307484f52638c6a1854151923b213d32e66438cc7197213743329220a4c30d441ed525f85521544317521b89ee486a92ec4fd08123e2a913d2270bd217ac57f525b8862316a92cc43118cd2c7e58f85e90bd62c0258fcb1f0bda324a92bd2270bd2320292ac4f701ee127c243525381ee05b2928c62508e21972927c1c5055d493608e8f9ca49746ec2b952498bd62c5a923c5a50b4249162128fc8a487029c0c78ff8a483038c72c523f89c61364640523da37615d291dcbcb09ba2eaa91cc1b30399486e250921aa46f332426e8c8895a32c7c5f08ad1246b07148e552338c7a46c28f2c66523c948c63a88328a45f065c90a815297b318e431e8bd8a45b07042a5922b8b5615ca2fcc6490bf148a611482b4a44f32442f68b1ca3c313942718a52a39f1a6c8e74e0f85e2383c34f91e0a44b0d441ef5223890a038c71a52218c7646c271ace350c1e186472c521f81c6169e2d38652a43b138c26c8c7ea437) (ReplayFast.packedGroup 6 0x2b1a353c029005a11821a2c25d0266203a133cc350c6a01c466b86630d4e19bc39a8b1717aa0a8c1334125824a2e1403881251c62489c1a283f71702198c1b343f789c613845a9434580e204945bc866316c22d5c2738e31244e0d1212ec31504b90496038812505ea04cc56483f7163e236c46e8cb092931e7c3cc813309e20bd429184fb02d233e44e384d091bb138431a8ce1192a2f8c6628663054611243d6881f22763fd466f836106d2472c63581c10b6e15ca46dc3f719b51e4e20f83da87ef0494038922707ee236c270879291b7489c200879287ef049491383f71912139c3c948d786d23f8a3c9c13309e20bd471a875b81c6059a36cc4e108011a9e652852189ce3222200c4e318e9049603883c9024a38c4200852116ee17348ce8b668a4301c409286a716ca2d745be8e3108962e0c2908faa8d4f04940388e3100e20f242e6840106cf44645994345a33a2da2133c2af038a2b2a092c267068a0494669417b8546401a092c6a7089601c41e486350e0a2c7c3df878d0ef2479423580e301ca03a43ad817b024a2c041e68f8b1615049631a8705163e1efc3c6844b06c21e4c3d68ff505ea050c16686d9103e235c7ce83671f56047402d8501024a1b9446d8ad71049236e4ef88da91af323c2a585b724951b6622586d88f270a841518793249a2ec20bdc361089618d458f807107921c143d68ff50f7e1e340a182cd1916275c4e98b1912aa0d9c7d5811d02f61e4c09282a1055e2f2c372475b80e20f2431a8705163e1eb47fa8ad08d4f01c41e487050c6a2c7c3df878d194e32bc63b83cd19310d161a280710792495c3538663246646c431d8bc08d4f495c31a8bcd161a0a8c8548735055e0714562444f835e48da1a2c267089e112c332863500e20f241cb82f512921efc3d6923323ca1de43c68ff50f920d8423580e301ca03a41a286a7023a2b243c982a10ca6235c15746a788963e7432886531f1e48b45ec436f8a9615ca1a2c36105ea2b7c1a2811d15923e3c46b8652868b237446f908d068a0dbc3ad86a703863e3a4a4c66513391e4e17a8ad88a1313ec34a444f8cca01c41e48bd707ee113c28483cd0c6a19943df878d1f1648cc5d9450997ae18d45818bbb05461eb47fa91db055d113e0388c74801f031c00743f780e232921e4cc7d187d099e133840100e20f2406483f716ba2d445b28b7706da2e0a1fbc26700e20f2420085cd1c620fdc2278b2d01924462227c0c908021734718844f0a124464592450988960da41b181dd079a1de48a48b30889f100488c8b26889b09ac19e4235896e08d425e43f784ce01c41e480c90802173471890571f262ca21e4cb57169a2cbc5be8b6112922dba1b6c44b079a0d8e1b4843108d20fdc15ec76b0eed099e0a1826706c631f431a836d163e1c143cf87bf0cde1e643b687790e6a256462e8bd119a226fc4e18b1119060da4218913b08de3f8c15e852307ee113422780e902ea0f2428488db0f25256658f86350cde1cd43df878d0ef2050c64a844b0c6a0b3423591e501ca03a41b48367174625744ac8af518d23eac7ce8501024a1b9446dc6ad0386472a46bc1c124550db663e863513320db492b8be10f8e3e4c31a926b17361efc1b4877916e6184c8d8436d933219944ce844b0cca18d41668be123ca1efc33792330f8e0db41b483670ef21e3439a88db11ae2e7c56e846b1f3a3eac0728501024a1b947c78bcb83861ab24ccc99924ae31fc5d48b078cc648ca4ccc665133226762f38ce70c7a34aa4ccc66524662eba4a4c36906d718f466c436399b631bc61a8bca84cf01c46c18bd7187e2db431a87bf0eda3b1c5df8ca118a232bc4cc8b07133a31dc1518431079a25241fd836b06c618d43378735200e0abc0e182230c16031c84d82669d8f2f5c61f8b6d24662ef26c1cbd7187e2db431a8ca722322eda673cce70bda17a45724d2b889618d415186510f8e1ad43b987b9055e07742a0911299cf2eb42f58ade99b343140ee400f824a1b740074bcb98fa18d43df877924662eac5ce8bcb06d20772665cfe90ca12b665648fdd0aea2b5e33b816688032b5c2008ad8997301c45b14955991625546658f9d19b1326e2258f9c98f7005c016837c97c31dcc3cf86650c2e198c5f0846898df19943318cc6987f30fc27184d918d930fe63784dd193518568548735055e186430a909e986b492464385ed16292f8663f836918b12f5e65685eb16092ee6234877b0ef21cd43e78f8e96e7077423484e117952db6332866319392d6631e863917712d56151863d05812b263158551240926de142832492ab332c2258ca68fd7112489d46b989b63ffa204c6d305cd089626c840880e31ae41ba822500e21fac5bd422589ee08924a7c41f24c11ae690d86b8901f191418a92671b26109c28c809b15911fae0648b6b16b62dd45c08b4f079a10c492e44099fda13f4204479187ba1cb620f8421239d1ae627b92430d711c8e2e492008d7301c435c8b8500e2172406485cd0def489c90046b98b9a489c35c4235823a08d235cd20716fa1cb490045cd8cca198c5b945c98c7a18ec59545358c7a193a290c4fd16d914765b58b5b16ea203c5c045058a0a2a32283ca8d0b662d3a282c5af16fd12be31889b6880317b45ac40c989c613645aa407189ee01c4064822588ae1fac099851524c2)))) (q (q (q (ReplayFast.packedGroup 6 0x88478e4fff89c214aa561c13115853fe613582710bbd32e62a6857119723fa6023856e8f8706bc10c41b18c5606c43e14fdd830e407a7e8c1f71f893e7601490769f1f0d440174f6f818a041a7a8c27504353cee1ae83d89e6b126c2434f2f89ee482a796c2ff0e5f1cbc15744b18e821ee425882d49c6318d47184ecb84f20782763c9b722063fba65bc4f108be04c465b8e118f26134a65bc4f117a2133c1ed81311f8132865b28cb71941372e09684ce81e703cc17a8d83825e059a695c43107fd33e62f68238991f323c6d94cf7838a07c266cc1c51fdd33461ce8df6997315342f1906f0ae132be020903c991f323c6f24cab9b9e07b46f8484f8062213a653c27b03c1326627184310a55323e0f48dc0990713dc7c8802f01e612023f1c2ad0fc531f627a919498bb034c06a862e98b312a432e4c5181be18ba61fc4f702d92f865558c650b5e31aa5e8c4f109992f361a88b3d88420f62454c0ad00f622a2561c45f099d22ce31888b2950f2cf454381d316452afe17d854d0be6082c2ef8abf026613c467c868f05d52afe5f0854d0be6082c2ef85e308420f641ae83510ade16ac2ba8021005a2f4403383c505f6050c2df86030bfa2f3461f9035012a02bc03d82a104aa09fc8948ac30ce6135c27b8abf0b76314432d8c590382087463e8e891e6a3d447b2803519ed31665ea8acb18c233546448f2f19493146150835118b2070463e8c8318a22ebc5599013191931466478c5d18a22aac63281d31b95317655e8c5d1951323e5de8c511741320e5468b7f20262cca63ecc6f18fa2ebc5598c5d191931f62188ba118ca31745554c6f96b610c45a74c5d9f0e41541574c5997aa2b2c6308cd5191232941b481d31e7531461b48f74957f0a842d581c119a631440b180e316ca2e1415987310e661c2c3bc846b177e2afc7c38caa98a30b8428c87f0958716ac0e0867d02d205b434d811d01c648346698b8505661cc4395870b1ffa12f42288bc915863e1c6604be18be62f6617d8bd697a317cc17d8bd117af13d47584bd18be6153410585e30bbe10841ec83510aea192c2b785ab03820d7401083c505f62f4403d825504fe17f42de86530f8e1ad43b9878717ae30fc92a83c903822f643398be0987f0b9c345862e97c30a845f0816301c60acc8b98b6297c3047417084bb09f61fc25ecc169023a45125ebc6530f9a1c2c5e78ac71f0e33325e8c54d0be6082c2ef85e30842019c17d8bcd8c0602b418e8bcc86270c441894bcd82560baa5e5c2fb00f60a4c12a4bc3a18e354c5e0c45d07b52eee1388692974f112c26d8344974704cc2694b9f8c4a11fa5cdc44b20112e0e26d8bce96fb136c2738c7e96f309dc1754b778a1a431a38dc71b046d0d161a287d696e7191c35084a320392dbe35084a721cd2da65b484db09ba31da5b4cca109ce320a5b3c2f5063a04ac1744b65889647c25a8c31b17860b9a5a6c4f709012cc6318919c965301a40b64b1f95a23fb258cc51d16d5089e11387c4885318142144b118c7a4302586c4e716ad2c2e8f38f9c95ef45942364af5868a1caa56ec3691fc60af41ff4ad98d3638244df8518959313dc5644ad78546190c3d74ad1823a059a564c6610c4a2abe07b84a10901277e33286631619275e3328663199d274e13b8d92938f074c2c449bf8d36364c2138e08933b107c28c499989ee04cc8b149598942369a4a4c27b0e111f0e2b780470399049625488dc80e301c40928cb880e304945bd8125170201c40928adb09c218cc278813305ea1f0c3bc816701c6377c5b548dd8b76369a3e1c66323d1147631d909280e301c40928b7b079214745b145cd8a961f0a28ec6330b9a489c3eb8ffd0a391b6605582770db1203e21385188db31a7c8be43dd8c921a4a1b6c41f07b90d8e1b09188868b3ff425c426786d210c4130d01103b90496092826105ea0d12130c12505ea0984278813304ce21e48558da684cf01c4133812504c216ec36c843b244e18d41b1836d0cc619bc39a899d129210c45558ba10b8f48d4579436d9332324492c8d3286c701c4133812504c216ec36c85b5244e18d432d83630cc625243378735133a10c45d08c6518aa237462743638db210ec4cc8c9124b23492130c12504ce01c41e48261244e171c1b1866306d91e9e17f91a286db18d4337873506d90d8e6d38635193a30c458684a906c5171e6d389bf095218d491386650fae1e9c3df878d12b204742e386350cca1efc3c68fed0cde1cd440749598c6a19bc39a82f5159225641509007055e038c0e08ad70ae1270e020816a937f369c2548635244e19943cf8799195a4794648925906d2148c27e8c528b8f0f347ce84bb0c3613ec2e385f7239d203e57b8ba7246a2aba1b1cc7f17c231643a887990862148c27d91a305fe26dc5624261879216ec2da92270c6a0984331866f0e6a0d8c1b6cbcf161e0a8c407436386c630ac611836d18290d8e31a86630cde1cd44ce83cd138626fc582836315e5270e6548c6506c7112c1b149bf879a18d433187d70f4e1efc3c6866f0e6a150c80185c70bee473c6c984fb05fe12dc7d6861f043e0aba4cecaff175e48d4559426184c2266691386350cde1cd458e8acf246a2f7a4aec3692275256656492051fba005c016837d0ae52556445856e91bb150c3208e1091b70a848dd480fa49e) (ReplayFast.packedGroup 6 0x5140a58e4e86871364272882c835318dc32486510f8a1cdc3e7879d0f8e187426c8523017206a43458e0c84c718dc32486510f9e1e743e287370f8e18c41a482ff0d160e2c2918525017218740d486650f0e1d0431b862311ce233c2288f8b054a1c3c3dc83c50b8a07d42f288f8835319943be87370f0e1d0435a863100920a8c16082c30fda26a448e84511f163fb48288fef0e1e12440d48347081600dc13183428fdb015470f85851c79187647689b505461874160438b89b2138c4b3434986921a7c73b833c86931a7c34b86370c9219443e387730d6a1fb47e684d706920e2c48e88cf1096074c427438b8c463fbc0e0884f21a20e2a427c0531b9d1fb605280a30be618221a4c64b00a219443e386b5067600c41a48115093e11e42de890b109e21847f7438b9e9e3f8c7a9434980a60144071811120a23d1c7698f710576233a15fc69f0c920bc418a87f10d2e0c54178869f014a028c049833d1c52082c304417f856e273492b838b02fe18dc32486510f8e1dcc35a84fd0d3e13ec3118349136a1fb448e82bf0cce3fbc4c681c109c23f8c598836110ab179c2ba47ed8c9223dc31287ed218e13bc41b898d0b03039c42f43498c6e19443e687a50f8e123427e869f09f60d2427084e310aa13ec2c082bf12bd0d2601886370c9219443e687a50f8e1ad424684fd0d3e13ec311805500a60d2442a8581057e250c48886671fde2cc40e085e71ea615d42b883b51e7d160601886b50c4a16044a5898520a2127c0718375090521560188625014200748db88550276252c4c2885989ee03dc8fc48558d3e0c5434b85f70c9218dc3f684ef10aa3d4c2d7858c8fdb189424ace0f09990d263b98ddf01ce0d2424a47e78fce293c86387ec892b1894476880b09e2431c17c867d119e179c24a43498e8218941a481d324b90d2623186c110ba13c486384cf1096497408e82bb0a9105fe34f8649139a18dc31288e7054619443e387cd0f8a1ad43b987a50e6e1d744bf84e10062239c4d4817f09f621647a785af05820bfc34b85f70b1a1624208861b069211ac1c48fc71edd1d760188947093e1d7458984828ebb00c41ba89468b03245427e89188a930a9416a44958cce2cc2244c49f21b10e2e15b92570c6e19241c588e713520a8c42c8f4f0b5e455c162438b8d3e192427d82b7139a495c318863709fa140c24488f7136a0a8c4d2914f0f8a0bfc39b8697058a0e2c224858113190e2e45f877d00620294051849503521abc1a4838b0eba15242df8608917f01446744489a4ae0adc318863700a2122432887c50e6e1df424a88fd05460b142c18ce91621227e34f86250c320a9446782f1218e202c2728b310bce19f42778fa511c1212605280a30b9e1822244c9cd09fa192427d805500a6014422484891d9221242c08f529093015402880531d9223b430ec1d310b9160634f82bf8c4a029401084ef099a133c79c924c856f22d415b925709f61a7c31b86510f9a1f143d28737109249a444d8649117e18dc16282bf0c3a0bfc34b85f70b021622424c6370c9222fc44d84fb091a498c32887c50e6e1f343d2884905fe0c5444f8cef854e0b02424c69f0d2e17dc2c685818b5e212215bd257116a18dc02a805324d20adc79f88a5134a127c3e288af0efa112424842b7a4ae49a444d8649117e22d4318863700a619443e287370efa49bc2498cef1b9e1a243468dd31b86160415b86aea4df187c24582c4a4d3226c32488bf24c7074c424525d80aa014c6e352578c8a27b2928c4f71fe14936050801d12de19f417c8138a3f713848fd524b89d211ba915c49f2455492633382a50d5d45068a0864ca4870a9c18082c0a46f07040fa8250a4631f1c3b98fe2a14b0bcc8524e338bea38cc2ba522da15a082c8fe50ad8be642b2915c37521d948a61ba8824a32b1a7c8ca4ba389e22e8a557c4f7155d488e35288fa8c1b176c30643f985e60fe2039c0b300e543ee35090fa9c131a6c7044ac389e22b0a83bc5f520ed43b627790ec820b18d4082481f8cc6207a1e3c05f078d05e60b78178800b012c00245cd8c8e1732910d221226b19a41169135246148863cf87ad0ea23fd49148328a1bb18cc86e521d85260a44056520d89ba1eb28ddc69d09da46ea704c6450d2209f4704520b892e14e2903c6490c0e1a4a902ce2d0d2d47fe073905091af139c46b482b8d3a20aa8f8c04506f93fde7fb9050a3d31a4c13b8b5105d6037409d51e789361ac285bd0b70c99479618c8317015922b634e83170d2609c445651db893614e28ddc50d0a7546561789274a313065c2728524a2fb16cc567517399c217a464a516384b2095c148821aa29308ec19682ea9f9701ec7e551458bbe36342d4511980c6019c26950e78c4a189c07040c98192481a613c54f06e615ba60ccc191836139c613496b89b6139c4b550c189b647922cec59d0c5d427e17c8f18a137138c598509388ae116c80f40f389ee03cc01750778aa207242b85057805e04bc1a5501181ee126c29c8163098e12026f4c1f71bd1306626d84dd1831402607b88869d8f07147634f8f843e0c925fec4d924b92fae1b9845909092fa65f48bfd09ba2faa5f4c4d909c62fa27a5c5ed0bd6308278ec06300ca0bb2740c67502d939f60338f8e9ce339c47a58e8104463c82738ce71043e08a473e4e719ce2)) (q (ReplayFast.packedGroup 6 0x15ba360c6a10a7d09ce2a585b50ae106d60da827320690d5e20e835707290d261da87d4849b17c41a4404d809601341624107858a041c025824c8d7f13b428684ce8d6f09ec0f246b181ce13a489746ab89fa436a30ec6b71349171631a8b108b1b19c4839435f81c61ac20bec629099e134c1af8792820f0b04162817d020d161e20f83d88b071bd42c3452987ae1332284c2a709ca425c18086eb20860b52229c0471cf910d635084a30cb9101e80084b8879f13ec3d3832687172b3c1c3c5e91565083e107820300e101d61a3840b009e017c0bb86cf0d8e1d9c81f86bf079e419408f8074870b0194030824f108d06f610b8213037a17721a4c54d0bbd0cc627786aa856f12a43f0426383a616320ecc7730ec5075e79b82bb1ebd064e82891651bbd060e17f850883030dd42fa882482ff154c85641018c5a0ba201dc4e1225d00c60bf803103061e5c8cf88cb0692098c3cb86250c6e27340c0864913c2256c48182a3056e266c22484e1070a0e1c3fc862300a60124198918b032606641c587390efe101c0eb8493020200ea0ebc797120618dc05280a100a6490c49383f30a32373a01dc2a303b2075c2c1902f0c4223ac01d90de87e7189c31283f2880f189c31286650cce270449383f38266431c17a909c87170a8c02886b50ee6472c1588fe301c6044c08a838b0f3e199433389c1124e13c409982f521550e2e1b081c110a90cc622491770f361e843c0875709260c9c15d8d98856f1e5c4e6805300a2127c0d48a6f23163b0c2928f111a2a122c198879884c700c40c1879702fe256c31282b70062060c3cb88cb12060a8c0bf83490c6e01444cd844909221dfc35a826305610d2601881830f2e26c20c1c031030619144d841838c8a00c40bf864913c218941658182856f273402a849f0352462c78d41839206273427e89c109f6028c050805500a601440c18ecf1e620aec15b831f218e462c78a418380a60144246886f1d890606322893e806305fc01888a1030613ec4e686370c4618940c0893111a624ac6ac81c10ca21f1c3b982a31cb2038c1a4848912590d2627080e71fc6204c1b090c7120e199c42a8b308303273449984fd126100c60c189cd0c6e188c31288c50ca21f1c35a87730062199427e84d92362239c2f391cb0eba07044bf90d103b900c601888c50c6e192c0bf88ed05463964071861c806305fc01884ef09e2192c00e801101fa1872018c9cd0306231431b817f0c4a13ec267811d030205d40cc819700620a8c3608e588063273431284fb0c6e19443e386ed0e82114c35a80310c620124473850311b2202c1f990c70692233c470838b0cce0a942a48fef0606428c22480e501d21b240d187b90a8a1ab20c0c8fd03062734462818109ca138431b86510fa21d5c19387c70f0e00c427d86270c4a0c0420384350a52205c863890a8a53231431b8625069110d62e28820880f209c863891487e7192447b41818c6e273432887d10eae0ca43e7879d0a5602ec024832704be0604203862509f61f1c376874108a6133c08e8031086a14a441e909707e633ac8d845298c6e19443e88757064e13ec31290c711fa0c044914453a1321f9a15fc6270c4a133c33d82e8856f01540288ecd091a3d720c1c649139a18dc32887cf0f3a0afc8c489ab0f8a1df439b87c70d6a00c43258051056e229446c89530fde0a8c8e58e5901c611540c1852908a6118c25581148a531f443ab87cf0f3a066429486d181760ca20c1c19302060c1c0bc818288ab031422a849288a700dc02a8053009203b436887ed0922371c22991268fdb0e1c1c288f2856f273431b86510f9e1e7415f918913561f1c3b9817f0c4a1fb440282b710b222ba15bc64b056d1fb64e6863713560afc312817f0ca21f3c3ce918906920e2c360c0e30c96187602891aa8b8b0bfc180891105ea0ba408e81331fda26121c5c6510f8e1dcc6ef8e59054623821a4c051093e06a440581150546490215fc9ab139a05fc31b80511142234c49582a3057e24b424f8ffb1cb10afe32586510f8e1dcc15bc0511bbe098e07191aa835313dc85a417f82fe0adc92b89cd014a028434f81a90a321a3413182bf071618dc1a443db8cce198c48f43498ca21f3c3ce8093002202048bf852511fa0a8c72c834910790e2e260924c857f19e434f81a90d1a273492b82b70142029428c8263067a0afc2f98e76857f19e433b86270c4a029405180a10042007400f83db09a604e417385f50429098e17c869f09e219f434486370ca21f1c35a86270c4a098c2698ba3023a248c2f387410c62188c33390a30f3e07d427185e50bea25c40fb887c84c713c417c80a50126008400884c91b8a248c82880e302d635dc04141a98c6e495c4e682b70c9219443e387410d3e05fc31282bf0352098c2788bd1099e493408e88490d2e0bfc2a4892284c706a431280a1012600740088139099e135433b867b09de020431b86490ca21f1c3b9826311ce227c4058e9911c1098e151801d002203f434f80511ab239640e081130d820714131825904ae0cb438b869684c722040738800835318dc32887c70f0e024c008826305ee0be403f81a911ce23b4467880b0687047c7f641a98c6e19443e7879d06861494050801d203e1f143be82a31cb206a417f8349105a209c22884930576213a1a4c05300a2) (ReplayFast.packedGroup 6 0x18cc5d3490585f20cf2466c6731d0122ce05e823d223d225e165865b02292246260813a87c309ac1f046fd8a9a15d21c4c0c10711167610d86fd042916662cc859c90f71a2c2ecc5d90c5d213e34886230bb90e26138904a800b00141c4484ba262086a423c5530bb616821f0c23b05310b1e26282c707c121060c581089037433c2a4480385f601ec0b647f7936e440c92747e5890206a487947299c2a0e6471746dd8cc61b72393c7271d3507b617981ec8e0713c46e546dd8cca199c60046d79c8a3ada220c4411d720fac725444187e20f8c72443ab8dae1c0a1d4c03d01f90a6e02280fc83f310941ca400d8e520014006838883d738046e081eb1b6507be253865c83db3f540c382e6811f18bc16f85e280d7037409c404f809e023c0358db1011f013c0f781eb1b7d01ae0f68dac804b0e7c7bc4023875215ba00dc8910cca01ac31889d1004a006c8a9897b09ba265c4f3844b079a008c427881b1081008e44b899700ce01840118013011e232407e884100da1b72047c2f5228601c200dc06b003600944e888910cca12b4318809d01220184032829d049e07e40e087e512f6279c2f487ad1fea23247f78924803722cc2fa85ab011e0a6c412854b013e027404d801b01220eac4018dba853717d4030806505ee095412b829b0136008c084811885370bdc03191490ffd023e035886d0b5e2772012c441053624f442389d11122004c012889712ae0dd492a8841109e1fdc6bb832d039a023a3fbc9e712f60f3444b806700c201b4743429b853611062d585f5116621ec24f84408537212c07b80e300d60c844e888910cca18c404e809100ce018403287f7053623244bd89e7112e210426e83cd00da1eb473f8e791fea087c15a484b8b56212c459c957108f211c035484b893e211442590d2913318ec459489389c6198c5984891937a01ac4e8897b13ce17a4331916f132e139c59889ae909f225c68a884f12f51dbe7c9876f1f19213e033806100ca018c0368e791caa0f3408f89208d7b1af4427487b86ea43bc45e484b8cee11061ba809f0122009c2208825072a0ee2423c5b310d92116279849721a51fde721889315fd1f964b5898909ba258a035c9f1013e009c0358fc90b561eee2548da68dbb039c724440b85e23c721a3c6270c56167a177c06d07fd0b3e27287e484430bdc178800283f7114425c41778afe388a035c5ab1baa01ac89f817710e60c546ba4177a2b201aa093c6b5239502ce735884a80d701ac059812702ee07e603080650bea36ba0bbc013004a16ac0e6808f11322244423869b0c8a31642d8887a824f027404d8873063d02ce04e80250b5640d46e7408f80c2019403accf700ea350410f8d4680eb08841118db080d72744033806100ae019403185ab1c0a33cc3fb890513d2250417787bb22be24a416783011b16375c6a58e071bce35ec0fc81f703f602cc205834702ee032c03a808f205e0f3436e806b024d1eee4e8809d00ca018c17587bb0cf23832177c9d113d2198c4a08905013a019401280630b56278c0f08ced1b8624a417782eb1aea2334316862b0cf219ec17a8899223215c442285eb138a070426f91c89b870b3c180857f1b8533ce04e80250b561914679854b23d933ce6c989d1013e02743044ced99e615fc67642cf80ca018c6ed82cf1b1d3836812918c9c0b01840328d77000617d417b82549bab024400d809b013e02744018dcf8a9636ee32485a49b5f0bcc12a4d7f813a026c001831e8f77168c032806305de1eec8f94d7780ca018c6a24d7580ca018c82f4d4585e20baa68ac89713ce07dc4924cf79a8a36bc1148dd4925719242a9892a859f0b3c7024cef805a00ac15649318a9624c2675c6630bd213ac3cf4ce98c9248223fac2f30fea0952588c54d0056082c15590ad065e3f54210813707b127862fa837b1cdd271e10582f307f226d612b80bd010126a6272879e931b18f489c91ca8fdb02fc3f649718c7a42da4adc2a503ee0b5a4a9c5f30aa6177a4a5c641138d251e82a8cf69287154c2fe85de927f0c047c6832503ea46fa499c2fb06551bfe15286fe926306d42d443e186ba13141f0422f8bee08ba496c2071fa924ae2fe859e8f6b047c3da492384f21c2248fc5f50ae1247634d8d930b9a473a485c5fd239d241e213841f1f6523e632485fd0b4123de0e98cee809f3ccc6dd404b8096013c6bf48f382ee05bc6ba48d98cee19e40b448d3805a009400f801705ea102245fc4ef0cf922968e790951b25228631d84fd1fd5031606281712055227e27684f5027521f601f903c9093011423f483d88a245d2265c4cb05d9091e2f9820b05d60b9c31580dd048e178a393c87d107a2122145c7270515035606880d5099d220627b848490fb052c424486f8c12109c34a486184ee086a42ec64103a6490a42ac69f23ca1a52425c84b1c8d213e7268ea1028e3ab2425cea9028e3a72424ce69028a395a41ec1491dad200e40180ac905b14fc0608539083210fa40bc2f902d1204e8988212900b107c3a647efa2623e823f6c415087d0e361d4838c8fcf0254054843e8fc71a94279849b0a720454240818d050d1f5620a92608ebb13cc3ae47a7854e0b523cdcadb20a22baa3cbc18902711d9e0238373005d1d7624d853e8df3017402d8e548deb40cc37c46cf805a00ac3f146c78bea))) (q (q (ReplayFast.packedGroup 6 0x44a874d0db13d93b4686d81a11da2437e02881189da33b4489784e1094a2732768c9b1094a27346ef877b0e6a217c48141d783ae3b424b3c99f12ce139c87e50db856e0682869c5fd230d434610882ec938701144e149498be6082c86682eb0c5619f434290ac91cf18ec31e88e68b4b145419843478c56189c31685a512920d1a790c5dd0bc609dc4094f1584ea3c5278fcf1f0cb63c82864c5fd12393f9e06f8166893b16ec1ba849d0cba19c433990f09f0313dc2434f7f8c46189424e8fe68fbb1f741624eab8aa206b42b848f7860223dc8a68fa29cdb39b40a481471d5539b669d81451cd93dde0b18071203d0e6e8b8831e804b0e6c012400d9eee3dfc1cc8f80801338140738f1a800b003400480049cbb016402f8e5ca18718bc85dc4c5083e3cea85bc2f305cd42d61428b20a167017402c805f1cf142ae7c88484a15303c42415079a0f2146284ec69d240d4256317845f88be425284bc4f5174d425622e802ea11f2f8c6208301181d41e634e8692949b292c52b8a4d0db63a72832ca750bd2295223bc4771f69417e34e8538a0af1b7c14d8574a0ab24a421090ac93f3138c4fc4d87812a025c286831f0d2d35ce60a8a47032e3182479c8f31b0e05c46b950538be6156410485dea0970bcc1058fc29e9f3d3c52a84e51911412609b845f01c11fee03287fa80d7061c170806aa07f155c2ac80f09d4b3a94326503b862a40e617882e6947b13ac2738a3ca06703bc0b145d38c52174c26941418282058a7abc16302da13c47ee4e75852e3d5a0a0ce750281110e0608442a05f19dc338853ea0571a7c18a89048fab127c3ea41d99fc607641d0501585f629da808c209037d40066d885a89b7f36fc1934ff78b7a03327f5d1651ac510b6180842d10b93f5679c915110b93f2e0c4813c8d770c0435d8f389c8339047ca425fa2724142039c25f00e640e481d4fc78c6243227d6c4fb23113e962fe8fb29f4718e42d7864c9f3f16dc8c64f99995a17a463a4f7985f6291a4a5c5431295045e16581168e7b018412744178cf619d420b873c9ee317a45ad4af58056006407e414d823e039c0a64955a0ee2552011c3b100451e9e08f8af520a1101e20387a69edf2c8c50e80e717113d7e7f0829a927324e46b14f538cce12ba7a7c4e309d629b279cc3010f4d05367fb814c9e6f3cd45fa4f319e622e0279aca2f01ce2cfa799c575075a15c2798ca2d01ce2fca712ce250ddd380e66d8e0314ed1f6e12d87da9347268c2664f1ba2ca0aca78ac6271e2318b44254ed781b2210204fc055093e3f249228423013e005c31391711dae1a6276cc3cd17f9027e02a849f1f92027c0788423248a189c34c849f1f92108c1c892450c4e18b402a917112ca19cc242837b1daf02a4055809f0da60c7a078c0f101f200ba6f3c5531bcd1f5627787d4848f0bcc123483d89ba20f265bc029196d3b4e17c8fca8db3029c36c4ecf89d242ca764c4e5212d38f624f8e3c9d8b1a947034ec38d4a43e275cc4390a790a56060829491f3154c47c4eb7882a43a26d9c69d1b651be627790ba819b17c4066418580b21be20a0c18502813ab605f904c8963199c2584ea989e63cd2750c31b23d13a76319919c91d718cc475460b8cca182a74dc2f520ad3a6617b91628c2b18d430a4e818c6242a273ec633236539be27491a69cd7191c7cc4cb7802a32da734c4f5202130fe07b8c3e95af18d456b46d9862e1b62133c4e104cd07fe20981fe84bb0bc412e41358a2e04d272cc4f123a5278e26489e28e9f010c3a74891831203440ac88909caf188c3158d149c9f09e40f24e4d8f7e43043c68d97096d392e24f90d284c716c41314e4984fe2412723c64111ed391631c92009c87414c4d246e98c8e41147458fa323191156224863b09c219448fd87c70f8a1f3c3b9877d0f3a43f47f1849308aa148c01c817101d602e436a86e89c7b03e41bb848284c7190c1c182629c5313cc24c80cf850e033c2404227844e1932711c49b0351387e26f811f0689387627a853e95a3038c568495d89ce25723ead0ed0faa42ea70bc3010f4e051476c4e0789e6476a702c0e72495053607384e90299213e28b884f09a213340c386250d3117962f2884f8cee19cc42745e589a213343e986250c52499c34c91070bc937a628a860122e108e603684eb1f3e08e26f3c5fd1f6617942f98d8c8aab154c2aa821a9bb717b44d44dd780ba41226eacf9d0dbd373e10881be9b9719143304dc38c66430a6dfd01505811bf62f886fc9b77199c15387b8985f138c61743b7876e10ea2c9c5930d6d36ce32485110c0a1a426d8c24b1f911c3613c870c9b5f13a470b4dad8d4a25ba6cec6490d29366683c86949b2f0f8c1f487d89b1705a401e81669af7010c01f816a9a970bcc1058b11157e46b26a3c0d10275196601e86589a8300f40404d1584960e4267bd25b19012f365e685e28a1f143c3814cf39b2e36740f48d9899db0b8c2634ca78cce480262cc5f304160bcc12b4c018c6a3eb25d3c2fb02cd27a633d833a93c706244ce49dd994e177a4e2c6351bd11ca63948e1c937b0be41788138936f13a4073893908dd26be2f6806d09d647124c4c231211e0aba4b5c5f50ae9258e31186251fcd25067df9234927b17c4108888b019924a62f9820b0bc5249605f807e86570bd419549218cca) (ReplayFast.packedGroup 6 0x3e422b807f07ae03c436982110c5e0b9c345824c82eb19ac3318669170238d463440b7814a0b2c002c32d00fe0c7417f80fd0cd6183c3348d2718d63a0432887570e6a1f1c19283270ee60e941ed8d29000a12ac27691bb2372042468480b7091a348c789828f08ba133205bcb99169628fc2c08c4c800b34a40ba80b700fe0c7407e80a509de46e419886f90212441c7898d091a3a348c1df825b082200121edc32d05fe19ac3348e810eae0c9c07e80a50a1a35ca1dfcd290df212347898d22874b01fc33586190c2e3ca407182b108d603dc5a4432d814a30520bfc5fd02fd0b4e286910c857711ac807918885730b6c33e428d832e3442111c31b0c061a4a052c66518b601fc8ca82c918d6004405285170a2a01fc18a8d7705e21a7c33586691d021cd419e921d17422d3c2e38aaa83fb198c63341a1859246520b9c07f0be21d84066867d117e011c27884bf0956091c21d888506fa34c46998d0515ea0f9c6838b471886039c51d40a580fe03f405a807f062a1a7c8d186971b3a44848db910b05e21fc40f380a5023312ac69b8d2d1a3634bc685848d05762e6207ec66518b502d6933862509da1252052ce0f0df1028e2de80a18bfa2592049c50d20bd02062f9867c80ff199c5f24075a03214aa037c0111a9a431c103845e80ab154c2fe85df0ce22592029c6651f510146171813c806700cc11181a300de416c0fe4011874a004416481188093183c30b9140806311246e140218382356200fc4fb199500460088868803b1a9417c83408023068403a8051003a004400f84ef09e203f408a83bf00ea007c27784d707b613c402488e70ca21f1c3b9807f0062467c3398677139a00841b083b510ca3f8c45788e112be20841518ceb13b2263a024c9031196266c421880113610086473807f0ca21f1c3e7879d0092008445788e112be20846ac8ceb03821bf44c740218ca21f1c3b984491bbe00842344049874a014c29284fb0d2a0cb40518cf2804300e432887c50e6e1f1c35a8011012602041d2832100a623148e1880b246a209441b81d316aa05cc67a8d42803f0efc1d28075139a0c84010801f119622bc44d88b91f261f1c3e787730f3a358c45a851d09fa1aac0a28454804302940498055093e260c23e80b4803f0efc03a84d7139a014400f899b1382008439587331ffa1de43ce804901c625f408a90db03ba13f487f40499336112c26b846a80430e9400f83bf00620294050804920a200844934049803e0f6c1d2890313360ae43cc877f0e7201d4151924f1382112c3fc83bf0062135c33989cd0642029405080510092038c08a90db0a32190c27e86ab0d2a499c24984910a4602e41968927020610140e8828d1be10ae600f807512fa2704332899b077e467c26b89cd00a21dcc3c382b901c6045486d81dd1f1613f46cb42b98ee60efc4e68ddf1361007e1df80750ce6467c00f82b880431464933401f80620e94010801d003e13ec34a926708c2239c17f82ad0ca218bc3e3854105a619943a582a509610b4e4768985133e24642248dba857326e41d28075077e13e41ed80310cf619cc33b80a50142014c010801d003e199428c846111ce1a54933865105fe0cb415687c71c6e32ac3178741022215047ab82b90e960a9416992371d491d2e48888cf122a11242e243db80ea0efc4e683db074a0284028874b0226465424f80e31abd200622480e723a90f6e86f849f074a239c32887c70ee601447058113232a13c40718967115e356c48840a3838223f46ac88c480ff25fc45a91c3104d01d603a8375077e01d424f80a50126015405a4075874a1a7c4d58d5d07b6028c0498e77022201d433c807f228e0a6203ad19313da19f41d280a30142024c00e8011003e0bdc4de82f100e901fe33c83a501460284049801d0022007c19e89ed062a04e4768807580fe084c69e807510013b4633c91469cef0f6c705c051003a00448c04d619b3e37fc28f8dfa935726ac34f83a49abb0f6c028801d00223b421edc3a50d3e26ac1ed82f91aba04448a383a505f20ae40b64d5d874a0be405180931aba19f417f9185067926ae008801f135607326aec3a51c1636e419690f91bdd0f6e1d283bf0d3e0be44e680510702465408982ff01c6357c33e83a505f20d042f38e770be609241ed8169023a357485f88e09abf232c4cd89b10326249a6aecf930f8e1d0485f88af0a922442184c5f30bbd074615381d106120b024f6c0531aba357c0f48d6093570e944c9c2f7228d0efe1df88fc92ef13cc75843bf894a260c071897713da0efc3e386b510be23121dfc63d0c9a16ac1df497792ee1f1c7c989ec92ef12943b9898301c6264c4bb84e721fa26aa89fc44911d5259e6b18966a1af13bc86b5127895a0f6288fc5f512653e3e1808f8f1f1944660b38dd902c543e602981e91b9927663b081c1055e1cd43e88fa313b10e961d281a0a1df199490643bf80aa127c1df43a5a1de16ec1d250efa1de369c1d250f185f617d463e50ef823212a416550e98bd2207a86dc4a913610f7634e83dc9da303f408a461d8c3a13a47f143a5859604661d290e9023225fc4d287c70d6a014408980e3115e217c47041198342014424f8118874b436c76888cb074a27340d084a521bd0e961d28ed111690e9622484e1134a1f1c3b983a508d53b460288ed101c6)) (q (ReplayFast.packedGroup 6 0x2af2655c5b31595320e07891e6969700541bd8c830b56309c00d856f0c52188c5a549dd83ce2772642c01b0b56222c462856e98c70dd492a4ab99572318c27084e30b5e2ab255ccab9182e139c2d78c8499470dd424f8caa9573328c2d78ab899eb065c64c4ce988e218ba665d1c104a932ae2d58c27003615bc314855111c1320e00d85ab0aee15c41bd88c498e318ac0d8857098d3198c44c4c6389c2138c6384c5f81ce370a629c4e324013136276867c989300540414c4785f2494a622c2f909e204b4621cd8b0106205a0dec1bd0bc1305e27084e71561296626e8a58978301040b64b9d88ae18ba5cccceb21de2962424c84909012d2e3a784849693063c056480189b220025a3c4510f4d08e62f682388f4f137c3d34a49894a1a744dc88430a7d290e2748f5487a3142c266922307a20f548da4a418c0e18140564a3d8892039c78d846a933f0bcc916499b933e266c52045298a5228f46214a3f89b6112c57b905094770f5c2ee49ed8d4a24124ecc0e71b0917fe2ff8e67083a3eca2eac5d51f65273628b91a3030e0cc24e0c4dd188d26e6289853892bf0bd44af435f888e0d7a4b9c973097926c64378692935720dc240409389e6024a4cfc4df09d631124cdc4dd147526664cc84eb09ca311a4ccca4309c628ea4c7c041053d25f609588b887e335a419d43e7898e25f2061c0c311690f8e4c783f107ce0f8c74143f19ec60fc4743498f9d123da41f58f6492fb25f434a49859afe22d24c1c5130c121a5a4bfcfdd203e144c370497d8df23f7244dd01f102d1b162888513062e226a206c40d015a1b1447649678c6a3e9a4afc0f709ee1a7424d816d0a7e32bc7c045a589ee04cc4cc85a502e635f24aac6d30c5d228626c88a0929317f4365493d8412178a493ccef1b612466314862d2001245647d80ad017e3c62488c4f71cd2388c07b849b1f0214fc29c8041098e4462407c3150d3e499c40786929207189c81d48fd9b0204ec155926c90c33b0c476851310c102d628680b491db13d43fc4011802242aa3fdc0110ff5239e008909488bf004422f48e1802242a23a7c0110e9d03c600880f0919f00444aa48cb802224f2229c01108a50e260088388918b004485e485580222152452c01111491d9e00887668813004420448b98022487245ac01123c922be0088e9a81e70044079431380220c4a454c0111905226e00888a88da7004436945f9802217e2445c011111521a6008911090cb00446f5486180224212056c0110159210e0088f9a805f0044017483780223e42413c0111f2d208628683a490170a3c856480189fa390a3fcc69d0a7d1df628686bf178213423a5c0e703251cfe2f488988bab3c4c2d445c78bda426a294c4e909ce28ea258c7d309a112563f388fa892713b40494491a276184c9004411802219246d98854880b129c360434b8436218413a869285bb154c8a242bf80d2058a15dcfb11bcd04a63128f3b217604a215cc2f7068107f605f843e82e70bcc4a441198c561a3c2ef40fd841647f449440a580220bd4099899907ae0d2a043c37b19fe121203fc087110a00fc37e40339ff241b2002c1fd00661a6c00280fd014a01fc08c84fb0a1a17c472c8b4f182a313c6308a470cd6185c07382ba82330014627803300fe03f434d83a50cd6186430b8a47169e039c8b4403383fa00cc32485fd1b6a093405bcf13126100ce20280fd00fe02dc08c82b90d0600cc33d85bd02e50ae62a685f1000a0f6c6da4033816e104420285f100fe1a0c85c867d1fee004407e85150a2e274430180ad015e01fc17a81191a5a001421d8d331fc20a6c63d88851a0e341415c84c90e2e114c6878d1f1a32052401942b980fe0bd41978d3105ba0f9c6878149147504662f886870d1e36d412684bf057102de202800501fa01fc05b84910ce619ec34a86970fe2079c15f912122160462248c0fd00fe46e47fb89d10a9a17c40028c7b077e011c2de85708823101400284aa880b15342f8800501fa143434e84ed014202dc3708625099a0f6e2de888e877f004422f8529005d0e966a98e590baa35320bac2f521a903fe147862e800b05d407e845723ce4364250800501fe318c7c98b9c81ff00143078651002201fc05280fd22de05d486c84a1074a13bc5f58457090a0dec2a686d30c5e0b2c1f98c171492065c689400598aa00443e2877d01fa45bc22b84ef02ea12141bd807f17d61b4c1d286170c1e0014108802f2372412427d80fe800b004403f80a501fa45bc0ba90d909420e942778beb08ae12141bd854d0da618bc16585f10bbe001434482bf22160efc68443a582ea03f422b91e721b21284052807f0cd6198c6098c6918a6317c4d287cf0f3a0e941f98c49148a065c92c852a874b01fc008845709de12148b78beb06f6497c369802f0c5e04dc0be417581fa01fc0ba81fd0022191425084ef08ae11fc07c916f207e18bc1b986d2865b13bc24c8092851f004439f425b89de143434e91da82eb038c07e84ef08ae05d4196825b051e134a196c01101fa45bc0718175207e13bc22b807f0cf20cb426982dd0bc50cb6008807f01fa45bc05280e302ea03e422b83d701e21b4c67485bd019a0b2c23d8d26851f004407e916f01c605d481f807f08ae096c147862f05ca0cba147c0fd04b61be43448db484b7004407e916f207e) (ReplayFast.packedGroup 6 0x1f1c7cf85e7173e1e7a018cbbd14522ebc5ef8bc701ce17a43318030804748cc67289d701c6122200fc009142e007c01185991a3d008e7a7801f942e002400f82790a0a002450b801f0b32008c21589d70c62489c91987bf15ce28a45d78bdf179e1db40368ea6803f008c1fd8a170856002491383af0c721f5433189d7003e335a3eace45075d0fee0048023142e2e945c08663244e10ac3188b5b15b6286c583806d09f61efc3ea876d1a360fea5d2c023244e285c5b0c0090b560dd46a1836e942f168450b4a4d8db629342758b4b89be31b2583c6310fb22dea50bc023244e2e7c5a592270c621efc9198b06942b2d8450b84e714292d8627484eb16a5296652c8a5d09ce294a52cc4e909d631ca526c66b0db629645264b4b96c63a745b54b078ef22ccc5de8a2901ce43f45e349a3a40a0cf2413c9fd0b5e29ca2d1cb611531167e8e58bbc882310dc21c88b50822144c84e8842875f2dfc69183ae803f007c3ea43af99ba2c1c5ed438d8832106c1cd42798d3a13cc24b801b0b56417c28988430c0e481c13c83af0b4618a41c688bc8b3314343ea402380462d2c0044023801216ac83b85f5004634a428289910b32268c6f58d368b332e7c8d840238c92152c011859f068e3a2c413859897372e6c6894b9f8cc62f7c6568e4317012d862d78bda969717d46514b2598f217a46614b0d85462e4a2d0cdeb18ea13ac52f43af8b460ebc2d0838d173d062e0c6818b0d292ac63338663153d266e31c899a87ef0fdc5868b60944f289c5d584e7176d289e27184e1174927e651384e509d62eaa4fac9f9156213944fa4a279442138c5134a23a3c229aa4fbc49f21d927064e08ba509d6288a4e0c4e909ce28824d1c9f709d2343a4cdc63b0c7a2f12004c0090b591d7e002923280d713b40354465999609420dcc4e901ce477a0d6c54318cd01ae31189a28013002423285ab0a96247c0e0875f0a0d00260dc8009035a01aa0dcc46500d616ac004801b164a266c22b8f2f06f60dcc65b802f0c9206e41a7499ba47e270462b406b99a20024232854b164a266c3248db300d52c962328b250c7a2d2a668cb250c7a11944cc8b4b98be00149004b259742119623285b30b56152c48f8a990042141a232cb25001233440d6c54b09e6006c2d5849b08ca388c613918d1696189445481ad248d347e68f8a5509ba29a268fc4eb09be3202035c4f300d533462d992271532347c55989fd09d6446a655cbaf09d628a2232c49b01ee11947c0406b8a1a1df45ce806b0dc12ea617886a50c920c5412e80b524ce1a4c47ec18911f92c962d98a99159e347c6558ab30a0e18f41c3921094272ebc84d8bc6938b33446fd452989d6137c5d440098a9600242d585070a52152c48f81c10ebf35645d045298b56247c0e085b3092b356454c40098012313c00485b31579119e4bf812d0a1a3662232c679205e32bc78c40098a0e12540048c5f08ce2e845798465038a3562233c5ab000a119c5928d7f1425119e29489c4801312542d580090a0e16cc232c5ab0ebe135c27389910ca21f1c3e887410ee61d5c54c8d5924060704071846708ca463433c81671a26308c57f81331f1e2fba50fc07119ae30e45ea8b171ae6301a3afd12f01c61d7c4eb8f2911091d7e3af863d17be2b9c2f5849189221852442c6670cc6302a3afc6510f8e1dcc35a854b2402179c2b7918d06c207043af40099b2e00240e0836f231a179c6f588851ebe390c69d4495892a2d3c24a8af3174235640e28aaa938b001450f8491838212441b0836e892b141c6e184950382356471a8bdf0cc6271224acdc305f21a7c324801b0b560dbc8c683610bce430473b8db3132222b432887c70ee6379c2738baf1902480c28680e3092a24526f3cde7092139de2d5836f231a19dc17c864900e21b3c1be91f11781370e2d58dc29cd31b3c1be4d3b95ce28a469d8bae9b87370c6cbcb811666286c56d86631b2d370e00481c1231a179c6e140099ab238d40048e678cc62f7a6e1c36f06c237ac7218bdf1452198c6e14e438c7a48cc901866301ce29d262fcc670bd62bca50fc0050c6219bc39a8d59143e039c8ee8c5e938b0be46ac8bdf15ce271471bc4e7175d27162f590c1179e13c486e80e31e52059c5c9811d138938d61b48baf1ab22d6a004c0091ab2187c5ef8ae7145217ac705c4e918bd37c60ee8b74801335640048a289a7701b40738d3a9bd713a42738a54976b2ed426e8ba49bcf185c2344dc3a276437422480e71655365e2f58d7f89d2446a6b9c1f70edd35a6088833a9abf0dcc4544ce98aca33a26aec6670cc62ba24d1c6290a1a268c1694d5b85f6451a0fcc1f91f6e1a426a6c0bd1a8133fe126832f0c020f62521c50519fe16bc65f8ca9148629ca6a1c1c10c2934f655e8d378b5e32a2699c9a516d534c645c82f7067934be7b88b809a5b00fc021816c869f152c745834f248d34a669185af0715348e66e85e91919347e331917d000932ae6558c609a3b13d43528ff08a4317d44a244018a421004652452189c2148268dcb5b17020f345ba4d19906e320a689c1dd08d234462738c80955b13b48a349f7955a13ac4fb4d0f89ce27d2685c5af163533fe55c8cfe9a1317d44674d078056006481085f5190933fe55e8a8d238627f22d6c5ad155616bc63245ad8b6616b45664c17982e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24331801f019628547b885348197007c05d863d0b42045a00fc0bb0b32032c05d863d003e002432687c70d6a198c42f80e3029e489c8d881a309ce290c57f8f291ae62fba0d1cc75112613747948c9e829f192c31e864d0f8e1ad442f80e31421032e05d863d0196296c1c881178cc646c42f48f990d622952065c0bb0c7a002433180cb244e100432740cb817618f400f80090cc6032c1fb8f710c9d032e17d85f50c7a002432687d10eae1f1c3a0898d038224fc20081a28177002405d80cb0faa18f432687c70c62286c6758b5a81970e4405dc63d001219343e386b50cc6192c42f80e30176126c27987d5110e045c5f583df0196347c8d840cb8b820b2c7b540bb803e032c7a78009131a18f432687c70d6a217c01b87c50e6e0a8c02687d10eae1f3c3ce86ed0cc646c42f585e9164a2954644810323123f6c806819709f6140c27e83050a56320405d83310f96053a076c45116c1032e31e801f001219343e386b510be038c4c681c10546118c3e28737028613dc5f580cb03460eac076807105ea17d4719893311e20dec34043ab803e002423181430196068c3368663075601c45f7909b143d0eae31e80090c9a1f1c35a885f01c626340e084630286032c0d184f717d60a8c3e287370bea0bec71988f106f60eac5f4832b0d03073c079925f040e1a0446943ab8cda13dc5f58d0f02662fbc331909b180d068e31e80090c9a1f1c35a885f01c61e1c33191b10bd22c946448bef1e5232042288f8b0b821712076cbe709c62fda065c98d0c7a19343e386b510be00dc15187c50e6e1d046b983011e721dbc35482c30196068c0e383ab01d9284684b8971a21646aa183ca1b09be2dd2081c30702060b0a1afc3011e7205144b8411790be0d7c2e2401f803e002451a8117003e002431e864d0f921f1c3188cb915d2284422b8a3119d6137c60d4a31946243bc5194ae9997216ba508c6b523ce2ba40718ceb10be2842574d1e701c6217c5a04aa58a1a45e2383c6630e0d28d65a2863d0c9a1f1c35a8a390b0230aa08bc01f001218f43318a351972193a00fcd110faa002455281170c7a19343e38aed1822330c60c8f2915d230b427a863d0c62007c5a14c198cc630649004c1185f617d45eb4b438ee6198c22487b90a86304446b8c1e95db18f457641178c7a192c08b8aed8c9a038c3e386b510be2d12552c7d5168634a45768aa51ab11f563ea86758cea0bd44884d2985f61f546154aa5838a2a9208bc4f5094a045c885816702c619d429c853f031a376400a81088fab13d407b849b0fa9344e445896a9a2330e465c863d0cc648042718c229a1f115c7088330966f2c4c5c045af8c7a198c32741cf906e18b42d78207039e465c85b4ae985462cda54fd1cb00122a7c354923515d12a7e5408f8f153d2d562718bd48d5318f48e586a903d22d52685c2851611341e91a8b0499bb095c8cd825899a3198c2574ccb962a326457e4cc38bd62bc265cc5e918452cde1538b36993b17b427383691bcd31ce63990ef193932de2f48bae935301ec05647078bd626a22d7c837040e1c1a1c8cf710b5d0d661c8835908fd328e31a8cea93731a744dc49858c6a492225ac315130901be25a806e91ef18e447b42c7883e0b1a636c6a51c3931a6352875c80a3061c028440589ea10120bac4f102e903f617980fc98af16ec7bf447786a611da2e9c6770ba5311602d8e5c979b0b7c78a4bc58c6a48825e1c6671c3d2ede33190b097572f342ef4ba589c2193a0f7c6a103dd2e460538ea08dd316d437448cb80ca232a163c35d058d1f9684987e4938f17cc4e34b618c6a475a43fc66710fd2c1e2f88cb88813076c2044ae986022ba248cc62512312ae600486dd079212ba467cd39095d224e6158bbd195a2c146b98bf4910b221453384dd14a5221626f84eb18fd21168f08a2309d6321a40bc69f062a26c239fc4f5213e034440b44918cee18bc62e8fe68787199c3318b90803f1a746d986490a1a2f0c3be812d1b31006e04a8c448013006c5ef86630e7e2f5400485ab0b462ebc27185e9003e318c5de84911665006e44980090786152c00f873f003616ac42289d7110a01c483b85f5119e247c6838cb691270f0c2d585e7231a07046ac8d2e908b1cfc004801f18c6100488d43c38012007c631873f0786198c31e8d291572480239fc01f11262f7c0048bc7108a2ef4331873f175d211607b8844952319c433a82509487136c6884a1781ee1f8a449c01f0012318c32588930012129416585990236038c6724893803e0024252801b0d4a387444980e30822285a2ccc59916c5285e672850491270be425284f50fab059c3b6d10b022916be5c08b7b16d6224c5ad459997022dac7b88c6916b50fee6858a8287872b3c2d78cdc806322143cf40238c7a2a4200fc023003e00242d583c3006228541fd4489894a1222018c01f0046002401885ab0787125c1ba83c2806300c469e88270b46039c6724577990217a466740318b4200c2244c6a50a7d0d9e073866309d205ea13cc69f062a3672011c6311e9e008c5c086631ee20d9a011cf4f001209e42d5848906ea356401181c10bce15da244c5a300123d3c13c8181244e2d8213cc2791e9e0fee5c08f71166618f48de8b62829f04740a743af9fc6299213cca431e9e00c60048631132200c46ac86510382) (ReplayFast.packedGroup 6 0x16ac066800893071a7c05380a90632260a54fca4b164129c636c911c946b05b451a816694b31a742fe895301420f741028a5894d719242f985530142430c7d242ed84160bb2533ce090c11298e2f185dd0c0644721a8ccff06a20cba2ccc1e11d96166252cc513063d294e333866318191b2e36590290d251a662c386908427084c7d080a70156180c83c869894a3177c2f0855707b1293609e818703121a52525c5ed19291c0e28b870287a70f4c522c6010bb9213e4e3803d18b1179642785e4945b077463a430594b21b6c3e387c906091a2634485870bb920161ec8805145928ee4ec8065051e28ec0174a43823e12f202ac5530bfa19246c680550bbe1c3460e4a35808228c2176c2ed146a351a51bd0e3065d143e28780ac946b0b9c0c382ec94670e3c84585dc882f105c1c94a3182da020c04a901e804b04cc278845d07ae134a006c00d004a3dd41ce8f72936b26d41284a2d8c021a5a512c41f22e1288e8408442944318f45d24a1f9e9e193a509c06d19f11b5e2478e27073d110622086d71d69284656584311565282e4668f5706790e7e70a8e2f073e38e2212c42522e1268e45a89a2940b3c4c8908db4940706d42c9824c82ef05dc6e3857b1ba527ee78985911b69279e13b821293b3177c2f08067051d077e0ef9037067927166e690eb1b7105de2be8176889f08ec227489384963f046d845c39c56378c2e18e3e910b106429c47bd81821ef2422c9c51c011f2e6fb87cb1bf520ee6db9121239d1df6276877c906b16d441a47db886232523e5c3991be91dbe13886088d5336ac82c8da88d0313c48a343e788b60f9a182c3051696292a2fcc5f909d6137450245f99406137c57c45c5805604e2295c4571a1e0d44269446789be13745284445993211147ca401f803e2f7c233801f1c6e007c5de801f0a561f5465584668a5314a451084dd144916965c18bb48b3309ec3494011802238ca295c01f08ce2f5433686631425119e004801f0cc632dc2574325a4ca48ea0e7c009095d007e00f8b81054600240e7863d1b0a038c32687c908ce18c429583250b32296444388848b331f542cc8f2917da139c5f945998cda2df4639452b9842137427584e7186228dc8048c28839f073c91385a488cf119c00f81cf170218f4004864d0f8e1ad43e887570f8a1cdc3a08a9f0a550c9631e864d0f8e1ad48e587d10eae1d047c783248a572bbc91a8aa688cf007c0e78071108a007c0e78b810c7a002432687c90546361407187c70ed21ad48e581c100e2119c3e7879d0a5616642f6822b001230d47ed8a528b33179c58a8a0b0d62065c58185c51996317a295c01f039e2e0431e80090c9a1f241518d8501c61f1c3b486b500e2119c3e7879d0a6a166491a852b0bf2007c0e78b810c7a002432687c70d6a1f241518d8501c61da423385350f9e1e742cc923513f517e62c08aba8a5718f400f80090c9a1f1c35a8b81039e0a8c6c280e30f9e1e7403887c90ed2119c29a8599246a1994562801f17020a8c004863d039e3614071864d0f8e1ad48e587cf0f3a01c43e4876908ce14d42cc86650f9a1d9437684ef17d6343c08e852b19ae3f6c1148ec88a5714ac5294599962a282c4ef86b1160613bc57e8e4b0b31119e3188aef186e28dc35884e5185230847a590ef00da30c427790d71c960d846958c1287570194030915a864b18f432687d10eae1f1439b87c70e821ad44c682a31b0a00dc1808f8d064a1aa43ed436b89da3ac20e7c63d001219343e386b506d6007c5c083ab039e296423385811f3218f4004864d0f8e1ad45c0858110be18c446085351e622db4179869d1559119e00f836b14e9073e1d5863d08ce002432687c70d6a007c5c0885f01c60dac24d84f323ce121c1bd8a75001226340e0863d0c9a1f1c35a885f05461f1439b874113ce073c70b8c0a8757002400f8b810c7a19343e386b50bf21a041d585811f310eae2fc801f06d618f4004864d0f8e2e04340866d0cd217d44c681c10ee629741d58a628d0317d431e8467001219343e386b5003e2e0442f80e3131a07041b585c5192229d466b863d001219343e7879d032e326463345f986d6007c00485f914b22e7c29a45f9803e32442338009003e2e044c681c10c7a19343e386b510be038c2fa85c506d61f3c3ce87cd0eca1f2431890ef0a5613ac29a8cd70b33065c2cc45c5893e0dd42ba86290905166664c80048a57002441d8a6314d6288c5338b3109de115c86b866717d6392c1b0837b145a343c3698a45026e17e47c48a7086d7304400f84670c7a002432687c70d6a2cdc29585c5190e13841b586650cce166463f45c58a56119c00f84e70b8a19a41b5c5f50c7a002432687c70d6a2cdc3e887570ee61d0417d8b81131a070449f836b07562fe47948cb2875711241d58fe28b8b14ac27385a5803e192c5c09233059633c22cccf2917d914ae233801f195a17d431e80090c9a1f443ab87c70ed21d043e482fb01ee13dc6318b81131a0704719893f06c23244004852b164a335c60592591e522284667452b85f613dc31890ef0b32138c2954599980a1694663452ba4b22ca41ff4467803e30f2008c1cb00210dae225836b075717141b085410ae90e46032806104ad0c162f48b9883470a8c4ec414fa44e193a08bc66d1499032e34e84668177070449f401f8176)) (q (ReplayFast.packedGroup 6 0x2c142c08a0c82972af42c089fc814718f42f88c3501460bdc60c86fd0082008c50a8c130c7a19343e3877306c211bc5b140a38046304c32687c70ee62d3c5ad8adb193a2d8a011c02306ea30d405182f70bea25ac314854f0aa238f4602830a8147304c0a7802306ea1bf40a5863d0c9a1f1c05186b5244e09644fc849f21da17e44ef84ae866716dc1b7414ba44e18c432987c70d6a0ccc0a5836313f22b945008ca315bd0d8e56a8a0f0e0e2e02199ca7b152627cc3838a968617127c4704259a44e47dc6688b8082971ad4318814b13f22c545038ca315f5052e50c8b5719d62e02051c6b50c7a489c4fa8a8d10be193c07186650cc62752026c2ff1a19008e12c8baf04b2304c32987c7004617d461a82f70c9646841bd89b5036a053c051814b06c601343188f4f246623043318bef00823242026cc4b1826194c3e3863d0f8a1cdc3e687650e8217d417b864b23420dec4da8361074e10bc2198333052201342df80650bea46841bd83731f9a11e423a8e390b7a15743248955109501364bc82a3009a07d410e8c910bde082c5f781d10e1e0c2c3ac436384b2053c64442599826194c3e38741004617d461a82f70c9646841bd89b506c2028c0a5814f04b22f541bf836313310dfe0fa8cb717be28a45d0820b088a2e4c1528cf91c810966609864b004617d48d0836101460dfc12c84e306c61d7a12cc64b029e028c60986530f8e29b4651825886ff304c01185f50c9646841b0814f0bd209641b18aef18cd0d8e32987cd0eca10c41d34333938a11e47e6425995de335a051cb3314362d6c3258023029e10ec1998c130c7a19343e6876523ee052c61a837f1332192c2fa8c130c9a1f3c3ce87c70ed20bdc2188c2f04b213ec3258631095e33ac6928d3517020cd4051425984b2094403481b507fe0d8c027437f9ee22e045a7854d0dfa1d84501843106c216f41d0837f21a50cce0a78b7a82972a640118a8d199617d40a78c3519e20a4c1998ab318262b144fe863d0c9a1f3c3ce87c70d6a217c4cc814b19310cce609863d0c9a1f3c3ce87c70d6a217c5598387087627f45558acf1422326437e814b209a3a5c1998e8899e3304c31e864d151a053c0118ccb0bea30d417b825904a201a40fa8cf115662b164fe8c130c7a19343e387690d6a1f244fa863110be328c4cc90ef01c62844562836107fd33c63e386b5070e217c6788ab299f3051416b4cf18f9e1e743e3874113fa2aac5678c9907f205146188aa09997053c5654ca78c7a44e491a433388f20cca011c14f0876008c60986530f8e1ad41778ca713f2332c7a78af315fe10c467d84ae9997053c58b49f9838a48d44fc8614994f192c9138aef8ec227ee4fd85bc85df18c460986530f8e2bbc8fb8769133212bc3318b810dfa0d845bd8a1b15b62d6c21882ee95df19a45bd8a1b15b6376c5ad4ac58dfa275686b8ac48047304c0a78af9087627d461a864b0ca6008c3e7879d15962aac5598c2f142212bc65384fb1a6a2a8413c85bc829f304c4ea8375092e1bf445e90ed1322347c31489d712d6053a4eac4f3186a1a944c98c3513aa1ef463449d59826264424d8c350d4a13cc04287e301c633c4665864d15de1f1c4ea8ae699e3264454c8d6f1519333e6c28d6f054a2e4a665ca8d15de2b6a663c85f056244ac5de4cc396c6358c5ba4a2197022d8c5bd8b330cc6288208bc64b022d0ff65ad8b7507fa0af40ee4cc18f0e2dfc5ba8b6b1666346c2a1845118ff08d46dd8b3e87fb489c56d8d1b07f931ce5cf8c7f18e532e642385bc9967144c0564cab8cf60962020c9c70082316261bc7610dfa0ed461b4999800a26642574c878b7a01562f8854d00a930d600f8c1b986a1d845018846936f0aa460d446f88de077479b8a69136e2dd263fc5ed14aa1ac45ad4c7395b638145064c4d876a12aa61ecca9192e0e0c6274c358c9630d461bc2cb1bf930d600f86fd0ec2192c1da85bc9863428c16b82a7166530a65019010984316447d88db4983f081c4da4c1d936a350404b821a98371d845018dce8ae716f42b94c198d4a3132609c5ab0ec20022575c297191d16a62d48aea981b059c0b6803f14612f9e5f38ad2844f18ec1134385938a39c41c24bf997f218ba605cbb704a202f412b421384260862602c06513692fe60df883697ef17f41264bed93a22eda042c0850a7d2fa620d84190d2d2a164f18e0e93ff27fc55a806d150917562a985d497cf42d46204bdd8aa617f447c8595230d211e2a685f10c9217f442385d483db07b409d4bc98a5a04525dac4f10be62ed473d4bb78c0618040564bb5877e1a0c51d422f83ee44cc1178bb68823214c34f9223082210e421b89a3096a27b434b860305310f2691380090dba0f243274b9f98ea17b458245a98bda2fba02ac6490bfa01547d28fb10b512e66898834a92a71a7c18b920680ab17f40da895300a92e0e16b908d16fb07d45b6c3c5065d2d2e57385ed175d2ab632485f30bfa3e945568fcc93f717f44fd8a031c412d0e8a584112375008e31d8022968341d47454847849a36d42db81b5108d2cde2db89fa9653065c35d4b25832e36fa581cb03179218fc5ee4b038c82190c6604afd8be2078c5018eaa95f32a0c2f68ab295df27140da8e7095db1cdc7234ae98212045255dc11f1fa92ab625f917081871a7c061833c954f) (ReplayFast.packedGroup 6 0x11bc00f442f874e0e2c327425f84be1bf401180e10a9e0dd43258abf0ec215cc64341d788ae1bf417d85f513a21c0c0eb8c0b0499075e2a685f512662744104842f08f6075a2b9c25f01c2008c208c5f509ee3f3212fc64b0046038455f854f04be10443b0425f804603842a7854d0bea1bf45d5804d18262a3455f825e8a9f306c01180e108df13c48aa40e1804603841b1804d182618f491380711562193c1d3cacb09c62aca070c6fd0ec2192c0708c130c7a0e9c1b1864d0f921bf43b0804d0c9618c41658af91406305c42387ad0b7a0ed469343a7809a18f40118c1305f217c434f8e7b0c622be432687c9074d10ce27b837b06e622a4017847b1b0510be4f08d5e874f2b1c1d0d0ef15650d8e0118c1100460d8c00f8c130c7a19343e386b5009a2a345678b1305f21d0427a8167023a2a0c4ad83a715410d8e011864b0be21d8437e82590b7a13d41d983b50ff1068e2a689b68217052c5ba90ef16b50136026802302160d8c00f84f70346304c8aa863d0c9a1f2465380711aba489c3188b1722da2bfa1b1c0230faa013219acc2121a5042e325804d0ec21bf4070c37513f5013601183a1003e0d8c2fa81a30216304c31e864d0f8a1cdc68e87c70ee60bec15184331f9a1a7c217836112d618a431586230aa2152c1a58e9910e609440ae8161066a0a44070804d136110be2178ab888670bec219836112d618ac311854b062a1a7c8504433982618f432687c70f0e1dcc2198b9b195a329464f83cd233110ce5168c80885f3e640ee85768743192c011836302162afc3b083a1082330dc64343a19826042c01183630bea153437e8bab157e068c12fc63d0c9a1f1c3b9874103ea0d841d08c310e1e047417f825f0d3e038c1e4c2fb02c608f419e43a1980607745fa410b86c617d401184f102163f3400f43358bea1544462807d1d31075e27882fb174e23344018131025a01f45db90531769042e37e802306c61d845018c130c7a0bec340864d07421f1c35a84f10bea068c32583ad02162c4c5d3410b89e2313488589c5066a042c0eb43ad8ec2280c61b8cb887433044011436388220d8c1d083ad0c7a0f221b1c41100460e8400f81a31826329c27a82f9182618f41b1864c8823068c6098ca708220eb41d092270c7a304c6ae8b05174a2c5a208c0230742007c325801b85f2006c2868410875b008c1d0801f074e01c21b1c7c70ee61e1c58e8aff160a0d8c58743a79a3a0eb41d343a18c961d8450183a105962baa1d0c0230dfa0d840d18c1307420ff617c85f10d3e39ea1d0c63d0c9a329c3e38773160a077458741a396b618f40d183a107ee2e047b88b810cc6314c5bd43f78faa008a1d7cdf116c50e860d18c1307410eb642984f520562924456826b1205006e42986a505f2006c249850d00d646ec3de801d13da044418b909f122a32bc6d98572874f13d435282f9062a40ac4168d69213e22cc05e903b0532189c45643a197023dc4331863d16b62d8c273864e86c7326c5688d628347068c37e83750c962bba0d1c1a30c7a304c5b1864d0f8e1dcc1b183f70c961bf41b087611406008c23484470c2e0e8461b8abf0b7a3f8463d82ad17b90e861b183f718260dfe0a584ae86c7192c01185f117b20b2c3b08a0315d5068e01185f103462d8c177c69f24a1068e01184630be234741fb86fd06c218f4609864d0f8e1dcc7f18b6a82972b6c2f68b5a8147039c4808ded0c99008e0118c130b42028c5de8b331452039c4c8864d0f8e1ad43b98cc68147008c2d080a31826052c6568f990b5d052e31e80a31826052c32687c70d6a41942c08d2e829718f460981a316b6052c5a7864d0f8e1dcc46b8b6a8297068c0518b8105de18f401185a1186a304c318814b05ee17d460c8f9f1a362dd45bf844b0a8619343e3878718fd052e0d180a3170230d401185a105de052c31e8c130c6219343e3877306c62dfc2a18b6b1982112487e80b51b763cd21b1c33316860d841fe41a38046028c2d0814b1826068a0a5c14b14e90bbe051802318260bbc51081a38c7a068a177c63d0146304c53a8a6d0cc62e92162c5c90c9d052e60985ae8147052c60986fd004627045998bbd0ec2028c2db8bdb0c7228a40738361058a333c0208b4a858b3f1c73e9212829f039c57b8580829718f437e876101460eb41da85b706f20d8450185f1004630d4609864d0f8e1f1435a87410ee61cdc1778a5b06c60a8c0a5924f029e0bdc02089b5199e3cdc0fa90a3058a16041d742c58c7a32a452f8ca503a605141628c971e7e12348d2436396fe2a340e98dcc85df304c31e864d0f8e1d0435a87610dfa028c1d983790be227440118c3505de0a8c0a5924f029e0bdc0208945136a333c0fa8f370e1e14f417f85110a2622e48ae42ef80461684609863d0c9a1f1c3a08761014616dc37e8379140617c461a8b7f151a286c0e982ef05ee01044da8c19167e07d45ba811f18610bbe5ad8a1b00fe2b6c2f6806d19fa193a051c0a300460bbc51486b117790bbe0518b3284b336cc2fe86491f4a0b4c3a640a38c961d842de80230be230d40518259155a13e47e642598046028c52d8c130c7a19343e387730d6a1bf41b082ef029631cc6f38d068147192c3b085bd0dfa008c7f08c7b186a1a940518041055a29aa051c0a3182618f432687c70d6a008c0a59235029f))) (q (q (ReplayFast.packedGroup 6 0x197a020cabf00821bf20d0c2a303a61f7491a41778a9616d43239247204a02ac13d8fc9208900165a7832d17ca00140d08c14800b2e840bb8af3000a16ac2da8c65155606b60e98380800b2aac0bb8af30e96313c5d08635000a27e491a8c610e661cd462a84e10ef219bc2248469110a317a0bbc6450bea24cc5558177123a09cc8398607204a0d3a0bbc645126641dc34d859918ca1d2c6278ba106420a8c1968be5000a315441d8449127e05dc8e5847b0e56291c5b08abf035905de0e08761009e05dc4b9876e927f074c6e84933865a2f9434d85f52172135c179874b189e2e8415186350c8a16ac2da8c65155624cc2c08a471cf62afc6258c5b18ce112c87449338c82074c17987310e561e9439b82c105fe1a4c1ee85f71296319a3a5cba105460cb45f286450d3612846d38aab0b5616d463281d30c820e0457985f513ee0bcc52388bf172219844bb82ff164a3182330c2f307ba26c21c0d235050a251a196cba1065a31845a7864518aa24cc17f8301182a0b243308381189e1d2c5234933926616d45a7832d1556319449581d31c8e1ce439d86b50e821d4c66c8fef15e607042fa893f182a0b246e0493f98c20c9c49f81971ef124ce43c893305923052499cba1065a369c5558c61169e18d416686450d36255c1808ec718aa12845798c4f0892064c0738a470866312c62d84fd1f56319c06687610d9e3f844fa432d8c8a0cb45b78c14865b2e845a782cd0c8a2aac0f789f90b6a2bcc63290f110ba291c4998739065a1ad48ff8c4e93f32e845a78645246a071414281ef0e6216ac2da870b1f0e31924fbc69b223d0f7655f83dc93eb072c0e4802e93e716d448f497d8b2625f24f4c4f721b22d347c0845b1469085e038821693c337e46ff84b31b11153e179869f062a153c1ee48218d3a20824efc3750df9249e4938fc88ceb03dc33a8f188dcf025c37349d58b224482170c2e1221d1a9e35381b2938f3cfc0f48f249383092c0fc49b7a22a09bc82e4999958226166858c2c8bab17f42ea497d9b261c348e74973815641f21e5c3cb236925960e98a0892bf0f2c1ec495b873e1ca432b8d1492ab09bc6c94933948e31945d08be51576316a495ce4f0d6e364a492c41b11f5240e6db91210d21197e2da865e9203065c7ff48bd919a230445e48fb94ce473a470ce6d1dba39b472f8e9e91b311fc1b980f0919b17d42a881c90ae9230631489e1106d20b60d9882c915f13cc24d8d19106e0dcc23f48a9996211ec53b489b8be234722c1c5430b0513162628518910b0d8406646338c6618d45b1488187960f7a430c6710cf20d0207dc4f701f6270c440484f99b6138c64a484b807e2492423c67313d11f6e66d87db18d520b689889b48ff305147f645f98bf22cfa3eac06500c20952031c06300ca018446c82568e7b019439e475f89ea421a058c0b120d50efe2788ac3077d1b1628a860512c9153e2a7904a85bf1b1414882de8d8b214c76189ed092640ac36241d58ebe22ba052c4f70266029407d89c321ad015602a81d5203d1e6e4a181b511f11da60fa89428ebf0844204446788ce33242728a688eb32c5c2728a0c8e7f11445fd4707805604ea161c2a51619031606282c286f30de466e4681895a3ec2335c17f14b117e633382c48bcb27dc5ba43d58a2a0f542f242bb851e24ac47c8b43062a0aea2abc4f3241514ae277852a809319ac02443d38aae0f4a233c4d908cd0b1e31482c6893b315c24e440d89ea10322f7c0911a61171e26f89728b8b19b489a447b89d228f216fc85310c1046616f8118877f11ec1df45af8d3a361a2d0c5c5236915de304886f0842109c3128bd08ae7074c66a450f85f231b46b4909e87f3471c8b843dd8416091c3f8428f8bfa0f72097c5f307f23164769806100fa153c18990550c560a3c09790cc87a3214c27a83d10a1d07b610589c70082213c00a801921ae15cc31581ed219915ce494905507b1153e10580fd1a8a267c210897c8a7f33bc1e5447b80c6019c268446f85f239ea219c2fb0d0110be7cc84ae88231ad43cd43fd94222aaa1fbc69d0d22377447d43e78d3a257c48843c381ea2f021d6c8850a7d0de601e8c1c864b199c3318bf2860b11244c2425f8c621934182864e83af13dc62341d59892008a02ac4f505f2310a026cc5d20ad008e27a873f1135006e02a80230036007c208804d00aa008c1bc8c1303aa01c41e181d7064a12ba0ebc04d00aa008c0ea80710036304c12f845700e20f0c1bc84f71e5e194c257852b0f8e04743a081d7170e138c5c741d783ae138c5d6895b15bd075e5e9895b15c5068e31283e680ab008c00d84f7009a304c2f886fd06c20dd40ea81a3075a3f340eb80550ca61f343b28baf17aa2e845ed8f89178d0eb65a58baf17aa2e4c2718f5283471bf44e882f5034610ca12fcb2716462b545978b2b0cce171a0eac3f70037013401181d5003e0be400d8a2704be0de434f868124d6304c2574379996e2f7a12fc01b009a289c01181d51826489c03883c3095d006e01181d5003e13d4290804d003616940ea8e671826489c257401b8046075400f86a505f2192c340801a83ab304c02686fd06c2097c5de81d5179d0d8e1bc8371115d0cd62a6833484bf192c1d683fd0045038617a8bd6809b01341b1825f01c218f460989d7085d0386070802304be) (ReplayFast.packedGroup 6 0xb9c17582ab113d014e08f805282470c4c81c40a389d2028a090c1fd02d101561cd805501d718941e840399666074c54640319186231c318803116c602945ba86650896136c0c88b3f032a2d140ba8b7b1a661f1c3e787d10dda1dcc3c3879f0f3a1d5c1d78cc3045a08dc0cf8199007213fc25b84030a4500e6091812100721b2436a80ea833306643688ffe833f029401881951a661f1c3b983af06c22a9c0c88b45167e0c0c0cf8283151908de052817504b62dea116c11f2312065c764908d09fe14041938329060608b47a44175932206440ca8b45167e00c405286510f8e1d043b983af19860d84553817514360d7c599417582ea0294018899116ea19945b184db240217c45eb82fb029507463c48743170506560c88175032a074411ac69f0bfa254c050864905b907460ca803116c602945ba84db0cca14141bf41958d3e05d42f88191167e02945ba81951a3a286c5998a8d023e08d417f81d0846b064459f82a702ea00c45b180a516ea136c225840705aa13ec3a180a10e76391c5bf41d185ee1a7c0ca801b151a07040ba8b33051e0cf45bf850504fe074c0f890630ca5065601882f70d3e451c0ba80a516c62d6c00d84f903822a3469987c70f9a1f143b9870b0e6e0ebc1b08369154e033400285b716fe1a7c0c88b3f1666074c72381f105fe39220c8c19503222e040208a8d0392153417985f10c9605fc5bf89dd1666074c6e082cb062a1a7c1ee4195814a00c40ca8aa713220d8486283ae832b02940188b6316ea136c332837e832316fc00f85bf014a346c7b8803116c62dd426d844b0cca18c43eb8ffd0469029605281759702198c697800900622d8c5ad84e7095d02962f880a509da1a741b5850d01422dfc0ba894505e62a345a28b3f11ee2cca0bac0a50d3a1434050899100622d8c5ad84e7029605d459f86670a0a193a0bacadb029602940188b6316b6139c00d8821143647340368b6b0c3a3a741b48d05094a0012052c5f1003607040188b6316b6139c31888c9014a042c0a58adb032a0cbc7d281f5035e2dfc31c817508be2e8c50d806d135e08dc30b871d0f921dd4326819108d105d656d814b003607045ad8047008600fc553817512a2286c3e3806d0e350656464801b014a042c56d814b00622d8c5ad84e7032a011c021803f154e05d450d806d19c612ba0cac3d71192006c052810b15b6052c0188b6316b6139c32586d316d60654108903b151a2d1414b828516620b2c69041959192029400d81cd0217153449481c903962c441eb802e814b02942788b6b14362cfc333803116c62d6c27384490c76042c0a58a1f227606461b08aa6821718ec0188b630892199c5bd85f10b7e2d6c27386311186087454686510c3a48043e387c50f9e0d841b483ef0e821dcc39b879d000a3ffc29190fd104a06540c881450a062dfc59982a71b76074416b85471bad029659f866700622dec2f88b6316b6139c00d810b154e2dac31d80a50c9a1f3c3ce82651f9a23340e58b4511320fbc4808523143613ec1df4265967e199c5ad814b2135042e1b08b6b014b00c45b18b5b09ce2692018c031000a0dd42f28265151a042c018800503022dfc7d187c70c7202945ad8b7b09c618c43328b6b114246a41f2879e8063042c5bd8b5b0062099450d8a8d088a065c5a285f5058a2dd42778fcc858b042c5bd8b5b014a194c3e7879d147a30ba132c0a50062006c50d8b5b02162dec271814b15b647340368265169e10ec2188d03095d09961ba82650cca1792132c14b014a2d6c0858b7b09c60b12018c031014b2a9c1ba850680632d6c0858b7b09c600c40a585f916b6042c5bd84e30062052c27b82f500e217c433e8b330a6a19945ba8457218e1a1c052425b96322dd2018ca8d0bea00c45a28b33003e18f455f864d167e1f1c47b874116fe1da47c64031966618f45ad810b16f6138c318864d0f8e0be427b869f05de451c2f385f100e200c2085c10b04b62dd2085cb5b09ba1994279869d13222dac228810b1436006c32892010f8e179c0a58d2f0f0e3ac485c8264821713cc34e8991095a18c432887c91ab6042a132c265167e0f145214a3d89fa2daa51ac1d31b81241e2a5856f20ea1ba216ec54b0be22fdc16e89071b1a204c88e8f3312311c268408708946341cc13986e9008e389a516c5f31489250631a8940944f263457349a5a4622692430c50d05a609f437047098d3e0a6445a8bba83cb079432487088f831a7c3e043f18cf219c41f888609443058c27c4a199e863e0c2c28f7a942b3d142bf8f7c83570b8c7a840c7818e05140d58ff290172edc4054a0f88620012504d0f515e9281e256874c8ff740847ce84608cbb233483b85bb18f50d36323865c834b21a43fd9078820b39845c24053a3fe1cac7fe9043211a2df4851400f8546199431a81050cde1f5c8038053069a1cd47fe82af0972069401b800e81fb03f41238e0e93f717b431a87ac93f313643df878d163d255e0fa8b6d0979252e54c8a8d158e2af44fe8451029d251e51580e7177d161e2648586883310645a4493f946204fa009c013004e0df2499cd2d039924763948004910b41ec19e47dda15e3b3a002c7dd0b56001463580090ec207045d08d59169d1f760028c6b1742006c0e0898d169d1d2e838816a8cbf19bc8f1864e88f7355c828432d8c8e)) (q (ReplayFast.packedGroup 6 0x1d443c387b91f1615042e085dd159d102e0c6811484cf01cc1e58ad304ce485c563426781662b2c03983cb15a62a8420589fd158213f41d38ab30cce2a3431a8267000a10c43ec89f715f1102e54c80b31596047c5948dcb1551099e1e58ad3093a01ce546840b024a01ca0ecca8d13fa2af40738ac101662b2c6ef877b0e6a2a3442f8a9880e701cc55486a315822af4059800508020b2443c85ab156628441b481d907060cb45664073957a2b0422480b3159600142008a8d04ce2b1c03989fd1e522a84333869b156625742198af880e7065c07384931bbe1dec3ab86f30e6a0ca419390a700e60ad2133c0b3159600145608abd09fa099c55944959fd6217a249c4e519ea0da480b40b3951a02cc205cad31532008400d433f8d3e0cfa0fec9d103f9048e2058122892318ec8d4444586ea22f20c1c0a9030505ce3528172886b00744bf442589b61c4a20ac54b13e5018e17d8062881b266c581440780622e12170c18705c1100e34f89a287f319e424843f791fa3f2a1f7c55118510f7e40283de87d7188c34443a185f2282a1c6c3970dad0cd6352850e85bb0cd447c414f89d2053a0c1c0ab0719040e3218102802323340084173812a17ba059cac1151a129c00e8ac715320e8408e83eb157a13cc4dc8e2905ba129c279905f09f62a64321801d158e11446d382a30c6a033c4fe84df0cca1cac7fe86af241e0f142da84a710da13cc322818315421a8406789fd159a150c567849d065e05cc002890304220e0c457808501f202ca1f5ca99151a033c4fe858101ce3faa1d0c01d158e114454680cf13fa137c54c83a1157a252c2c0872b0e663ff437884bd1d9e0fac55943a188a2129c27989b920be38a427d84b90f123fd416ecffb10bd060e25380cf13fa007456384df15320fbc554811f06023ce43a18ff5151a47fc55e8ac109e6114420384fb20bd0486073844b023e1e9c0c1881a819f048427a869d07420b7455e8557092e144c06780f702250b7609083a105ba2b4c5468991003a2b1c332869d09ea136c8d885e7094a1d7c29c8af905f614ca1d0c00507ee2b4c4c883a1157a19443e38ac10ee6235c55943a187ee2b4c4c88631003a2b1c34e86510f8e1f2435a83f90bce0e821fccad3151a0cac1af8aa087ef048441542dd89461f82090c3ef0596191409085bb0869048627a83ef05960fdc16e86b515322a3442f90fb080a129c07185110eda04821fbc2dd0e821ad454c83ef05961a7455482fb05ea2a0c5468aa11222217c8c891cb1e723e340718acf038204740fa812502c628dc37e42dd87de0b2c56086450d3a1dfc0f790fb09f60b744888abd024a0fda16ec3ef059604941f782dd0c5a388c55e82cb21f613ec32281ef0efe2b041fbc005203616d456642dd85ea0fbc16590fb0a22144c27d84a7080a2a3400e8ac710da2b0422886450d3a2a6427a8b51149202b42068005156602fc07180f501ee137442f8abd02ca0b741b48e8c87df0f441edc2c910550f4656983cb80362a340e08494875f0da400243a5878a1fa4395439b82f62a62115c4e5045208ac917436f8b6a0dba1bfc2971eb10dae318865e86bf3fbc1a6c1c100350cfe17b831507b90c0e2f4916a846b17f432487c104690b7639987790e563ff403484b90e2604741f5833f02c50b4e91a9155164107f6085804081d7487c86b40d58bea095a05aceb30cb63af2050cde50cb637ca00ec0d5016a143434e80eb1b3a02846d98649003a13b43be81871b3246e442091aa81ab02d40758aa50c0e143434e8d9d092636cc324801d229613b406a81fd0df213440c380ad05a60b746a98d9885bb152c82b86df022217d400d8be71bc907f607591bb0a1a1a74050864903fa18b41e541fd81d6143434e80a11b3a124c324801d0d7e061c6cc8b7703f90b4e06091ba81d702d48dd8493094a1f9c075801d05a618944b886be85a713b4075801d0a1a1a7434a8861063e46e408491aa81d703ac16984ed0a1a0354249849b094a3d7c36f86fc85a703ac8dd830305a6106c16e4303a376124c28684ed0c4a13340fec1fd23690b76430860905a507f624d8af481d7124c8dd801d0a1a1a7427680eb0c4a0fcc26686bf082a055c33e85f1094a07f42d7843e83fb46ec276850d0c4a133420a869d0d16420c2bb40eb8d3a21842868695003a0fdc1d286e709da143416991bb08361a7488040b589da1434253905e80d7359400240558f96001200ec2dd0a1a02d434e84ed2376007402a83f90d2e0c6409c802903fa44141264055803a46ec02a80b50a1a1a7427680eb012a01ac05081fd0ef901ae8dd80eb08721434035801d09da02d404a84b1012e124c02a86090b9e129c24d83da81d7143402a869d09da440200ed1bb0a1a1a7400e89ed0dc21a5c13880c101d5007617c91bb0926015416e850d22961a7418c84b5062e2454060801c80ab0b7428680b50d3a13b40558099015246ec20a8be90836015425842dd8d3a13b44c9401d822200720f8c33d04fe07c216bcd9d0aee1a5a16ac2f701010b161ba8aa68127108c212402381263b0c6368513207a008a153ca1700e10a3e34f8ee4850716d41a642659ff2422212dc1b5204e094211bd1cf124a14da116c6a10c8a1f9c6cc41fd8b421f4a0cfc6951dae18ba0cccfe90ae106560738eae8323251c59a41758cf6) (ReplayFast.packedGroup 6 0x39543068d928113001c0468001133a1914622901f221e131c014862f0a32016402f805d1cf202ac21384230aaa02244ed408d8002016402f808d00ba39e4103820b188a06ac095800715b102360038abf244a486c20080cf12f1022674a81e11ce5001e00082fb09e2001c0998168800f0bec00384010d361edc73d400789e2000417d84570c8a1a6c4e680811732061485989e31b31000617d805b00be0174062869b0002001c2788e7b010209143db88c71de6100475b872d0a563bd46be8eef01c60fb42dc890e800f0004062805b00be27dc32e80070112090c37e87610b76438c6c840898cba001c2a685f500b6017419783511d6e3ec42b78eef1dea3bc42dd806f87320012003c69b0c8a016c02f805d0f220d2c77940018d36031403d807d05f6087404480070002023402b805b00be01740ab806f0f223bcc121823d1dc2105477d81e71dce07a40e38701051501be03d807d05f613c409a8e5900de091428a82eb063602b20abd0cd04160aac175831d101505564848a4f1145031634d80c4819f016c02f805d13ca26ec2f4860a818b05746ad400ba1e20c3420280cf018a10e425184f50d4214e4005815702aa057c26485f106d9057e02f80591aa1055e2518439001619e478c903d002a13d4350853903122ba2067c0c5094613d43508c7d019e14e40af81570312442408a415f89ea1a84251853905ea2dcc1d8815f207a00543d881148763276c02d805900ba39546228d8d0e2e394c73285850afa396c1d88e62819f13d436040c5818a231a063cf391139031625380cf18fa1edc06285bf18fa17c4063897909ba26ea062c4a7019e31f43db86a10a36050c044800100b6244487d84fb082e293c15287431fea1cec3c085c111c624bc4c0864306021aec062885e8b830a0c4ed8005203626b220bc91309ce243a067c6a105ea24442e080cf0506105a2e0c05b00be220c43b8a4f0e8a1e34846801d1111105e17a890d122e016c02c89db082e0e0c748815b1e15033e02d805d1f8a0714067430d861a0f6c4f745bf932a139c4bc45afa3d642322bbd08d0f0a3b3a186c9cf0aee16bc4f742bd857a0c322dcd0cf149d16be89e82c9095212842d788bb134225344c391951236293c3a1877511ae25a22d7d13d094212a416486a30b5e0b24351913d095212842d0878f0e8e293c8ca85b88b5f16843c48781116e229c2d788b08b7316843c487811226245c48685af89fa406c19689da8b43016c02f908d1f162602271c4e509c620722bbc9cf13de231c2bb87b709c625e22bbc69f08de20fc6e584e500b601642d081510aee1bba2d0c0e7132915de3ba8ff510be0ac430f846b11c5155e49a801d126d02ee05d91ca8aa303ec36943cb87962dea29aca57184a065c645452599aa074c5ea440988121c1c1754209805a17cc2ac82090a05143e33b89b50cee337410d80972099143601786d31259141e15784068a07177c59e85e2814b12bc30c80a489ff310466d90a714ed029615780a4873f0e7c00244db8876247225bc55d0c5d0c3e25b830e899b0c4c17444b9836a09b412844b788463edc2dc8fba81db199407644b58c7e190c54a44b185fe0bb201cc03916fd06de0f381b71c9e42da24bc5530b223ec42ee439f891e408c1cf41db83b61ffa249c005087610c47a0441f88763d0219cca351c9e09b419c42df803e1f8c0718a1718d2006c0e09161083e10e41ba90f50c4a1c2416f441f8036070400f8a1718d21ef416fd227003e002400e828f0ca61b743e386b5056a0c1c39142a780120dac5c0402385be0a9c01143cba0a2301a1d3c591061e473a1cdc27112a90e2e027800e870f0bec33b91ee85db0a8c3ef885e859f191c80e42678ff21aaa0ecc2fb0101031e09980c682a713d46ad410389462372063c52b21d902ce1e8913d00e500ee1e88dcb00e5003e01d8073151a003c0718a9919ca2b4c6e581d880e701cc1c5807315f2031c0598acb007627f45548197151a139400780e305e607f417682a115320ac47f2873304fe1bc48e8904a818f00ec5468aa901662b2c4fe8197001e038c55090510d6a1d441938301153101ce0598acb151a00ec4fe84e5001e038c039878b154101ce0598acb007627f400780e3151a13940398acf0cc60e6a039ca8d007627f400780e301662b2c554819709ca48540a980691c2604740398a8305e6082c8668c5905d60a840e08f2c80e700ec4fe806d156500ee039803b15422be41c38abf159d01ce54c8a8d001e038c42f87330ef23fd40598acb00762a8417a8ab30c6a43bc56381331582377c8058abc807700ec56980b3074e003c0718a8d054a199c565900715f227dc55e8193158100ee546800f01c602cc565803b01ee2af2007c00f00e60b3c1e58ac915a5003e56080b3159601cc13382cf1552107c56384d90cca2a3454c82a302860b3431a886b10ce190c22884fd018e003c3cf87390205107e17a84f71e09031e03982cf04ce179c19580c70d362b4a063ca8d01662b2c54c807304ce0b3423188010a3a35646728037018d0b3e1e882cf1b9601ca167c9fd01662b2c27280731552065c25090d9158e2b0427e82cf23460bfc19387550f3a1492167c07313fa2a340598acb15322aa425090d9158e2b0422886430cca065c151863508162b6428c82ff0d1e107c16783270bce)))) (q (q (q (ReplayFast.packedGroup 6 0x32c402f8c0f12720074669405f99623b0c91182f900be334c24a8be280bf04cc27a816909a212943f6405d9d8a398202dc2f701a9016603882170432025c70d402389ea0be435286250c5a22b44408023002e362c10a903b0345008e22d84f505f2008c239909f02ce24fc14f828e80af0c5417c869f0a9e082c3f8899f00f60bac0c48bb680672a9c2d38406804b01040e082af00170a84003c1fd1a95000600080071f2623fa003c7c70d6a231c47f8001069a472a000c30d127600040198894800300041868072800300040e288c680030a1401289ef0002016c02c805d04621c743908ff50de2426402f8ecf00ae0ad447a88e301c6002c443800680bf0094142805900ba08c439086f121321c647fe89ef0002016c02f8b7b0d42007445d80c5211a054404688b080af0a8c02c805d050a07144c440338002017c019808900ae031c4178833100e20a431a84fd1f1611443c4878f1fea1d1c5278811101a20748e58fab038207b441c40c793de015c0448033061a031c06789b3126a42640cb86ef0de23fd43aa88ef10be0c9c07182ff0942468c2058ad8819f0c3449d808913de273c26f805b00be42640cb86eb0de23ff43aa83cf0975031e02d805f00b222ec4518b7b116e065c22885c680af02240198001061a016c02f805900ae22ec451880716f622c422581970b8d015e02b808900660c340638987194a24bc2d087852131031e02d80591d9e031c37788ef1fea1602063c05b00be01642bb405781121004019800100b6017c41788230cca42343c48ff500ad031645d84df100d022604480330002347a044c9ef0d3600cc000805b00be1edc04484f3093242e482f84fb018a1e3c25d88bb123602342dc40c58f6e02244f7869b09e642e40198001061a016c379874702aa031452780c6818b016c02c8811011a0542044c05b00be022437786eb1fea3ff40628033000220bc45d898701ce217c47740898002022441f40c5a11a12f422889808113265402d805901110236071800681133b3c4634033806627bc000830d003a201c451808916f500ce01989ef00020c3402d8059011a033c34d80df0256242417980c5125e3b3c0738e248257023406f89ef011342640cb86f30de21e843aa832705fe022206fc9ef003a033c046805b00b2037c39986f11d9e329490c8d6d02a1037e00e885f0b02486465240cf803a23d44f7869b011a00cc27287b7019e13bc85c88d0819f023418688d511c6426407386ef0eea377c474408d806627bc0008811003a1a6c1798833018a023440640c5917e138c3db408d8002007441989ef0066204431a805f00b2208c200881d10520234254881911ae0da421882bc811b000440e89ef0d360a0c3fe805f00ba276c0db900303a620e41058f2a806700cc0124057901a472c41481c10eea112456b8fe30a820d844b5403393de015c019801d16f648642dc403380ae016c02c801d16f600cc652405780ae016c02c90990a121bac8218a4f113902267d691a280af12b44f78001061a016c02c8557102a13944518a4f0e8a1bc47678151243224ba019c7dd149d0096000883e80171a844e7400789e61d7424d8ea923ce3ab47d785391b023112000c9ef061a002c01289bb000e1a6c000805b00be199402b84d90f6e0cac0468635011221d446f803311c50236332805b00be21c445588b10bda16ba044c0070d36000402b84d90f6e0cac3328089110625842f6894110ad022631a869b00ae1364332805b00be42343c4878d1fea1efc44a92350bda214202bc05b00be223447a8b7b12da13743db832b194a42343c48ff5246a218a019c5ed231d00960038133000201c401282f500ae191434d8e7b0ba61edc20084570aa22e72003c00100b60174322869b000e022401991cf011a3bdc76a818500b6017475b8ef50a3e273a046c5db0d9500ce04480070002191404680c51b26037c02e805b1dda06142e785d70066033c76a40df8a7e1e4a067cee9064624ea062c0890002001c04680c50d1e063c39686450a3213c40be82c70c5e017402d8ef919de1c347718e6b13b60d5c2c28ef0818b001c0008089011a1a3c163805d00b63be40c280c50bbe19e43db840101f61b9c04140c580b601742a9855913b60d5c77885851d963b8a046c72d0d36191436585db1b26063c26287ee8113001c4f191a31c12061c18f40078d3600040038089011a056c0ae81870cfa1edc2009093155d02360448001000e1a6c322805b00be017477986cb1f421fbc13a8017011a473c0de87b70802020c22b8fd2811b017c02d805d1de600040448fa10376363477389491e023c344ed869b0c8a016c02f89c10cb63c242bf8f0e81130004003869b0c8a016c02f805d1b2602247798f071b1a1b2c4f385d11b423b9c0d780331dc23b6c77d81e906462132044d1a30002001c34d815b02ba131c33e87b7155e1002003c69b0c8a017c02c805d1cf2311436580072346364c26385d11b423c82003c69b0c8a016402f805d1cf21b2c6228fa10fde06ec6768e931216270421e8e8f052e39442468e7f130a216a000c05f00b201740008007011a02240628e79188a468c8e78e091fba0b8401480df10f6086a062c72d0112001c00080c5030a19148d182e112bd031604680070c1a473c044c08d000e000402d805900ba02240c4818f188a) (ReplayFast.packedGroup 6 0x54419e86951bd2145c45c4263814621cc2fa864b22aa09dc145810f0222194c3e3801b03821ad42a681cb0392117c131868b0bba28ec26190e685171a7c21982f706ca0c64153868b07aa0a2a153c2f70d3e37a4145c8b90681052e0a58fef0b5109de04682718c96006c0e086530f8e1ad4062c0c50061012600d81c10cf6023434f846f026a00740a886931362025c13b827108ca0122046c69f05e20c544b781510d261a544d884c116f1012604686670cc60c9479880488147028c00d426d940616f432485d481471a7c136846f051607042d580a30062194c3e386b5239628a2051c28b0b5604d40e086530f8e1ad401880a30b3d0a2e71c826d04eb002460981c1154e0d8434f846f026a1e6c28288271b5e34f2046c08d0c96101c6ac8ce684db007409a84010bce17c400d80090ad2233a046c401011a061631886110c6e18ec31e85c9054e2e2c0c28ae084c718bc1508506826b006c277915523ea070422b8135247109166c781471a9d08de31f8304846328542be857b1e7908be59a81d3151d0876325840d0c9a1f1439b87c70d6a3fbc10e88a1197e2a6c8028b8a843b2e3454e900517fd061e10d84fd030d086e65f8b391512391c59542198bea1534588820b065e34244474217a46a440c83042158cca3f3a0f8c6450d36473c11b8d9903e22fb20eac2f503a907c605f904a83df010c91c41ed8bce140c91341eb8396006a0f4c36b0c1e186482041e39fc231ec1564001800240b2083c001020d078600086cc838f000435641bd96f61bfc60341a58a2206920ddc4df20863ff408f8957214506de3c184b8836307147e841ad9182236424041ab85c605020d1c2f103620b9a0d0c32d0ce209ca0c8c6450a2614dc32d81ee830f2cb45b88a8b1c8e2cea0abc389114902ee5638bcf017630cc164883502ae333205dc187193e2dd45e782a3158e03f405d84a7199232d477580e714d2064458781a10fee333418090c900e2300a0d0c5b10359064664f8cc9196a03f41cb85f5190228c467b836911ae33343bb83830eca0e8a05dcb75179e1a6c3228da7050616ac666892b158e19040e98381161e064433d80bb180606845348b9101ce12c433041a181fa0e5c8788cc90926320205dc5f510ba1ce439d86b50e821d4c05d41918bea356c85c8a691806039c18082ec830f2f3c34d80fd072e12841418ac7199a24ac0e98cb510760e0c79f40fd81fa334c0928004830b17ac152822e82bb0c5434f815302b903f600d81c116ea35645e74057862a015c07e417d8b6e0aea0afcfef131a2e320aec2f1113627b427a844f11a624ca0abc92b14690556254913c814302846f7414f85ea31f209cc53f07b104ae0f5800e81db0c642f9829313a222d45db83090bc2188c51240cf923e344c2de4089827626f403440818b7a15ac1dd405d8c6a19243228cdf0c6e188c3138625001e2f8c66281d3054601741658a351c9e06d4136878303ca1adc0f190b706122a4405380ab0d2e00a4016908f181e33843cb8109072a0b0477e8f4d0a863b347ae873909160b4202ec64514ee2f8c151864919be003c0e9863701120bfc18a868d05820bb4607873900ba398435a8cdb05a613bc040408985ee1a7c322864919be2f8c00781d3198a188c0348cd308a245542fa812b19b6022406781c119c2472c2a180ed0e5504ae53b84f3020a32c442f814f0e620d84385856f0aea16ac09541378c8a1a7c53b800f17c62c840e29235067a3254398827f0e3e284a095c1c103e1033e32280fd14ee303c040c6450a3602040e0808881033fbc3958ffd19a60d0c66240698d3e007406781510256020403482d501fa13bc32284070c8a32c453b864501ce04dc65e91d9079504de3228cc501a3039c0c98ddf172a3b7c3bd4069819e02040a8864522e6055c277806917622d7452b8c9306ce31da034c645080e188c32280cf02a202040ab867709de1a7c0aa8be90a2a1a5c210836501a20cf408880690aea1b0c0ae40698c4619243228069003a033c0a8808102ae13bc34f81550c4a145434b842109aa0d9406884ab015204ac1a48139026e342209cce3122e6294c09c8029002a143c0e08fbf018d034631281550a2a1a7c34b842109aa442c0ab84ef0cee033c040862301a10576082844081a30454068905682b71ca41dd800482ab033c32480690d3e055419e4157a2aa033a0aac69f05220a4c30480ad0a2e1a5a040c64900d21a7c312890509e21c0c14880811172145416b4151819e006c0e08645080e1a7c8aa843309de05445148e6f177905463228d59080d033e067801b038204d63228407003a35645a58baf16aa1852052c7c70d6a029206fc66901ab12bc5a5898d0295033e322869f019e0f4406a85f701be1a5a095c6450d3e189426b840114de19f461f8f2f131e241206fc5f11b6a12fc33e40d58c92191466f869f080e2f8c6628b210546071491a87310f4a098c00285f1245639ec45440cf8c92191431b8cdf170a2c841e88be3198a33840e992350342198c2a187310e561e945b08449091632c42c5922b0b622f82063d1cb03220ad2062c2c30a0d0236004864e81131914324862322aa17d42ba891f0b7a0dd427c40699aee21ca02fca17080e3b0c91182f909ea1a94658805f01c63c642528cc5000a19f4034842b0bce32542738adc80bf)) (q (ReplayFast.packedGroup 6 0x1f5406280c90112012446081690c5e04e46778ed7065e03c412181150186127c21d40df811202e600481c102690206325869f00060bdc1a081cb0392070406285f504b61f5418c831705fe0324044915500920c8488f80ff1ea2037c12a8bcb02c202b404981510172043c04083c1071a001205cc143022a002432987c50e6e1f1c3c3864b133612ac1cb80fd01723a940948b7a81731f1439b87c70f0e301c39f899b001204a410e8ea517f6200428e84fd017205bc113819b0dea445a07fc69f0006447c17b81cb0392070406285f504b61f5418c82ff019202248aa84d70092153416e8169116a01ec5e580c303ea10ac21d81bd072e03f40b982ad01fe32141d0844711420874071899b22822d7a0b9d033221e31420b4c60107a61a6451641518c0a3882062c0030d3e0bdc19e80c90d3e1a54052800322aa012428c8151108e062408880c508f2006c3618a20818b006c55386530f8e1ad406241518006032434f8695014a022402485190136063408a81510d9e006c2b28c5d13e9054606480490d3e000c34a80a50a32063408a809b0d2602242fa88cd02a21dbc4128927088624720a8c00305260324044854d003607ac62e83e1005e14fc19740c981922a9c00d81c10c6e02240b440c98006006c064829307c2455426b804906c205441cb837106ea03f467f86650012194c3e3877303ba10ba0a8c0030c92006c2b591550c9616b471c84790955032600182f70d3e032419e41358296194a094cb810436061c41e845516a50326001862301921a2c18480090ca61f1c35a801b018b070404480c48193000c34f86230c92006c0e0863701120bdc2fa80490c9607d436c903102a217741e280c90b5609b41cb80fd025204744f1869705fe014488f81bd0c9a12443e387c50d6a1e1c39b908d04363fbc5f841298092192c34f80030112188c324801b0db240c42fa80c904da0e5c07e856b0b560bdc0a885dd06ae0f1412181f5038218dc094890505fe0d040b18111037a0eec248842b0c9a08743e28737043504a6024864b0d3e000c04486230c92006c36c90310bea0324136856b0b560bdc0a885dd06ae07d40e0915509f2127c1dd833d08560bfc0de821d0061032600185f50112188c324801b00921b6481882f702a2177412181c922aa1b1c7d78453019240cc27c847912c60e7a064c0030bea022434f86230c92006c02486d920620bdc0a885dd23061b1c1ef82ff0392114c1b083c503ea070431b811d00a2447c7f0839701fa06f428e8cbf0ca21ae43e28bb3156e2bb45f8408980060224313903b003608ec147408980060c5434f82f70092499c4078fd31d82062417583e10035008e3588b8880070224024869f0036032400185f10a9a298c094853f0366084c67f40038192000c0c1801b011201240b984f3030a0be45eb8d2d004606cc09a4185a44e012406486dd0012006c0e0869f0346061432741a3860e356429441738192060c00d808900921a9c0b982f909ea24ca0b9d227132205ca0c1c0490192006c538902119fe1b740c18467244e073a0c1c04900360324538902119fe3e748b082f901121a7c0c18629118a07bc01f8f57110a3dda0c1c0490192006c044869f030649440aecf9d02b9060e02480c900363e7417c80890cee303449980f70d4d057635387fb0d6504d617784f7106e15b42b1848518ba1aca064c69f0112006c064813500e2088c18a9267009224147e98298826b006c06480890d3e0c5434992671aee0bc4024864b07ee371412e8fdf0c5a0aac2f8823512de13e43b380cd20420c2c2de40c981121a7c18a869324ce0bc4024815d0a260fdc6e2825d1fbe0aac2f887b302122f246d640898d3e189c00d813501920bc418a8dc50346221400a8088819304d406486370c461894024800303fa005c00c81af1906060a0fec01b0c4601240fe85f1204241bc28141fd826a032431b8049244e05cc24d82de82e71b740b9413580360324324804905f2226c27a8bd702ba34b44c18135207a0a7c911868d13d907b67528a2e835f006c024869f223a1f0c0d789e7062e17c405141a3a0de40ea0c1ccff0dba33fc0f681738012097a0b4c64d02971f1c35a80c58c960312064c14b01910546345869f0679052e0a586270d3e0bc418a8dc500363e7444280888297052c064c01b01920124538902119fd052e0a5801b03821a7c06485f124a2100431380490c9637145428b0704da03561cb80fd0cca03520a5c01b019217c431180490b562a9c0cc906f06a1032631b80c902a21bda064c0090092052c00d80e30382169c06441518092275a0a5c62500921a7c26b8401003612142b6925108cd04d60b489a702d9037e18b818320622f2c45a40a58d2a109c34940a387d61a5a046cdb312a60c5413c8d7702e632ca024c01d0c9604d405184ab0036052c18a808d0bea45540fe826304ea0122046c01b038204d400e8401014a02342d580df03d200c2052c135003a006c0e084010bce17c400480a50ca5023609a801d0c96028c255814b062a006c7ce82630346232c046414b82a2006c0e08135003a192c20082750ca61f1c35a814b095e18642834275803616ac553856d04e9054600d8135003a192c05184ab0bea098c0a885ab04e9098e34f86490d8a254c41285b7204a2d020a8c69f05ee17d4439827704c6) (ReplayFast.packedGroup 6 0x10746da403b803600cc2b5864b000a126c001803b05963db2019c01b0382192c0878ea901c600ca087c43b0006192c002801f0596043c066403b8b6600ea087c7cb02172cdc50240fda46a003a05dc28515fd01ce05d810b19a601cc5e7801b16ea07044c685b301f9042e0018cd281ff0b2c73a40ed805a084467f40e185e60f7206ac37302ed031e2bc83388187053c03840b998de2dea05bc0bd066901462a182368017002c068402385e62d44330400b8c96000c05b805100160b2c00d8afd1b82070405c8a871ab2008c50e40b9816e006c0e080311ab20a942d190ca8017030c12685f113a201440058003003602e40f5810b05e613e433e86850812025483384648187082c06140b7804203442fe8bf71b6a02dc2f885b70f35028e15490d080a3034402880a313a20bd400d90211f3a031c27881331fbe35ec01740c780160144051864b003607040688021018e280c2d5840105ba03542de40c78be2153417a80cd0ec206646388b071f3a41bc4ec84cb0c021d32051cabf01a1014602880210016028c061c01b01730704325800b0802031c20340a381a227442a684f105f610cc0f5801b03920efc4738683055a09346da89e318ba1d2a028c00b01a2100405180510036082481a81c105ba02e40a586530ca22a9c282861306c22ee205cc64b17ea2d646de840680a30344051802100a2304c553911d0d9e33fa028c6530fa21d5c3e387410006192c0288c2b018602e2028c6530fa21d5c3e387410d6a000c070803100a2057a070c7c70ee6077406883610dfa00842a6815c814703440108603014609341068212814702ac2f980e08017002c051869d09ea076406840e1840a2942051c0d1003a0084051854d02ba006a051c0d1001617c40704081884a483c64b400b80620204005801b0382031a040c01d022d002e040800b00610206040801b03822634018408181a217cc010854d009a000c325869d059619ac00d89d1003a16ac553882704320d4452682430e4d002e00180d10cd6006c0e0800b0e6a1f445ed864b1f460f42005cfef056a0abc0058f6e80431914010840680a32c3c6018bcf1f1e30ca010c05100421a7400e808102a6006c0e08d590b4a028a064cb4b03d1020602880210192020400e86490c6e189c36d801b0382031c00d81c1000e39bc6ac88271d4a2872063cd5901472d2c30a40518c8a008400e8b69019217c4650864901021a7431180510b7a03343b0819906c20d440e0906f02a6031c472873280a303242f88021003a014437e876106e20ed41d983eb0a6d0146010801d072e03f432280c90be2189c0518bd700a21a2c076800705d2375409b897081db008406486450102303c2f88bd70c8a014c53b4051804203242f88bd703821a7400e824d1b6a07d4076869705fe01440e086450c92337c31b810f01fe1cac06340ff8e6e410c38780fe821f191406480810c4e001c6e28dd514ee0b2c14b8be7032903fe5519005172903b61e28021019217c45eb80810c8a13ec21287891fea031a051c5f10d3a0074076824d0482069c81080a281db19ec4e886031491037e7f981fa81930324068c003003d0326010801d0c8a192466f870519c2150c3228021003a101c3248cdf19422f8c5b0872b01922c8491a8ad281931914203869d02a60172062c3830b05020632280811961030e5de8b051f1e2fd205cc407131a2ef202bc4f503b1008602b80210103020431b86510f8e1ad400d81c10b3d020632284068043015c01880810892006c0108bc68103100402b80c50c6e19443e3877308d20d843588081003e188c2f8801b01862a9c0e080b914523a941f98b92818b020400f86450c6e188c31386650896006c20381c10ca21f1c35a8fef0be2030c8d88b93000e2d2a061c6b50ee611a488991ca8173015c040801f019a19243228fd701f901a6311862700d1015e3228057080d01a6852868b2159015e3228cb10c8a192466f84011c6218dc3138cdb001e2f8c66282a3089202e4166805719c2198c2a187af0f721e8c31087a90e721de439a900508d648d417f8e611f720b9c1f981f519a60c0c64a40578c8a33145f189f1001e192466f862715fa28d416583151b8a0bc402b8069023a334c5908fed1fb248d205cc64517c60a8c3248cdf001e074c6628cdb0c6e188c60780d1032629dc07180b90be22bf451a82cb0d3e11bc66984fd018607047f7872b1fea3ff439b81d11f16401408e83c505fe0cbc1e48a628187192457e85f10c8a188c2b885750b7a0ed41b883eb1e8d02e63338449054633848b98808811319941a24049880e303c3da8a768013337c3ed843b0b7a08c450c40038006006c0e4869f05ee012400481df05ba006c04480b880130024044801b038216b409a40898006020400d81cb0d3e054c17b8049062a35dc02b80c28013000c040801b03961a7c0a982f700920224004831501870234760898305260f8420440098112002413840898112000c040817d13a20cfc024915500360704279869f02a60bdc4cd8eb9094a14f48e08437116a0cf41f0835119fe2a9c0158af5027e1af40f68030811327442a680030102006c17b85f50d3e144428985331172030c19e82430d1e0c22040c0c50102000c149801b07c203b406f40818036000c8aa8049010213e406f854d0d3e000c17b81c90bea))) (q (q (ReplayFast.packedGroup 6 0xc4ff4185800639820c1c003149505f600187da82ef000c54f417380062f9a0b7c003211d05a60018e0282bf000c80a415d80062d920abc0031f71054600189f0829f000c4f5414b8006331209fc003188104ee0018c768273000c5d8413780062c02094c0031929045e0018c8a821f000c52b4109800629da081c00319c103c60018cda81db000c60740eb80062e5206dc003156903460018a2a8197000c53040c9800632c203bc077053d031600191728063000c5f1401f80062c8200dcac300e5002e22b80728007007c0018c630015000e00f80d10006274400d84450015006e01880d10006032c00582c506ea03243e386b5004a00c400d81c1019603243e386b51fde1f3c3ce8787001603ac03982b5018a2fec1338c068193266c32640038062003c06d81c50016000c162837501d6263468f80c881b7032c00d81c107f6289a06bcb1b050a30ea06ac285172d034e317905512523cec17989290416132a065c01f01a217c4914800a818b00c41af8a2e818717cc128826504ad02ce86b8072813b11bc0394091866201ca042c4a3227901e627a85208097127c67a8004807f00fc5e2922e807f19b42e290a70dde1bc47fa8755056a08ac19440279e5201ca00ec44b09c23932000c4a70c8a1a8489e87e11b4e00fc00e802b06a60d54025800109ea13cc297829b033e225a000cda7007e012c1d9801d005a009c00086a113720eb40ab843f012e40d4094404b803a00ac3f0913d007e064408484051b4e1a843ae829b112d007609b87e100960074202819101b5007601f8da70c8a0274289801d02120a1c06c84b6803b021404e803f1b4e01e4025913d0c8a045400e91f107ce0bf42b38532803b007423b841b23e210fc048925f01e1027601f804b1b4e1f8489e86450d421b841168e07063a3f848f88109112d0216042804b80f2012a042d1cf0a26364c01f83610002369c2d587e1227a01e400e86450d4200140a5892b010a10142158caf040203542ae8567018605cc06586cb02c6038c7388117138a29f47c28a7e810b01e401f8d93239e144c0428da7227a191435080b3239e14bc04e40b38aba159c026867d022a0bf416c82870c5d02768e78513026e036a042c03f029624ac6c980011b4e44f403c86450d4213cc1f3855d0ace0dec14b867d010a0bf416c82db070a2fe2045cadb01ce2c1201fc079007e012e35082cf000202cc495913d052e271201fc01d00e6022c89e80791b4e00fc6c98295000a37bc4cc84510002164c4e285f7137e16ac33286a105061bf425a8609013a012c53c8a7b150229fc31a82a30189022e01f87e10402000435080b3138a0a0c495404b9bde00046d387e1227a191402580bf029e417c0698db9043e3782025cdef1b7208a46aa403f9b4e1f840c88537080a056c09f89d50056043c57440019b4e15ac000813702b5000601f80791b4e040c89e82970ad21a841418f9d003a19146f7800112ee14cc63e86e10fce04ec6ea90271a7e3734059804b050a28e2025c965140100066d38079227a0a5c081856b20421a84141808b1bde00fc2b48f9d22c20074322867b20be144c288810907b210fc04b912d1b9a012c7de86091c7604543a78fb50a3619d409d80008097369c03c87e10abe15a489e801d14c603b43d98896807f369c03c856b02061a84141803f107640f40ad4001a24a09a402588f301ae04e40f080010f2a17ec1224139881e104c70c40d79b3636940ff8da280f301e406b91cf0a5e1a842fa90b90206129c2888d93227a1b9c21f407981ae01e4253801d0c8a1a8420d81510a5e0a0c08185f5228e42e4120815d02720cba0aec41b210618220a8c4a70d42035c3f086450dc2080489e828302061f9c0f840d781ae129c09b413f8d420c3a09bc6a10506040c41d40d780f2129c6d380c18ad6056a03cc4a700f2035c05e80c1013202546d388ed0d8240bc33d82570b7640bc06d883b208e04fa06dc0050d8213cc3948fe11ebe2ba206bc0790736129c89e829c81a7007428981a480f3129c03c824f036a04a203cc4a71b4e1f8489e81370cee19ec128873d029e064403c81510a2214da03cc4a7227a1f8439e81371b4e053c0c8867709e619ec12884f502960074322809700f2034c0ae8d9302be035c084802901b2036c2ec859c82bf1cf409b84f509e6129c0a5913d0fc2369c0a7807901a604520aec15f0229034e3f08da70c8a0ea4069815c82bf1f846d386451dae05762dd800502ca256a0a8c0ad10d2274a0a7c4f50c8a02fc32c852f0dc2473c38a889682971a84141413f96e600146d98da7003a19143948591092e163c2cb8d9312322f343174137894e1a840a9873d003a191482f85130a2204fc350813705e62e4209fc0ad017e1b0209bcda7227a25f409441358cee32aa094c9c5001d045e2088762821f473c288883b074e165c8238919141103568e785111b26063c00e86450be236d412688690dce04644af409f8bea152c2da841520e6066406a8e270dd100ee00e807280670b2c5f3837e803f002c001c003007610ec00d80330ad60dcc3258005003e045c04f8135021e04a209ac01f0c9610ec00d856b0aca15b40028a330251027e325856b06e633a404f81298596211208bc01f007610ec00d80330ad60dcc2b2856d000a123c519810f0bfe411a087cfc90b36) (ReplayFast.packedGroup 6 0x1240f589770d02449c5038c270b7a01dc7e1904f00cd01de8948067893e056a030c54d0185012633b80c50a9a017c010824d0c0618045fb832f02a205dc33981cb009203b406980e102621b4c08c831d0b7a08240568eb9043901260bb81c10042031419783c5080e017c26b867b0ce619dc166804903f61a5437389b708c901267f7872b1ffa0b34010806109f61a5417f804880c3109425d811f0195017e26b867703da13dc001805f00ca101c06280ed00c209341978601078a281c37e81c11fde0574834406180ca05dc062820503ea19dc00180ed080e13dc02f81ed00ce0bfc09480c900c207041218fef1f8a1cac08e8ffd02c6109407183e9147d018627b80210ce61a4c2fe8677000607b433d87610dfa0d8451f80e300c2050408983490229018627b80210ce6029427a80610316313408a406789ee07b438787431fea1dd47f781c101921bf41b081dc80cb13dc06484f509ee07b40948e3100be03c4332801c80bf13d40f680f109fa052a01bc3af218100ae10d862e80371a9419e8a17066a01dc11b400380e60bd45eb8071000604cc0f680a30cfa00ac01b80671b16006a01bc1ed02660bd402f820d0d0e0402015c1f104120832001c07302ee19940418e3105ea2f5c200802b000600dc337873501ba01cc03883c50c56178c0f38065004218b404782a9054206341658c711b8216f40cf8363247900de03982f517ae01c41e2862b0bc60a3c03982f517ae01c417282ab01ba03aa001c0f3051e01cc17a8bd700e22d9c78e802b078a020c33284011c6219bc39a80fb05d20bfc6da868f176e02bc01880f10006140400f814f027e0324203812910be472c600803701ca070c14083c681f70bd45eb80f105ea020c7188bd7080219943df878d023a3fb40a540f380e60a5c5b382f5010600845eb869f062a01ec93340eb98e222cc2de816301ea0844032888b0e4a1bf2015c2f517ae020c20086651c6200aa00dc1d5005e1a1c00d40dd80e60bd45eb80711286083c0d380ff1c1a23e205fc073003d020e039801f00e605dc01882f517ae01cc0388083080e18d407882151fea03f2041c2f511e213dc099800b041a028c07d820901e501ee052835a80c301844d4407380e62afc081812905ea17d45eb8117080e031417a8bd7017d01ce2038abf0206031417a813303da451c03981fd03fe1a1c341867f1aea0bac17481f5040618b4150862b015a083403d83c5235e253c0b5893112d6038c0c681c10566150c4c5407383da04cc17a805f003601cc033862906ba020a05fc3cd0cc6259c11440838bea14344fa89c30ae9017e09981ed042500ae7d38228801b03742fa80790056017c827800d08720bdc3528533010602fc3139266817f0bdc78e812303c208ec3fa4083805617d417b8533017e003202fc00d005610e42fa80dd05ee1a941c889930a5e100c3b083b30df900ae00685f505ee45544bb80210a7a144c02f803b09f6101c03c802b0105037600684370a2214f2006c18d0b7a088400640cf93ea033a05fc6a512ee008443986910d2a09f418c88430a7900362fa82f700f200ac352803b12ee008400680dd0d2a499c3488319027a02fc2109183224d03762fa82f712ee00842039155007601e4015851301ba017e19f805f102d037627d8082801b17d417b89770042455483b80790d4a013457a862b0a9a0374296852f112207e40068dc50aca0de206ec5f500f20bdc4bb8021009a15342a0803b0cca101c71890770056499c075837903820acc395815d081a1aba05fcebb1d7e12cc751409780421a4a042c1bb0e55020e08480ed168e052a02fc2f10d4a0c442268174805708bc01583db020900ae071802b00f21a9427a82f9213e14ec05f8ec30462020c43e801700be021432d87bd03be0e2a02fc05f00570004071909f04021a9405e8905012e08d429884f505f2059c0c48079045e3474244803b00420a3c3478219098e204c01580dd07f2161c44d822c8403038c27a82f902ce08bc1228249023a347403c85e710a6226c100422d845a0902100c4fb049e080449080c8849f040c1898407003e03b40d8800e849308d42988404848b08bc11bc0790d4a0be419e8299046e3472120c1030ab6170a11bc021115908d684f8c6d09ea0be40b3818900f240f400a8ae884630d0433e80bd04920fc2117c0e30fc508b6110854b0319029e34d91a3137e26c4053835a84573ff4114c0f11f16052a113c3750875088e00581eb09010886110800e822f136426e8116800b0e7400242218b62001210fc3830009087625684f8843712b4230413d895a04f210cc4ad203d01ce267807284271344039420d89a601ca096c12d00e508261eb80728403142c03941ff8a2e01ca0fec51500e507ee25f8072826704cc03941f188ba01ca0f6c4f100e507ae277807283d313b403941e185e213320d9c1c9036506be3209004811b02340d741db8442076a0e7c66513f106f632d890683670fbc3b041af9752069e2fe86490f8103fe2db843b02fa05cc07f41a5825213ac08441a3832e085a006c3b9001a0012075c2a5054603aa098c9d1043100fe09880728067065c01f4003800600ca0cfc003045d012600180488013000c004405d8006017202fc00300bd066e00184fe832b000c29a41918006213a082c003020906360018cde830f)) (q (ReplayFast.packedGroup 6 0x241418b81e5223e44dc04c90470ada2fac2f885610ace00bc02c81bf068e1824004402b804a13dc00d869f001a000c1668d5b09ee03dc17c8167023a146c4f4849f010d00960128451001a13f400184070c6a00445e18108804b07ac01291550035009600f80030cce069400884070c6a00943d68ff519b2061a012c4070c6a000c0d2800d0cce00443d68ff5004a04dc66c80da804b06943f9876b0a361e2c07182230166127c1b0817d07fd006e006851b0006199c0088129080e064431a82a510621eb43eb81c10eea006c064814b1fc60d841d786fd0666040c028818c8037006c006851b080e000c0c880110cce0a9480380e30c6a088c01284fb093e05f43ec40258036003428d8407000606440088667059a18d43eb9043012204740b785488037003428d8407000606440088667054a401c07186350fae3ff4094814b04520d0c1e681090206019403f815f039d00360a5812901e200ec26e84070c6a000c33380111f7e003400f840700063364007400d81e21a740a980f10076114409484dd0006101c31a80110212047c3c58105093613cc82f84fb0111001e01086cf1fc2078c0154003800e03b4094800f0062000c0068011080e006c3328663007601fc081401b803e18d40e282390091000e8ca831503b60a3c178869f0006019c0618a17003600947168096809306944a080d0806300340088031017e019c06182f5020600ec007840709ba198c31a89fb038a1efc7fa82af04661e3430f82a1161500c60068297003e101c00781090c6a071411c806d239a345a012c3150c92254c04687090e9202da006c27f051e05ca003c00701da040c2038073004a0a3c1488031001a017440b400d81c60034203804900e646541478293062a076c34f81a50cc60044324808f0f82029487285f7148244a43d5818903fe35140fa823d0b962384051818102f900c60188102801b01cc046800c809301cc084402582060094018c073080e0694331801101590096012810301c601cc20381a50c6a198c00887bf0f1a1e740948031021203c409f804b04460f34114403185e617d44bb40258206004403984070cc600c2003c00701da17cc00184070c6a06940348665002219bc39a8060800f03b44e8854d000d00460a880c502ee1534012801101da001e003892902fe2c441548209019d00460128177080e179c0088fcd03da07ac08480d301910046008840700ae0124012803b01e203140bb815100a6032c07b80c88023015c012803b01e2101c08480cb0021015e0248025007605dc062840702a2038c029810901ce0042029c2fb174e200c0b6803f025a2fb403e8db520a60824017402580a61ccc3bc80250192101c02b817705f6031403980ed054a3fd40e8811d0106038c02f40839ac6032202bc0530e661de4378872b004a0324225812902ee03140c184070cda179c0848105037611b4076815707ea0cfc0cd80491d61014e01280c9004205dc062840701061a7402b810900c2014c076408382ee021417d8082810b0094064802102ee03142038109043a45540b48061029a03b2041c407018603b415280250192112c062866d055e0ac40e080e30dfa0d8402f811d03a21dd4234405f80be059a012c129018a05dc20385e70106047401280ed054a047c084815f09ee2f5c07880850eb60ac2042c14b09fa19b439587331ffa1e7411483e50a4500962a6892905e600941e2897704561caa041c14b08a203142a68177080e19b4042808312520e94012408582ee179c27b82fb1d62318c057408381da052c22880c5080e0424042840701da0a940a58177018a179c28382b10382038c37e876113be042c05782590106087c0c640af81e2021e0be8224802305dc062808700220a84152800701d9021e07880c50a9a05dc0a885e70286069409d800b03d6021c8aa813f032a01d407682a502722ca4180811d064e1cbc0488755038213ec3ce89df02fa149a03ac54d000e02bc494401181e203142a6817702a2179c0a181a50192002c0f5808722aa04fc0b4801106e601d436980068023004423f80e305621ccc3ce804a80eb04fc078837502fa05bc03a40d38d3e118c0738021024200ec07880cb8326052a061c06700e601c2018c1a5006204140bd40af84121b4a056c17b0061028e09d80e7021d01b6036829702e602b203fc177025218d400f81910146003c14b81730be2071443f80ed0006042403f806d015b340411c40a3801e007c0e281290be2028c07680030062042491a87310e3e284c13f828e8147007c0e2819102ee21fa040c2fb0bea2f5c0c880ed080e0a9431a8129018a040c0a8915505de2f2c0f680c90042112c1e68031103e063404784fb0102052c3c48ff50eea3fbc7f181c11f3e0eba047c69f0d22181442a40838bea020c1798976810713cc0a8801102520424076803b023e479c01d84f30bea189431488c108b611c421a905f21763c241e6893d020501de273913e80cf17c400140618a9a034c46d80408093017c0bb80c5027e101c02481f5041603b4030806703d2042402980c880cf008420386730212019c17f869509f603248ff87330f3a46240784067820a11ea030c177018a012410580ed03ea101c33b81eb00c21d844ef826c80c3017c0e08fc5023e0422024c0c502ee017c33d8677049a0cbc5fb860100c2) (q (ReplayFast.packedGroup 6 0x72001c0a70005030e354800281830e6c001409f813e000a05fc00101ad02860508002816f068400140b586de000a059c959000502c60008896815f06f400140ad9462000a052c4150005028e001800112f902760008972813323ec00140978002419a049c92b000502461968002811f20ec001408d80023662045c9bf000502260928002810f473c0014085a08a000a041cda7000502066c9800280ff12a4001407d894e000a03dc69b000501e632b800280e71914001406d8002308a034c0011471019e000829c80cb000418f4063800230ea030c5b50005017e0008b9680bb000414b405b8cb6000a02cc00115e1015e0008c3880ab1eec00140538506000a028c02914bd01360008c2c809713f413040498fc2000a00bc0030002128400882f30bea0eac0d6801703920bcc60f40458942000a021c01120460d6201ec003007a128434d8282807b2dfc001892b09422dac01c849d107600d610f8f3e80530004001800d194a1a6c3228c2b032e2d8c5de800f042e2c1401482ff0602468c34989bf17ea13ec12382f3231200c43cc81c1024d00c600185f504e61dbc437820304a100a600080031856085c58285f505460c9c397875303821cec13981af195100562248a648003000c1648003106a000c0248031009600d40219195002a0114007883b0002038c073808b187a07147b38f23109600a474281491dfd00060018049107621e4018804b00020054021804d1baa014451180550ace00f2028c00f066e393c647404d8006012443c8031000244f41db8eb2806300c45078045006a010c63a80e7232a2fbc018819318f1012e018804b0092283c026404b92f6000c02582f70c8a1a8c1b2831900a22ebc15c800f1172031c396809303fa10a4646405180a601148ca82c300a2459c6b14053808631d2028c045006a010c0738c74809b0134001864505ee010c022803501ce265c1b28319177a012c8ca80150d460ae400788b9018e1cb40498f17195210a40a281fd027a3c0a026c00300960bdc01a919510f2005435182b906760c6405a8f1721e63c0c0a38d4d1d11012e001887900020edc89e403d800620d415b88790c8a00540218eb3009a157472b8054806b000c43c8043002a011401a8a5f009220d441d8a73001e087c01e8a0d038a3c8c2b58f61075e295201ec003002a003c41a8a730d460bdc0638a28806b0054532403180060054018800114d900c600180450002010c8ca8c07194a100407391ff0e661de4235844919750056024803108760052018c3db00050056029800305f21a8c1a080150d86012419d8143227a00d4018810d2216058a01ac879000500c600180551e261a8c4ea80310b9a36da018c3e31b3e37d46a48d791ac200d40b880b0802b000c024803d00f210ec17c86a306820a4c031833b04de010c00a823102c2044c37180310c8a024c02a40319fc2210200ac003009200f417c86a306820a4c031833b0086005402b80ef00b2016c11f90f7009605640188c7b21c23a646da886513c100c600182f90d460d0401e823f0096012403c843b0526018c19d826f008644f402a887900a22754789865500623ecc788405b80b600f202cc03d00b6000c01e812f008644f417c86a30676015c0778015009201e421d81b5179a081c095865502ca224c02a405782da058c08981ab070d00f601e80538092010c00a837d232a000c32286ce807b000c41a800305f21a8c1a0908100921ef401e405180aa01441c789e0802b000c00a86a305f20cec07a8841022501466db841900a9012e00186a3013901160018155009601141d78b5a80972dac00182c9106a0f6c21d8b7b18de3d948118f67043e2dfa024c155000501165b180439b96000a01fca0f162d00f61c980548077000c32385b5065a0d3c2c640318006191c125821b0b2900a66e481128023000c0088da6804b3c7c001401d9b3201ec129835a8023000c24e80030cee19ec012913d075613dc014801d002211f408d40298cee18a422d845908ea27d42ba40258b5619cc279802500522dec017c003001e2c5c5ea82830ae60e02014c02509ee00a450784f3005710ec7174029801e29545ad8baf03462bfa012c00309e610ec89e86731872308c001913d141e0a0c0078b971256404c61d4021800644f47938a0f1845004600186770cf6004400e913d075611f41b980210c4e1b4c41682ad01b20452010c003003a369c0018657096d007687a801d003f000c24e843a803b000c23f867302b6006c141883a803712740014011800644f400c88490cee19cc33d8011059e0ddc2418043007a04d412b826b0e2225cc1ca815a8023000c42484f30cf619dc00c913d06f6120c021803d002204d412b8fc904d641f2008c04509b500360008002801303041cf40038012008400d869f00060b3400e8025001a356c04081ed06962e64014802d04350036012800d0012000c20380c90296064c071801d0206004400f81f7001e06c4015811d057d00960a580090192000c203800d030a064a00ec14b0012032422484070006199c008801d1c16042200ec011001a0024718814b0006006c34f8407004a07640f680c90cce04a427e801c805733640e29090804b003428d807e8013052c00d869f001a146c01282f909ee0bbc07b81d722f6059c015800b016600fc42c83c3053e) (ReplayFast.packedGroup 6 0x89001a0014030800119aa002c0028061000600cc0008063000e1ad400b8751064e147c015400780020014030800700260a8c005800f00c61fdc58d80090006010c42f858101c629cc00a8c8d03da0ebc507803704c2348c27d807d157e004200bc001000a018400c400b8026000c00280610086001c007800105fe002c27d80630602302400b80198e661e742918a0f1919005e00280610116020402191cb246a070458d804105e601ec01840038006100200ac07b1ab5004603d808c801701ec34a4009800632a2000c00100120bec005800f0af2001404485f5006606dc02f81d31822015c20f40098022003c00285ab0016001c00480688023017c005c00b002228a42bc800f0016004404981d3000a00cc0448579011e00d45324011800601ec00082fb0026451c0f68c11002a32942258011000e10041518635002e2afc8748cd6802f01ec0018011001e022400082fb0026074c6088015194a0ebc8a381ed0896001c0058665139619041518635180e02f4180842d1faa217407480e51b7e0a240bc8739033a1ee437d85450a8e071a00ac0110002003c2fa857905f606dc009808903a6304421d80050066283c7a0401180f6000c0038001001e17d42bc82fb036e004c04481d31822451c0f6843b08020a8c0028033191231d44ba84951e8203a4072801100de023c79f4013800a00cc0448baf001a2f5421d8a0f1c5d00460e986410896199423488eb0ee21dcc2a285471ffa1cdc3cc81c7020e217437286ab09fa037a005c007001e000400180050b56002400681430052039c274857900220bfc009800b0561004e0018143005213a430f8bd5032e27241934011800601ec0028043028600a407380110562414415080231725004600181430052039c274800ba24611245e340098006050c01480e709d219040e9858105da1cc439982ff0f4a1de404085f70b12186c2354001801e001c00285ab0012071400081d3246a1cc438581f2800300142d5805d00020282004cae70af2024c00680050066003c0e98089007e107a003c007000a01845bf4007800e00345bd4007811215e400280330a3600e404980b9083d001602a8003001200140068401000e02e45b18b6b0016012a003c003001218cc0028665001a10040088c75192e283c76c84fd17fa32b43ec83c5019a15345cf8929000d00460018009001e00140068401001607740088773178e2ebc3cc84fd0099002e006843b06c200bc04780210015004600181dd21821dec2f38735015a472c04981c10ec2009402740098006003c0028665001a32945bd8cbb17aa190c1518c89075e01dc0ee85410ef61cd48e592350382247c58b40058006020c01e807b001a01cc21d8011005e31ec009800503da009c6ad80530d9e39a402e907f078619e401d8599071500160018083001a10ec0178361007a100400b8009002a006430f800501ce34bc89d40198006003421d802f06c2005c2008015037234bc3f58b6a802b003421d802f06c2005c8328003001a100400a913a802f000c30c8663170201140dc8a748027000c006843b002200bc63d801300e61d8402381cd00ea39a2008c083011e008483a800b9f9200b400c80b5013e0732004c051000702cc0198011000601ec0058d5b002d000e039800d00a6006c493801d016600cc03080030146038c07c801f0186029c00483fd012a019c4e2401d8166016400d800d003e000c07180a7018603140cb8048800700cc005801100c20034039807b0446121c240801d00060dec316809b036626aa02cc07b223e002a02bc04900ad014e05580a900ca022a001c07300f60304006801d031e000a026ca0f0a4501160148a5c807702bc01d404380f200ea01ec111007500ce02d803a805f0ef403540059ad635c40028d66804b003402e809d012e02941ad80988043181421180868017008400680450352002c31280f700f602cc03e801d00e217c41954021807a011403d800d016616ac017802101c602cc02c800f00ba071415a87310e160094019804d00be01ec00780450112014c02180630126074c01a403389ca01b41468032804b003c0e285ab00d228a40368f8700c229ca010c059001e00f40e280b3008a0044243856b001a017401282850112089c0104059801e0114008805d00b22b6c5738b09141a003458b8759032e01fc04280e3090e2bfc0488089044e283c7ad4091801a2c5c58484fd08a202cc03d8adb0c6a003c0228fab163a014c044856b1406010c05f821f138d021627e8665032e0a8c7f282b1200e1cac3998ffd0f3a3e2c29383e5017501fe0598073008a088c00581ef19e6248c2c9808080fb00ec03d818b016101b6142800e80d700ec0ad805b00d50126507806c8077031c03e803b00920114048854b00c201fc33881990ade09ec713808480ff02dc812803a80fb012403f807d087637ec06480931b810326064800f191a074c5d740c9941e149400740c780fe012203ec07d009102fe05f800e807f00fc57f40c1811a02a404c40678182019a062ca6d141e2952017c02f00ad02f66038b7b147e329204ac15b001a01cc04a8e6900221f9407b8a6d018a02f44e283fc818716ac06140c59aaa051c6ca40a79ad637ec0888e2e8003000406a401d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31513 : (runProg 6 (evenMask 217) (s31513,get4 s31513 0) p31513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h44 h56 h64 h68 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31513 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4054,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1049,(R Z4922 u91 91),Z1049,Z1049⟩,⟨Z1977,Z5562,Z1977,Z1977⟩,⟨(R u127 Z2865 127),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4214,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1184,(R Z5069 u84 84),Z1184,Z1184⟩,⟨(R Z2185 u122 122),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z3244 127),(R Z6988 u44 44),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z509,(R (R (R Z4360 u56 56) u91 91) u120 120),Z509,Z509⟩,⟨Z1554,(R Z5266 u102 102),Z1554,Z1554⟩,⟨Z2405,Z6059,Z2405,Z2405⟩,⟨Z3491,(R Z7356 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R Z4555 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1770,Z1770⟩,⟨Z2625,(R (R Z6758 u4 4) u68 68),Z2625,Z2625⟩,⟨Z3719,(R Z7844 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R (R Z4955 u91 91) u102 102),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5604 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),(R (R Z6867 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4262 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z5766,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3302 126),(R Z7064 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,Z4408,Z615,Z615⟩,⟨Z1606,(R (R Z5310 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2469,(R Z6495 u28 28),Z2469,Z2469⟩,⟨Z3533,(R Z7518 u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z814 1),(R Z4591 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u44 44),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2661,(R (R (R Z6785 u4 4) u68 68) u80 80),Z2661,Z2661⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4112 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z4994,Z1107,Z1107⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5650 u56 56) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4300 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2325,(R Z5809 u107 107),Z2325,Z2325⟩,⟨Z3375,(R Z7178 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z651,Z4464,Z651,Z651⟩,⟨(R Z1658 u80 80),(R (R Z5341 u90 90) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2507,(R (R Z6717 u4 4) u68 68),Z2507,Z2507⟩,⟨Z3591,(R Z7623 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z864,Z4642,Z864,Z864⟩,⟨(R Z1869 u68 68),(R (R Z5473 u91 91) u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2725,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2725,Z2725⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5019,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),(R (R Z5690 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u122 122),(R Z6928 u44 44),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z436,(R Z4330 u91 91),Z436,Z436⟩,⟨Z1485,(R (R Z5213 u91 91) u107 107),Z1485,Z1485⟩,⟨(R u62 Z2360 62),(R (R Z5869 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3441,Z7314,Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z4515 u102 102),Z696,Z696⟩,⟨Z1712,(R Z5375 u90 90),Z1712,Z1712⟩,⟨(R u114 Z2592 114),(R (R Z6737 u4 4) u68 68),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3647,(R Z7741 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z966 u84 84),Z4702,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z5504 u91 91),Z1923,Z1923⟩,⟨(R Z2769 u125 125),(R (R (R Z6825 u4 4) u44 44) u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1056,Z4932,Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u120 120),(R (R Z6851 u4 4) u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4223,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1199,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1199,Z1199⟩,⟨Z2200,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2200,Z2200⟩,⟨(R u127 Z3254 127),(R Z6996 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4371,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1564,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1564,Z1564⟩,⟨(R Z2427 u63 63),(R Z6195 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3506,Z7377,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),Z4560,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R Z5421 u91 91),Z1787,Z1787⟩,⟨Z2635,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4087 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R (R Z4963 u56 56) u91 91) u120 120),Z1088,Z1088⟩,⟨Z2024,Z5613,Z2024,Z2024⟩,⟨(R u121 Z2961 121),(R (R Z6871 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4268 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2288 76),(R (R Z5780 u56 56) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3318,(R Z7075 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z623,Z4416,Z623,Z623⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5317 u90 90) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6559 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3550,(R Z7568 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z825 1),(R Z4602 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1845,(R (R Z5456 u91 91) u102 102),Z1845,Z1845⟩,⟨Z2665,(R (R (R (R Z6789 u4 4) u44 44) u68 68) u80 80),Z2665,Z2665⟩,Z3805⟩⟩,⟨⟨⟨Z88,(R (R Z4126 u84 84) u90 90),Z88,Z88⟩,⟨Z1118,Z5000,Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z5659 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6895,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1439 76),(R Z5173 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,(R (R Z5820 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3385,Z7220,Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4480 u107 107),Z657,Z657⟩,⟨(R u1 Z1675 1),(R Z5353 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2530 u50 50),(R (R (R Z6721 u4 4) u28 28) u68 68),(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3608,Z7637,Z3608,Z3608⟩⟩,⟨⟨(R u114 Z897 114),Z4660,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1874,(R (R Z5479 u91 91) u107 107),Z1874,Z1874⟩,⟨Z2741,(R (R Z6812 u4 4) u68 68),Z2741,Z2741⟩,Z3860⟩⟩,⟨⟨⟨Z247,(R (R (R Z4178 u56 56) u84 84) u120 120),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u44 44),Z5703,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3181 62),(R (R Z6936 u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z460,(R (R Z4335 u91 91) u107 107),Z460,Z460⟩,⟨(R Z1496 u125 125),Z5231,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2367 62),(R (R Z5963 u4 4) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3447,Z7332,Z3447,Z3447⟩⟩,⟨⟨(R Z702 u80 80),(R Z4523 u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1723,(R (R Z5383 u90 90) u107 107),Z1723,Z1723⟩,⟨(R u114 Z2599 114),(R (R Z6742 u4 4) u68 68),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3672,(R Z7754 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z971,Z4716,Z971,Z971⟩,⟨Z1930,(R Z5534 u102 102),Z1930,Z1930⟩,⟨(R u62 Z2780 62),(R (R Z6831 u4 4) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,(R Z4939 u90 90),Z1067,Z1067⟩,⟨(R u7 Z1995 7),Z5593,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R (R Z6857 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4236,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1210,Z1210⟩,⟨(R Z2210 u44 44),(R (R (R Z5747 u56 56) u102 102) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7018 u44 44),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4382,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1581,Z5290,Z1581,Z1581⟩,⟨(R u127 Z2435 127),(R Z6307 u80 80),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3521,(R (R Z7419 u44 44) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z762,Z4576,Z762,Z762⟩,⟨(R Z1815 u107 107),(R Z5427 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2645,(R (R Z6773 u4 4) u68 68),Z2645,Z2645⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),(R Z4980 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2041,Z5628,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6875 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4275 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5141 u84 84) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2308,(R (R Z5786 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3324,Z7122,Z3324,Z3324⟩⟩,⟨⟨Z632,(R Z4434 u107 107),Z632,Z632⟩,⟨Z1641,(R (R Z5323 u90 90) u91 91),Z1641,Z1641⟩,⟨Z2485,(R Z6659 u44 44),Z2485,Z2485⟩,⟨Z3568,(R Z7590 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R Z4614 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,(R (R Z5462 u91 91) u102 102),Z1850,Z1850⟩,⟨Z2676,(R (R Z6795 u4 4) u68 68),Z2676,Z2676⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4147 u84 84) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R Z5005 u102 102),Z1124,Z1124⟩,⟨(R u57 Z2095 57),Z5670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6911,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4315 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R Z5188 u84 84),Z1464,Z1464⟩,⟨(R Z2345 u125 125),Z5833,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,(R (R Z7253 u28 28) u44 44),Z3412,Z3412⟩⟩,⟨⟨(R Z677 u30 30),Z4488,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5361 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z6725 u4 4) u68 68),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3615,(R Z7647 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z922,(R (R Z4664 u56 56) u120 120),Z922,Z922⟩,⟨Z1908,(R Z5486 u91 91),Z1908,Z1908⟩,⟨Z2749,(R (R Z6816 u4 4) u68 68),Z2749,Z2749⟩,Z3864⟩⟩,⟨⟨⟨Z269,(R Z4191 u90 90),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5047,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z5712 u102 102),Z2164,Z2164⟩,⟨(R u126 Z3201 126),(R Z6955 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4340 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1530 126),(R (R Z5244 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2384 126),(R (R (R Z5991 u4 4) u28 28) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z7336,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),(R Z4538 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1741 114),(R Z5392 u90 90),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z6746 u4 4) u68 68),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3707,(R Z7791 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z4724 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1937,(R Z5542 u107 107),Z1937,Z1937⟩,⟨(R u126 (R u114 Z2803 114) 126),(R (R Z6836 u4 4) u68 68),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4075,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,(R Z4945 u90 90),Z1074,Z1074⟩,⟨(R u71 Z2012 71),(R Z5598 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),(R (R Z6863 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4248,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2280,(R Z5759 u107 107),Z2280,Z2280⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7056,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),Z4390,(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u127 Z1589 127),Z5296,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2449 u107 107),(R Z6387 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3527,(R Z7455 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z778,Z4581,Z778,Z778⟩,⟨Z1819,(R (R Z5445 u91 91) u107 107),Z1819,Z1819⟩,⟨Z2652,(R (R (R Z6780 u4 4) u68 68) u80 80),Z2652,Z2652⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R (R Z4988 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2074,(R (R Z5635 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z3020 57),(R (R (R Z6879 u4 4) u44 44) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4282 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z5150 u84 84),Z1355,Z1355⟩,⟨Z2318,(R Z5798 u107 107),Z2318,Z2318⟩,⟨Z3339,Z7158,Z3339,Z3339⟩⟩,⟨⟨Z646,Z4450,Z646,Z646⟩,⟨Z1654,(R (R Z5331 u90 90) u107 107),Z1654,Z1654⟩,⟨(R Z2503 u80 80),(R Z6695 u44 44),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4638 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1865,(R Z5468 u91 91),Z1865,Z1865⟩,⟨Z2700,(R (R (R Z6802 u4 4) u44 44) u68 68),Z2700,Z2700⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5013,Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z5683,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3115,Z6923,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),(R Z4322 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1474,(R Z5204 u90 90),Z1474,Z1474⟩,⟨(R u62 Z2351 62),Z5848,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,(R Z7300 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z685,Z4505,Z685,Z685⟩,⟨(R u65 Z1700 65),(R (R Z5369 u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,(R Z7694 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z935,(R (R Z4698 u56 56) u120 120),Z935,Z935⟩,⟨(R Z1919 u102 102),(R Z5499 u91 91),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2758,(R (R Z6821 u4 4) u68 68),Z2758,Z2758⟩,Z3874⟩⟩,⟨⟨⟨Z285,Z4206,Z285,Z285⟩,⟨(R u71 Z1172 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2173,Z2173⟩,⟨(R u126 Z3208 126),Z6976,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4354 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1542 126),(R Z5260 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2396 u102 102),(R (R Z6007 u4 4) u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3470,Z7342,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1754 114),(R Z5399 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2613,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2613,Z2613⟩,⟨Z3713,(R Z7823 u44 44),Z3713,Z3713⟩⟩,⟨⟨Z1038,(R Z4914 u84 84),Z1038,Z1038⟩,⟨Z1946,(R Z5555 u107 107),Z1946,Z1946⟩,⟨(R Z2848 u56 56),(R (R (R Z6842 u4 4) u28 28) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1051,(R Z4926 u102 102),Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R (R Z5563 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2866 127),(R (R Z6848 u4 4) u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4215,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1187,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨(R Z2186 u122 122),(R Z5730 u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 Z3245 127),(R Z6993 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z512,(R Z4362 u91 91),Z512,Z512⟩,⟨Z1555,Z5273,Z1555,Z1555⟩,⟨Z2406,Z6083,Z2406,Z2406⟩,⟨Z3493,(R Z7357 u28 28),Z3493,Z3493⟩⟩,⟨⟨Z728,(R Z4556 u107 107),Z728,Z728⟩,⟨Z1773,(R Z5413 u90 90),Z1773,Z1773⟩,⟨Z2629,(R (R Z6759 u4 4) u68 68),Z2629,Z2629⟩,⟨Z3722,Z7848,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4083,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z4956 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R (R Z6868 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4263 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5113 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,Z5769,Z2285,Z2285⟩,⟨(R u126 Z3303 126),Z7066,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z618,(R (R Z4410 u56 56) u120 120),Z618,Z618⟩,⟨Z1614,(R (R Z5313 u90 90) u91 91),Z1614,Z1614⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6543 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3534,(R Z7524 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R Z4592 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5452 u91 91),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2662,(R (R (R Z6786 u4 4) u68 68) u80 80),Z2662,Z2662⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z4995,Z1108,Z1108⟩,⟨(R Z2081 u120 120),(R Z5653 u102 102),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3034 57),(R Z6891 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1364 u28 28),(R (R Z5163 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2330,Z2330⟩,⟨Z3378,(R (R Z7198 u44 44) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z652,Z4474,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5342 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R (R Z6718 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7625,Z3593,Z3593⟩⟩,⟨⟨Z869,Z4643,Z869,Z869⟩,⟨(R Z1870 u68 68),(R (R Z5474 u91 91) u107 107),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2735,(R (R Z6809 u4 4) u68 68),Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5025 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5691,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6930,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z440,(R Z4331 u91 91),Z440,Z440⟩,⟨Z1487,(R Z5215 u91 91),Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R (R Z5955 u4 4) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,Z7320,Z3443,Z3443⟩⟩,⟨⟨(R Z699 u80 80),(R Z4516 u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1713,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1713,Z1713⟩,⟨(R u114 Z2593 114),(R (R Z6739 u4 4) u68 68),(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3653,(R Z7742 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z4704,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1925,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1925,Z1925⟩,⟨(R Z2770 u125 125),(R (R Z6827 u4 4) u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4062 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1058,Z4933,Z1058,Z1058⟩,⟨(R u7 Z1990 7),(R (R Z5581 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),(R (R (R Z6852 u4 4) u44 44) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4224,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R (R Z5080 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,(R Z5736 u102 102),Z2204,Z2204⟩,⟨(R u127 Z3255 127),(R Z6998 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4374,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1565,(R Z5283 u107 107),Z1565,Z1565⟩,⟨Z2429,(R Z6219 u44 44),Z2429,Z2429⟩,⟨Z3512,(R Z7379 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),Z4564,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R (R Z5422 u91 91) u107 107),Z1788,Z1788⟩,⟨Z2637,(R (R Z6770 u4 4) u68 68),Z2637,Z2637⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4088 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1089,(R Z4964 u91 91),Z1089,Z1089⟩,⟨Z2030,(R (R Z5614 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R (R Z6872 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4271 u90 90) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2289 u107 107),Z5781,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3319,(R Z7077 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z628,Z4422,Z628,Z628⟩,⟨Z1634,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1634,Z1634⟩,⟨(R (R Z2480 u44 44) u64 64),Z6583,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3563,(R Z7574 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,(R (R Z5457 u91 91) u102 102),Z1846,Z1846⟩,⟨Z2666,(R (R (R Z6791 u4 4) u68 68) u80 80),Z2666,Z2666⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4134 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z5002 u102 102),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6896,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2339,Z5821,Z2339,Z2339⟩,⟨Z3386,Z7242,Z3386,Z3386⟩⟩,⟨⟨Z663,Z4482,Z663,Z663⟩,⟨(R u1 Z1677 1),(R (R Z5354 u90 90) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z6722 u4 4) u68 68),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3611,(R Z7639 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4661 u56 56) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1876,(R Z5481 u91 91),Z1876,Z1876⟩,⟨Z2743,(R (R Z6813 u4 4) u68 68),Z2743,Z2743⟩,Z3861⟩⟩,⟨⟨⟨Z265,(R (R (R Z4179 u56 56) u84 84) u120 120),Z265,Z265⟩,⟨(R u71 Z1158 71),Z5038,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u44 44),(R (R Z5705 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3182 62),(R Z6939 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4336 u91 91) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1497 u125 125),(R (R Z5232 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2368 62),(R (R (R Z5971 u4 4) u68 68) u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3451,(R Z7333 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z703,(R Z4524 u102 102),Z703,Z703⟩,⟨Z1725,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1725,Z1725⟩,⟨(R u114 Z2602 114),(R (R Z6743 u4 4) u68 68),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3675,(R (R Z7755 u28 28) u44 44),Z3675,Z3675⟩⟩,⟨⟨Z974,(R (R Z4721 u56 56) u120 120),Z974,Z974⟩,⟨Z1931,(R Z5535 u102 102),Z1931,Z1931⟩,⟨(R u62 Z2781 62),(R (R Z6833 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4070,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R Z4940 u90 90),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z5594,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R (R Z6858 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4240,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R (R Z5095 u84 84) u91 91),Z1222,Z1222⟩,⟨(R Z2212 u44 44),(R Z5748 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7024,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z4383,(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1582,Z5293,Z1582,Z1582⟩,⟨(R u127 Z2437 127),(R (R Z6311 u28 28) u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3522,(R Z7438 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z768,(R (R Z4578 u56 56) u120 120),Z768,Z768⟩,⟨(R Z1816 u107 107),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2646,(R (R Z6774 u4 4) u68 68),Z2646,Z2646⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4095,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),Z4983,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2048,(R (R Z5629 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6876 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4276 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R Z5792 u107 107),Z2310,Z2310⟩,⟨Z3326,(R Z7132 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z635,Z4438,Z635,Z635⟩,⟨Z1643,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1643,Z1643⟩,⟨Z2488,(R Z6675 u44 44),Z2488,Z2488⟩,⟨Z3569,(R Z7591 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),Z4623,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1856,(R (R Z5464 u91 91) u107 107),Z1856,Z1856⟩,⟨Z2686,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2686,Z2686⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4148 u84 84) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z5008 u102 102),Z1125,Z1125⟩,⟨(R u57 Z2097 57),(R Z5676 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6919,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4318 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2346 u125 125),(R (R Z5835 u56 56) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,(R Z7287 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R Z678 u30 30),Z4494,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5363 u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),(R (R Z6726 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,(R Z7649 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z926,Z4665,Z926,Z926⟩,⟨Z1909,(R Z5490 u91 91),Z1909,Z1909⟩,⟨Z2751,(R (R Z6817 u4 4) u68 68),Z2751,Z2751⟩,Z3866⟩⟩,⟨⟨⟨Z270,(R Z4192 u90 90),Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,(R Z5713 u102 102),Z2166,Z2166⟩,⟨(R u126 Z3202 126),Z6965,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z473,(R Z4342 u91 91),Z473,Z473⟩,⟨(R u126 Z1535 126),(R (R Z5255 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R (R Z6001 u4 4) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7337,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R Z4540 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1746 114),(R Z5393 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6748 u4 4) u68 68),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3708,(R Z7799 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z4906 u84 84) u91 91),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1940,Z5547,Z1940,Z1940⟩,⟨(R u126 Z2807 126),(R (R Z6837 u4 4) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z5600 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R (R Z6864 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4254 u90 90) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1232 u120 120),(R (R Z5106 u84 84) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u76 Z2281 76),Z5761,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7058 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z4391,(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R u127 Z1594 127),(R (R Z5304 u56 56) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2454,(R Z6435 u44 44),Z2454,Z2454⟩,⟨Z3528,(R (R Z7470 u44 44) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z779 u12 12),Z4582,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1821,(R Z5446 u91 91),Z1821,Z1821⟩,⟨Z2656,(R (R (R Z6781 u4 4) u68 68) u80 80),Z2656,Z2656⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4108,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R Z4991 u102 102),Z1103,Z1103⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5644 u56 56) u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u57 Z3021 57),(R (R (R Z6880 u4 4) u44 44) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4283 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5153 u84 84),Z1358,Z1358⟩,⟨Z2319,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2319,Z2319⟩,⟨Z3341,Z7161,Z3341,Z3341⟩⟩,⟨⟨Z647,(R (R Z4459 u56 56) u120 120),Z647,Z647⟩,⟨(R Z1655 u80 80),(R Z5332 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2504 u80 80),(R (R Z6713 u4 4) u68 68),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3575,(R Z7608 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4639 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u68 68),(R Z5469 u91 91),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u114 Z2706 114),(R (R Z6804 u4 4) u68 68),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4155 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5014,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R (R Z5684 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3117,Z6925,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z428 65),(R Z4323 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1475,Z1475⟩,⟨(R u62 Z2354 62),(R (R Z5850 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R Z7301 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z686,Z4506,Z686,Z686⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2587 114),(R (R (R Z6733 u4 4) u68 68) u80 80),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3632,(R Z7723 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z940,(R (R Z4699 u56 56) u120 120),Z940,Z940⟩,⟨(R Z1920 u102 102),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2761,(R (R Z6822 u4 4) u68 68),Z2761,Z2761⟩,Z3875⟩⟩,⟨⟨⟨Z287,Z4208,Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R Z5058 u84 84) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R (R Z5723 u102 102) u107 107),Z2177,Z2177⟩,⟨(R u126 Z3209 126),Z6977,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z484,(R Z4356 u91 91),Z484,Z484⟩,⟨(R u126 Z1546 126),(R Z5261 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R (R Z6011 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3471,Z7347,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1758 114),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2619,(R (R Z6755 u4 4) u68 68),Z2619,Z2619⟩,⟨Z3715,Z7825,Z3715,Z3715⟩⟩,⟨⟨Z1041,(R Z4917 u84 84),Z1041,Z1041⟩,⟨Z1948,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1948,Z1948⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4058 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1053,Z4929,Z1053,Z1053⟩,⟨(R u7 Z1984 7),Z5568,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),(R (R Z6849 u4 4) u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4216,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1193,(R Z5071 u84 84),Z1193,Z1193⟩,⟨(R Z2187 u122 122),(R Z5733 u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3246 127),(R Z6994 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4364 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,(R (R Z5274 u56 56) u120 120),Z1558,Z1558⟩,⟨(R Z2425 u63 63),(R Z6087 u44 44),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3498,(R Z7359 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),Z4558,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1779,Z1779⟩,⟨Z2632,(R (R (R Z6760 u4 4) u44 44) u68 68),Z2632,Z2632⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R Z4958 u91 91),Z1083,Z1083⟩,⟨(R u71 Z2022 71),(R Z5606 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R (R Z6869 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4266 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5117 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2286 76),(R (R Z5771 u56 56) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3306 126),(R Z7070 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R (R Z4412 u56 56) u120 120),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5315 u90 90) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6551 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3546,(R Z7548 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z821 1),(R Z4594 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z5454 u91 91) u102 102),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2663,(R (R (R Z6787 u4 4) u68 68) u80 80),Z2663,Z2663⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z4998,Z1112,Z1112⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5655 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6893,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5168 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2332,Z2332⟩,⟨Z3382,(R Z7217 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z653,Z4476,Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),(R (R Z6719 u4 4) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,Z7626,Z3595,Z3595⟩⟩,⟨⟨Z875,Z4644,Z875,Z875⟩,⟨Z1871,(R (R Z5476 u91 91) u107 107),Z1871,Z1871⟩,⟨Z2738,(R (R Z6810 u4 4) u68 68),Z2738,Z2738⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2143,(R (R Z5699 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6931,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z450,(R Z4332 u91 91),Z450,Z450⟩,⟨Z1490,(R Z5218 u91 91),Z1490,Z1490⟩,⟨(R u62 Z2364 62),(R (R Z5957 u4 4) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4520 u102 102) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1714,(R Z5380 u90 90),Z1714,Z1714⟩,⟨(R u114 Z2596 114),(R (R Z6740 u4 4) u68 68),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3656,(R Z7743 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z4711 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1927,(R (R Z5529 u56 56) u120 120),Z1927,Z1927⟩,⟨(R Z2771 u125 125),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4063 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1062,(R (R Z4934 u56 56) u120 120),Z1062,Z1062⟩,⟨(R u7 Z1992 7),Z5582,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),(R (R Z6853 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4227,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2207,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2207,Z2207⟩,⟨(R u127 Z3256 127),(R Z7012 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4375,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1574,Z5288,Z1574,Z1574⟩,⟨(R u127 Z2430 127),Z6245,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,(R Z7384 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),Z4570,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R Z5423 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2638,(R (R Z6771 u4 4) u68 68),Z2638,Z2638⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1092,Z4975,Z1092,Z1092⟩,⟨Z2032,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2963 121),(R (R Z6873 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4272 u90 90) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5138 u84 84) u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2295,(R (R Z5783 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3321,(R (R Z7078 u44 44) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z629,Z4430,Z629,Z629⟩,⟨Z1637,(R (R Z5319 u90 90) u91 91),Z1637,Z1637⟩,⟨Z2481,(R Z6587 u44 44),Z2481,Z2481⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,(R (R Z5460 u91 91) u102 102),Z1847,Z1847⟩,⟨Z2674,(R (R Z6793 u4 4) u68 68),Z2674,Z2674⟩,Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5003 u102 102) u107 107),Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R Z5663 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6897 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4308 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨(R Z2342 u125 125),(R (R Z5829 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z7248 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z675 u30 30),Z4483,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1678 1),(R Z5356 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R (R Z6723 u4 4) u68 68),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3613,(R Z7643 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4662 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z5484 u91 91),Z1879,Z1879⟩,⟨Z2744,(R (R (R Z6814 u4 4) u44 44) u68 68),Z2744,Z2744⟩,Z3862⟩⟩,⟨⟨⟨Z267,(R (R (R Z4180 u56 56) u84 84) u120 120),Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R Z5709 u102 102),Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z6941 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4338 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1498 u125 125),Z5237,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),(R (R Z5977 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z7334,Z3452,Z3452⟩⟩,⟨⟨(R Z704 u80 80),(R Z4527 u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1730,(R (R Z5388 u90 90) u107 107),Z1730,Z1730⟩,⟨(R u114 Z2605 114),(R (R (R Z6744 u4 4) u44 44) u68 68),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3677,(R (R Z7764 u28 28) u44 44),Z3677,Z3677⟩⟩,⟨⟨Z977,(R (R Z4722 u56 56) u120 120),Z977,Z977⟩,⟨Z1935,(R Z5538 u102 102),Z1935,Z1935⟩,⟨(R u62 Z2792 62),(R (R Z6834 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,(R (R Z4941 u90 90) u102 102),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R (R Z5595 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R (R (R Z6859 u4 4) u44 44) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4243 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R (R Z5097 u84 84) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2213 u44 44),(R (R (R Z5750 u56 56) u102 102) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7026,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4386 u107 107),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u127 Z1583 127),Z5294,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2441 127),(R (R Z6335 u44 44) u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3524,(R (R Z7446 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z773,(R (R Z4579 u56 56) u120 120),Z773,Z773⟩,⟨(R Z1817 u107 107),(R Z5429 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2647,(R (R (R Z6775 u4 4) u44 44) u68 68),Z2647,Z2647⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4096,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1100 u30 30),Z4984,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2053 u56 56),Z5630,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6877 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4278 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5146 u84 84) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2313,Z2313⟩,⟨Z3333,Z7146,Z3333,Z3333⟩⟩,⟨⟨Z641,Z4439,Z641,Z641⟩,⟨Z1650,(R (R Z5325 u90 90) u91 91),Z1650,Z1650⟩,⟨Z2501,Z6683,Z2501,Z2501⟩,⟨Z3570,(R Z7592 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),Z4630,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1858,(R Z5465 u91 91),Z1858,Z1858⟩,⟨(R u114 Z2694 114),(R (R Z6798 u4 4) u68 68),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1126,Z1126⟩,⟨(R u57 Z2099 57),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3105,Z6920,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z422 65),(R Z4319 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),(R (R Z5193 u90 90) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u125 125),(R (R Z5844 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,(R Z7295 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z683,(R (R Z4502 u56 56) u120 120),Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R Z5365 u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R (R (R Z6727 u4 4) u44 44) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7691 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z928,Z4666,Z928,Z928⟩,⟨Z1911,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1911,Z1911⟩,⟨Z2755,(R (R Z6818 u4 4) u68 68),Z2755,Z2755⟩,Z3868⟩⟩,⟨⟨⟨Z271,(R Z4195 u91 91),Z271,Z271⟩,⟨(R u71 Z1169 71),(R (R Z5051 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2167,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2167,Z2167⟩,⟨(R u126 Z3203 126),(R Z6972 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4343 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1536 126),Z5256,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),(R (R Z6003 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3465,Z7338,Z3465,Z3465⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4541 u56 56) u102 102) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1752 114),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R (R Z6749 u4 4) u68 68) u80 80),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3710,(R Z7808 u44 44),Z3710,Z3710⟩⟩,⟨⟨Z1023,(R (R Z4910 u84 84) u102 102),Z1023,Z1023⟩,⟨Z1943,(R (R Z5548 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u126 (R u114 Z2816 114) 126),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R (R Z3963 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4079 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z4952 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5601 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R (R (R Z6865 u4 4) u44 44) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4255 u90 90) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5107 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2282,Z5764,Z2282,Z2282⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7061,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z599,Z4402,Z599,Z599⟩,⟨(R u127 Z1595 127),(R (R Z5307 u56 56) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2458,(R Z6455 u28 28),Z2458,Z2458⟩,⟨Z3530,(R Z7508 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R Z780 u12 12),Z4583,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1824,(R Z5447 u91 91),Z1824,Z1824⟩,⟨Z2657,(R (R (R Z6782 u4 4) u68 68) u80 80),Z2657,Z2657⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4110 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z4992,Z1105,Z1105⟩,⟨(R Z2078 u102 102),(R (R Z5647 u56 56) u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3022 57),(R (R Z6882 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1361,Z1361⟩,⟨Z2320,(R Z5800 u107 107),Z2320,Z2320⟩,⟨Z3372,(R Z7163 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z649,(R (R Z4460 u56 56) u120 120),Z649,Z649⟩,⟨(R Z1656 u80 80),(R Z5335 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2505 u80 80),(R (R Z6715 u4 4) u68 68),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3579,Z7613,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4640 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u68 68),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6806 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5017,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z5685,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u122 122),Z6926,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4325 u91 91) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,(R Z5210 u91 91),Z1481,Z1481⟩,⟨(R u62 Z2356 62),(R (R Z5863 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,(R Z7302 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z687,Z4507,Z687,Z687⟩,⟨(R u65 Z1703 65),(R (R Z5371 u90 90) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2589 114),(R (R Z6734 u4 4) u68 68),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3644,(R Z7734 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z943,(R (R Z4700 u56 56) u120 120),Z943,Z943⟩,⟨(R Z1921 u102 102),(R Z5501 u91 91),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2766 u125 125),(R (R Z6823 u4 4) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3876⟩⟩,⟨⟨⟨Z290,(R Z4210 u102 102),Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R Z5064 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R Z5725 u102 102),Z2180,Z2180⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z6978 u44 44),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1547 u90 90),(R Z5264 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2402,Z6051,Z2402,Z2402⟩,⟨Z3472,(R Z7353 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z4546 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),(R Z5401 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2620,(R (R Z6756 u4 4) u68 68),Z2620,Z2620⟩,⟨Z3716,Z7826,Z3716,Z3716⟩⟩,⟨⟨Z1044,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1044,Z1044⟩,⟨Z1949,Z5559,Z1949,Z1949⟩,⟨(R u127 Z2862 127),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4059 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,Z4930,Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2869 127),(R (R Z6850 u4 4) u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4220 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1194,(R (R Z5074 u84 84) u90 90),Z1194,Z1194⟩,⟨(R Z2188 u122 122),(R Z5734 u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z3247 127),(R Z6995 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4370,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1559,Z5275,Z1559,Z1559⟩,⟨(R Z2426 u63 63),(R Z6155 u44 44),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3505,Z7364,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4559,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1782,(R (R Z5420 u91 91) u102 102),Z1782,Z1782⟩,⟨Z2634,(R (R (R Z6764 u4 4) u68 68) u80 80),Z2634,Z2634⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4086 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R Z4959 u91 91),Z1086,Z1086⟩,⟨(R u71 Z2023 71),Z5609,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R (R (R Z6870 u4 4) u44 44) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4267 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5123 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2287 76),Z5772,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,(R (R Z7072 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4414,Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5316 u90 90) u91 91) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),(R (R Z6555 u28 28) u44 44),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3547,(R Z7557 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z4596 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R (R Z5455 u91 91) u102 102) u107 107),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2664,(R (R (R Z6788 u4 4) u68 68) u80 80),Z2664,Z2664⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z4999 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2083,(R Z5656 u102 102),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2334,Z5819,Z2334,Z2334⟩,⟨Z3384,Z7218,Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4478 u107 107),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R Z5352 u90 90) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R (R Z6720 u4 4) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,(R Z7627 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R Z887 u50 50),Z4654,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1873,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1873,Z1873⟩,⟨Z2740,(R (R Z6811 u4 4) u68 68),Z2740,Z2740⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5032,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2154,(R (R Z5702 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6934 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z459,(R (R Z4334 u91 91) u107 107),Z459,Z459⟩,⟨(R Z1495 u125 125),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2365 62),(R (R Z5959 u4 4) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,Z7326,Z3446,Z3446⟩⟩,⟨⟨(R Z701 u80 80),(R Z4522 u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1717,(R (R Z5382 u90 90) u107 107),Z1717,Z1717⟩,⟨(R u114 Z2598 114),(R (R Z6741 u4 4) u68 68),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3670,(R Z7749 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4712 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R (R Z5533 u102 102) u107 107),Z1928,Z1928⟩,⟨Z2772,(R (R Z6830 u4 4) u68 68),Z2772,Z2772⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1064,(R (R Z4937 u90 90) u91 91),Z1064,Z1064⟩,⟨(R u7 Z1993 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),(R (R Z6856 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4228,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),(R (R Z5086 u84 84) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2209,(R Z5745 u102 102),Z2209,Z2209⟩,⟨(R u127 Z3257 127),Z7016,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4379 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1579 u63 63),(R (R Z5289 u56 56) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2431,(R Z6279 u44 44),Z2431,Z2431⟩,⟨Z3519,Z7386,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),Z4574,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R Z5424 u91 91),Z1814,Z1814⟩,⟨Z2642,(R (R Z6772 u4 4) u68 68),Z2642,Z2642⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4091,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z4976 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2035,Z5625,Z2035,Z2035⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z6874 u4 4) u44 44) u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,(R Z4274 u90 90),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5139 u84 84) u102 102) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2297,Z5784,Z2297,Z2297⟩,⟨Z3323,(R Z7118 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z631,Z4431,Z631,Z631⟩,⟨Z1639,(R (R Z5320 u90 90) u91 91),Z1639,Z1639⟩,⟨Z2482,(R Z6639 u44 44),Z2482,Z2482⟩,⟨Z3566,(R Z7589 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1849,Z1849⟩,⟨Z2675,(R (R Z6794 u4 4) u68 68),Z2675,Z2675⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R Z5004 u102 102),Z1123,Z1123⟩,⟨(R u57 Z2093 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6901,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4314 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R (R Z5832 u56 56) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z676 u30 30),Z4486,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1689 65),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z6724 u4 4) u68 68),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3614,(R Z7646 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z917,(R (R Z4663 u56 56) u120 120),Z917,Z917⟩,⟨Z1893,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1893,Z1893⟩,⟨Z2748,(R (R Z6815 u4 4) u68 68),Z2748,Z2748⟩,Z3863⟩⟩,⟨⟨⟨Z268,(R Z4182 u84 84),Z268,Z268⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u44 44),(R Z5710 u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6942 u44 44) u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4339 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1499 u125 125),Z5243,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),(R (R Z5979 u4 4) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7335,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z707 7),(R Z4528 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u50 50),(R Z5390 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z6745 u4 4) u68 68),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3689,Z7788,Z3689,Z3689⟩⟩,⟨⟨Z983,(R (R Z4723 u56 56) u120 120),Z983,Z983⟩,⟨Z1936,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1936,Z1936⟩,⟨(R (R Z2795 u50 50) u56 56),(R (R (R Z6835 u4 4) u44 44) u68 68),(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,(R Z4942 u90 90),Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z5596,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),(R (R Z6861 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4244 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5098 u84 84) u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2279,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2279,Z2279⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7027 u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4387 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u127 Z1588 127),(R (R Z5295 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2443 127),Z6359,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3525,(R (R Z7448 u28 28) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z774,(R (R Z4580 u56 56) u120 120),Z774,Z774⟩,⟨Z1818,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1818,Z1818⟩,⟨Z2649,(R (R (R Z6779 u4 4) u68 68) u80 80),Z2649,Z2649⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z4987,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2061,Z5634,Z2061,Z2061⟩,⟨Z3018,(R (R (R Z6878 u4 4) u44 44) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4279 u90 90) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,(R (R Z5148 u84 84) u107 107),Z1353,Z1353⟩,⟨Z2316,(R Z5794 u107 107),Z2316,Z2316⟩,⟨Z3337,Z7147,Z3337,Z3337⟩⟩,⟨⟨Z644,Z4443,Z644,Z644⟩,⟨(R Z1653 u80 80),(R Z5327 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2502 u80 80),(R Z6691 u44 44),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3572,(R (R Z7593 u28 28) u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),Z4636,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1861,(R Z5466 u91 91),Z1861,Z1861⟩,⟨(R u114 Z2695 114),(R (R Z6800 u4 4) u68 68),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3833⟩⟩,⟨⟨⟨Z194,(R Z4151 u84 84),Z194,Z194⟩,⟨Z1127,(R Z5010 u102 102),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z5680,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3106,(R Z6922 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),(R Z4321 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),(R (R Z5197 u90 90) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,(R (R Z5847 u56 56) u120 120),Z2348,Z2348⟩,⟨Z3417,(R (R Z7297 u28 28) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z684,(R (R Z4504 u56 56) u120 120),Z684,Z684⟩,⟨(R u65 Z1698 65),(R (R Z5366 u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R (R Z6731 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,(R Z7692 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z932,Z4667,Z932,Z932⟩,⟨Z1914,(R Z5492 u91 91),Z1914,Z1914⟩,⟨Z2757,(R (R Z6820 u4 4) u68 68),Z2757,Z2757⟩,Z3873⟩⟩,⟨⟨⟨Z284,Z4199,Z284,Z284⟩,⟨(R u71 Z1171 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z5715 u102 102),Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z6974,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4350 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1541 126),(R (R Z5259 u102 102) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),(R (R Z6005 u4 4) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,Z7340,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z5395 u90 90),Z1753,Z1753⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z6752 u4 4) u68 68),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3712,(R Z7813 u44 44),Z3712,Z3712⟩⟩,⟨⟨Z1032,(R Z4911 u84 84),Z1032,Z1032⟩,⟨Z1945,(R Z5552 u107 107),Z1945,Z1945⟩,⟨Z2825,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2825,Z2825⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4080 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R Z4954 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5603 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R (R Z6866 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4258 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5111 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2283 76),(R (R Z5765 u56 56) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7063,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z609,Z4406,Z609,Z609⟩,⟨(R Z1600 u91 91),Z5308,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2463,(R Z6479 u44 44),Z2463,Z2463⟩,⟨Z3531,(R Z7512 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z783 u12 12),(R Z4590 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1830,(R Z5450 u91 91),Z1830,Z1830⟩,⟨Z2660,(R (R (R (R Z6783 u4 4) u28 28) u68 68) u80 80),Z2660,Z2660⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4111 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R Z4993 u107 107),Z1106,Z1106⟩,⟨(R (R Z2079 u102 102) u120 120),Z5648,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z3032 57),(R (R Z6883 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4294 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R Z5155 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2323,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2323,Z2323⟩,⟨Z3373,Z7170,Z3373,Z3373⟩⟩,⟨⟨Z650,Z4462,Z650,Z650⟩,⟨(R Z1657 u80 80),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2506 u80 80),(R (R (R Z6716 u4 4) u68 68) u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3589,(R Z7614 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z859,Z4641,Z859,Z859⟩,⟨(R Z1868 u68 68),(R Z5471 u91 91),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2719,(R (R Z6807 u4 4) u68 68),Z2719,Z2719⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5689,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u122 122),Z6927,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4327 u91 91) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,(R (R Z5211 u91 91) u102 102),Z1484,Z1484⟩,⟨(R u62 Z2358 62),(R (R Z5866 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,(R (R Z7303 u44 44) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z695,(R Z4514 u102 102),Z695,Z695⟩,⟨(R u65 Z1704 65),(R (R Z5373 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2590 114),(R (R Z6735 u4 4) u68 68),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3645,(R (R Z7737 u28 28) u44 44),Z3645,Z3645⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z4701,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1922 u102 102),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2767 u125 125),(R (R Z6824 u4 4) u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3877⟩⟩,⟨⟨⟨Z294,(R Z4212 u102 102),Z294,Z294⟩,⟨Z1182,(R Z5068 u84 84),Z1182,Z1182⟩,⟨(R Z2183 u122 122),(R Z5728 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3243 127),Z6986,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z493,(R (R (R Z4359 u56 56) u91 91) u120 120),Z493,Z493⟩,⟨Z1553,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1553,Z1553⟩,⟨Z2403,Z6053,Z2403,Z2403⟩,⟨Z3473,(R Z7355 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z723 7),(R Z4554 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨Z2623,(R (R Z6757 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3718,(R Z7828 u44 44),Z3718,Z3718⟩⟩,⟨⟨Z1046,(R Z4919 u84 84),Z1046,Z1046⟩,⟨Z1950,Z5561,Z1950,Z1950⟩,⟨Z2863,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2863,Z2863⟩,(R Z4052 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31513 ok31513)
