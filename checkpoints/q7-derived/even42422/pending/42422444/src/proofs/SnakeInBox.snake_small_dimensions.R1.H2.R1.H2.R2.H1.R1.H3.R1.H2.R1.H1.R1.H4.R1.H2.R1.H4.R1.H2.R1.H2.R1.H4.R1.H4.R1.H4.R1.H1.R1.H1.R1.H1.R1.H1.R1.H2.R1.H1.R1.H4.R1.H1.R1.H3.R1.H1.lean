import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s35165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 102264782798906) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 981890278997311552) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 8559964867118130970636) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9740205152083120300038) (lf 3391869) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727112241161) (lf 8412634117704157593628) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 136354877866086) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 1044931880506163220) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 94567060553772) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 868392) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1103503965234642976) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 882802294323183642) (lf 1941693) (lf 1941693))) (node (node (lf 120409073868947) (lf 16644104312) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 109956800512052) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832853149) (lf 7305586267904576503816) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 111063023878218) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335429) (lf 3342681) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 10201415764) (lf 3422855203) (lf 3422855203)) (node (lf 918844288368394372) (lf 136352864600136) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999238) (lf 792723703766220812) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1155085) (lf 102264782405643) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 1116978477548781596) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 16443179131) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317388120144) (lf 5903651740395191353366) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 46732801122309) (lf 136348502523956) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 1008900880973856812) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 134701986955306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 1071953479075741728) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 125353654567012) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 1026940568519524404) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 7674593206973476683784) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 999907980739330118) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 85765396955164) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177416278150) (lf 1008918473831350348) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032777) (lf 8560181039900245147660) (lf 8121032777) (lf 8121032777))) (node (node (lf 918828891447050372) (lf 10470088732) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577771) (lf 864793387331960872) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124497688531337228) (lf 96766419443724) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007219) (lf 7674611229068567592982) (lf 2007219) (lf 2007219))) (node (node (lf 152834129715206) (lf 1116998268757737483) (lf 152834129715206) (lf 152834129715206)) (node (lf 104465954128022) (lf 8043699245025388494892) (lf 104465954128022) (lf 104465954128022)) (node (lf 14698569875) (lf 134703463465030) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 7305793448880598712356) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 1026906487148806172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744817) (lf 9150503897146556252218) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564843680) (lf 999900281473581064) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506485) (lf 1071971072872398928) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 85767544537116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028805) (lf 1117018059967332436) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133265261609002) (lf 6272613642368306118676) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302663) (lf 125351036780555) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 1035937872303685672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 134701986791446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140754200461496) (lf 8560199059796312801302) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635278484) (lf 119852807913483) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105016045559963) (lf 8486484153190006341676) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002698) (lf 1103512766159634536) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326229) (lf 936849888703545382) (lf 3326229) (lf 3326229))) (node (node (lf 12819112095) (lf 11543969836) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 9150611983537613340730) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 5903624713299868942348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522881)))) (node (node (node (node (lf 548869) (lf 3539277) (lf 548869) (lf 548869)) (node (lf 106113677893785) (lf 1026926278358106176) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926681079912863791333380) (lf 918844280784126024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 828747003226963980) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 109960357789828) (lf 3506557) (lf 109960357789828) (lf 109960357789828)) (node (lf 10920940888539839889416) (lf 1116978477548601372) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044945627757707400) (lf 1026940568922259546) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927759) (lf 8781505944386189901844) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 105557411659787) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 1035947767908483112) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730831) (lf 96768030105636) (lf 16040730831) (lf 16040730831)) (node (lf 17248805055) (lf 1044936278955327514) (lf 17248805055) (lf 17248805055))) (node (node (lf 8043618171440365453450) (lf 1026940568519524363) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893935505438) (lf 1117004865827602484) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 792721504474497032) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 882809992380973118) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 15302066276) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 9150593976835685220424) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1071983720075411622) (lf 792727002301153292) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217805837) (lf 10201235467) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 981879282806915112) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981896882577490058) (lf 1103472077786349576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 7305604289999667413014) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 102260219002891) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387172460461588500) (lf 837764095804915756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709085556937) (lf 134703329181764) (lf 123709085556937) (lf 123709085556937)) (node (lf 3252619) (lf 7674755349754201849888) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 1117019160754192486) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 1117015860944044084) (lf 1564847) (lf 1564847)) (node (lf 6510223393) (lf 101166882029576) (lf 6510223393) (lf 6510223393)) (node (lf 3195179) (lf 1044946176036372554) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902597) (lf 10469310492) (lf 29139809902597) (lf 29139809902597)) (node (lf 4899528773) (lf 9150621000632472748108) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 7305586274501646270484) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 139271) (lf 85769020735499) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 1008908577555300392) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 1103509461450686476) (lf 114912724082829) (lf 114912724082829)) (node (lf 134155586912434) (lf 891809493309505558) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 711652314142883974) (lf 112155823800331) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526425) (lf 9150503889449974857772) (lf 12953526425) (lf 12953526425)) (node (lf 6510256201) (lf 134705745166440) (lf 6510256201) (lf 6510256201)) (node (lf 3260685) (lf 101166882275366) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 94568200896552) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 119859250413626) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 7674728314962298044424) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7674755366246876266558) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 1035913683047710748) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416009) (lf 125358956118106) (lf 5436416009) (lf 5436416009)) (node (lf 893035) (lf 7305631310497920057364) (lf 893035) (lf 893035))) (node (node (lf 1695903) (lf 9329000488) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1008918473160097832) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 1103509462121775126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007707) (lf 6125039693076896153626) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 136347495596043) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 9150593961442522431532) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350227) (lf 6124949611188743929864) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277079) (lf 7674737338654227218470) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1116987275789402156) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 112163071557696) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 792714907673067532) (lf 128108474425541) (lf 128108474425541)) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 864779649745649816) (lf 112160387268684) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 112713432342723) (lf 1026930672914825288) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643239) (lf 7674539165976971395084) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 106507) (lf 85772107743243) (lf 106507) (lf 106507)) (node (lf 25841543503907) (lf 126454307012636) (lf 25841543503907) (lf 25841543503907)) (node (lf 50033081294923) (lf 9150612004428334268512) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 8191246162823429537812) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 425995) (lf 12013756563) (lf 12013756563)) (node (lf 12886352044) (lf 1117015860944044072) (lf 12886352044) (lf 12886352044)) (node (lf 14966972615) (lf 1103509463061299236) (lf 14966972615) (lf 14966972615)) (node (lf 17181687998) (lf 792723705108398112) (lf 17181687998) (lf 17181687998))) (node (node (lf 18143888236557) (lf 1026943867054456843) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 125351037141044) (lf 106115691405487) (lf 106115691405487)) (node (lf 1576312102422429726) (lf 792723703497785352) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3309861) (lf 1071961176730878014) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 1008926173499752538) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 112157300260940) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273498665) (lf 101166882062348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017453136398098442) (lf 123155503997024) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 1116987273641295912) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1103489669972656136) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 7010483406417541988374) (lf 1007699) (lf 1007699))) (node (node (lf 85772108734610) (lf 1026922976333217803) (lf 85772108734610) (lf 85772108734610)) (node (lf 12819308711) (lf 8412580083304722071596) (lf 12819308711) (lf 12819308711)) (node (lf 123159329751240) (lf 134703731834954) (lf 123159329751240) (lf 123159329751240)) (node (lf 3350935) (lf 101166882258980) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 85772107841564) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028256) (lf 105565599039546) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490641) (lf 909823890879496200) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 891820490707484740) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1116978477548240924) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 15301640276) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093924) (lf 6051225691885624573972) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385035) (lf 94567328481320) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 981890277923356712) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1103472078591655956) (lf 130305886871693) (lf 130305886871693)) (node (lf 958549) (lf 999900282413105174) (lf 958549) (lf 958549))) (node (node (lf 88520954929289) (lf 112157300195339) (lf 88520954929289) (lf 88520954929289)) (node (lf 136352328261784) (lf 94565114216492) (lf 136352328261784) (lf 136352328261784)) (node (lf 1549304248956256328) (lf 1103509465208782916) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3244303) (lf 909823892892762150) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 109961363914792) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 12483117114) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789603) (lf 8191246156226359771144) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7674755369545411149892) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 10847144907794660253702) (lf 105563585773596) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128106595147973) (lf 125359358771296) (lf 128106595147973) (lf 128106595147973)) (node (lf 893029) (lf 792724803814735892) (lf 893029) (lf 893029))) (node (node (lf 2214731789) (lf 837764097751072812) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 688168) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 1103472079396962336) (lf 5436465223) (lf 5436465223)) (node (lf 2105589) (lf 7010483408616565243930) (lf 2105589) (lf 2105589))) (node (node (lf 85232590831888008332066826) (lf 15033491552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 1116987273641803820) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 909823893161197610) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 119856968712244) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1116998268757901376) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7305577262904345001996) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453062808) (lf 1245268) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 112713432342661) (lf 123158724870216) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 828750301761896460) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 10201686056) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 981870487788011548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 1117018059967381604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657385143260479568) (lf 8781559987581718446100) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46731190509587) (lf 125351036878859) (lf 46731190509587) (lf 46731190509587)) (node (lf 1532083) (lf 136347495776296) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 101166210834470) (lf 1712209) (lf 1712209)) (node (lf 2105537) (lf 882802294725836832) (lf 2105537) (lf 2105537))) (node (node (lf 1279039888305635348) (lf 1117015860944044043) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581247) (lf 15301640244) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 6272640657369000624136) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 1044942877501489220) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1026943870544150624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 126457528238156) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 1044936278015803404) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552835717) (lf 837755296490422283) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532857727317475340) (lf 123151745187880) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 1103463281961631756) (lf 59928551661581) (lf 59928551661581)) (node (lf 679987) (lf 828753600967917590) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 105558753935371) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 8043681230626878980140) (lf 12819259543) (lf 12819259543)) (node (lf 5704933443) (lf 134705745100904) (lf 5704933443) (lf 5704933443)) (node (lf 3211529) (lf 909823892758544420) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 85772108202012) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421873) (lf 8043681238323460374586) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564942032) (lf 1071953477465128968) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375413) (lf 1044943977549987910) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 8412490002516081475612) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 1026940568519524436) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 7231817312605183361044) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81605370723245044590002182) (lf 1138728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 109956800512040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 1103503964429336596) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 7674701301061115166742) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349909) (lf 688135) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957909034) (lf 126455380754476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1549304248956256328) (lf 1103512763877933126) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 125354526933032) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 9150566947541339553850) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1876069) (lf 8191291192222633558024) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 8191291226307494019142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15503581351) (lf 900805693018800156) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 126459138850916) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 855780696156258324) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 981879282806915083) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 136347495596072) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 101165808181280) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 828753601236353050) (lf 2007277) (lf 2007277))) (node (node (lf 102814874558611) (lf 15301959780) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 12885426228) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 7305577260705321746440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 8560181056392919564330) (lf 3326235) (lf 3326235))) (node (node (lf 10625756950164884652048) (lf 10201415732) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 126456722931776) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 8559955859918876213260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3440973) (lf 90117) (lf 90117)) (node (lf 106113677910169) (lf 105563317502016) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042054213) (lf 9150566950839874437184) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 6051225687487578062860) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 918820093004709916) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 16643981418) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 94565113888779) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 16643981352) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 1103509462792863776) (lf 14027448523) (lf 14027448523)) (node (lf 1810621) (lf 891809493577941018) (lf 1810621) (lf 1810621))) (node (node (lf 6862900449933387776138) (lf 16643981323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 13422362676) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 5903651732698609958920) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 114361558761552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 136349643374676) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 981894677043822664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999206) (lf 7453223273088327909388) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 42333143965709) (lf 102264783069242) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816082649251) (lf 864785690750451752) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 134705744666728) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958563) (lf 792718206879088662) (lf 958563) (lf 958563))) (node (node (lf 10182836931262867980292) (lf 136347495333899) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 1026915279751774252) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 16443179184) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 1044936279357980704) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 1117018059967332359) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564859) (lf 1035947767908483124) (lf 1564859) (lf 1564859)) (node (lf 6510338129) (lf 8781397851398063046664) (lf 6510338129) (lf 6510338129)) (node (lf 3457321) (lf 1044943977013116998) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 837755296490520604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 9150593979034708475980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032745) (lf 7674755338759085572108) (lf 8121032745) (lf 8121032745))) (node (node (lf 918828892453707914) (lf 10469212171) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915460059301) (lf 102260219002920) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 134701986709516) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 101166882144278) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 109956800512007) (lf 10268893331) (lf 10268893331)) (node (lf 101167016493206) (lf 8265060173910305767468) (lf 101167016493206) (lf 101167016493206)) (node (lf 119860928987282) (lf 134704134553680) (lf 119860928987282) (lf 119860928987282)) (node (lf 3178765) (lf 7674728330355460833316) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 1035913686403563548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171377) (lf 12482936890) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214430625952) (lf 1044936277747367944) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522869) (lf 1044957171689521246) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 10469408796) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899512329) (lf 126450951569492) (lf 4899512329) (lf 4899512329)) (node (lf 109412288176133265261412394) (lf 792721505279803412) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1433735) (lf 126452897726504) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1117002666804314152) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1103489670912180246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905574121656) (lf 8560226081394077073430) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 828746454143238280) (lf 123154362794068) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916399583387) (lf 981879283881033772) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002650) (lf 5460866824533992112136) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 981879286968041516) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 1116994970223198266) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 6051198665889813790732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 123705863938201) (lf 109961364013128) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926681115941660810297348) (lf 9150503904843137646664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 7231817308207136849932) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1333122667058085896) (lf 119857237147676) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1044949476249747592) (lf 9150612001129799385178) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927727) (lf 7305793440084505690132) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 112155286732811) (lf 10403111059) (lf 10403111059)) (node (lf 11879694508) (lf 119853881704488) (lf 11879694508) (lf 11879694508)) (node (lf 13893198023) (lf 134702523777060) (lf 13893198023) (lf 13893198023)) (node (lf 16040845503) (lf 7674701303260138422298) (lf 16040845503) (lf 16040845503))) (node (node (lf 8043618172539877081226) (lf 119853881704459) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1432179870104141854) (lf 688180) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1576312652513886286) (lf 7305631303900850290696) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3277089) (lf 891817191635730494) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 15436284006) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 828755799320117260) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 10201686100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 1008900880973791272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 134701986676744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 7453178242589612261398) (lf 974931) (lf 974931))) (node (node (lf 86321931657349) (lf 12482723851) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819308723) (lf 9150422824656682041388) (lf 12819308723) (lf 12819308723)) (node (lf 1008921229322191048) (lf 107763951689796) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260675) (lf 792724804888477732) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 136348502524010) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564831) (lf 1035953265466703924) (lf 1564831) (lf 1564831)) (node (lf 1585320401457250336) (lf 855780695350951944) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 1044949474571255888) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 55528894308389) (lf 981870486713860124) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 1117004865827848268) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 7453160227091591118868) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 253969) (lf 1116978477548142603) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 102261695397928) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 1044912087619141644) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 936845489583292438) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 981896874993221643) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 11543412780) (lf 16711688377) (lf 16711688377)) (node (lf 8120967253) (lf 134706147819630) (lf 8120967253) (lf 8120967253)) (node (lf 3326221) (lf 855780697364217894) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 10200973352) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 123157785346106) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 8191237149027105013768) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 10846892702916925472774) (lf 1116978477548339228) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729796874249) (lf 126458467762266) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742821) (lf 7453205263087864905748) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695919) (lf 136348502523944) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 765696607303057434) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007675) (lf 6272613645666841002010) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 14630838362) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221098) (lf 8486529189186280128556) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350219) (lf 792710509358055432) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 101166882308138) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 109961363914804) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 828743704692031500) (lf 128108474425509) (lf 128108474425509)) (lf 3260741)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 1008894837821505688) (lf 13691453516) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 125907571876035) (lf 109958277005384) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 8559982881516640485388) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 85772108652572) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 10469851164) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 9150621011627589025888) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 8560181044298291658772) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1138740) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1035953265466703912) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 134701986922534) (lf 16040714439) (lf 16040714439)) (node (lf 15973728446) (lf 792724804620042272) (lf 15973728446) (lf 15973728446))) (node (node (lf 15944730714125) (lf 1035951068926492768) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 136347495596084) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321435) (lf 828752500516749320) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 891820490170613828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 1026940572009267290) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 1117004865827668044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032807) (lf 891809492638416908) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017453136196747268) (lf 774704907143184412) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351104630041640972) (lf 105557411659816) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 1103490769484300296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 7674566193072293806102) (lf 1007667) (lf 1007667))) (node (node (lf 83572884127876) (lf 102261695397899) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308695) (lf 9150449846254446313516) (lf 12819308695) (lf 12819308695)) (node (lf 123159329734856) (lf 134704134488144) (lf 123159329734856) (lf 123159329734856)) (node (lf 3449251) (lf 855780697230000164) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638221) (lf 774704908015599644) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 8043645209526441345082) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 936845488643768328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 1044942878038360132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 774704901304713244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 15435874388) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 6125012668180596998164) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385031) (lf 112159246352424) (lf 385031) (lf 385031)) (node (lf 103915460010125) (lf 1026926274868150312) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 134701986775060) (lf 121510062301381) (lf 121510062301381)) (node (lf 958517) (lf 1044936278686892054) (lf 958517) (lf 958517))) (node (node (lf 101715631349911) (lf 112159515033676) (lf 101715631349911) (lf 101715631349911)) (node (lf 1531963) (lf 1116987273641623596) (lf 1531963) (lf 1531963)) (node (lf 189122443116616) (lf 1103496271203270726) (lf 189122443116616) (lf 189122443116616)) (node (lf 3260687) (lf 936845490657034278) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 10201235496) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 136351925076026) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 8560181037701221892104) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 8560226106682844512324) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 8043645193033766928412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 126458870415456) (lf 110514274869385) (lf 110514274869385)) (node (lf 893005) (lf 828753600833699860) (lf 893005) (lf 893005))) (node (node (lf 5435957261) (lf 918828887084204043) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 119852807913512) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 1103475377931894816) (lf 6376005711) (lf 6376005711)) (node (lf 2105581) (lf 7231844337501482516506) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897410068490) (lf 15033171979) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 981886979388424244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 6124985639985762959368) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 936845490925469738) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 123155503644724) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 119859653066816) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 7453151215494289850380) (lf 130307497435301) (lf 130307497435301)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 119856968712276) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 125357748158536) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 7231844329804901122060) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 94568200896523) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 9150566931048665137180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 134699302215688) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522370664) (lf 8560226080294565445652) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 46732801122323) (lf 126452897726516) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466531) (lf 864785690750517292) (lf 1466531) (lf 1466531)) (node (lf 5436448841) (lf 1103490771497566246) (lf 5436448841) (lf 5436448841)) (node (lf 17249018081) (lf 891809493980594208) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635340) (lf 1117015862219309152) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575599) (lf 15435874356) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 792724803009429512) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 1071964475265761348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 1035951069798908000) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 13691076684) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047258185) (lf 8560145011103226118156) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552966797) (lf 837755301926486044) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351139264859242508) (lf 125351036878888) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12249124497688531386436) (lf 666609718919331852) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 792727002972241942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252017190627065862) (lf 12886007872) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12013854871) (lf 8265042159511796252716) (lf 12013854871) (lf 12013854871)) (node (lf 6107586627) (lf 127555160989800) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 936845490522816548) (lf 3227913) (lf 3227913))) (node (node (lf 6936696433977169445004) (lf 10470227996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 112162668904506) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 882806691161735176) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391797) (lf 1071965575314260038) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642914) (lf 774704904928591900) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436416069) (lf 119853881704532) (lf 5436416069) (lf 5436416069)) (node (lf 59930564976683) (lf 7305604288900155785236) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302667) (lf 119856096297000) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 13422362664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1103509461987557396) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 7674737329858134196246) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 1106004) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 136350985551916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 1103496271471706186) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 94568200962092) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 8412724206189379584058) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 55531981545509) (lf 8560226073697495678984) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 8560226107782356140102) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 109961632350236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 15301689444) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 882802293920530452) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 15033172008) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 1103489671583268896) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 792727003240677402) (lf 2007261) (lf 2007261))) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 981890277923356724) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 7674512142180183867400) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 7674755355251759988778) (lf 3375389) (lf 3375389))) (node (node (lf 10625756967207516225552) (lf 136349643374644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 12885770304) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 8781316788803793485836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 12886147136) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042086981) (lf 9150611986836148224064) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 6125012663782550487052) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83572078723204) (lf 3441021) (lf 83572078723204) (lf 83572078723204)) (node (lf 1333088032240467976) (lf 10469670940) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 936859236700815496) (lf 1008926170412744794) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960551) (lf 1044936278552674324) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403094675) (lf 1116987273641295879) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 1008926169741606952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 96768030056484) (lf 14027448519) (lf 14027448519)) (node (lf 1153055660864929980) (lf 936849887898239002) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8043492070650799079562) (lf 16644137080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 13690830900) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304989) (lf 792718205939564552) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 127555698294888) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 14630977626) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 9150566955237920948296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1044962122311188646) (lf 828753600296828940) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 24740957888517) (lf 105563317952576) (lf 24740957888517) (lf 24740957888517)) (node (lf 6862972516324592599178) (lf 94563637493800) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1103463281693196296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 828747003898052630) (lf 958547) (lf 958547))) (node (node (lf 10182981046450943836164) (lf 136348770959412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703204) (lf 1116987273641361452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085573325) (lf 12349472891) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7674737335355692335136) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 1117018059967332363) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325103) (lf 1117012562409111604) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 792727002032717832) (lf 6510338081) (lf 6510338081)) (node (lf 3522857) (lf 1071965574777389126) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 24741763391493) (lf 918820090991149084) (lf 24741763391493) (lf 24741763391493)) (node (lf 1646665) (lf 1026932872340865100) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 8781559983183671934988) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 12482723880) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 96766419492876) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 855780696290476054) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 13422878792) (lf 10671562903) (lf 10671562903)) (node (lf 104465954029718) (lf 8412634126500250615852) (lf 104465954029718) (lf 104465954029718)) (node (lf 5704818709) (lf 114361558327376) (lf 5704818709) (lf 5704818709)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 85772108382236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 102261695610938) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040483) (lf 7305766411889671651336) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 1071984267011932264) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 981870486713958428) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 136347495776340) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288167125515646877738) (lf 828750302298767380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695879) (lf 126453166161960) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 112155823800360) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 1103490770423824406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153058410180968632) (lf 8560289131788860375062) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635278472) (lf 125351037141003) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911276699) (lf 9150566939844758159404) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 5682227753418909384712) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211543) (lf 1044936279760633894) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1008900884732313644) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 900825484228100160) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 6124985642184786214924) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178821)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 13423018056) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943859833552900) (lf 13422461000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407277777123) (lf 7305604284502109274124) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 109961364447366) (lf 3383707) (lf 109961364447366) (lf 109961364447366)) (node (lf 1333122667058069512) (lf 123155772080156) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1044949476249731208) (lf 1117012562409242714) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076833839) (lf 8781532965983954173972) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 5637570571) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 1117012562409111592) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972619) (lf 1103489671851704356) (lf 14966972619) (lf 14966972619)) (node (lf 17181819102) (lf 8560181047596826542106) (lf 17181819102) (lf 17181819102))) (node (node (lf 1286173) (lf 1117012562409111563) (lf 1286173) (lf 1286173)) (node (lf 1432179320012783646) (lf 119852807913524) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913153249393756454942) (lf 7674566185375712411656) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 936853187909517374) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 1245290) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 1117002666804592712) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7047274597) (lf 7453250294686092181516) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000833945388945089052676) (lf 1245319) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 1026915279751708712) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 134702523547656) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7674539171474529533974) (lf 974899) (lf 974899))) (node (node (lf 702645114753925252) (lf 981886979388424203) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416606375) (lf 105564659515436) (lf 12416606375) (lf 12416606375)) (node (lf 114912791199944) (lf 134703463399494) (lf 114912791199944) (lf 114912791199944)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 136347495776267) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 1117018059967332404) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 882802293115224072) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 1071971072335528016) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 55528088969221) (lf 1026906483658653724) (lf 55528088969221) (lf 55528088969221)) (node (lf 40136939708425) (lf 14630469716) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 7674521155976508391444) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385041) (lf 1116978478823964700) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 1116994970222805032) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 693635714730115092) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 1044931880640380950) (lf 991349) (lf 991349))) (node (node (lf 84122774184073) (lf 1026932871938015243) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 1008900880974118956) (lf 16711622809) (lf 16711622809)) (node (lf 8120868937) (lf 1103490773510832196) (lf 8120868937) (lf 8120868937)) (node (lf 3162383) (lf 882802295128490022) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 102264782405672) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 125356808634426) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504023779) (lf 8560172030501967134728) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 8191246189211708604484) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 837755299711893532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028745) (lf 14630600794) (lf 7047028745) (lf 7047028745)) (node (lf 7315742797) (lf 7674566191972782178324) (lf 7315742797) (lf 7315742797))) (node (node (lf 927837191354269830) (lf 136348770959400) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 7449468967) (lf 112157300195368) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 909811794976522266) (lf 1695823) (lf 1695823)) (node (lf 1007725) (lf 792721505682456602) (lf 1007725) (lf 1007725))) (node (node (lf 50031738740763) (lf 14630871130) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221082) (lf 1026915280154820652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350171) (lf 7305541231908302716936) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 882802295396925482) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 10201235508) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 12885590080) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681093) (lf 7010429357724455305228) (lf 130307497681093) (lf 130307497681093)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 1008911880453079196) (lf 981896879154085964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311491) (lf 1117002666804412488) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 6051252709085342334988) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 10201653288) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 136349911810076) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 1117015860944126048) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 8781541973183208931348) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7748434236364146507923) (lf 119852807651339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1117018059967332392) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 101166210785318) (lf 16040845519) (lf 16040845519)) (node (lf 2105593) (lf 828753601639006240) (lf 2105593) (lf 2105593))) (node (node (lf 18143888187405) (lf 123152416636939) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575611) (lf 14630469684) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 7305649318299359805448) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 909834888680128580) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 1035947771264024666) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 123158993305676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274537) (lf 1044931879969292300) (lf 7047274537) (lf 7047274537))) (node (node (lf 95118293049477) (lf 85765396856843) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351139264859291684) (lf 426024) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 59928551710733) (lf 1103496267042521096) (lf 59928551710733) (lf 59928551710733)) (node (lf 811091) (lf 792723704437309462) (lf 811091) (lf 811091))) (node (node (lf 85771907383428) (lf 102263910383674) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416508055) (lf 900814489111822380) (lf 12416508055) (lf 12416508055)) (node (lf 1728595) (lf 114361021456464) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 882802294994272292) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682637) (lf 864776900563173404) (lf 121506840682637) (lf 121506840682637)) (node (lf 21475368992) (lf 9150449853951027707962) (lf 21475368992) (lf 21475368992)) (node (lf 123709890896033) (lf 999895883427069960) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506477) (lf 936857586492899398) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 7527046286976412385308) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 868436) (lf 7047028807) (lf 7047028807)) (node (lf 136355080093896) (lf 6272586620770541846548) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 647199) (lf 112155286634507) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 105560230330408) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 96766956363796) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 7305766419586253045782) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462601) (lf 1117004865827602439) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576050203) (lf 123156845821996) (lf 34638576050203) (lf 34638576050203)) (node (lf 189124053729352) (lf 1103503967784779846) (lf 189124053729352) (lf 189124053729352)) (node (lf 3293455) (lf 1044931881714122790) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1245224) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 8412697184591615311930) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007331) (lf 8781541966586139164680) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 7674755370644922777670) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 8412580074508629049372) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 15033253984) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 792727002838024212) (lf 892973) (lf 892973))) (node (node (lf 2214731785) (lf 94567060373548) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 125351037141032) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 134701986873376) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 7305631313796454940698) (lf 2105565) (lf 2105565))) (node (node (lf 102815008792731) (lf 15033524320) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559227) (lf 102261695397940) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253867210) (lf 792714907404632072) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 1044931881982558250) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 125354526933044) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 123158187999296) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 7674512144379207122956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 125354526933076) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 126457259802696) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 7305631306099873546252) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 94568201674796) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 134700241739798) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317522370640) (lf 8781587009179482718228) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 46731190509573) (lf 9329000500) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466515) (lf 11543150636) (lf 1466515) (lf 1466515)) (node (lf 6510223437) (lf 1103509463195516966) (lf 6510223437) (lf 6510223437)) (node (lf 17249018049) (lf 936845490254381088) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279038238836817932) (lf 125353386131556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 868404) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 828753600028393480) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 909835988191756358) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902627) (lf 125354526982244) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486430125394151096454) (lf 136353133035596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258153) (lf 7453376395475658784780) (lf 7047258153) (lf 7047258153))) (node (node (lf 774704907278172292) (lf 864776894657298443) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 126450682724392) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 693631316683603980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 7305676347593705472022) (lf 2007267) (lf 2007267))) (node (node (lf 1252017190627065862) (lf 12885426187) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819161239) (lf 9150485875051465343020) (lf 12819161239) (lf 12819161239)) (node (lf 6107586579) (lf 134706147754094) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 1044931881579905060) (lf 3260681) (lf 3260681))) (node (node (lf 8117288054694580748428) (lf 981870490875019292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389089) (lf 8412634134196832010298) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564941984) (lf 891813890416492552) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424565) (lf 1044946176573243466) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 9150359765465805717532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1117012562409111636) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 8559982885914686996500) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 123151745089547) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1008916274136809512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 1103469879702585366) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264583272) (lf 8560181045397803286550) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715631349897) (lf 688139) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104749883086422042) (lf 8265123224305089069100) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 1103503968455868496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 864785696656195628) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 5534689831825006821388) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 8560289158177139441734) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 8043681221830785957916) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 136354743648356) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 891809493175287828) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 15301640232) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 1103490771094913056) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 7453250302382673575962) (lf 2007229) (lf 2007229))) (node (node (lf 120409073885339) (lf 15435874315) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 1026926274868150324) (lf 12953559197) (lf 12953559197)) (node (lf 15101305051) (lf 8191020976244990836744) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 107764488994884) (lf 3440925) (lf 3440925))) (node (node (lf 88521357631641) (lf 12483493946) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 6272568601973985820684) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 981890282084319296) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 1116998268758081600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 6272586616372495335436) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 900803497552822404) (lf 3473789) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1333122667058085924) (lf 1008892084881096732) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8560226109437932765320) (lf 9150593986731289870426) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960495) (lf 7674701299961603538964) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 1026940568519524392) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 134701986906148) (lf 14966989007) (lf 14966989007)) (node (lf 17248936159) (lf 999900282681540634) (lf 17248936159) (lf 17248936159))) (node (node (lf 8043618172539944263818) (lf 1008926172627337306) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893935505438) (lf 981896874993221684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 7305604282303086018568) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 130854233178222) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 15033630816) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 1008916274808094792) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071984270166769830) (lf 7453232280287582666764) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 42333143932933) (lf 10201653332) (lf 42333143932933) (lf 42333143932933)) (node (lf 783720904639398026) (lf 11543085096) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 1103464381204840456) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007735) (lf 7010456384819777716246) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645083369476) (lf 918836583665713163) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1387172460461703188) (lf 8043618180232095678508) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709085573321) (lf 134702926528574) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 8560181050895361425440) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 1117018061242564708) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1026943867054456884) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 7305676339897124077576) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 936859784979284042) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 85767544438812) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 1035940071595622476) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 792716007721582612) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 139275) (lf 981870486713761803) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 981886979388424232) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 1103496267310956556) (lf 130306155323595) (lf 130306155323595)) (node (lf 1728691) (lf 882802294054748182) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 13422911560) (lf 10671546515) (lf 10671546515)) (node (lf 104465551376534) (lf 918828889097732140) (lf 104465551376534) (lf 104465551376534)) (node (lf 12544308434414017740820) (lf 134705074077790) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 828755801064947750) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1116978479696379932) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 1116994970223018042) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 7305793433487435923464) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 8560181067388035842110) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 1026906483658752028) (lf 56627600613411) (lf 56627600613411)) (node (lf 7047094345) (lf 123159932829786) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 7231844334202947633172) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 7113867275) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 13690830888) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132620) (lf 1103496267982045206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007723) (lf 6051252716781923729434) (lf 1007723) (lf 1007723))) (node (node (lf 828750302635262088) (lf 7114227723) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911211163) (lf 1008900881645305900) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 5903588682303826657288) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227927) (lf 1071957877524906022) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1026915283241828396) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 109964048269376) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304034852) (lf 6272559594774731063308) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195205)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 123708011454617) (lf 1008916277895102536) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115943860034904068) (lf 981894675970031688) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608643271) (lf 7453178237092054122508) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1138699) (lf 85771235328007) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 125354795368476) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 7674737328758622568468) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 1105972) (lf 14161207443) (lf 14161207443)) (node (lf 12886352046) (lf 123152416636968) (lf 12886352046) (lf 12886352046)) (node (lf 16040714443) (lf 1103496268921569316) (lf 16040714443) (lf 16040714443)) (node (lf 17181819070) (lf 7674755346455666966554) (lf 17181819070) (lf 17181819070))) (node (node (lf 18143888236565) (lf 1117012563684425818) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 123151745450036) (lf 12953575611) (lf 12953575611)) (node (lf 1576312652513787934) (lf 6125057697579801018376) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195173) (lf 1044939578966605886) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 16644243576) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 13690896460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 8191120057635816423436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 1245323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 94565113888808) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1103486371437723656) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 792721505414021142) (lf 1007715) (lf 1007715))) (node (node (lf 702645114753925252) (lf 1008908580441292858) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416606359) (lf 8043645201829859950636) (lf 12416606359) (lf 12416606359)) (node (lf 123159329751244) (lf 108863463317574) (lf 123159329751244) (lf 123159329751244)) (node (lf 3326211) (lf 792727003911766052) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 136348770959466) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475369022) (lf 136347495776308) (lf 21475369022) (lf 21475369022)) (node (lf 123710025212065) (lf 891809492369981448) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391789) (lf 1044939579503476798) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 85769020833820) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436416071) (lf 15033172052) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 5903651739295679725588) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647185) (lf 94560953106443) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 12885426216) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 720657312494387220) (lf 121509793849485) (lf 121509793849485)) (node (lf 958565) (lf 1071953478404653078) (lf 958565) (lf 958565))) (node (node (lf 101715094462613) (lf 1035940073810214988) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 1026915279752036396) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967241) (lf 1103496271069052996) (lf 8120967241) (lf 8120967241)) (node (lf 3211535) (lf 891809494383247398) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 105563317338152) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 126456320278586) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789635) (lf 7674737322161552801800) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 8560181070686570725444) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 10847144904496058220550) (lf 9150422815860589019164) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455614661) (lf 136354072559706) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 792723704303091732) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 94567060111404) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1117004865827602472) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 909811795379175450) (lf 5436465227) (lf 5436465227)) (node (lf 208915397509228) (lf 828750302701420570) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 85231410240267290920763402) (lf 15033171975) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 9150611975841031946284) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 5682263782215928414216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 891809494651682858) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 1245236) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 981890277923520576) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 7231790286609372577804) (lf 125909316706469) (lf 125909316706469)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 1008911880453079192) (lf 1026932875427872844) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840344261) (lf 119860189937736) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 6272613637970259607564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 614411) (lf 10200875019) (lf 614411) (lf 614411)) (node (lf 58827831861283) (lf 8265123215508996046876) (lf 58827831861283) (lf 58827831861283)) (node (lf 99739700883462732043010058) (lf 9150621013826612281444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449944145) (lf 7674755343157132083220) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 123154631229492) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1117019159478976552) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092566125297862) (lf 134702523793446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105569) (lf 101166882226208) (lf 2105569) (lf 2105569))) (node (node (lf 10477894764999764770828) (lf 1117015861950873696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575583) (lf 15033172020) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 7674584199774221926408) (lf 15101321423) (lf 15101321423)) (node (lf 3227943) (lf 936856486444400708) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 119856968843354) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 125358016593996) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500754985) (lf 936849886958714892) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112710479093893) (lf 85771235524636) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351139264859291660) (lf 119852807651368) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 44535388872717) (lf 1103509461182251016) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 792724803948953622) (lf 811059) (lf 811059))) (node (node (lf 85772108734596) (lf 1116994971498381370) (lf 85772108734596) (lf 85772108734596)) (node (lf 12819259559) (lf 109962706092076) (lf 12819259559) (lf 12819259559)) (node (lf 6107603027) (lf 134705074012254) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 891809494249029668) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 918820096091717660) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 109963645616186) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345375905) (lf 1044931879700856840) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 999907981276201030) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 774704903452196892) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528713) (lf 16643981396) (lf 4899528713) (lf 4899528713)) (node (lf 136355080077512) (lf 828747003763834900) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647215) (lf 1105960) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 1116998268757737512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1103490770289606676) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 7453340372176197894166) (lf 2007269) (lf 2007269))) (node (node (lf 88520954912905) (lf 1117004867103031372) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 125355869110316) (lf 32439015923739) (lf 32439015923739)) (node (lf 189124053827656) (lf 1103509465343000646) (lf 189124053827656) (lf 189124053827656)) (node (lf 3326223) (lf 1071953479478394918) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 123155503644712) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 981886980462428218) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1035953273856082082) (lf 7674755336560062316552) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 8560199086184591867974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503515811) (lf 9150449837458353291292) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 136354475212896) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 101166882127892) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957257) (lf 11543863340) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 7114227752) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 134702523744288) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 792723704705744922) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 1116994970222805044) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 7231790284410349322248) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 1044936280029069354) (lf 3293467) (lf 3293467))) (node (node (lf 10625612834976808796176) (lf 126454038577204) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 125357211287616) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 8191020978444014092300) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 126454038577236) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649893058) (lf 13422641224) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143297191) (lf 7674566187574735667212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 10201686068) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 9150611967044938924060) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 134701181263908) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522337872) (lf 8781695095570539806740) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 46732801187861) (lf 136347495333895) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 981879282806980652) (lf 12550824099) (lf 12550824099)) (node (lf 6510223433) (lf 1103512761730449446) (lf 6510223433) (lf 6510223433)) (node (lf 17248821441) (lf 1044931881311469600) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279039888305586188) (lf 125351439925259) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325103) (lf 16643981364) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708908190) (lf 7305658325498614562824) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 936857585956028486) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 774704900767809564) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035937878814244998) (lf 9150566957436944203852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738601) (lf 7674737324360576057356) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918820095354028164) (lf 85767544340491) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318390292621) (lf 136347495333928) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 1103472078054785036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 7453250300183650320406) (lf 2007251) (lf 2007251))) (node (node (lf 152833659912198) (lf 105560230330379) (lf 152833659912198) (lf 152833659912198)) (node (lf 104465954128038) (lf 918828887621337132) (lf 104465954128038) (lf 104465954128038)) (node (lf 14698569923) (lf 134703329247300) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 1044936279626416164) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 1008892088639291420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 918836585679126586) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 936849886690279432) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473717) (lf 1044949475108126800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 125355399856260) (lf 918820090991247388) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 1117015860944044116) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 6051252713483388846100) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695883) (lf 125353386082344) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 1026930672914726952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1103472078725873686) (lf 130305886822541) (lf 130305886822541)) (node (lf 140754200461544) (lf 7674755344256643710998) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 720660063086346376) (lf 1138772) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105016045559979) (lf 8412697176895033917484) (lf 105016045559979) (lf 105016045559979)) (node (lf 50033349713947) (lf 1103509466014089296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 909828290939273254) (lf 3277077) (lf 3277077))) (node (node (lf 10805829783) (lf 94568201224236) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 1026922976736215098) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 5682263784414951669772) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506497) (lf 8560226109981379395658) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57727112241189) (lf 112160655638556) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 15435907174) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 936845489449074708) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 15435874344) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1103496268653133856) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 8560054946807259938842) (lf 1941725) (lf 1941725))) (node (node (lf 120409073901723) (lf 15436177510) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 1116998268757737524) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 792716006916276232) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 108864000622662) (lf 3473693) (lf 3473693))) (node (node (lf 106113677910173) (lf 1035930179077980218) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412161093) (lf 8265123235300205346880) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 7674521151578461880332) (lf 1892455) (lf 1892455)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p35165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a2475181b21d343a8887b10da1cdc3f9807b001210b2255c09f0955458e03882f301d9458622f8520a2bf43bc0fd515d83a6024c87e515b81d60c2a8acc03b015d4556277806507ca45528abc06522ab114c217515381b21d4439d807c8eaf1d5c06c413d80ca04f28a8c1030269453e073830a8937197424d514d8e76203a394c0650e51452e06c875310b21f4c1c651498e9a03628a3c35507194516855826ca2870e0c1a3514180ca09f401f8078870f0d541c3513f80ca0104232807aa27b071c073913b871642de1d6830e8f37019486b88350f3609ac0098007216d435e032873f0ed6435a89cc8590fa544de1578308a26b04040e8809506aa05bc88f91338ece1dca85dc01901b242ec39247ad906a1eb2898c06f03da05223f4c86d0fd144be11482dc8ff31f5c3fc512d87760c3a3bbc7d5106a1dda895c057058a44a611482588e9f1d3c06c50bd86aa036485e816ea03b0364290901d0e99449e19883d6a24b05641a8512380ca03bc055807b22431cec3a3511f820204ea14cc35505314476073830ea127025414c47a1a1261e823dec7bd10ea1f6c1da511b822e057a88cc7670f11445e40987d70e9510ee039850507d210ea88ac05b0265444e179830ea1cf026416590e6a223083c2e149f993f2443e510811f13894436165830aa2171b74884c6ef10e2220c44051078f7e1e8e43287a290e721d443947558eaa036240ac883102944163698315064d440e10683d6a2030c54192475b8eb621f439c50ff82a2021287ec101219d43ee28480eca1f3089c12c50eb8da643aa87bc15d21eb0ef410850eb862a43aa3d4c29b01b242ec3d447a790f61e9a879c2230c1209ca878c86d0f2d43be3c4873b90da1cea876c0670275433e03390cea1d70c94848835a8f8b22343e250e98da60c9484d86dc810f013c043474590fa1d127fec6bb0dde3ff443550e780ae02f286dc09500d2088c86d829b0f2a439643e87a88f2701a486d47318392064406c80ad0e9a21ec3a1472d8132013405e47238ff203643988756849b1e4c3cd87230e5a1cdc3fb824ca1c71d4406c472981b21d343a887230e521cdc3f9824d849a01f2870c0d9085e1d4486fc86d0fe543763cd88350fed436e111826ca1b30f9421a50d780f2001409d50d580a240ca869c09f21a3140c07650cda19a0362867c76301b11d9e4368766a19b1d9c43687508ec71d4c82e813a849b0024217424990f61d8a122c245049a092459150cb80ce00fc07a90c980f2429e06c90a70e6d1dd642c8774a18f092c63850c58fde1e12859d0b30f25430e0e8813aa183192c12f50bf90f61e4a3b8c87d0ee11fbe43d87eea17b1dc485dc87d0e9d42e63c281f8830f026c0c347698ed221643cc50b7827601e485ac763216721ec39b50b18f0e42be43e875a84c70274131504f813e413a856c72d0f35214e4418852a1571e6c06c872d0ea9098e17d82a884b7096c01082628317026c0c550a9844609aa0c5c10b0315429e43d874c811701b404548638d361cd639a8862a14b01cc1f4843ea147008c01a8258a02b014c80a487f90fe1bba850c09b0315424684887c4a13f08c411986c8a13b05ac0cc509b90e21eee44187ba8e6721cc39987db075d425637785ab212a2202370c6d50e3a0d2c3705099845600da84bc22900ae097284ac8831071424e39987daa12322343dc508f864e08b6377822d0f79208e411888d0ef542364468822a117208c446886ea1130db41b7831f054d421e3be908590ea1ef2841c0310066175a840c23705fa0a9a83fc37d0e0941f617c82a68e4314dc29e840700321f9443d8720a0f70db41b8809d04520bec15350798a22410a83bc39506d941d60368084a0370fc480d5073813e142c1f884aa989318b431c8c488dcb1c6c3725071a0c6376c22a8dcea0df0ddc1b8506d8a2207b42cf47cf90f61f3a835c0730d92187422150698e32419e1bd8704a0cb03a4109506388ce113c6e9506180e610ea043c06d02ae021a000c009000a0004278844f085a04f482fc7f520bb21643b4505b887a183e30786c8a0b3037c0728036a0af19c482ac6cf0bce414e3778847045b21d4442422b845608b4364505180e6142c21d504f8a1a12aa826c1df02a20842825c51501d941260848542a08f160c27350458a0e410e0f1859ea0831c74372503f806604d281ec1df02a2084a81dc06d02ba0212416c87b105940e60a58103025d40de2c184eaa06b038410a503380da120404450318d021c12817c6d50dc940b636a86e0a05716cc2838530a0530c3c813c0e7042940960368088a04701b423f8088a0430f24187501f8a421fbc80ec87b1015406e04f850b094516de2db85b50e0940662d885ad0e09403e04f83eb201d405e282807308de0fa421e500b8a0a402a80ac06d08fa0222809c06d0a0a11dc21e501180da11f4043500f8986140c251500d8a0a11dc21d500b88ee14c2804c6ef075e220444187d8a00f161c1bf8704a00b161c38250038dd2124c33690018ac23ffe37788231ffb223443f4ffb85fa0aa27fcc6e90cda124c3314ff78d9a1b742f18871108b220c4224ff5856a3fce37787b310ca221a7f8c6810b061c127f7c6e90926159a7f6c109022606fa7f5c52701d93fa608981849fcf19d43504fe58ce612ea7f1c67505693f8628d851f1885) (ReplayFast.packedGroup 6 0x195a8d8c05b23622192911c3c30e09488601d845f096e487e03d921da24202b285cc2492171472e02791caa43705548cb521985ee0c2290bc2f7061548561df9208a4270ba487152118b660852907c35503a605ba906c2cf21e5482e1dd920985ea0c3a1c9c39301d9481e17a81ef22f548160f7904aa40716a4290520187be10b28d2c1eb00de46928ffc14923fb00cc83051fb83f202b48fcc7450f0d47de1f78424a3eb0ce436451f38a22110a825c303209547c62888440a3df1d743a351ed83d6448a8f5c4690b52020487781f8a3d30fa48f3c51120c147960188132a3c70c541ac51e1896e02b28efc03504bd47762829060a3b716a40fc51d988e241828ebc6130885475687691d3a0ba1caa26cc76721850b5616a82d30e0906e60dc84d9017d47463f384ad081144662d281f9223243b28e7c7fb217147362a28124a397056c83a51c9a1da44cc0b851c787d2110a8e2c5ff0885470e39d807ca3831cdc85f826aa37f0f7c21751bd8a0a110a8ddc4db01810b6e28980ec85af0b6c38082d6a3730fa42388424a36f202c29051b580ae0b4c0d980bca36742342b051b1806204d28d7c249218546b608081c90e8e46ae3b390eca2ff17c412d517d89ae03021f7c3ef07da1b228bcc05705aa137c060517183aa1fea8b4c07922c342d4861515d8e2a40b28acc15722af013c83a514988f202228a2c8071109448e0818148a1e714c40de852ca1d74374217503f804640fa86dc06922891cc607887308e4314ec390505b80e6416a86cc4f722e10936035824ca197072c865479780d21e5a14cc095053141c607b91608937025c24d5063812e45a22c8c5010b213f96175915c911b01ac879488b89f24362444c0912245221e31590708277072c09d488380e645fa440c07322f904f60e5813c90fb13c48ab487b8122456243ac2e521b521b637590ea90cb016c12c485d88d2418a03ec06500f901e6032807880ff019403f407b80ca01ea040c0650101198e37386628ccb1b9c33246618dce198232fc6e70cbd159637485648ac31ba42b045e58d9e17920b7c09302dd09ae034826a815f024405740b3812202ca14dc095053505c6049817082e7024c0b9443180d610c2217c06b085d02ae04880aa8933025c24c442d80d610b221ac06b086910ce035843284df01a4137427380d209ca136c06904d909c60348270827f019c09f414180ce050224bc097092d02b604880ac81630244058485b8a3a3f92193c6d3064d0ca636983288a8f1b442a343258da60c9214ec09505391b7636686dc86b31bac1ac45678dd2159a2b1c6e90ac50d76375835c86b71bac1ad45e78d9e179a2f0c6cf0bc1178e36785e290b301bc8bc484790ea211a41fc88311011ebe44187ae8e4f21b4393481d90da20723aec86d0eb91fee43d91488fc721ec3fd47e18fc61f823e6c7e30f991f0e3f187c28f6f1f8c3db47a58fc61e923c1c7e30f0520f641f883c905320fc4144817907e205a403c83f100d1e0641f878090af219442b484d90ca2132402c8651009212643288488d77223435d4851911a21423ebc7d710b920de3eb883690431f5c41048138fae204a3f6c7d70fd920d641a885a909f20d44274791906a1e42419c8591065207e42c881e8f1721643c5472590fa1c923f3c87d0fcd1e3e43e878e8ddf222c377488591121bba440c8810ddd21ae44386ee8e5f221437746bb90d61aea00cc72f00311cae39580188e4f1c9c00c47258e4a0062861c10100ce430a8cfc1c9233d46a60269074a2031b4c88050ff80da43fa87bc1e121ed420604e9080a0fb027483e46e58daa1b92820c6d520814036039900c8947027c25140c581320312060c099018117de36b85f6894b027c25244a9813e12a213dc07104f50ab604e82ac854b027415242a7813a0a9a154c09d05510aae04e82aa8dbf1b5436f443d80e610f2046c06d011902fe04c80be817b026405e40c38132030a0a4c06f029117d636b85f48bfb1b5c2fe45f98dae17e22fdc6d70bf51b8e36a86e29fd3026c7f44185813606120c1c09b0305062604d8188887f01cc21f444180e61102828c3f120a1469e38b8704a34b0c0c87d51a38cfa1c128d0c06f009a43fa8cfc09301fe063c0b7519d8f7e1ece43287b2837b136c2db41bb837a1c0c0dd5183809a01bc8c14ff18e3e0dec7f8519b8d02138288fc1d300d2447a822c5b32089466602a812ca15306bc02a8136888701cc22147d5906a1f523cbc2eb03a60d54854838d07b31e5c43687d087a30f6437b83d090031f5c400519780a241d28bcc04f22f11dbe43d876e827703f409d408580e202148cac2f323270d2418751918066109a8c7c09b03d245ea8c6c24b1fed462e179830aa31300d42135011844e097a7fec14302293fee113825c8fa702747fd475380a64042044c06d00a202222afc55f1ff9036606c875310b21f4c1c55187809a40ea8c2c75301b1460e0aa8084a303014481d513580d244d28bfc479011145f628280eca2f7141c0765179829a02128bbc2f7061d1d7e42c875e8ec7019406c80650ec545d604a90cea2e71fbc39b517180ca025c391915490d321a48b7c7e30fc20ed28b6c4ad0a5945ae88c81faa2d30f9424d5167895a14ba8b2c7f10ffb21f43fe47f3813a0bc407644a7813e129a3a6c06501b21d3443d873700fa)) (q (ReplayFast.packedGroup 6 0x13bc2578497080e4ec63f487fea75f416421e53ad8a2610f29d5c61726254ea617c82c106154e9e26693a587d6128a9d1c571214140161bc9004a74315740b9539f83b60bbc1c6539d80ce07643aa539b834602f29ccc3f90d914e5e0a58148a72b15cc80d539385ca09ca9c8c05d084d4e3e02d85fa826f06a409b538d8a1e0fe4252538b90d6215c32f538990ae209a961c37525854e1e4fa89c1023e28729c2c07104f600b4076538390e221142f053819046066a9bfc3750e094df633d84baa0cf1c7c83351bd891246f4246537b809e022a9bcc5c70bc14cfe1cc933ea2071c043799102a6ef078496e53758e021bfc0e081bf00aa03029b1c5cd26c5451643588050981216e8a2885aa6e71a142e4865ea6e30dfc34080bb05b94dbe209841b006d464600f9190a6db0164062536b84764d36369934ca6d336747ad844d1eb94d9e7a38f5f0cba3d9a9b2c84710c126a64d4863511d948de91b807ca6c7192c2fa536187061c3a9afc09f013616042bc535d841e05829adc5290b854d6608b8546a6af0264015801d013604cc0e14e658b0e139a72bce651cae06446f54e618afa39829aac099013a0b7416b867f26654d4e42487bea68f0df404c809b268d4d468429100a69f397c0c88de2a5634ac4377534d845a4402884c6cd22114d2e2e385e29cc3027c04d85930af1395604e8e55269606440c98e60a697395404c809d1bce063c70b5109a2124d2632186dca68f161410681c0a68b124c32f53438c7a178a455c4930ac1227e449889f023e22aa9a0c63d11d94cfe38c87109dd318343644e538132026c7748e53032a381299ec86b0e6a1a6299dd25905bd4ce6431886a9dd721ac42485e09cab026404e809b1c0e3bac0ca8e54a66f215c330533585ba0374187526589ee4992999c01d005a097a998d2870cc1254e334867312a54cbe375883e86b31bac1ac49a18ce219a44d0532d8ce62212995c53109cd4ca618a908ea24300ec03d912110f54c9e10483d4a64b026404d858504160702708c195031e3842991c0dd06154c86422883f0d5e178a98fc2f9045e09ea98ed13f263742d4876531985e64c4a98bc05901810d66337829310fe1f141ac4235846a08dc36453158dee1bc418f86c9046e0dc2989c22704f54c46060837f017d48b61f4922ca61f13ec1f2860908694c363048432a617025c27c87faa6130bac0ed90e2a60f16942d48dd8a60b03dc79d53038b46163a980c2bf01814bfe0f3836703054bf60f080eca5f70f2418852f983c603b297bc51308814bd6178830aa5e7141429652f185e20af411482a4a5df19c495d52ed8a6e158a2f2c5c70bc94bae25884af1bdd49fe93f8660a5d31a6c973c73510ed494e929842c9423151450852e5807612c405652e38aba125a970c65d09314b7e29b9002a39b01248e652dd813a0bec07652dba01e37ca96cc5450aa51d6e23185450eb601ea96bc0fd0202377a3adc75b02494b5626d852ea2670444850416f81fa064c0e8816f226643b2969c05f0be2097a968c05f006d4b3e10f82b121254b3638b870ca597174c36452c989fe180421752c781d609ec0109024a567142c95950cd839643340a052c587060a3c1b552c3871e0c641b552c18b0e02ec0e252bfa57e2afc31e8baca57f190c31c8abaa57b0f6c90385c2a57717142f1471d8e3a1c1209bc105030504c609b801f02614ae632786dea56f1b4443552b5869e40b2959c3f108794ac63c1819c8853211c42a441f883e008c21452af90d61cd435052ad87d61082955c81711094aa6339927ca54f19bc43f88510cc54a9638f85b8a54721ac42b86648f8f1f1c8429104a54308341ea529d8b024a7294fc78111094a760be8576a537174401b52998a3a4a5e33984bca52b1aa42f052938ba2173c01b52918122025415b528f86ee1c12100c20101d94a3608f819ca51714642dc528986061c42943c85710d54a163e2877a86bb21fc18a87c506b94a0e18a835ca50308a4153527d812e024493e5279812e025493c527f90e6215293ec51d097949ee049809103e6066a93cc5c70cc949de29b8566832f024c04b8091032e12f43bfc8050efd49d603487f721be42b4871800f04d949ce04b84fb0ff549c604c80eca4df007c12c526d80b202fa935c4a709560fac81b526980b6097a933c7450fe149961f2845924c710bc8b9807ca4c3078c8bd525f80ce222c82f90eca4bb010c03380f124b604ec1248742a4b7065405552598dae097a92bc58503894956020844d085e494e8b9807a9c8b115c2318f929c7b39143048e3ca4a3013405f524f85ee49362848694a497026c2cb859301da00940c2524983ca042c0c152478d0213a2922c5711fd117062e086f50b7547e605591f903f1490e82086e50429408e0299022a483075c876523f820a07740d08182815f03cc02284b7015d48f60c18187022615d291dc055026548e62ad859e8c3300cc083810908860fd630c86c887e70fd41f986c8a17b025417390bca46f42cc136511fa23e1da4135523587de10821e7c1b5246a0f1e1e783c70e0948d60d985b7061e0c4407580bb0a5d46ee282843c85a30b448dd523386fe0c22918c04d21ce0b2c0608587037e0df4188522f83be05228e0c21d23824502916c471087948ae27987faa45301bc0f580eca44f16cc10b52258be2) (ReplayFast.packedGroup 6 0x36b4652cdc11b6a469a0d8c6f7036216f2477c13700da35d209bc44501ca038c039806d026e0f0c4778d79194a11246bb830f1b6a355429848ef826e115c4774d55a0ce0c2a477c0e300e601bc0368e83115a40840af43c380e60f0c22b941c878701cc0368d7b1af104de031813711de0f0c43248f18b4a36321e1c3c327b923be37e86f70e02162422280e501c614c42de83c7061d04de22280e500e601bc036813710ca23c46de8cad089236ec477853091e3219422280e500e601bc036853108ae35042318fb111df22b46da85b702c9219603988f108ae11a47da413780c604dc1e593dc826f162422280e500e604dc9f08dc102b221942de853108ae354c22f8d4c826f16242228705026e16f49ee8445279a01b46aa88ad089e0d3ca0688ee9aab11149e680731aaa3a44a06834f115935562c4807300da362c983897091df115422b8dda826f1c1407280e301c205641e482170b7214b4340830c80c7018c22b8136912b088c86d487b865216c69a985e6826f35c44b180630b6211140398027026e3a449f6846308d23f2c7da88f5280e170c7a2815911291e4e1728792826f258c6b880631aaa16cc037806d11de018c236846312c635c46aa85ad0b621114039813710f63f3a6dac0e5284121ee0398d5701ca038c012801b1f4621ec29684d50e0a0f0c919812c90f7038c8c9436384fa470209bc06308c6258c6b88d550b5a16c422280e501c601cc29681371a9a391418783c320620c2a09bc44501ca14b425689631ae2018c6aa85b30b5a16c40138dc1280e135426b870501c201cc038806f06c64dfc1e181371e9e3b2478d8e331e6e3c0c07a803b04fa45a21b1c07300e24f747a78f1b1c663cdc07a803b22821ce43a2887b015a0abc158818d03223dbc1c083631e0535562d8844501ca01cc7db8d5508c611a47e68fd9285216f40d894228b63038c039871f08ae36d42d88fa09b6b01cc9ee8d8588d23e7a031c963088a01cc036806311e236146e7845b1b8e36d438f93dd1b5d36d6036807311ea038c2e190211b5d3616478806d088a113c2248dc91b0a1c7c9ee8db29b0b23d403680e31203170c8108db283630564012801b036204b247ac0290036160c21048f180e601b46de844f1b7d018e6b889631b6a01bc03685b300c623be0b288ac80c7111407280630a590ede2248dae80c7258c6b88db500c60edc432c07300da32cc2248cb0876f0edc2d885ad01c601cc036886511de40646d783c3061d23be036807301c61a041858dae90cb1114071806d089211546e688650e0a1a041858dac90cb01b40718701281e21941bf837d061a36b2432c06d01c6009400d812d069e0c3c6d643b7804a006c01393df10ca496480c837f0269018e6b889631b6a13542228dc100c623bc071830f00e601b41db48ef80e601b480c83c3076f36dc22a8dae80c711146e084d509ae130c4b18d711b6a16cc2d885ad01c201cc038806f00da018c9bf9019076e0f0c09b8dab1b5e366c6c48d7f1b6235ac6c284f701e23f92152c1cb03f5018e6b884451b82135426b84c312c636d42d980e3061e4064152807300e201bc03680631b5e366c6c48d7f1b6235ac0e5809709ee03c4a048dab06c20d7c6c28da505ca43f2152cd71088a370426a89631b6a4064071830f004e501c26b806d004a006c09a837f054a372c47a88f111de240436886eb220a19a41164dcb9ad636441588da49b8300a400d86d7084936d622280e300e601b46e08dd1089e11246ec8dcb2852509c38f830f1b6950a6014801b09a61082a13c5bd284b056445654238e0a508626a852ca3df00a400d84250cfa10824b1d1ef27d6265c2a68962a83f1ab419353ed80e601c49f68f689d2311a42368fda9ae335c4039806d1af23a44a0ec4691d1d3a4603680731ae23a440378d7d0b66506e0af88ac9afb11149e64d7188ae35c44564d7b889e35ea6b8c06d1afa47bca0d8d71089e35ec2d98970a83701b403781f102bd50663fa90df20ba438ca0bc00d21d950562258dc8a827171c33585e2a82317342fb540f8cae19542e685faa81b038c32b867f06151cc60498730a8170bac3cd54078be249a29e7c7bb065147be9f594069deb17c49e74e1d832a47ba706ce0d1dea064c70e4e0d832a063c706489584fa2252a04c2eb2199501e2a78980a80b1a0405d84eaa8070f9424b540183a243f26c1c7bb064935be12591009acf35946b88d63032235ba6b2cd651ace064c6c14d65832a063c6b251ef815a47bc0925263802e001c93153ff808201ec9fec40927f71f9c39c53f9a4ce02b29fbc34b20814fd633f8704a7e70d348ae53f18fb20ed292ac3df24a94fbe03980711e9d4fb6039807100da113c2348d9ea7d745741a688aca5df4bbc9f4d35306494f9e38a86dea7cb1f9c2034fa1861e3e829f1c2730ed243b29f0c025003604ca9efc01b004e19f43408260a5830dfc96053dd81c60c3a9edc5810e094f66038806f07460c641a353d78cfe17f29eac07300e24f4e2e68624a7a301cc7bf53cf8036009c12f53cd81ca14c29e5c07100de0e641a2533b8dfa4cea9e4c73d0fea114c21693c7801201ea9e2c24d04d94f0e36186c704714f0615682a706324efe1bb836ca77b0f7c224842ca77708749dcc2ed04d94ede21780d704d9470e29091c3101d4ed6026808aa767))) (q (q (ReplayFast.packedGroup 6 0x66e25f88e710aa0ae433388c903361ba44c585930efd066e42a82b90da61bfc37986670126025c04886ef10d61e0c402819b24f612f40f893a3132912fe42a82b90da6199c04b8091100623e4481886b100a12fc20289669207024c04880950dd21bac4c5893302fa33ac1638cbc9007215415c866712064a443da87b3100e200c943d27d127f164c4ca48e790aa24fa0cbc911032e4a1c473885505721bfc3798667012e02444c8927d097a4a2c4ca4991900a2642943c8550572199c464893f250e1dfe4ca927d0efe49ea943c2b90dfe1bcc3338093012e02442dc85bd0a3207c425e877f0335239e15c84ad0dfe1bcc473817d0aee15e429f84a50a1e1c32473c8550da6199c049809713161ba4442882924ee259a401c6d313161ba443541979222215415c8667032e265493e88031012201442387b711cd49e636986eb10d52646369866710d61bac49948e790aa1b4c333886b0d5e239c4c8510f8d061a724c8c6670122025415b890291cf215433388f92686239a0cbc91110aa0ae437f86f30b7216f428c81f1041a083c0cb494d833623220cbc9110cce2324887819691f319fc4cf48d590e61b7242ac6670572215436986f3012e025446a92790cc6199434186b50e1a23e42c486e710d6400c402898924fa164c4c848f98de61c342c486e70cce19fc4359003100a23e493e859311f523ce324902f0662188a46ac6670dce233e369928690ab1b9c3698091012a233a15cc6d30cce024404a82b90cfe19f44a8885511e5233e7f982b685730ae43698667012202544a6868111fa267c42ac2b70dce3fca15cc6670572233c340895124f2171c42a88472686235215cc667012a024412882b90f6242143db86d3064a1acc37748cf8cce240c93c85c710aa211c9a188cea75b0c6419f534384964d0a9d1c5190b854a9e37392a690cf201c43352bb87321c3a318c631048e19e495d53938a8a049a9c1c031003e097a3a8c75100060044929537f86da0dcc1bb9080a6cb498c137530781ae10ca97fc6c7068548ce39b807aa44742d403d50f980a243e28fdc3df086147be28791c185fa1a5287ed263278943ce1119392a0fb1c5c388504b80b604d281acfbd1f8a19747bb50318cd219cc3388c449f6f18ec7db4fd988a636ea7e7c5cd0c413a46319864315c1221e74888869f9b0dc415e907a90bb3a4442e8dda9d23115c7484c2b9f6e30ac3218ade9f6f19143208b149f6b4d9434d4fb182264e8a7d0c06d20953bd6026903294af013c081814d025d295652a8a59080a295a12ec22904b93a2e2ea80369d070f8425784969c3b184c9d64dd9845e41f2432c8651e9d374618882f105bd3716025845d0bba1022526ca4d1b8a294c1258a589b8b090c1238a66949b28fc5268251148136fe104837d1b7b1c641ea4db585e609ea3c7c78f0f2935f61099067042135de33b85e092e31b642e293830db9256e4ad854b12e1258e30493b89203161c0e248f5834602fa460c0431aed0b3e2b9818480c709642fd40298052115c031896282df0d344c0406380521124227806d00c637240b7844501c623d46de89810e362402031c063059e22b46be820b1b6a23026dec54d12b536d6487811f12b53606363834682df018c08b806f00da05ba6bdc4c30a590f360ec90ec8053018c037802900da045c0b7c163115900a61e6816f00c611140398029003636d46de846908da3e7c7d18d81084617c46bd88d69b0301cc6df8e3301de01c47a784ad1b021ce48a08ef51e6d3606077807300e23d3c01e8745015a3bd40c681931af63cdc7818d812381370626184209b7f3704072801b21e6135c9884dbd82de0f346da80731c8936ee6dd845f08ca3f6a6ddcfcb08d63f3a6dac3c927b936360eb940a9a9b11946a64d878ce21bba6c0c073004a0bac1728f8b25fe3dba6bdc07327de219613e8f36879b0b3c031416f80e601b4031816f1b790d860ca836087030254111872486c303c4056416f80da01cc22280e10052006c4ad85490a8a15346e3842110ca0b3c0b78583042a084c1a78996859f01b40378117283505be8f7806d00e632cc0b78705079a40d438d898082df01b4039806f1b0203f40388d9f01c200941e28d7b21da1dac3ea816f1b0e060c1b083531b8a0bac1c6416f80da01cc0378d8101fa43b43b287450052006c21084ad02de35b405e82cf1b5d05be021816f032602cc1a982af070121964ad807300da15146e384450052006c210858723de01cc0368cb310ca36ba6c5c043032604926c2c75d0ee50d86070802506c135ee036807300de3604070802503ae07446e28d8706c306941b081829aef06548fd4d55896602b2652c04301e23872478c451282923be2c688370ed921969ee83cb8796488a2ddc37903090f0e3e1832883631db441b858e826f04dc6de84631f6104de22b84491b75018e03184450052006c4b185830b0a1084012801b026a01cc03681371af2118c745413788ae11246bb406380c604dc0d88865078623bc652858900da113c2dd88ad12e205644784ca580e601b42c48dcf0b4625c42ddd4250b7523be03984571b0906c6477845700c604dc4778d551afa162422280731cfa39140d88ca49ae31b7484d83269aab23bc09b845727a123be09b806d1b5235f403188ef026e01cc0368daf088a16240d8806d0892) (ReplayFast.packedGroup 6 0x2dc9ef449f8d8a1744a404063a93e161c33e837900c605f424f870906da0dbc36386c5064202742bd9089016e10749c781c2893f19f424f877ea657026404f80df2655018e031841727475174443d3a3110e315aa55c0310a8652aaa5fc31f06d552f6a2e93a3297e288aa2ecc4f28ba31da9ecc09b005a5202031c67d00c64f642c3867d2812532c04c80b7295652f2a65c3790d861b1c2a185fb02f241ea031c0350046173c03154c9894e531e286850f291553160f081bea9870db41b7809d063d530604d809d06dd52fe2a78a0ca97b0de418f803702f2520218fc31f064200daa5dc09b0132070a1b1c2eb06c5423e369908ea9730e541ea54b78a3e3f9aa5acfef1879510637486e719195026a2084e8a62b0bf4387508982fa0de4a4f84a10e124c54a049088a1030dac84086c8a967049485881f8a9631c641ca8710a95f21fc8468feea95b0fac25254ab8dae0c7c2e886c8a95319a433a8b62a91f19a4a4754a7a94e19b43378b48a94f2dc433d8c4a968f19a45a35479871e0c64a3c54a584860c92a51c6250c4652862899060a84719f4a11549f8dae19f4802549d8c561a6aa4dc22b04b1521618c83792909526618c83a306d9525e18c83a306d5525641f93f0a9271a0c34d54918e5a121aa47c67516e152161b6836b02ea05e46ec9484a91b0fac2544b478ce619d45a3548b8e2a1c325b6c6750ce22db26c1cff710e21adc6c154898d5a4fa2a43c05501791e0e33b88848efb1b4c3be8783210a1bbc3598326a90b0d1c9d6834d02912aae128824b1555520e128824b156152061b8836d05f60a9aa3fc251155151f618c839f06d551ee36a83190d9151e69d6834706920522a3bc7330db951d618c8372954709441258aa2a8e71b4441f5471a0a64de2a35c7c328d551be0b4828f06e151b6842946b8d5a0c92a34c251288d519e35e862095eb090c57a5465851e4b0aa31c3a70e214a6e2fe85f7083a4a6aa30c24b1549517e9a98328893f0de42bf849f02fa12fc2bb86c30d8e41ec1b685fb05f6133415381c1004e4ddaa2ec54d1831516e0738210a8b307c41da54578e1a1a0c32f40c580ae031225fc58106f212fa9ccc3f727310f0e1e186eea8ab152c6384b458cd62d1283bc375063241da647c5a7191d311662286790cee2d1a622cb6d0cf631125a2c66f0cda2d12a29c057017d5146202811f110a1ac419388170d72151a358c7c10f86205c37786b10a8d513e33b8970a89b0e8c3885393a726151a965c3192595512e1f8850b0949512624180530915511e37385c70cd6511682985e2a7171b9c2e3866b2715510e0f98a38a88312ac28184eaa117422c2b3543f806612aaa1ec37b0e3950ee36686cf175950e638a8710a86f0bc41565435806200cc15680eb0955509e07380e9284d50ce0b49282a86300cc0118132a85f1b5438d8704a85b07f4076542b87f212aaa14c3a30e25478e38c870ca12342448f153298dd6200e36993288d47143c17e94268ccb200c35186a50cca4e242b3480390fe4a8c8468802846f08dc11485f6a6c31a0c9b05427855a00d425554258a9a307aa11c41726c550861a0941f83ca042c0c2541d907e1cbc4389085283e1b72955d2ab0a8d506e2e39286981b421419448878a9e303242ec88710b9505608f89b4a31b18fc8c6540d8046097a38ec6d50e3950260718036a80f14a42dc5405882e17ea9f7c549183d4fb636686d117254f860ee80eca7bf107427550cd80ce4332951c6e725454f46178830ea6ff1b3c9bf53cd83e606629e4c54917054f1611782f905594ee623a86290ca14ece0828134a74715242a58c20a7431524506539783ba0852680c5a30b5234029bfc6e70cd64dfa9c9c6b9064d0d76375835ca6ff171c95152b18da2047c95853758ce232629b9c6690ce226725bac6eb0dce2dd29a1c54b173d4bbe31692eea38703dc8e151f981e247e288cc1cf223142f60e990bca3d703dc8f5533b80924e4a4b8c62f12e1230607888c0a61b1be499d530981ee4f22981c3e127654aee0349308a52303d40fc528b89e64c0a92fc1d924bd451e1739146a49707a4925511f85d6447a30cc5130c31436607b90d8a50f19c49a1527d8d8a4dfa7ecc5191fb13e8604c8fa09b1703fc6c5438180d20e02478c45911e1496e0ea93a0a44313fc98651e181e64782908c2f525f9418e021925a9f6303cc910429985ce0a62741c4fb093536c627b90628b23076c2c8488d85d22232445c06b1115222601d88888eff16043bf4ceb89de3a0a65ec1e9059d0d8602183609323161ca02494d85ee408249fc1df272d179633585e4926719a49b9490383c6484209dc067027523e638c92ba91cf07a47d848c9809a409242ac1e9248906e602a81b890771c54387482781d61292404c60921f9200e35a85668eff05f42bc44bf82fa15dc3638370897b024c04a92828573145417e80ec83373ce413e8db0832f24440cb877f100a20243c188550126025c2c4819b097a15944c58803119224fc41d858910aa0ae425686d30cce14742d5886b03e2240c25f9374900721540498091033a047c4b3477f90aa024c04b8589033612f42b2898b0572199c94344bd90aa0ae437f86f30cce024c04b8091104e20ac402878324fa12f44ca85190b8607c4106894c897f215415c866702fa164c4c8927d1329)) (q (ReplayFast.packedGroup 6 0x4bba42dc67310b5561e27f821d2b010d6e18a835aab0b11347e95053a0a635da973d2e70db94fae039807100de18943628346932f4fac4ad8996aacb187ca9754078b06501a984c4f12611451e0e99146aa2f02eca8b54fd8b0653f2a83c66b2a0d4de633593789f4307bc7d052f388ea4bca831c0f120c54a2638a9288aa0b1604a8254f18cfe5592a1dc6d3287524fe081893ea8331c6ca78506b87e641aa89ec2ef22791396033941889c7139437f84e2ab07151420555818c1243ac4b1525388be010403d413da612114c82e813d002a0014929557f812650023dec7bd22094c863679320aafb0c1c07655758e2e15f4aba5289a5121c32abdc6930e1d55e608f9104a13b01742105087a13a421c88241118e1e0bf498a836f02220612abbc2f725f10e761ce839b01d9440e38b839b0e1e0bdc88155758b2616faa5cc375297155ce3348673189555c617082df060e0ab2ab7c053011555b604c809f09d155ae0a18342aad31b141a055678ee21ce2ab2c5d104aa17da11bc2370559558e0ee90a0aac307140e081052229557e0bd81290385557601b81792985450e8a194769ffb05e40948ffc86bb0a4c1ae555b85260ad2aaccbed0a9a2f9a1b8c09b013a0dc2aabc6f70389553e04f954eaaab038c184550582f65412aa9c1e50291478602291e0aaa3079c850526f806249baaa7c3eb006d553600687faaa9703f4876554985f60ab25d7cbaf16490a6e32e829aaa8f0fdc25153ed8da64fb2aa2c2ff04f51dde07f920f0eee451aaa1c355139954562c0854102f65454a2b857aaa2b1604a8a8577094a05ec82c417782ee15daaa0d5330d9154fe01e807aaa7b0c541ac553b84864402a9cc3432a6f043c3644baf96ee0a4c5d755359676152c59a5533863654ca8bec05922f92cf659e8b690a922d4aa99c31d006d54c6283852aaa5f0c0413d53c9a7922e2aa96c0bb1cc954ae363833eaa531b4c1ae552784161702a92c54d176d548e9d08a188ea301ac3a8552180ba04caa8fc585285d547608381090d91546e0748216aa333d241408da8aa2f161c92355158b0215d2a89c34d067d0e4e28d8392aa23536c34f55058a8215da9e7d3cf10bd0e4e33992ae87230e441c953d98a7e129224ec49d208d49ae1bc831927b2018c38b949707461c3c1d382fd2a091276935849d209d543e2a68a1896972d2c2a68b36a84b509462a4c4d989a153460b550d898e1c12a85c40328e116c62d88324a893122ca249074aa0b541438b85850a4a54262dc85c30b2e0802a83c5c70cbd541601382a6a8c30944a3045638ac621faa81c7fd1019540638d94ff8c9a1b7aa7ec71b26b54ad638d92b4874f0de41d3817506d952be29b8c56a62b0e9498a836a8a4b14940765389a7123fbaa44c3fd0911520632f93890ac951b637394aea8d352242f14e8b8ba63a2a88bc34907a932162a58b4a92df18f458645e58cf219ac5b840638bca018c638896f00c617942a58c5092df1794031948118f91a1e88b85208bcb31042f2806306f20d4c5fa896f293205f46428b6d0d0d25cea36872e92df1b3ca408c9516d22ea4588863d28d117960318b6d12de152c4b786cf29024f7ca2093430e5e42144238c8316b609442f28545065125bea408c570d9e2e2c62a8b4b0c7251a2343cc7512de25cc3438afaa8df51bc7f751b38ac61ee2421d1b310854d2e8c288330b193ed6335863d1f6a4d2aa7dc84b108a1f8442f83af29a61a6aa7cc7150e2253a42cf502d8e2a070c0e08159205951fe125947ea9ef0d3481754f58e9e1ff46754b6d8cd22db2a79c243162553c61a6902ca8e31b9ca3854ef848e272a9f4d3e9269521a643486a0a9db3f9ca6d83aea927402441f838310be524c41d4c898dd21b9c64454eb85fa20ea99bc86b0b8e4cdaa74c7151076539e28a8710a9cb053c0a981bea3cb00848f254e38a1a167a291c52301d953869c4865e85b701cc16d44bb892612eaa6fc51d255d31163679468968b2d1462254dd87e6110aa23c6cf288d536e39a87dc91e7173447954d98c564f9aa6bc64f27cd452e341858929151a1e366883f10be1f6432183b5255e1a6c80481cd09ea03e4343914aa9ab190c1da85a91fcd534e34183831075534628684a6a99f140c25354cda15e1fc22b1d08d0ac5018ea408062a99701640e154b5a6de17d2a55c51d0d39529e1a686e2a93f00c401a8542a90b106c2fc548187465212a2ec0352955515e28684a480c7018c9efc17d06f25262031c063173e018c59fcb970a962e2a24fc58928ad018e031849f167e31ba9c7c24316192cfea2094a70da60de4442882918ae14dc641949902d252d224fc49f18ce152c626449f80c62cfc2a5849ea0f717342fc4c4186f241ea5a1c5890e21127e18c86e90da62d0c442882918ea14dc1bc8c3509263fbc0b48371051e4a8c35486b706f2520401086d30e5e21cc36e908f0c56045c9c7849e967f30bc59f86e906f25264a4b8169051e310462a52ed8b12158259fcb3f0cf619b45a84b3f986219bc59f507ba93205d40bc907a9fff3ffc976538f8dfe49fe06081c2a113008401a8420a0f74b0c6ec9478990b1ba43738c849883124c332449f893e41ec2fb4b678dae17343644b4396ce19b43378b4296cf310433d8b6698b71acc192477fa4fe1b72384c6e90dce316a05bc5870cfa) (q (ReplayFast.packedGroup 6 0x4b046798aab955631c2679c6fb0dae1bc436a8cfb0b8533c637e86fb038a028436b86f10daa33c42e18cf319f74d6c26b86571aa133ce37d86f10b86146436b85e710cf30dc81886a110ce1302678c6d70daa31c463b8d830cf219dc5aa92c1186933a635b8324997f563c4ac8b8b0dae314436a965918ad0066b2b958f0df61bc400c8545197e33c46a48d5102aa405467485c31abe04ec0e585a90ece1e24b1791da99e3563cb2b80190a8a32fc37d86f1199211fc2408d3f1a9e170c0aa85a919c604ec0e58b970ece047c66fc78923b5332636b86d50cad32fe37d86f10daa340c67d847f202a170c9d140198032256636b8af118a2092c5c540199992595cac7801912b23444685815519be03f409d87650eda42bc4108cf1119232fc0218195024933c622284810aa616a46874959acae563c044844512b235240aa8ce901fa04ec3b2876d0fce42bc3fc88210aa616a46af901508ee35446ab83df231a10c24acc0890dae014412f821b21aa220cb2b844508fe25640aa8d3f1a8635042d484f10aa64ef466ec7ef103125664ac895d189e16a46a78d5319ce01241ef80fd23a604ea00cc6d70daa33dc6818cf102aa43540288cdd19fe097c03380fd043608a46798095110633f49d1847f19f60124ace83df00313326ac786fb0de216842e18cc92cb6340c86a8cf0acb7595cb2e8089119240946858cbf0072055407881952966337a664c6fb0de2170c2d096572b1e1b5c36a80472cb6597446486571a9233240aa80f1032a52cc674565dacae563c22284810aa6352440c8155049204ec674565b8dae1b5468184810cad595e36a9657145d179e33885e710961f0c62d9056acaf27bcb2b89d50496563cb2cc6711b05595e36b8a28a2e745ccacc56198cf25862b2ac20d0b79594e3f2840aaca31d141b04d5da2e601fa680cd011aba33fab27c5a10a5d59363f787e4ac9713c480fd01f2b3135762d285a91ab959262668426ac8f135c936564588de11d46a853f981e6566425893f8ac871b5c36a8bad023e2a7ab20c1d72a9558fe33885c51dd558f66a484711a7d3a7e36b86d50d96313c63b8c710a8a19c474f8c74ac7703dc92956378daa58dab1ac6d72c6a2e62b1cc66b28e158de5cf86d518ae047c54a4c5f953a047c62f4a3b8a9628eab1ac11f151d563e36b86d52b1e2c0c31c8afcab1f1b5c36a86430c7a31f28c6c6d50a8a01241ef840b2b1e4cec62b8af10b8a19dc36c918cac6727bc4dd811f143158c6024958eac5f2e5cb16c11f189d58ae5f68b79023e29c2a40c66d092652023bfc5c90d0a18cc3bf562983c652c2b13c36910aa4202b12c1051979588e3759008a827091ca09562187ee15bc255561faa3a00daa9cc33f068607aca9c8148ac3b08d4153561ba6c20ebab0cc2511b05365e6cb84571e89585e1258d82ac2b19fc2fb48f38e2a23cc41d56138d0623e2abbc5152aed58466db8f5504fa3cf2772c1d103aa3b92b07c4f109ea3e92b06c22724d152ce07e81cb296558262be858503094ec637f870305b938261f08499276210226bbc04d0181210e29b85c7080a35dc249884293db1b4436989ec992f582464b8e08ac1719f42fe5609832a3822702c195031e3812b03c2eb04e13bfe04a80931dfd202627f8808a7fb01041f084b327fa03bc03e5605839a03e43ab54e7a9ce1a52b01c2fd0559580628284409de71c641ce87109d3f18e4a384e1b8c0a182474f4e0b9c16064c0c78e1a9c17382c0ca8ef29cb7396c6f855ff80464092afece590322399a72dce690322396a70cc4ff1c3157de6f78de51be213fc10e8e1987be1124ac04e099c32063c7044eef88920f7c11184ff2b01325e0c98eee962f57dc64b8b150c5a2c5aafdcb15157e094455855f98486091c5d652e7a5ce1a82afbc6430c7218cc589549b80a2526a64bc63d0c6a325aafac675255d57ce01f807aa13f427c13d55f1aa3a04b2af7c10102e157b61be81c0abd714342b993a4abd314349d24ea7839a3a9aaf3c46f087557961f284f7085d578e01d807aabc303a429654ad8a0652b2aefc0950126381aaeec4f509fe38fa8b5c1cb22d643b2aedd0150b85576610e826cabaf1fb43a555d580a2097c12c867f0be9374636f86f30dee374418755d3890214c446485330a0613a2ae8c71b0b85476e07c91daaaa7042caa955cf809e04caae6c50b07e2110aae5c477204949d693a842f0022005c86d55c9940a07cc4dd5203889e480aae3c3eb28ad5716280868ea8d315f42c985769b07360c35494689b07360c36e426180be462413055c384ee0962ae0c6c30aee15ec1fc9456ab7f143425155bd93ca152c4ef55bb8b1a05c43b8882eab73080c1cb83d0ab6f093c88055b580be553aad9c4c90a5d56c638d86dea66f1b3c99b55afaa323e12868c1dd01364342ad6c681062156ae1f0804b0e5500663fc8018ab53069c0c2515380ca454a468c09d01320b5c46855a78dca14c2ad2c03d01fe063c07a81712ace01ea6e2c4af1b89568e19694dcab430764aa5559f89fa4ef2acec4f12779566e3b290af024d566627b83e50859565e23791e8ab2b03fc0e48170a43f118c259921eab2716940e79290ab23042c65e475b807a1d6aac7c3df089256362a28406ab17140c26480bf0046128a9e5c3492795562628e909496870e0c5a152ef8496) (ReplayFast.packedGroup 6 0x331e2898442997f32fc30186051ab132fe68f86011a35329e98f931905bd2b4e264944a9567433c27289d7802a10b24e7c9cf1e7e3d9413e8dc2939f273c140827f1b25273e79682831b39081610285c092eb08142de492f83d215b40c348ff93ae273c0f989b091b3584446c88ff1b2124762ee8c10922f2acc5518ad291b35844141827f1b3522ee22984471b9922de02990248997132c2b595e8916319b4a3648a58d9a4022451c95f0a9625d2142c2850c86236244fc11f211d224e2c291a68cb7124c33694e10ac10a16142898486af0b9c86742858c564fdc31594a7194e0a1406d82170132026c00e802b026606ec44f809f114a0d5c32d891d062a224c4978cc712690d5e45280db042e007401581330132026c0dd889f116232fc4518315122e22dc0f98e5506ae393a458c099013606ec3758ccd1976333c0c888ba8cb7026404d801d005604cc0dd889f123a0c9c3e087bb0f021f6444988b1013e07cc72a93cd1cd60ec432d83551269247604c809b0376027c48b88b7123a331e0f98e550cb639aa65fc0db042e026404d801d005604cc0dd889f211e244a653c62b06e21bdc36f49af856239ba142c28501be00bc4c290612a02110a4d4c6cf2715269e3409006929f00bc22149078d8a188244cc67520111c8e31584591b750a1614280dd130a241c4d38723061e4d52391c899120e0374184828300ca027c04c808f003a0274016809b04b2253c7988f391dee3cdc7108f2f04f60cd419884f707ca116407785ff1d6a3ccc21781d105ce1c8a4d3c62b0dee40bc1a688ae93374d3c72849939c2a3b9c0c98e5e913318ac371834d1131253e06e801d005a0c2412c88fe920f18ac9fb48ff85020a0c79548b38dd622760f99494850b0a1444e89a70c5626a4ad8862b194e4fdc06f80dd0d2a00b413d80db013200ac00e809d120e24dc9d88587042a096409a8cbf116623fa49bc67d1335241e01680dd04f6037c29789071326253c28e8db2920f24dc4838da293374cac20b956c86e30c641b849378c0618047a749078c0a375244ec285113923b604e809b063241ba44ec0dd0c560c3c9fb89a8850b269c06e809b0c5617343128265113a0c2c187867f27ee41dca0888ed124a24dc11d8285220e440244ec99b013a18ac6518cc7113a26bc49b89070526369244ec01d005a18ac371834d04b232fc44e4cc79946026404e867f05ae0b7411d86f70dbe26bc49b89250dce19a49a6499b8132007404e862b204a329ca1189af12ae1b9c336899b194624dc663890705ae4dac4924cc7813e026404e82931c523dc425984b11eda40547b9499b8c56329c00e90252846255c83a89af0cda1b9c06e830b061e0dec99f834907321c64492858907aa1b4c0f8820f2b12266a459c099013a026c6638ce70c0a369c6ca88b31af1339e04c809d013636646c78d7311670ac46b288b299cb383472d4cc79ada18146b44cbf813202746e54cb59bc617746f74cad8afa15ea653c01d294e41d2651c09d01360e8ca3a4ca1832207e264ed0df085d326e04e809b06ee0dba4d3d4d92682269a5d3c30f05ad2c8633e929a94f719f42fa4a638dce19b441f463f8c7e585a4acc37712b20a84a5f4959806e0604a6148c586d21b22433c6cd0c664ce23d0c6d71a5246e46964289857e1cb200cc0190daa0a242f3cba717150a26ac782890a8a1b5c36a87a118fa2c0c12586d70daa179c63e47a18032152c74f42898dae1b541448c5684df15cc821422581ee34ca090d1630c45047607e813e8237087411283248233087413e826e80330064b2b811b02a6328408c820b2b1e1e842a2811f2c6a292412590568237046400c965704160814ac79637023a05743d085450a9a047c08d81212c6a29ec52488c510ce092c65190568f430464b2b8019041658dcac786d7051331444ac9658823b595c00c820f041658ac0f8958f022e1b041a0834302c604741c1826500ea2bc44ac83b10f420a2208ec0192cae082cb1b81192b1e045c2a2854d023e32b453d411996420064b2b820b040a083c0f8958f022e1b5c36a8b8b17322e7c4898b7914c615142a6811d02322e0c656815d10ce328c338947327e1219e36b86bd0daa219c6588ce3027e417439e807b01ee353c6948527129a458c9dc486788e211ec64d886719ca354c09f80f72445219e4338ce7027e1db482e87f90e7a566403d8d5b01de331c266926c90cf1b2c07b84f1261201ec82e8737027e1fbc64e886699371b2c64d8cb3196a329c278813f0eda1fe44334cad82c634fc23f8d4896430064b2b820b2b1e1b5c36a86cb02a605445c58b99173e298c2a2854d023a34fc5c18d49194232b4b1e847b1a82350c27880f700f61cdc3f78867ac7e10ca00cd6572b1e045c00c816702be32fc2a2886716421bc437d85bd03da170c03786d70d7a1b5419a8b99173e244c2a68b8326b659147f58b85289e2e6c312862908f60bdc6944ba7a6862e5a590ccbf10ce2c842a58b9696431b544338b9e95732ae45d38247164131c602f91df0849219e65f811f0a8a563c4338a4918e258d2433ccbf0a8a563c36b86d510ce152c5818c7d18e3092c2f348678dfa045c37d81c5014232fc2a2958f0dae1bc46788c7119e6170c28c8867197e1514ac786cb04962b9c33b9471160133ce8638afa98e31bf437d81c50dae))))) (q (q (q (ReplayFast.packedGroup 6 0x37e430a8dfb0c2e37c427f80771ac545a66f58de907920eec8b48de080ef37c46fd85ff038e05043b687f9086610d403b8011002a433c98dc2ef2a6d18760738deb1bd20cd41988ddd0c3a40846f0443181ce09ec30a8df92aca37c42ff81c708aa27540a28ddd02821db482e87f90e7a10c48fd8433001237bc278807f1bea40546b1513f9ac6071c1138de3007e4c7489f8ded03c207ac0f38de11bba4b5c07a931b00f144fe6b18227263a08bc6f38231070644fc6f081dd1bbe0dccaa1513f845e379c17383831ac6089c98e80951bc600fc03281c701ea4324aa6913f1bee37e40f6861d1bb9553627e8d031be14c766f18283227e37e22c7d59f0b1e4b6e41987f4a27b44f46f451698c3a37e46b180f51bda03a465c8deb227e37ec86b8df10c2e568a89fc0e901ce185434a50d7838e0bbc27f84e5219a02543a8c0111bce10d42ff931e8c3b358c07a8ded038e038406d8cb90c3a37ec6f490d70506378c6f582272632577419685ff0c3637c436484590ea237dc0f48ddf25ae430c98e876d20ba37bc3fc873d203e01ec2a0800910fa10bc6fa84f725b5435e6b180f5038e435c6f1803f00f21cdc1248140a1af18746fd8d6301ea37b4aee8df108b21d440408df70e6e07a41248763a186377a30ecde91ac603d43b18ddf03d237dc28091691bda071c07080db00ca32e486b82831bc637ac113875126320cb46f8861d0d92044c80f8def227e4c74aa68736a1af37b407a81c721ae1f5489e55dd81ce187c989475181ea071c073845909fa1d4417395d99bd2379c978c2bd06151d8e8b48d6325e237c427f8762a5e304048b48d630ec613d427d8df51be60fc40e380e91ac64c746f7846f20c11d8e0808093038e1d8a8b4cd63019a0ba41778de71bda37a40f581e71bba377c9788de3007e0a0c8b452f187424bc2adec2f51bd1357630084591aba10caac7c61f198d530e14294c32a6f369c6f654e1845e370c04254c385de37a46fd850922c54d9622c82810c0a4d92710c50d1bed02166e882f304f6388483a808502c138866ee82f300a637aca619193011a37d46fc84830c3e3882a61c0531bde17fc6e88de11bf211848c9808d08ee37c467f905f23f552b698c90571bc551ce19d86c907de043c2a1547189de51b61f08498a89f0f9421753f784f638561798de89ba338546f5815d230237a41e48dd106a14fc623b95ff2025396e34b8df49c1b379470a8df9277237ec7069197011a41d46f1805304fe1a5cafb84771be9385670a8df11cb64ee46fd4e1588f238529f1c44508ca10f41f48deea77337ac4a68de89b27364c29653b183ae019c007938ba1c6433c878801304e5003e006800f27c54dae17182f31bca088c139876921854d3e13e95d8a6574cac6ee5341821a54da995c33d1bd94b4634b8df8a16742cc03e529b9be657346f85237866637aa80ed0151bde409480e8df11ab6488e3fa905d028140760288de31bd602340ae8de104fe37e4011901d201a37d280ecd7909de025c07c8479204602348128def25d6008c70e8dfb23be379403482ed1bd605546ee85a908b6072c80e51df88f2185c963843ca3a7007404f82851be637e481284811bea11e44088df0a37301b4076518d831a060a8c4c09505ce438a890c1531bd5441eabb8de8a1d70b946f487f31bcd431e17b8de8a0df0fc4806505784fa37ac19a8de4a03f0fbc9684dcb9b9637aa408c44f1bd203e41f284ef00da408c975901f1bee20440e681cb039237b46ee8ddf013648149018dfb101e437c2178609067a3792408d02325d603e403584ef012e16a4901880b10221fec3c582e3205f42dc0fd501fa0464bac07c84ef0b4e407a803d0df2b313a7e91c8cea9c5310bc3028df899fb08bc11382d71bea13c403582af1bf238a46f080f91d3e0dec16f86f30dfe071467e8dd5877637aa67ec22f1bce0254118821b006237b41b583d51baa0b9c0c1874f19fa377a773c4f51bf53a7e117822722260b5a735c03504ee110a72fd3bd202a37ba72dcde91c1a408c6f784ff277a1fdc85691971bc6396c1798e549cb737941768609043a09ca72bc481011939561878e51879237aa727c0f700f938a66f5894d1c431a5c6fd4e15811a38360ae8dea9bab075c6e5c3351bb9370e19a8dea9b771434b104da7866237aa6d2c3e507c237c46f78da388e622da44ac0951129202622988089b33130ca564d93898637ba6c7c57320e51d36301874d0006003c91b4d79a0a237ca3cdc79b1bb924061bc89009ae74c7c6f34d6d88ae358a6b4cd691bf209fc6f1921b1bd535a66b28445204637bc23c84811be2577430483df21d622326b2c08d1ac305546f54d5f850a1a5c6fa8de905ea22026adc60907be13fc21a4d598f8e0d6a6a9c2cb22f9353e2388e1c97af1b9c5eb4d43992e395a53bcbf114ee047c5bf49e9ab7a27a24efc9df1366047c4ed41778b0205da5ebc6e90dd62f5a68fcd1f1d2e12cc6fa4d1f896e12bc6f94d1d8032334268dc3df2591340e2898d029a1f1b5c8084d03aaca187c01a844299ff072c0a04357812a0d5a67ed0e5053133ee6b08d570c123472679c05f084d33c6077912099cf015409a49d380b21b5c4e94cd7901a1ff424c4ccf80ba04d24e9c3eb2c91272e36b802123111d3617682810e9926c64e589d3023e26c2666c01919ad) (ReplayFast.packedGroup 6 0x3794179830f06160dec653867f0ca20d2c6f5479b8bfe18246fd85150ec70bdc34a438b85d601bc6ee81d727ba0eb41c587d122721d9ca0b91848e9b15dc6f8874d1bf211546f4806d0a0e01dc6fc828501da37c48b182f71bca386c31381c715c11d3628385771be237446f0806d00ee43546f18de90fe6408c6f391d31bde03b48b1920707be112417b8de51bda37ec0e695871ad2191e80e8ddc89cb13942164577abfe479a134c07705c646e20e3c27f0112378a070d0ad21e501de0e38d6300ee11140708df5116e116c6f741c780ee03842348df4828f494c6f7407781c237d403b84f31bee07b46ee81e31bc207a496b82050b521d348b5407781c237d40e380771bda07ac0f381ef1bba4b5c6fb90ed0eda20dc945407781c237d410281470aee09a46f080771bca01a40e382eb230a1e2c3238ddd03da37dc2d381fb0e9b039c1d6830f1bd1191e03b8de500d203846fa82050aee071c175938a8aef03846fa820500ee379404980d11bbe07940f38ddd276237b2134c0e11bea081403b8de5038e077c0ee81e11bba377c96b8ded01260bac867420581ee03e43b141478bfe051c6f880e11bea08146b18dd11bc209a423c84731bf237bc2d4874d028e37c4ae680e11bea01dc6f28069038e039c6f98d1f07c21484407880b0fd21fec6e282e52bb2378a134c1471be203a422042058aee01dc6f282eb04d208122bbc5ff028e37c403b8de501d21e6c6f7922d1bf20a042bb80030c8d1e6e0708df500ee379403481c724a61cdc12487fb012600346ef90ed03ca37723a6c0971485051e0708df509e2051c6ee81e51bbe024c0e380771bca01a40ef8de101f207ac6f682eb230a20cc0f6928b1bed051e0708df509e201dc6f281471bc238340ee81e11ac6377c6f680f71fc9051e0708df5089e13c403b8de5197603e42d48cff0eda1fe440988210866488429085570ce6219a070c0771bca051c6b18dd11bc21d346fc80e104fe37ac6f180892436213c6ee826d8fea417467f40e1828e358c6e88de101c21db41368cff1bb909b60a38d631bd62b043a68df900ee37940f5921b02aa37b46f1907505d60874011879b04d92b063ce80e18ff20384427c74d1bf2051c6b180771bca111423b847d1be237bc30291fa8f3717fc30290131be103860a38d63204a008c00f80890e9a37e480a8cb51bde038406d95e11642118456f474d828e358c65c8de90863120407480e706160c3c2988ff12bc1051e0a38ded1bd6482c6f44147828e37e403b8de5038e039c17584311bba07940f681df1bbe37dc6f0809301ea37a485b879b0f0a1d323cdc0771bca01a40e3930b0ff637cc28084fd1bf637c423a83f11c391d362d281fa8863071c0a080771bca0bac0e380e70ed61f5489d8de882ff0eb41c5414780ee3794140817f01ea37840ef81dd03c237746ef8ded028e447c3b5905d000e42b439e84310bfe581a0bfcac100ee379414081c702fe37c4302845924ea0bac102cded040a42d4040417f82fe37cc04b8ac10aef01dc6f282811b9637dc23680810e6e1cec12492bb040a37b20bfc0771bca0a046e58ac1038e4144222846f1bde020402087370e721cfc3b787e7109e15dc6fd864705ca379c6f4817f249d191e03b8de500d2071c86480931bbe07943cd457785020bb43a6417f8bfe11bc6f78445289641cc2568529098a508c0bf8229196a191ca2a840e82ff156c0e380e7055a0a9c1a9817f1bbe15dc0b986c702024efc0f58ddc958301dc6f2828101d2033c6e58df709f237cc560844508ca364a560c0cf1b9637dc27e8df115821cdc0404dcb80ee37940e381ed03de3774a058dec958342fc06b80771bca2b042ff82709583033c03b8de5038e372c6f68ac11bee07b4a058ddc9b9707bc6fb8ac189f2290eae68df2939b11ac4e647639bc237446b1443180f201fc07b846508b237d46f790171be1051e0ef81dd028d08160f581e7028f1d8c6ee40779b8601dc0a38085004208120a3c4311bf637740738a431be2435c2ff827b004200d40a39024948703a40738e6b0463185c13d40779bba01dc0e380e71ac608c407a814120ba1cf4040807908da115c01f8df91be24eac6f1443180ee10c40108a43040b081483a4a43948607c40af913e94874ee46f049cd89e6454a118cde103c237b40ee8ddf00ee08c42188dfb21861dac3ea913c846337840f08ded03ba377c03b80e901ce038406d8231045e379c1b98355139a50b41018a431582067c30ec7810fbe0ed2102cdd101d232e40b0832d040a39ac1f991df010908166e881611bba378403b8df119fe1db43fc861d1bee13f42d28e5f040a2bea30ec32d066201dc07381e90c3a08bc9e0461d83d2377c6f68de706e60d5456240779b96187403b51698eda1fe4219461d8c3a17fc8b486150c2e37ec6f890d7a04637bc6e88de101ce435c6fa8481011a37ac8c98de8a1af13fc1ef80f9088e435c2178ded0fea079c0f7905d25ae0f346fb516984ee04e4042c0851bd11876073827b004241d46f591951bd1051e6e88de12046477c2408def1be237d467f905f2b3901de0738d6300ee4c4c6f190571bd237748b4830e80ef18746fc8d630bfe185430b8dfb1be213fc03b8ddd03be378407a9255028e37ba98ec30b1bd1051e07080db197209dc82b833b028e407c6f140778c3a)) (q (ReplayFast.packedGroup 6 0x3ec8764173821a377403380d101f600cc22182f705e60bd41788dfb1bca37b46f381d7012a05cc87182051bea418423a8df90c0643cc856876b248116463b490f288870094015807701d90a766b98dfb0c3e09ea0b9d0f1238a43ca086c591021a431c6fd410d9c3216440858ddf0126043c08680d1197237a417882f31bce37940b98795053a17fc3c98d691ac60a046fc84430c1e37c2221cde500d213fc3a7820501ea37d44278de0853b05cc3ca85911bd20bcc6f280690216377c17a8ded05e2379c1aa8223021a0dcc70c809301a2372c3a7829d1be218244b18d691bd6358c07a8de102a627fa14ec59101d600cc22141738216377c2c88de905ea37b41788de706aa0bcc6f282231c3203ac06880fb006643943b8829d02e6197466b4e198b2203ac0858ddf004a00ac0e481d31bc237b49088de88b23164491b8dec99af156c2558df28b23042c6ef810d0b2244e41c1803119ae451c6f345918b22042c6ef81d3012603446e18de500d21eac8c2802b004a01dc706c4ed01d91eae012802b00ee081407685091be916460858ddf1b863794012802b00ee37ec3d5820501da37d428285070a0637c46fb8df30aba4c3c96d85909b9713fc27d929a8f5737ec0858ddf03a60e0c6e18de500d2024c08680d101f600cc0188cd71bce088c1aa87ab053a19746f98dcb230a1dd40b9855b209e1c4a6e5c033004a00ac03b84ed09ea13fc2528df51be2148c8ee47ab8126034407d87ab21ca1dd43a7817309fe13ec2ad8df120e637ca66bc2ad277e0a9a18fc03104f50346068831f263637ea400d0ed20be56621afd25f1bb90c7e06882e300620c7c1568de705ce54da18fc02b05c600940688033003e00c465c831f06be09ec3bcc61b0d910d7e171803102260d7a1fad3bf1bb20dca1afc3a3278251d2068c0cd05c603ec019801f004a00ac03b8de505da0bac1728dfb1bda37a46f38c8f1bea034490891b91bc2358c3bc8353063e0d9c1af8ddf1f9a378c3858695007e09f46fb85a707ea15042558df32282559c92d43f58bfe035c0668cb90d920fd47748df11bf2114c93291c31be612b49c647799bca0b8c1728de70e4f00c415640d19bca0b946f382e300620ab41768dfb0a1e37cc2898df107ca14546fb8025191e37d41728de71bd20bac6f680d701a6034407d8033003e00ac1a9831f06ce0d7c6ef855d24b61dcc3bc90df100233ac6f78fcd1bc60874393803f1ac6408c2278e28991f0bb46fd80770a1243aa560c1db066637b24e6c1d903aa073c6ee8ddf1bc2042c03b9121029110fe2798065040a2b02117c03508865734663843f09da14446f98dfb1bee025c6e58de5045e379c32e89cd08f211c46b18def25d6168c1f08cd720e127361178de705d2089c6f182331bee08146fc8c8f1ac60a0c01f89cd196b07640ed932a991f37e46fb85191ba211cc6f085c10bf232d46474dcb8a2237dc27692d1088a11e42388d631bde4bac2d183e1008241c48e1880d04fa1ff46f18499045219746f34dc588ea47726c9c651162e37e26b9c4f509fe13ec6fa8df11be6027c4404d0385ee03b41878515267d000e0eb8067040a000c6c987370e761fbc12490ed001a00546b28dfb1a0637c4278887d231217fc6b94d93840a32e49298def07de01ec222845308d637c46fc8617087d000e0eb8067040a000c0048005007e43b46f1876d0ece4c643fc85ff10fa37c430f8dfb1acb13d417790e29ab701a46f380950e6e1fec6f583819bda075c6ee81d31bbe042c0e68de100ee054c0a442998e6e1fbc39c8445241611d423d8ded1be237bc17583df1976379c111838101f60a6417b8dfb09fe182421742999976379c9058ded0e7a1e2c39b87a700ee0c3c1859021075a0abc6f09093053207341a98ddf231a07da65dc2f125e132762d381cf1be213c42c74adf9bde37c41ef84f100d6027c222820500ee143456f8dfb197637846ad806d2372458c3f982f51bca379c6f68609039a32748c44d5b813e143456f8dfb1be237bc03b8d631ab618248b18de49ab713c41029254997714646e8848495bf37c46f782f715be2b8672a8de095bf01dc28682f72372358c278820515be17fc92a4adf89e201ac10291ef0e16379c6f68095039a0b9c560d0e314871cec929474d8a2601dc17b91b9003a0a144418df88c8f37446f0848100ee01b48e989d71bf6409401190231bde43546f18a431bca087432391dd1be1191e6e88de10e9a37dc0e78e191aca191a521c481011a444c1a48dea93af0bdc87d486781ea01ea427c5ff08561a0c6e88d631972379431382ed109e09f46f58de320424bec16682bd059203ac6f385b7044614c423d8def04e643746ad484f9bca17fc6f5902125f60bc41578de710ea3bbc32e8def1b3237ca41bc79d217e1fe439b842f001201fa3e8c7d103b637b4419cdd524111f46229820509fe01ac1748095230a1fec3ab905d0e6e1fe43e888330c12379498c8de3007e01f4a568ddd106b275c1e64833812a0ba427f806b040a1d5c3fc845308651f4603582050eae1fe43fd873708a617fc9e3887c8d1f0bcc185830f09e214343cd8df322aa1fdc41a87d11bce0ba432e868e8fa314346f991550ff21d04229837b040a0af411782c11bc655c401f838f00fa37b482b82ef1bba075c86c429b85d20a6a3cdc5ff0f36) (q (ReplayFast.packedGroup 6 0x14c83a427f84e237c40348dfb09ca37e4142806d00ee0c04a9780ed0a1233f498e427180d237ec3a68de8838f0144894406989ca37e403485ff0c0237c49f88e5a80d3071c6fa80691be213fc2728df9202a37bc22583df085e1fdc85686471bca0bb42728df904e243cc13f8de70ed337a465d8de28c8f1da498f8de92632191a3b4c06909ca37e4341828500da001c313876900a2089c01b85d30c411da634184e500d2189c32394e11bd1191e2728df9038e37d480a8de300d237c427f8def08960f7c21787f121ca0a1403b8de71bd2087c8b182f30a0637cc24dc30b055e0a6a134ce211be501a603485051bea071e27292d080d337a424d84e51bf20a141348dd11bc201b403b87f32372458c6f382f51bca02541118ded00d2071c0e684771bea09cc10290f11ac9126e2728df9050a01dc24d8de522c637a224dcde9093637dc6e88de1039e14042728df9050a09a403680770fe6379c3c988950f3a08143eb8df52b8a19748378df2893713946fc8dd11bc201dc24d81cd1abe37b224dcde909ca37e4142826900da01dc3f991b91bce0bd46f687930f3244e43ca87fd000e01dc3cb838d1bbe0d4c850855b0ae637cc27d8da50935004627881cb089e191c0088ab289cb13946f44647889e1da22bbc4790c2e4b1c22044e59ba237848e9857709ca37ea2bbc6471bea37446f080770e9a20dc6f888111be513966e88de123a613948118def0c8e37d46e88de108f237c464e88111bee2b7c6f944e5a04637bc3238df508b637446f085a909ea08143d58ddd039630642e085771be220441ef84e51be6143413446478c8e37a241bc50f05ee46e23d5c00700ee35840a44769839613923abc4f1088e46fa118c7570a2637ec968822f04611d5e03b9384801f01dc8b140039bd637a4173809501ea0cd40018ddd1bea4334179807709da35cc8b1800f1bf51d466f58003866a0cc41968ddd000637b2308cde7039a462214cc2991bd11646180861527090c7e1f48d4e853337e42848cb905ee493c14c852d03020a766f5830f07961a0418542998c2a37943238d630bfe111423d8def008237ac4a6920b1bc237b407a886705d61cdc14c90bf269e378a0c0c52d0b0614c20bfc33d061e05fc6f6410d81ea04346f040d19bba0a141028df500ee01d407088811be2116406780cb2446034421980710c0a37920b9ce511bc103866b18de9019e0bdc17982f11bf637946f3860305021e4c0708df108b220da070cd6301ea3784070810da242001c03b814881c337746f482f31bca0a0417b8dfb0c060bc46f38793217e1cdc3cc905d040a37d406590ed000a01fc2228465087637ba068c077040a37d41428de913ae37ec44080ed1be2140c04283e51be5021622c92c8801f001c016801d005e027c1428df31bf213dc6f8861308ea4eba003c033000e37c40b98ddf001e13b427e84f71bee37cc2b984aa801f003c0688de0801f00ac01280851bf6003c8838df681a303840428dfb0302003c6fb829d021a377406880fb0396433a042c0e1001e37dc6f4810d1bba02146f2829d01a2001c6f886090ead03860428de5000e37c40868ddd01a2038418f8dfb0c124ec4ade8dec81c302146f280071be204346ee80fb019637a417b82f121da37ec6f3876b0c12038218fc10d1bba034407d830305fa37b46f381d722e909ae85590f2810b385413580071be204346ee80fb010a358c229831f0bfe10cc3fa905d248254da042c1731bbe044c0868033003e00940158031197209ecaa08611010909be286826e84d7003c6fb8025005601dc135429d804a00ac03b820504d703b42838df4801f003c6f2829d05fe04346ee81d902e6377c06880fb04d6433c04a8de706ce4f12135c03104d617fc13d429d9bda001c6f880fb021a37741e6876d0ff21d9c0078de503b2019c068829d219e46243a8429d82e6377c0898cb91bd20bcc84f85ff04d5003e6f480071be20a746fd86090b2204346ee81d901a203ec135800f219d16460868ddd01f60bc46f3859107991d5e9d88ded225a37aa14ecde9021a37740ec80d101f60bdc3d590cf030305cc6ef80330062025404b8de71be6143c1568181095505ce6f481731bf60094015807705ee1eac07681731bf604346ee81d10126001c6f8806701a213b428785090eae37cc6fa87f907ca113c21641739bd20a740038df102e63794304810d1bba0bc49b58de6888745546f9429d800e37c427f81731bca18240868ddd03a2024c06880fb219e09ae0038df1021a377407d8025005601dc10280ed1bea141c2818df724be37ca0b9c03127ee369c08681731bf209ac1028df51bd20bcc323830f063a0d046b183c901ea3782135c1731bf218540038df11bf613fc0868ddd0126074407d80d1219d05ce6f68169000e0434012802b00ee18ac0b983011c1a043400381690c5605cc18087ab1bba0744049806701a21d543ea9147071a379c1a993c482e7241c31086c30229051e2828df4800f04346ee80d101f6001c27685110a1614146fb8df31bea076404b8205219d001e0199061000e37946f4803100ee05cc179829c800f051c6b1844320ba1cf43b590ad000e37a40678172828f11dc6fa8de902e61d347734007888a034400382811bf211d423881471be9001e03e800704d5110e22180d502e637a2221c10d1bba) (ReplayFast.packedGroup 6 0x1fc4872822305ca43648bb8deb1bf60e0414d82f5226d001e6f88df509e201a46b182050006019403b809f22c63794072817f1bce0c3c8bb8deb05ea37ec6f68381000d05fe03b93dd0fe503960018077013e458c6f28df109e2081403e80691ac601940728dfb05ee03b4013817f1bce0ab41ca838b1bd905fe27880691ac608140328deb077637b41c09189028f43c487940e589e201a46b1820500ca0bb40bf827d1bc637ac1e483bb1bc237b40e68cbb1bce001e8c490f11119000e6f880eb00060c3c8ad84ed00fa003c0348d63000e37947288de101ea03946fa822f1bf6145428781471bee37cc86f8097257609366ea8dec845f01a46b182ed02fe09f46f18deb057a0eec6f383810fa2436413440e580d2358c7288de101ea13b407580e501be019403b917b0a06323c6fb8df3039e025c87190df111505fe0348d63040a20220a3c0691ac60a6428784431be9001e8ad87030dfe003c03e84ed01d637e465381471bea2b840348d6301ea1c0c37f800700ee09dc92a8def08f6134c299960920ee107c2f89570828f01a43a88d62800703ac0a3830b01d601a46b1817f061e0b041668de71bc609f46f28deb20420eec6f080031bd905fe075830f02e732e4117414780fa37c40348d63197205cc6fa817f242e45dc2878df322aa1fe43a08147007e378c166822e82ff13b46f880691ac601f40b98df5040a114c126926301d632e46fd89631bca05fc6f9850d1bee1f446f393a9061e08be1e58dea82ff13b46f8807d00d2358c0b98df508a60814931824d1bf6258c6f2800f1bf2123c347851682e7003c03e84ed01d6039406f8df900d2358c03b8299061e45ec2818dfb061637dc6f9837b02e6010401f8def1bc611ec2f882cd0e3a195a0b9c2af061e05fc6f281731bc632ec6f3865d10e905ce9dd878f02e505fe1f284350fea417489c8cb502fe05046ee417f996a05fc19e82ef1bd905ce1f282af27760874ac3879504a6111487285d90cae0a6ca1e82c11bcd051e2298e4e810b09c46f6407d80fa37942ff800f1bf202148bb8dfb0c1237c40a392b302e637d497990170a0a0c440c0924682e702149e8800f1bf202148bb8dfb00fa37943048df10bfe051c9598df300d2358c6f38173214a37ba0b9c65d0a3213ec020845f1a3e38242ec8652828f01f46f2800f1bf202148bb8dfb05da11d42388df51bde051c03b80730fe6379c2ff95cd1bea13d410280691ac637cc68f83e10cba126452187fe828f14442858df71be6025c13f408580fa37942ff800f1bf201a46b18085242e0c2c6fd80eb05c60bd417886091be248b46f78041028e20ec32a4147801e37e40348d63088a11d46fa820509ea356c086c86702e5021603e8de50bfe003c6fc8077060e04346fa8085028e37c4039822f1bce0254172827f1bee14444a780ec84ff11c46f780691ac6273421f422f801e37e4238807300d2001c03b82bd0fe6018421b822f20b1051e042800f00fa3794183810d0bfe37e43cd827f028e364a13fcdf508561114157800f1bf201a46b185d901b2378c2f88484810b003c18385ff1bf219540428df10f36051e6ea943881b309f410e803f1c9e094c3c8873e810b003c2ff807d1bca04346fa80772566021428880d90a2637ea06ccdf71be613bc04b8205075a01a46b1806505da37546f681db01b10216039808501d904362ff8df900ee0a646fd86091be214144408475010b00bc21e407d8bfe0bcc98c931f061e0c2c1bd82df0cfe1b846c9400f80d2358c14280850bfe0d7c0868de5001e4c643cc8de3007e051c6f8860108b237ec03e850f0e6e37cc3f79598828f0bcc1188146821b021414280770c0618146fd8df101a30bdc16d408580d2358c04280711bca0a0406888e281c3046401f90b281a337ac04280d101c644b2068c62b27d5021614280691ac6001c03b8cb904fe021414082831bca378c6f59163044e0cd419884ed065a034480f8def01c249546f840e18a221c4a042c27f1bf60a140348d6300ee02146f2810d0fe603b46f380e10f2642fc39b808100d211b46b1408589ca09fc6fd82850c5601dc8b184ed0e9a37c448387971bea140c28394c31be637dc0348d6307ca02143fa9139012e11641798cb50e5205fc068479780d2358c22c8285000e32e410287971bc6089c80f8def0eae01043fc87411c9d1d36179828500ee1d32272c28500ee13946f2800f05e64c646f187990f2e37c444082311be91e660348d631b8603423cbc0691ac6116401f84ed00fa1cdc3f7843289cb09fc6fd828500d2358c03b82ed021a1fcc0768de701c21e4c85f87370f2e37c427f84e48f2f01a46b193e300d202046b1410d85da0a140348d6300ee03ac276810d09ca37c43a6c8811cb5139622c90fc821b01a46b1810d01a109fe142807705ee09fc076435f80d2358c14082831bca4c646f1427f80ee0a144eb8df500d2358c2878df30a2637c48aa87f90e821fdc85685151bee13b4235820504fe379403d80691ac6001c65c8005008200fc6f78de3044e407c19d835e84ff01a49b28d6284e30efc6f0406984e217fc034427184e237c42728df904fe379430280699bd209c46f880691bf613946fc82851ba23784036807713ae0bdc41b830f1bea03b46f983ad040a13c4228851507ca37dc21781cf0b4e1fd43c581fa8c8f)))) (q (q (ReplayFast.packedGroup 6 0x10ee828843b09cd358e36686d317490ace2b982b29ac3016c84c4ca181e232826afc27b05c6433a6adc15b26f5353e2818d7a8783079c96e43b987720f043824d1f8ae6413a68dc44b1a3533f667e8457089e11246e44cfd99fa118c22d8dce99fb3f2c2348dc699af160c33e8529082e138265dc0630d02401265cc5d90ca11fde38c87f6996b12348e3848a8f570df43d545bb8ce616ea653c27704713276a0c814884e31c7c2c2837d257a09c2647c583234d31aea4c8319074650822b1c16b0ac5306697486dc97db1614b2a4bc98d024a3a570c6750e5d2b7e36b93f4958314240bf4ab387521c3a521c52d0b71066608f8198894315fc33e84a1082a13a251dc5090a6128360ae808c93ff02a47f982ba93ef1b3c3688c10939b1754156496daa1e28324b5d523144d1ea604a87a892c716142e1494f8496517c94343559e8e0d547ac493589264e2432f47f78fee1c42483c6cd221523a60f9886891cb092c4454895808a101caeb80ac91171b4c43586ef10921f0c445488d8cf2094442287bb111733a42f1487584962a9a427c2230c4504f6278813c9067072c0fc45b1862a16c2408c66b2a1520262cb86910e1918be31786d921d11fde38c83d507a655dc387443d8a1a10f203ec4fb00f91f5e02e943108491f461f990608f5b270c50f811f13ed1eae1a49326838f0af40e3479d8aa6206440e87ef0f1210b406a80cf03f11e6e27e85a5085a33742a947998fe21ce421680cf00f51e5e14185dd00fe4fec205479189f216942c6478f88c61da6ac990ef10cd1d568ed90b123991d4607f875a8e9b13e4971473f838201540df45e18e5e1abc2f047298bea173ca04471d820a061234cc10503ba0612347c055017d19567888d8904fa3c4a308c0510115182694985f88b77147434c43f987f212a22dbc66b266d164636990088a2f2e8455b8b1f0c622e8a272d07725860e3c085931f068d13563578ff689a7173432594848937319c1ddc3bb0d9a1c5c387838307460e645e48bf318da19a4b11444386fe06fa21fc6710c7d0eee1c583bb18cd10f61f584aa87771a4c348896b12da0eec1d580ec877741f42cc83ba886f14642e043cb8b760daa1ddc96b12da03b21c5c6d918d504b6019802302590e065b4851d16910d7e28184c9094d0d7651d8a1e85db027c28692f8828f051c71a42e58de61c041e942db8a5240da160c29d145d0ace0f494e2853b289c2a58a1885331b1c1a0427f8da60d72138c71f06fa4a82135c6810a5901de038807684d30acc8ce832484a719fc2fd424d82024722118c6e90da23ffa117c6812a59088e362833e840b554ca3a417f86064bf20b9c1052b5105b61be83d6828f3dd41588f3c821b1bd4aab408581f248aa03ec3e125c101de113901e80d3152c5f6400f888a4142003c50302fd000e6f4800f1bf2000c0038df500d237941798617046101a60038df51bd2000c0398077021a01a427a84ef1bf637cc17b809f01d901a60a380851bce0b9404a80691ac6001c6fa82051bd201f4032826a828f37ac6f4920b070104360428de704460b940348d631bd6001c6fa82051bd2000c03280eb09da144428585131bee37cc6fd810d158207646ee410d812a1d543d6849a810b01a46b1808504fa1da2042c0071bea08146f4800300e601f403b8deb021a1fcc04284ed0a22142c2898de31bee37cc6fd821d012e4eec17690ad02da436a086cdeb000e37d41028de9000601cc03e800f1bf201a46b1806500ee379c04a82e50f2643c48568147021a03b427685110eaa37dc0b6cac1273a3772086cde7013e23940868df2828f379c04a820500d2358c03282f705ea37ec6f683811ac904363098dfb0cba23a2042ccbb1bd1001e6f48077001e37e40018505010a379400380730fe6379c1118475053237ec03e8311055e43cc3ca90e5053635e2042c2f30c2e4e12003c00f1bf2000c2828475053237ec03b80730fe6379c0c092f3095a01f40b984c709aa37cc6f784fb0cba0f8424c81470ffd000e03e800f1bf232e46f88003000e0a646fd8085021a14b40c0816d053a12b427f80691ac60bc46f38173098e13546f98def0cba113424c9165085d05b61f283df1be605fc6f7410d88f637bc1ef80691ac611ec6f78041088a13fc21787f90e820432072c52d030214c43409066810b08bc0078df9000e000c6f880691ac602146f9817f1bde11346f8800f1bf2000c00380851be605fc6f783df053237ec27f807d00d2358c032842f01ca437c419816d061e37b46f082f101ea18420bfc47b1af505b66f8800f000e0a646fd84ff1bf2000c03e80691ac601dc65c827d10660c446f18deb1bda0b3416485b70a62085c23d81531bde37741ef81d7244610d2042cdf1001e001c14c8dfb09fe01f41f28085085e1fc4872830f06220bc41578de704460a6a072c4ff2b02561c1118de31976379a042c0691ad9001e0018df100fa01dc6fa80071be603946f3809d0fe6458c6f2817f00de37740348d63010a4364175824c810b072c0eb808481cb37c403e80691ac637d40038df322aa1fdc85680e521e63792072c0e5051e37c403e80691ac637d40038df322aa1fc43fe8003001e37e403b859122c64b0c6fd809b05d219746d88ddf21b205b449a40e5800e37cc6f88df501ca08be8898de481cb01f40348d6322aa) (ReplayFast.packedGroup 6 0x3fc03580f101ae3b0485e84f71dbd0cf680a80b11d9602c414cc0fd202a0f240f88ea10bfe11cc2228f9f067a0a644008fa687930144687822700da097c2f7909886af343c113825f0bde17cc6f9936f02261b2219ececb1f3e3eb4413813a805740541ab802b1dc6405419a8fbe81630b2c8c5402b80a2089c12f85d30602089ca97861b01620d5c0288d0f00da104c2f9802b013a37cc80f94731d9900ae20985d301620f24222847306ae39744ab8ecd00a200ac113952f0bfe343c87f833d066a0cec3bc85430ab63ddc78f8fa91f1e03e41738099011e026c278806b289e1fc486f87fd21c6378c2588e3b03a6384a4abc4130ba6089ca97861b01620d5c0288d0f00da4dbc766810f2a81174e058835700a2089c03685d304f6037483a825f26de050c76643c985320f221dfc3eb077d0f261f5822700a2174c13d80eb04be0efe20b84a485330fac028806d044e553c04f8d0f2a66407420b90108163089c028806d26320bcc8c5825f0ba60b3420984171c8201441ab80b1044e465c12f84170826462c98c85d30c36529c16582f31a1e01b41878dbd0792083c1df90ff0532380477095410962228c4ab4dbda32e462c16482f3061e0d240b0833d1b79397676e83351f71209e27f916886af02c42399015088a0144687822700da0d5c74d8fdb023a097c3b684130be6105c3fc95991fbe027caa78df3203a3f3c413827a86af11cc222822700a201b41ab8db504f60374075825f0826105c9b784a501f63e8c09f876d0ff256647d44357888a17fc1ab8e5d0eda1fe47fd4e5d8ba6186c05880511a1e089c03690c304be047484c8e5c86af174c30d82790bfe3de40588473088a0144687822700da3c9c749918104be104c2f984171dca42647868e4103a2430c3b687f91fae13bc1ab4e41813e143c2518df3203d0d5e07e806d1fae3f1c7ee85150e16078c938835701e6390284cc41301364dbc08995409dcb105c2098139013a405c6f9936f2a823f5c1a0811309de48147868ee51fba3f1e2ae85a311dd3de60588473088a072c8558f79263e17fc7e3813b0eda1d9c3fc87892132476c0c681951c820b1439650998bfe3fea7e3ce9309e242da7bcc1f1027202c48588f79232e464c0b04f79888a11cc85590b1262617fc07c81cb03e204e4058805100da41d40b083311d0203f409d876d0ff2035c1abcffb1ef23f1c7eb84ef06ad3fee27884328ba711cc0288fcf213218847fd86810ba6109a858d01508e60b8c17990b2a157405422284731fb602c474d813b0eda1fe4acc8fdf00a201b406bc2272a9e0c74687825f0bde105c3648541291902c680a80b1232e056c7df40b18162041407d90b1216a072c2398445044e014487687670f12035c78685a923b632840c68e410d1e3bfe20b825e81af03ec0e590ed0eda1fe407c8105044e13c406b85ff0865035e98f8eff1abd02c603682272b6a42d48588473202a111402890ab01ba4c4c2ff80b11fb63f7c27b90b6816302c48e590b5216211cc0088fb88163037498985ff0132026c85a90b108e6405422280d7216e3f6c05882af21f142de1368432816303347208fd71e1a12c40c891ad016142ce8598fa2a16b21648e58ed2a16700447d550b1a2b2465c0ad8f22a1574dbc12f5099a13240460289010a1333f3c2399362a12f0c3c0758530a0e7170c0f185b8a0cf1724342865aa0b31c5c83e85bd158216e282bd04b199e17ea778c4dd24d91dfe36c877e9d63015c12f4ea78cee54a2750cea103a2072c0eb8ef09d433a840e481d31d613a867538ea0a0431b4c08f83c287970f2c1b9501f80e200dc13d854116cd4076287952f274a15043bc50178a1e1292809d59d24ce02ba47bc09905ae23da15cc09d05714016049917081cb485c28480e522ed3ffe1a3834922612cee2a6854b16753fde036804f2c3d26be4d780029fe3417c8614fe59bc64594acc4fcda53e4f3264cc0bb0d0250222f2c5e516de19bc64c45b1849618f42d84fcb8a1e4e92789c67310fd3bbe2c9907c9dcf16248014e6b8fa218a272fc63d11c9396e37486eb16e5395636796389ca307a40c34e4f8a3a1a8271ac6cd283938a680a95d29c431b6431b86dc9c3b192ca084e1b8b9a094a70cc279068d383604c82d693f738342fa40258036009403689fa9c2b19c44724e0da526095c2fe4e0982d646cc8824dfb89b21e226fcc29905fe4bfa4fdc13502c527c650d811f13e1066608f877d0331271e51189c7023e27ea6fbc6391b0537d678e86971e4135ee18a824b1af5200e08f8802986319a46184df38d8a0c74a5a4aeb8ce22baa6f8c6710cd228f26f7c671142d37b617582e71e8d0cde3628623066e1c3a650c1c9194137ae33a869a89cb0c742724de9839256923c7c0410f1d22ee27e8432802303e4008445188a222ea6f3c66f2ab537960f192269af300c46bc4de389ee500a6f0c4af28e12fb638f8bec877716841dd4ddf858a425a41bc09f106d377607795e29bab140cad94dd1831e56526e5c3492b71370e38d940690131c5c4044db1835e1a3a34cc1a10d31369e04895de831707940c54111874a0442332c6e90cc9369607e91aa9b270de4aae4d8989fa50026bdc66b27d11ac636886b09af3007ca8a477783a61dda4b6c96d145d35ce2c1935a9adb4e845134d698b3a518a477c8ef2a95)) (q (ReplayFast.packedGroup 6 0x567478c47ff9e0600447764357859a465c0ad80d7027200ac11383572a8a37fa2f9c4ff08650b3670980d7044e014401582cd1b6a5514a97827b01ba1c3c38b87ff1f224c7c37982590dee0b7412f85d9088a17cc7468e951b7a14646ea89fb09ee3a622f9c1d701fa43b43b287e7215e3e6c2a28049239a17cc20747ff859a089caa28db510021ffc7c5914908ee3e3c34b8f8c8fff035c0eb8801044e0b346da9545027200ac3ff8dff0aee3dfa3ffc801059a089caa2952f0e26014413d825f01ba36d406b81391a1e01b48c0832d1b121ffc78d914908ee37d478f47ff9002089c1668db5263e5514a97870f0de6014413d82590dee0b7401586f50e2e20ec0758c630ece1ffa6c4cdbb0d92173c9498d1f0229318e11382cd1b6a035c09d8e131cf91ffe3ff8c6308ee14bc7b78f931f3a12b403e4c638ffe1e242709251031a476c7cb8f9f1f4e39fc7b991490cba15146c48c630c663192719c0f91ac9384e1668051044e09ec075954501ae04e40158d0f2292568c6ff4801844e0b346da931f2a8a54bc028827b01ae00ac389825f01d6039c68184ff0bb211147098f891cf63db40eb80fd023a20043b58f950faa15cc8a38f0093f71764222806d07be48043f887f50fce417466f813f028203ec0eb89fb09023a1a709c3df24021fc43fa87e720ba337c0a081d71cf138461bb836a9bc312b42524dbd9bc236f47cd4de1823a05040eb8e889b7b0f7c3b2876d0fce1fe466f959d1d3936267ba8fab1f523e6432e8de08ba719ccb11440b87be174a19ec33d1e410cee0498d88859b089c02890c106ad035e0158227232e0cec06b82cd044e0144036827b0286097c06e92932ba9035e19d91970056089c6de954501ae056c6ff40d7867636f41138db51d9a391c015833b1b7a089c6da805104be55146ff95d50d8654bc196827b0bb203ac68784451d8e1514024906b1d92035c1ef87f10fce102a6ffd5692ba936f619d83568be712b40c692508ba701ac27f90e0879315143cd433b844e174c13d80eb01ce0374a97954500a2343c036825f0bd617cc19d83c90e26340e164859e8be7174c02882270be6097c2ec827b05c654bcaa2931f1b6a15dc240802b088a340c76589571d923b147238ebb1d8e583c07c81cd009202541ef85450ff6594a681c5d3044e36d476191811d5d337e2a2804908151dde02483df2b0517ce11385d31b6a465c0a6815b1d85174e02882988a831c5cabd43c98d920efe2a0853f006d0d5e0158227059b014412f85cd2ba90a6611390c081af3b3c7648d1b1d8d02c634082da8057014483a847f00560a14028822700da0b340589545294e2c5c209953301ae46041a040d7844e01b423f802b050a02c4a5390152a5e36d458b936f01f60144aa2827b01d60efc17182cd08e611141ab8ea101ae0a62164c7170e1d0a667cf8fa710023b2a06bd01508e6174a058c2cd08fe00ac1428473088a089c028806d04f2340c80884130be6105c9b795331c82096414c82cb058a494405883570252063407d806d00a20a1468185ff01ae0d048c08ea105923c6c1e490ed0ece337a1e4ced51d7a3aa43bb8e4885933a8427882c30592437caf28eab1c963b5c3bb8ebe85931e248ed8eae8163089c036847f00560a14808936f082e0a64928812900a20b342398d030162035e19882c88163089c036847f00560a14808936f00a2104ca9984170532494409482cd079202c40c6901508e6340c12c82c501f609e42f98e410bfe11141a091811d4243b43b2876d0ee21fe46de95e51e4a035c7474dbd9e1e3f249078f7a85930b240b0429988fe4044036802b050a0b3402884731a06104ca99829923020d04164c69102fd0a6614c8051044e01b423f802b050a0b342398d032022104c12c82790be6186c68790991fee05846de833127820b72161d16921d90a6623f901100da089c80a802b050a0b3402884731a06104c9b7953304b203ec30d85ff088a343c37b870305920b0c169837f06f642647fb8dff23020cc414c8ea11c223a8c7238ec51d5e3aec0c787769c2343b43b687670ff21e247fd8f1b1e0638cc2d48ca0853301b402882271a1e404423f847300560a14681861b21320b3480a84132a661bdc381936f04b20dfc1bd8ff71bfe0cc48c08ea105a603ec13c85f3082e390422280b105323a3c4008e969c03152c57d40b1859a40540588e4c9bff0d040b092050b72078410a4d03844e3f3c12f495780ce01ac76445d39bea1a5c767833d80223e92166c47f00560a14113805100da097c0a1936e816302c480a8eca816311fc1e4802b050a11cc80a8445044e0144036919726320bcc0e3918b059a02c42ff825f1f9e0abc209841726de390407d81431dbe3ab476d8ec11bfe13dc0c9944f0fe21dc43a2920f20c63b6475981e11a050a6606b806d00a2089c239802b050a0f2477f9015088a03f414c82f323160b3412f8fcf1be6104c720834123023a8479288011e510a662ff83c908e6405422280511e3a460471b8227067a0a640c98f04867b430cb208f0a8533010c3b2876d0e8a1fe412c82af0156033c2198f9e81af01b4028822708e60f2477f901503e23a8419e80d7053203f4222822705e6462c166825f055e104c7e7925d1c8238fc4008e4281af40541e48e1108e601440368ecb1d5a3b6c6ff8ed9038e) (q (ReplayFast.packedGroup 6 0x145447c4eff8a2a0bdc07648d38692234a4ffc67b13fd3bce38b8319074651341a385992aa605241b9803127813bb638b897501d9213e17a82f7109d3b9618e956a9d1b1c5c7464ee38c862bf2770c7170b0a0ae42de8edf8b3227aa76ec7170b0a0ae44ba89ea9db70c641bc949907463b66aa983469daf1a4c34880ec9d5f0e647574bdf8dce2f7a19bc3370d913b56082812e87230e447364c238b0e308a765c5830b853b161bf8ec38176161c0e04bed8e3e08340b64271841a4d1c1388bec9d830c640f681e907ea0d1a75fd41f068d3af61ca8375267e23e4b1392c292eb16644ba4ebba702159a759c39911f20d244eb83d09d5f0d243fb4eada9ce1c3a746ce8d0e193aae0b58fee9d531bdc3874ea381d20842750d5512142166483e47338e66070a74ec6830e1d3a6e1d485409d333a34a454e97a8b24b0274ac7d304c61c4a4bdc37f12f53a4e18087129d1f0c3c16c4e6b8d861b1c7354df583ce5312272cdf520ee4cfc2728599030937d62c994b0857316146fa401b80360ae24fdc01b13f50efe00d83be9d1b006c82c4d61803635826f9c01b1be52b0600d8ac08783006c1e04271803609c23fbc01b0fed182600d860885db006c1764e8b80363a2a744c01b21a5275e00d89d682ff006c0bf495980362562743c01b2a8139e600d92929cdb006ca5f4e61803655f21cec01b0739397600d90d09c9b006cabb4d938036364a725c01b2859392600d954e8723006c1c8452580361492721c01b2a65148e00d85229643006c5904e4180364dba71fc01b26ed1fce00d87f29c77006c96e4e378036484270fc01b24e1080600d82009c2b006c9304e1380364812707c01b240d37e600d918e81db006c07649eb80363faa01bc01b006d26760b48fcc8cf319e46fc4977933a25dc60d93f3115a19c44f54e0382d237fe1bb949893ef07cc1da49eb93d6397c4e8497793ee25dc60d4df984a240824bbc8ad12ed37d600d87172a11372e5e4926a92ef308431c89769b7f164ca3493d90af133a631e8e14985b48f42bc4c278d0241a2611c01b01764b044c8951721a2070a475c57d11d5305e00d88091de5304e10595d098230ab4b0182fb0e1d26ae073830b1b9526766088b810ce222b472f8ad893030e0c44c497b8d0202ec16f4977970619c443588491c6a241c2a292948853536420284931086452c2144945814206ea487c6d9120d237e2ae8c16915b1b9c609890f11be22b4a1c859327de309a49dc57f179124861bc93da9237217c6f5490f8dce509461648eb8036164c730905911c7164c96648df8dd21b9c61148d7876a536c6f548ad874622b2469c3991b7d22b63758bb6897f006c25f929d05420efa399d5630389066e374900082df4d040a440e38c725862039c66d2689006e00d93cb115901c67388d7504fa39ba037c19b1ea1006e00d88ac80db13c421640298c6605ba013c55b02e100960df93110375006e012807300da0d34014892100de006c47588df11c619c4328948912e1006e013801b004a01bc12f8921069a038c038806d061e194446c406f804a0d344c0892100de25ea0b7c6d91be901be487893b11ae388443c87e110e21eec0b7862b00de01b41da8df903e2446c193416f82de00941a688eb1242238c36c802900e601b4244848b082e146446986330ce64b9a0b7c73302de0092399c07100de1ccc1c1834706261b14487894504760c943e188791c42246a4a2c07100da2364b0a9554923724844bd4733927624844a2891b0e6638824a2c93b075e1f643dd893b01c601c40368643061e36dc7aa8df904fa0c92490c0291242192c9ea492192ee235c0128945069a24ec4ce892104960ebc3ec88450f7633a4943499d91ae19c431f890e928b235c487807100e601bc1c183470d8a18a4341802500524fac325862b069a4dcc4a289ab0c7e26724a2c69b10be2114a0d8976805300a44a24df980e201bc18986ad228537d633486851831374e1bf80bb0d020b824cbc37f0cfe547a4adc0cb00f51716338824b0b8a53ec2f148a78cee17148294025932e229c6e9802512b537560e781f8932f374c2a58997115a0096037806d0049374e8ae8980804b05941058024876f0edc6d64dbd80ba532a6dad24902160794a3c445188a2376cac28fda88a33f642288dd29b13534c1d746b18d620c9c35986b925553216089927e96ab174411385f6957332145aa4429a6f210a4a834aab809e40924cdcaab1571264e4c9899a9abf357c0c981911cd9357e001818f1c3d318e928872d0b06466a615c65d1f0127ee04d93e09327264c0ca818f1c0522ee2be8542904f38e40ca8f228fff1ffc31c8c2a8fff3edc615863d15c5109621284210cfa50422bbc473204900ae028802b20490d5e25b8045088e0f7c3ab964d081100ae028822706ae00ac17190c126250cf64138140859b076491188ba8533024404b8e0e81af15bc286954680570d5c24082cd232e056c11380510056035c14c952f1f81035e01587ff06ae15dc166915901ae014411382992a5e0cf2400c3cb21411ffe1ab8051044e430498c402b86ae014411390c100a2089c06b8139232e0d5caa282cd02b655a48ac8db50aee09ec6fc80eb01ce037434184810056343c3898ff71a060fec2b98f832a8a04e475084f50ffe024c08090c31abe1db407c87f91e36) (ReplayFast.packedGroup 6 0x3e962a78a269ed711ec2e14f078cea19c44f34e6981821cca1fdc6c707f5302e7f08c0a9bdf19cc6f74e598d9e51125eac6e90dd62f524c2c8a3130937360ec8f069b93141c29644679b9a11b423084671b91359e2318d669bb733946b3844d1c16000c6ed81911cb1399e07e959b2a95376e733844d1cd137366e6846308b6376a6e6cdcd08d23f4a574cfab0a3e146c5744c298a26478a605cc0b0a3a30a2302cf6b1b39180e149877e8847017c21146018c02180c3028fba8c033d743008f669f3f3efc7d984b71c713dae7ae84531ec13da602e95f09b43107c67e42b19e5a38941588f4698573dac6158f869b3f3da46d0844f1b3d3da622b84691ed13e76a128c8288bb03ac681445188ba11426dfc5070b790fee36283fa9afb47c497b948a985b1a046be48118d9e20423cfc79f0519164e839821083073b8c2be8f9b0b26238c616850f094a36fc01981829f370e8c7774e8b9d163a1a7ccc17b006d2d4633a890694b7296c08f8b50908b1b744388873108a17827cbc09d01324cd27c6c8c91b39020e01184aa80c3020c0304f898cfa508c20b8cd70a520b6cae6872d09093de607b807a9eef19a441f4f738cfa503cb054f519ba64f444bd4f2785be50dc1704eeda82a280a58dc9911c9208ba551caa3122e091c58d4ec19382510c5044e6d81de39b2103c57d040d213e3698a6285e70bcc42743a187423b024bac71712e912fe9af84be9b97161c6e548f7813a23da26ac6a709a91dfe334877e9b9f03e46e7413d81ea04f2590c2d31641304e2c28c129af300cc6bc4ee38e2e3c9a169c5cf05a50a6604982988ac71bac2b14eab8dce4cc22f0c6cf0bc11e5e01f87969abb13fc6ae411181ce0442736c045243d24d60ea95ba8e5319b449a46ed8cfa1ca22dbc6e70b6d135637684d48f23073c3c84085839e02122c7c4fd0b1d37ce17593b081c309f40704dcf89e2480a6e3c0972b552cf6375934c96772cec59e4959993625625a6d4c11cd92ceea9a8b3b0a9e2d32546ca8d0a962a12665c8790fc221dc39a961b1bd52efe28c92ae957b170c1604a6d8dd61b9c55e8ccb14da02a45df4c858dfe1b24a8e8c84998f0de40e24c8f859603022a0c5411fda55d42a14239854208e2628c6930c45305e38f911082cf083c0b345418a4e0e7460b85990a8227aa618c54b18a923c6a2a8c50915714dc4554723ab9a52422cac5371d55081e103859487230dd41c8445d8e4623c46e3845d1b9d2ca636b867d191d09fe337827e95bf3a2c3114abd8dd61b9c59446419d46170231bc37f15bd18ce36c8b9a866f331c8f9870c85a7105453d4115a63e3dda058c637157a30c41d5828507523dbc32089eb0746045411d8ee3066e02c431988eb05722f5c6f940b18cfe1b5c20b8c8f05a602c219bcf6f066e045477186d711d63bb26f9d34d0c863e245614337822a18ac011805f00a20cdc8de8640866f3b8c315811500be30c436b85cd0bea1bcc37f8f6f050a008c00f862b11d63a343858543066d30c608a8ee30dae1b6c142862b0c6e19046188f6f0e2e3c9c83e85970b261c3c776867f29e237cc7a8952f067e0d1c0a1835106f641a473085af07ad3bb693790a304b2150c1154e4b867e3ffc99f4c318c8218ac011805f00a246f231bc2851ede17b638b88091d3617b2304c673186117de72581c48bdb3c9c07641159dc63e6432085ed0c6e3dcc1d58285075227ac1d1862b1dba23ac0c38609022a17dc37f83419dda165c7464115850a106c2098e430c561b0c1a08e79066604540ac815b0b8247cc2454609850a18ac2fc85fd0906173c37f91f31d1917b67cc86410c563b8c36b82850c123de420d84131c863e3437985ed1d5a311c073816e9f1b18247cc8ee30db618ac2fb85d11f1a0d4431b82230e2e3e5a7c6cee31f32190431586091ef2106c38c88f91d5a0c0417b907511b23e327bcc5f90bfa1b142e786f31d5a311c0738149003e41d48de46099f32190477186d7050a182420d84131c863de437985ed1d5a1c3c62386c905fa0c0408793c31c813de61428ee31f321904304841b0826390c31585f71cf2050c62387170c6d182631585f90bfa1b143798c470c123de27ccc2851f320ea41d58f6f101203b27ccc2851dc618aca0886f32af61c44387869101da16647b74abd8c862af2623cead0e1e0c041a346338c66311a7cbd52f0e1d0d0e33e83429f27161438f907e9f230efc2ba4c478cd219cc6234f8d8c662bfa7c5c3d50b7a383c2e14f89a04229220bfc17f068d3e0608495209ef71bfc37985c28c130a1431580830286182255ec63315793de62fc85cf23793dde13d82f305b10d062f683409d2303ac29746418c823a427b9c64313a93dbe3218e019c022bc27b6c6db274516562ca85be986b152c61a4f51850a18ac7208e790be918de7a8854b18e618dc57d4f5198a618dc5784145828a0e841a24341850a18ac1a081431cf101a60348bf496ab573427143418d8a0d021a1c2850c5617f420a8b2086830d0c1a08b552a892b06560815e9e53420ca8e4f27875616643884f259472152c50e4bdf8dd62f7a790c0c12bd93c76a3f8ab69e370ea4076439f873e0e840764f19867e0d0c1cf92289e1f0fa4a504f0d85b23ac416e4f0baaa649f2782c5050fa13b8e31c8ee29e07202474d8eec840308047704f01a67e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e213bc6130909094e26a8e59120d08e608f887a81d31ab442f87bb2949030e200897680c301842e680e904a6030c22e867f1c3a02c436b86cd04720a9c381837f1eda060c5eb835d04ee313474689070b121aac2b19010854f4224793805907da108416c83e9061e45dc13c862884ef54945e1423980c2173407482530cfe387406186d706320ddc91a805905be0b8414f830e81d3018411c864b01861b6c07480b106220d447c240e981d201842e6833f203e134c70e86f30e020a9c7dd8ca704ee4c94451433f80c203a405886db27460cfc5a386cd0b0a082c38b88eb0b862f5c5df433f80c64f7c0a38e9b04c50a9e18c806306e24c5476e4263a8ba0a9a0a3c379292d03a603085cd01d217ec37f86f3203e2d1c06180b10db61b349d194252ab22d2c37388eb10123b8c44c933914860e0c3418d0281d34db40308b47018602c436682391c3a1bcc0a38ab900d2332c36e86a701d1051e0308e1d0dfe192c06180b11e063a6c04e830d028e23da11ccb47018602c436d86cd27465094aac8b4b0dce1c5c07441159c923e42030c2630c060dfc33f85410796030c36d8239067e045403082c0867f1b6c1e582c104c6180c1bf867f018604542a0841b082608e422e8e43067e00c432d433f84c6180c1bf867f018604542a0841b082608e422e8e43079602c436b8e411cf21b241e880691f4e527c3758581114a3f841c18683067e0d1c389857129c908e613186030a820f2c36d82390c120b0211cc60311da098c061837f0a8208e40bc949880c3094c2e886c50cfe0dfc22e80611cf2196e0a1834707525524747460984a61b0c476831900c23ff473c46038186098c1e58b4700c601a455c8fa70dd61b34700883f22121f6442f86d929aa31ca2a0cf6d0797098c2c286090e2e18dc77180b10dae15041e586028a8323ac5a385851dc61c5c105838f0b862f5c28c865b0d061c3c1d485411db9196e366933c8c13098c2c287170c6e02c436d896d0b0a3b8c38b820b0c120e3c5eb8b470d9a2efc2e1460991c63bbcaba83a924990db618c8ed906d9018605a812b00c104564688114847319fc18c841b1c8239e446882388b2b36fc2e14541920e1b644bf43cb86320e8c3878c471e1605ba1c7c31907461c3c6238ead02860bf41e542638162098c30482230dce3152179c6eb0dce2f12131c26301620bcc1bb83a3292e0a3c14f8ead0e2e152c63a877f18e50bce17982230dd61b9c5e842f3871e0bcc0c185410f721f0c84688790dba1b641dd8c7f1522165461c45418a8219b45c2957914fd15065ce957915250d76334867318750bce5dd866d17a1098e0588b4704461a9c35986e70dba2e744388d710f76296ca528b008447241c36c8b9b1522414c62940e991324d8499c40c3a0d2030c1be82230b9a407c32584d31c3a585437f82f300c603a41318ca704ee026c04c9357041257b213bc4130dae390c6428e4081d31bfc37984130b9a0df436b87ab26ae3a1c7218f81190a39a472080e904ee0d1a179ce1d0dfe407c20984d30b9a0df436b820d268e150474342238732088a14ec9eb1579088e832822301862fb414e42e5968e0d7436c8c188447234c061c399018641a436d82230582387432585cd2c2a0d2417982e48447030c83486db04460b021e8c609071f19cc61a42239e0223e438c834929ce1d8c06e830105ca088c19f8ee50bf60c6c72040c3873241a405883d10b9a192c70e96150186199c1c78a6d09cb23e43418fe085e70bcc18543d18e3e36d41e888f9267e060c27286830b1228b45128a2b142627f42e4865b290205ac54250698db64e8c99f83990e321b5c36d906b0cfe0dec83485af222e25b2835c8f90d0602c45a394250dce3f8282bd51d20ad419638c83991b6b23e417b94e687db422421083ed07d24b2c9e296030c51329e18d8ca6871f0c641c792c320ee37646da834687a3083c1a483d08fef0e643fb4d938836104c6c9505988f616e2829c11f1c692a0e33486731505411e3398e4ea03f192c83d501da13638821cac719072a0f5c83296291c3d3afe38182e091df07a407648d58d4e2352468d31f04ea3a3a1c8cebf277d0a8e1518390890f076447740e982de554c89880e9094a15e2228c45101bf121c4bb40db81b6027406e80df270a41d4468501195162a4c8018a7ea003148c2754fff813a2346142809911a13e967d2848d12ed3a568d48e5709c52e9e8ac848a8fa71a0c2db445d813a026406e8ba685531f4c15482631d2a039c22e48d1828e236446845259c3e14927fdc3ab1e350c161d483049fef014c81d95da9c4712dc2578e2290cb21946d74fed8cea3062564c63d16dd2b0e561854b1591324e31a8c9286b30a4c1ac93611d552c6631e8b189fd72be431e8c60991f015c6474235846a30421cdc719073655ea575c67315d53f76566863d17c115ae2b59068950b3f745424fe18d9a4ce27efc6750ce22ab2394c5c902d61ca27eec5371515229e20288a68c07278451589fd0c0628b27edce01160515ae2b591e29933161c64c4fd98cea4ce2292c525208d3f5e33493749fa719a43428eaa9f9f4a2434a4fc9892619927e3cb53186602a45444e0b9c1657f40014fc18dd61b9c5f14fbb8fa6098c387459d830e079c0f4871082ef16740bb4fad8db231e272cc6a91cb13e9e5e1854b1795) (ReplayFast.packedGroup 6 0x1b344b991088cc34a14946442586fa1b5c38c89da883b1bbca35890685a74244882407797062b6c60f866900ee307434286d3115a18d499c4077915a01dc60d8b8319d22b6a089c88d123501de03b8669183d01de4528683170601dc3158adb0c9230840748b370226217c430885310e64d243548c1f0cc20a3c1698bb707eb0ddca4b42d38226217c5c182578da64cba089c8a50d06527403b40e98cea3fb4074869a80ef2e0c2e686d7114a1a4403b811304ae0c641d187d116ce18946ec83f5292e051c37b88552899095e59b8c1f176e31fc56d4113983e19a42e6867f2c2a17d411d82571972321203bcc1f0cd22e0c2e686d7128e0b4c53d89af083a528c743842500ee3224089823b1bfe321265cc6d7063248d2653c899258a3fd2644c5cd05a629ec20e94a32b861092642cb3d176d2f9e1258fe30f62421442394a50d6e4a1a452c8a511f22f9a452cc1f0cd222b44bb88f318424e8c1648383114931fe1218de7233a54ea63ad49707463aa261dcd9708d2113c6ca4c379b22115c79b4c35abd2403c2dc4c3184ae095401b4c2f951a2a52611c0f501012fb6180909f065a1de25bec4b7088e1d1c3f490df07be1d5c20485ff19712cc631e8ec0922f2fb40e246038c06245c5be824316612fb60e081052b9d2f7e23f956e969f1924b0a4af5969e2bd45c84bdb8132027c2734bd58cba1a725e8c67d28092f3611d8b3c87871b4c1e14bc5977e540c67542bd857a096a5e1c61325ed2efe27784af20e10d961b29132906b09243f784fd10692ef6a4f822a97771314a864b8f83c2078ca1c4b8b87e60cda5c2c4850b721444a6e4b75ab92289a5a5ce4510ca11246d64b2181d60c3a320d1f1088258043204b1fa732128a58ec2f510752c062278db295d747c497b870c95d31424a454ae59eba13f47b14ac58da654f2561cfd915592a9ea1585fa954b3f3ca454aa3aa8a54bc41d4a939c1611246724a8fa9e200dc12b8b208ba319fc2e882550bf50e56289839494db23242714a638e2e3b8c7cd838e842b04a410a4a5b8daa1c544d34723a84614a466b867d082e1c8c81b4a438b923aaa500c64f294d27ae33a89de93b7161c8d149c984f6527c84f49af882a1074721497f8da21b4c5c849539dc61fdc10787031d66305a47bc3110ffe195c79e48ed8c7a2942471caa1023e319246ac11f15f123465a9811f14b9229e2c4856290f7092ca2348798a922b6a428c37b0fed21165ce824b1089091e78e947f048e2c7a422cb9d04a22aba3d5c9af1ce918fe31f89c90496276a3cbc16b06b505260b7908302911dfe780859f267d1c2637586e7140119de36186c72a71199e36788a68cb70c641bb931507463ab231fc25129dd182e61a8c2e8c132bc42a68ada8c07176455145f7813a026416e45dba88e2e722ddc3a3275916c604e8e0c8ae3161410585c28a8330c463a44e5a87e428226ac4d51b9a3a9226ac1d103aa3b42269ce010c7e2cfa24fc45d1ac1120ea1895212811117601a940c8837096c06d4401823e293a1f6c7e3236d0f4e01981848187060c03080c3186d060e03080c311e202c433980c300c21b3463d86e710fe241c42886a903050f2e344860a85e71b343ec87db11aa20fa061c0c301622e1453f82f30c7e0dc408f8ae485e719ac61d42238a8a0dc2061c3cb016219dcb0c863f05e60e641fe840501862a9470083190746384414f93bf194602c477187171f3627ac0c2870f0e120e44019958f0446185424143cb8cee02c43668253073210142ed8b9d0dce298c483887f10be21440c18e4f171d0bce1e580b10cee360c31f86cd073210142ed82f3120e21fc4288af71c02060e35586cd0b421c5c0c1849b0926127c80143cb816219dc1cc840517150e6636688450d521a9c7754395a4a249b424243719c6a1a9c3598d7081871764061436d86fe308a103c71f040d0b96a5d85f685bf0e6472542779d7a41da0ffc6710b6105b6232879681b7036c05882df11f20bdc36d871907321eac16080df9e024d1c77180ec81b71c641cc806101620b7c3d58f0111f20df436d8bed02da0f4c29781ff01b60e6c076801d005e40ec2138fa504ee52f206dc06101620b7c1be83990e324cfc47c816d03fe006c7808bed0f561b6c32880db01da0c0417282d905ae1bfc05a81a32352236482188f907321c64780816d03fe03b41808bed0a5e35e472586c71c862ba42bd83f107d6037a172c3990e3223e45f686830f5602c417240db803a036a16fc06105be0f2c57583ed06da0dc4272436d9e024cfc47c839906f61c6447692c3063241dc1d08eaf053e2154730839529ce0b8437c877906d90fb603083cb15d64cfc2c488f907323b8c77783d117ae241c36686ab077629242b18ac487970f2c338863f079610043388b7509c90f2e47c868305be0dec03083ed0802106c1e586dd120e21dc375873517b616ec5de441b92a619cc7578a1688034cfc47c92c30742006a1f6d33f0b1223e41cc8ee31dde0f448188bd50d9a241c35583bb179a158c54743d180364b0a1b8c6eb15850b7e16f837107a2586455343d185be0dc40308b450c7d0dc60308b4504a60cfe55a824716390b7e03082df11f20cfc0308b450d060dc41e5c6a71fc10dc60308b4517be241a19fc37506e23abc79242df80c223e40c1868319122d147f042a78692)) (q (ReplayFast.packedGroup 6 0x3ae442c8d9d0d0e183c78a468789b23ae408181411eb601740a5c14b0265183e2d18445039e564c8f587890f16207498485571eba190c41844d987da06347b084f30b4605047ad8da1088a076426c8d9d0c1e092440190ed1e2a00143b444d987da06347b085a302823d6c6d0844508e63d747068a2702ae3c521f6cf6109e6168c0a08f5b00ba36841f68f1520723ae440184d90c1f1114343860f1eba20c62388f6490070764124882d2186163477c855b0d31183e07b85a30e6e206430780808d0f03dc0ec8001106a48ca1f6cf610b4605047ad8da107da289c75c81f10b4611140b2847308fe3d747b2883515f62064307c6430aad128676a84a1137d0fb60e78f6101f213cc2d181411eb6368422288591b3a01941f68521095a49b47128091007637744018737075a373404243ed81f2203c39d8ddd2be638941a2cf2d0427439c7a441419ec2368422283451ec6168c27982131e2a050475c88591b3a58ec3c78741031a204c70090708283073c07c84f30b46050477c8101218644643b6818d10263804290414187da3804290880f0ece05021f6c18d034e1a1c71242139ec20d147b184f30b460fb475c860f03b23be40d0869903ba156c109858d02ae20c46ce873b2c75183e1a28f631ec20fb475c85a32186417439e963b09b336740ab8a2687db052c0ef88590426374c6ce4345868a3c548ac83451e2a24fc75c8f611b3a58ec39b82490fc624dc638434587fa3d846d08d170b520d1475c88591b3a1214246963b20da1cdc39e855b0fc61e2c5e2915d1c6a3d7c4c28ef907e257342b78ca10c1e389402a8e42868b3d842d480f91b4211147258e01068a3be408281e9197a0fb40c24345906e3d842d48ca11c4a03e47258e011b4239046ce8139088a1364407852109ea3d9c7d08344906f3d847258e011b4239046ce85a901f2111468b87890f0e1e3486f8745102656742908f5d09ea13bc7b38f5f1e9220dc8a782af015e389430c8ce69c97072c7b0818d23b61e243c387670e8a47847128e49834e31c2720c1cb1ec216a407c8da1088a0104b1d88030e7a1d041d6878b102620cc0c68e0120e213d47b391771e9138d628882b303d23a7c7af4e299fe25672706c0f90b4e20d43c288329c0312b425b868f1c49379e88689ce9ba706340d78fb11c4937361718dbf861e3d226dacaab1b3936868ae93a29b2f4ecc77c4d9589ae130c7128add98623d7a56cd0c52b3121e656c887915b9336eb1d874110262efc66d4d7988b611a47ad8d9d00ba4092681d309027a417478a90c30d323be2675c4791b3a58ec3a0881319ba2efc7af95cd2036184c2568f6709ea41c266ec5a90b463c5483c8f6299b741447af4ccbac7612bc1f093e50e7132ee23b8d9c9973140c2974c999b623892644ccdd0aa932160a6875298e3430c77c4c3188ae30b68b98ddc9843579c7ae4c1fa2b23c5260ec2fd1e8d306e9288c2d0e592ede34b8f66893f4ccc24f4b8389ea13cc7b38e4d1ec5225625b8894966f12c42904687896e1a1c8f04adb80d63d72547c04f026926460808eb8926f1a642ad857319d63d7a401c5a922be219a399c4ef1ebd0fb67af855b09de0fb467546ed9df257ac7af45d1927e3ae2255d0171ecd12860c88ef8882b065485c813a877f17c4638436d88c611b422b8f5b1eca0c7c7ae42cf831a064477c8105059d0da666d870485e31b5438a8cba84ab50e41a39513226108de04d8099205a4d5a117cde726a21ec210bc209011507f61768e15045d05ee0e1828f286505de2e894f10c9e4222073cfc117a6320c62b80e7173d058e71d801b1a0504a62e48fd281cf19a440140b7816e4b041bf8ec3020a026c59b80bb01ce25ec9b88c31223a1284187947d2141039e05b92c106fe3b0c082809b01761b5c0738c31082a1284a8b939906d2509c89940e79ba60bc459b830e816f2cdc05d858706fe19fc07381fd02c602dc4c88e6517b6105409481c31ea20954618817902f62e0ca1a80eb061e4dc2094c0e70cfe058c4c884150b0e2f6c0948c1a82c705dc073820b0176161c1bf821702c6055c0e18587126e2cdc05d867f1ea238a480a8c3102f61bb210bc0e70416161c49b8b3701760dfc33f815903863d44618821702f605e464c84170a62425c075823726e1058e0bb836d01ce082c2c3893701760dfc54781290386042c0b1436d966e039c1058587126e05dc7a882178176161c1bf85f11862557c64c417781ce07f405d858706fe105425095171d12140c0bb829f028d05de10580330e66052c0ac904307523a4c1a240e78cfe039c36b837f1125039e59b8587126e546c56d80e709560db405b8bb729e20efc0bb8216976f264459b85f11ea10db659b8587126e3794a828bb681cf2cdc0198023082a085c073813306d9306e59b8bb798623d425c1c4e509423e6259bc5870dae309a56dc22f2a2e105c2984a7b8706443c38746b18da21ac233dc67b0da61cba4edc0f5239d26be38d85b90b0616142e093e7287245749448bc3077a43dc4d7864928323a8c34a49af9b4225da4bfcaef1712090c5a444b58ae656fa148c749096a13e404b80f120c6461411f82911fe925ce367897e928f0254909491b8aba24d2452c8d11649218612d8d110d5357ec35495f929062c9230fc61f0915214e3288cb48d532c54afc8b6e8d37) (q (ReplayFast.packedGroup 6 0x3ae4022814b02833be403e85a108c6377439e878b194224fc78a4045825e3ae40c681a11e2a05047ae8449008a12b425b84b31ec23d7c42c8d9d0f1e3d8c2b994ce808b01140dc814b90b236720a0c1a11e2a026c0978eb9020601140c6807d0b42345c0a084ad015a1d243c581f9039e07347b18f590a2247b419c839f025653741f988e71d1505060d08f15013601140c6807d0b42050405687430e921f8c3c581f901aa073c0e68f631eb214449ca83c11c263d7c9b3946c828312dc2598f6102963d7a097c07d04e201140c681410fea1d2409791e1015a3d747b084ad09663d7c80d855b02963be40e8824c829714140c6939503423d8c78a878f197614b20a0c18d00fa168482e878b218620cc77c81a11e2904be1ef8449008a1684ace959f085a3d847b180d509fe16cc7b38f1523f20abc90c8f4880fb345c6d08445028204bc7ad807d029606340b984ad0992389402281b91b3a120423b88591eca3d7475c83df04ba02b43a3874321be1d9c41a92c921863d8c7b38ef903521c1c5dd425d9b420504222814b031a05cc256807d099238940978f5b008a06e46ce84771eba216475c80cf01e24ef478a87f50342417463841b99bba03bc90e4173828232e403e414b80fa05040a584c90d1d052e0a58d9d22ae055c78a8da1028212047b2807d0a0614bc0b98f6f0dc618f431a8c7d284632020b9ca491fb62bec82081f3159d052e6d08e25028201f4281814b1b4211140a0807d0a0614bc2568cf1055e46c20a5c4451c4a14bc2568cf1055e0ac47a4914f0fe501f60978f5b029621646ce80411b4211140b9807d1c4a06e44338215035e3c520dcc07d1c4a052c42c8d9d025e3d6c7af83e10e6e1cf43f1878b037207b40ef81e51ec63c5477c95930e9a0634256868e83731cdc03e8e25029606440b98f65050a05040a58859025e3684244850501da0b8c03e8e2525aa06e46ce80651ebe3d6c68b818d035e06dc0d38f150e0a3be407a878f039249cc7b187071ecd06460818ce680fb05cc7b28285029621640978da1091236747ad8f5f07c205042228e6d1bba03bc259818d0e6e33c49ff87e3055e17642ee8f2d00b640e412e8f151e8e064403e8ef91e923d9c0f282f7110105ce0a588591b3a3d7c0a08da1088a11d47ae8173185a38920b9cf5f1b42050423a8f5d09ee04bc7ad814b10b236740208065012e111404c8173031a06bc0d38f151df203d4433878f03921cdc7b187fb0a0e07b4151c2e301d905ce02a915102973d7c0978f5b028236842228eb9054611d42408f5d1b3a01040a58c2d2b3238943fa87f90d1e41743a084ad2186219c7f28ef91e2a156c0ee817285473d7c0978f5b1b4211147b282a300aa013c02d8e251b3a3cb44e785dd27f90a8e75c8f5f025e3d6c0a08da1088a0a8c23b8f5d2b321fc43fa874520ba430c77c82a5031a06840d38f151c4a01140788d54854b3684222814108ee3d74acc87f520ba430c77c8ed502ae33fc78a42a39d723d7c0978f5b1b4211146ce80410296085439b82492186365a10acd9d00fe3774ad789cf21ce38920a5c12f1eb601046d08445031a39b471281af034e3c5477c916110cd04be0a08da1088a11f42378d9d1eba04bc75c814b1ebe30b4acc8e250fea591c82e8e48829736747ae8d95197104be0a0812f098632e2097cda102820b3c78a846f1eba11f46ce84451ebe04bc0f28215031a069c0a58e251ec6377428387370b3e1f8c2ad91671bc508562dd9248825f36840a0847b059e3c54081805d1df20854b23812f1c4a0644a538c2e842b36840a0847b1eca0a141678f1508de3d747af847d1b3a11140c6814b1ec6141c0f680ed0b3e0ea42c0952b0af5052e56c959282833d840a08f5b00ba0a8c2d48f15029605047ad8da1088a085404c809f050a38947af8f6508fe11c46ce8c2d1eb9085675c8f61054616a478a83ed1ec605047ad8da1088a08547ae82a508fe367468193090ab641748618ef90ae63d7c7f28c2d095a3262152c2151b423d8415185a9174e3c5210acda11ec205047ad82a30b523c541f68f6303c60174238851101da471c8ae8ed70736085416042a382823d6c7b082a5059e3ae415184ef1ebe027c5c18f48859f01740a5c1030295085610a8ade85470a940a08f5b00ba0a8c7ae82cf03a23be40d093b289b312c471242a387da3d8c0f181411eb601747b08da107d211c423985111eca367414280f701da0b8cabf8ef9020a068491f9397054600da167cf611b42111400083450e6e0b3c7bc8d9c859f4564152c1411eb63d846d084451e2a03e4167847310b23d7475c84f10022072c17183450f0a0a94250c3ad1b7d0d163f78249085a005487642cf9ec23c5407c83ed1ec605047ad805d1b4211146ce84d9068a38942508ddd0c1e05943a081ed10260b3c7af84ef166d0d1607c868f095a13347af84ef0a42203c39d95f3068913666ce8f611e2a03e41f68f6302823d6c6d08445031a183c71281a71df207248ed878b0e7a57cc79684d902ca289a307c0f90076377439c873d0e8a1e2c05692e5194212b437644d9831a36741f68f6302823d6c7b08da1088a345c0d381b722f23be40e491db0f121e1c3c6873b0ee2204c433800502e2156c8368f5d0916373c2f884ad1bbe096c5de8c8f1e190fb60a08f5b1ec236841f6818d09b2) (ReplayFast.packedGroup 6 0x48fc34c813102ae36741a9855b00223d7428289fb026a0b8c03e85a100aa016c7128f2d01223774077873726961e9c28092cf183a3d9a096c101027200447ae800500fa17040968165026104b602795ca8203026c09c806700223d740048f5b000a14440f48cbd0e3a03b47af855b05c6025c09881011e2a05940e5804f204a11dc7b084ef01f253d2080c0091eb601f42d085b302ae3d845e28d9c810f01044334011800a0044712808703223ae2043c087000a004471294870d0201f42c180091eb6112421580770a523d8427084851c52455c77c8157020a32f42e04011810e00247ad844900fa00447b0852900ed021e002868f1c4a021c7af81011d72295c6188d9c8203021c7af84f7000a1a3c71280091eb612cc2249201185a3f943fa8d9d0ab641748ab90c31df2041438e81450311021e002868f1c4a00447b0842b00fa16840808eb9010e2b942d98f15025a589477c412d9bf63282080c0091eb611240028a571b3a377439b87ef2b3e3d8cac88140810f00140048f5b089201f42d092010fea417440f90c30aae3be40618105209500460048f5b0892001403e85a109e238040798521101e437cace4009800a01f402e80111de2160c2be8e2500123d7409680871ebe403c2658fcb1ec23d8c2e08ae51ece03cc34c90391df2135475c833b02021a2c161412d80123d74227845703523d82043c4f707ca021c6ce885922ae3ae40ab8f1504da10b2043c00500223bc46188e24802300447b080091eba40546ce845700223d8480a8d9d000a591c712805d1bba1cdc1248135020604146388eb8802300247ae800509e2113c008880f10161cec0438f5f025a38946ee8d9d10b2455c0ab8eb91e2a072c1a2412d899a1a3a008c0091eba04b422784f10a320174002807d0b4200446ce80f7035e148471284ad1bba4274213873d0916207c2f880c30aad00460048f5d0a3201f442c915702ae3ae460b8f151b9a0042096c44f09e200141f5812d1ebe021c40781c11b3a22dc0ab84111e2a49b426c8dce838301f42d080f7035e13642904087889e401a004c0091b3a11cc0438f611af201da043c0091b3a0fa480640098012579c7b040098012389404383e900fa03ec25684b11ebe027c285901b03823d9c34b91d91ec9070628c8f4905ee03b4103911c81f711a46ee874110261cf43c580ef000a01f42d0852109e613bc7b18f5f197a027c77c8f4919422e0c78a4009800a521c3479647099a12b47b08f5f09de03ec6ce80f708d206bc407880d0e761ff4af9807b01023cb400490e7058a1264ad7831f185503ee02e8576810f001403e85a101f6040c0828eb91df2019c04981d1010e389434796471ec2069c876876d102606bc0dbc8b71b3906be00296471ec21a3c03e85a101ee11a402241a7899a3d7c277844508e611c46ce8f6501ee0114407880b0e761fec04082e31bce5462043c1031d72041477c83e9010e11142398d9d22c23772043c1031d72041477c81d10212041c07d807d0b42345c876876720ba1e2439e8ca11e2a021c6ce8ddd08d211b40a6cf611eca141482d403b800a01f42d08e012c76453483840058076001471281af00fa1614097c7170b8500ee01d8f5b000a38940d78f15034e3be40e4807d031a16840978d9d008203d40fc87890e76118c03d412f800a38940d38ef9036e01540c6807d025e141423b808b029a3ae429681010b42345c26484db1ebe40647b1855d09f224d2097c03b1eb6001471281a71df206dc03e85851a2e3d74224812f099214a426d8f5f20323d8c2bc88de825f00ec7ad83df00d6001471281a71df2024c0db805500fa345c0608f4905a20b2c98090191e5a3d1c7b1804b043e567c3f8872510b2264201dc0051c4a06bc78a81a71df207240c6807d0076579c09781a9a02a3672097cf5d0b4203d40fc87890e7604bc79684572be504be6a98f488077001471281af1e2a069c77c81c9031a01f42d08f6101f207e43c4878d0e76204c01d812f1b3a1814af980451e5a323c7a4412f9ec200ec7ae84f1000a38940d78f1500fa16840c680f9089e06a201dc03b1b46367201dc0051c4a06bc78a81a71df2072403e85a1031a3d8407c81f90f1a204c3c4873b036e161403a803b184657cc7969179285e011464795af08e24892022c4ad099a1ccc290403b88d23d82002c07d0b0a06342d080a1008a3d6c0028d9d025e3c5401d8f61038211144b186050de60fa421d909c838303bc6ee860f0e7a3d8c3c58dd4807700ec77c812f1e2a00146ce80451eb601f404d80ef031a1684af38f5d08ae377439e878b03f2564c0e68f631eb206867078f48807704bc78a80051b3a00ec07780a100fa16140c685a102d232840e087890f0e1bdc39d87451bba02b422284ad12c637242de412f800a01147ad818d00fa068477c85d103a204bc2d98f6321861d943b895ef0ab615748078f5e825f46bc7b08d9d01de1d0c39b92e51bba3d7c22290510c09001660f80051ec201f40228f5b025e06342d081f10b82052c7ae844f09e206a60b988591d7105ce0e58833068a1e120a5c47323d100160228f5b190a3ae40c6807d0b4204bc23e80871e2a20cc3c387450f121d9c0e5827121da00148fc80ad055e12b429680eb061a3d22097c0f301e23d8478a820b0ea5011602280ef01e2307c6ce4045825e)))) (q (q (ReplayFast.packedGroup 6 0x151403581f10086024468a8d1901fa09bc7b181e306724ef48fd80d50c02552c73391d500361d943b683171e8e1f9c410821f19be18bc2aa43398a8a010c3f887f50fce207c203855309724252137d5a120be567a0a0cf5d000a39cc7b08053031a064c77c82b11d720c7c1378f630b46050218fc0051ce616840a08f63059f15cc65e8033209d050627881d902810ac60ee9591209a40f4085960925490a460a8808c829b123c0ed80051ce603c40e781950b4a014c0fc81910f123d6c86f959f0299076e6ce80ef000d04261f891f3013e3b5a003cf5f000a39cc6ce803d00ca001c7b084690b4613cc03d87370e7a1d043f7881f10261484256812d02123d6cacf944b1eb904b641687ef09e6168c7af850b0a1e3d747b386970be6181c03685570d161b742c583e7200a422a084c0071ec2168c6ce846909e60014739803d00f61d044098521095a4e942ad807d9b3a3d8423480051ce600f403d8737105a168c279858a800f367428180070a5e0014739803d1a2e12b426484c50986131c7128f5b08c606e40c6819503263c5477c9397078e3d22003c519000a39cc6ce803d0b42001c25685290992130c7128f5b08c6151403d81b919e2282c39c873d032a19d40b387e7103e2f9420785590c7221a2003c5a1000a39cc6ce803d021201e439b873d0fde0924416881f2b423ae40038f5b08c61514acf85591eba0fc46e2807c800f16846ce900f0ab6162404f80051ce600f40038d4f1eca11bc7ae8ae51aba16347b381db234a3d62084cd9d0522001c6a795af139e11bc6478f5d1c4a04b40848ef8852316840028e73007a3d6c231854500f61cdc39e87ef103e567c2ac8f5d07e237143218f6484e30014739803d0a0614147af8f5d08ae09868b9807a80a709c47b080051ce6010c14883eb054a014c6ce81b9111212b415782b1015a017c13084210be2122a158c0051ce6010c7b08291054a014c6ce81b9095a512a056c2af01423d2497a82b080a709c46d18f61052209c41f580ad095a014c210847f1eca1a5c25540ad9ec23d74278827105220a9407980051ce6010c05687470e96437c40985211b9e168c78a8f6308660bb403b847f1eca06bc30042a5889e003c7ae429184e23d840028e7300863d7c25882911b3a0a9422288b6854b09c40028e7300863d847af84b1052236749fc8da31eb90a4623481b884e33d847ad845b1ec23d6c0028e73002b47843a3875d01e615148e680151129097604f80051ce6010c6ee81b9095a406c25a855b028a3be2126c091000a39cc07e81d9219e552c171876513f61d141b08f14828b0014739819301fe1cdc3b7817103aa074c7b18f590a1a0512103d41f1202062a0e0c1cb000a39cc07e8067032a03c402180971a2a346409d84150eca41742d08745215e0d8409184ad09663d6c029847d084254c41ee8f6305221caa0c4c0051ce6063c07f8189239a36740c88f5a83633a2428180051ce61dcc8cf8f490fe60bd41aa41af85ee3d220c8c3eb00a611f46e04189800a39cc0e491db1ec203d4ac987511ec63d6cacb900f1eba156c22b8de882af07240028e7301fe3ae40ab8d9d01ea36943a887731eb605c40b2c55b201d055e0f8800502c23ae473980ff0ea63d6c8e68759049204ea0a6d06f1eb9050607e81b1079904b628185a1013e04b478a814103b63d640a2ce371e9105062c78d991eb504b604884fd00d6001473981cf01e206548e781f905c61e24744876703ca552c75c4109800a39cc2d08193020f001473980ff09fa24d42ad900f1eb60416acf94cd239904060808f611b3a11a403b4103a4da3892080cf611b3a03dc0028e73007a1114238807b1eca1cdc39e82490f160404068c2850d2e3d240688f66820316840028e7301f63d8c2e095a103be3ae207dc0051ce607b40f181e91d723c5477c818f106501f60588f64807758ec8a68bbe802302c451140099eb63d842d08d9d2c76336c3a0848d10262efc7af83f10a1657343098f6709ea37848384005800a00247ad803b1d72040c0088f611c02295c6ce80fb02590046008803b1d72040c0048f5b000a295c6ce8463028100460088f5d0a0a01f48308005207d01f639c87e700223d740048f5b000a01f422284770a5211d46ce868f1eca1b940208e2502020f741f884391ebe12cc6248408820300447ae84751eca0a1403e86e50a5211dc01d8eb9020600247ad80051a2e040436386c51ac23cb44e785f90186177458a410180223d74002807d0a521a3c71284751eca0a1439e878b0a0a00ec75c85a1127e3c546508ef91e32492201dc0111eba00247ad80051a2e040401981070212041477c8145029a3674020803b1ec2055c8b0821482af141423a905a807705346ce810100223d740048f5b1a2e00ec27a86191ecd053608080111eba345c0a68f6102ae11e47b28619176d055e0088f5d00fa455c0ab85c10a2247f20a6c101006600448068f5c828b0424083803300223d740048f5b1a2e111422d8461029904060048f5b020211142318db4820304e400281011df205140b28a8f1b39059678a80091eb6001403e85a100ea021c0b2873d0f1632848cc8e24828b040477c90c320ba1cf40a091591b3905060028ddd025b339c712410180ce00247ad800502023d8c0ec812d0262055c6ce81411ec213cc01d4141800a) (ReplayFast.packedGroup 6 0x2ac7ad80491ec607bc06485071c763d1c0f880071ebe0ba47a48e0f0136026477c81bb1a86389444784b30e6102ae06481a9019202ac22b8c20815703d40028e73007a3d8c06488670e721d140968e25032a02ac1578f4905ea0c2a096c099034103267b180071ebe00147398f61017e03e42d48e250132384c7b380c91b3a00f401d846910ce3d6c39b874100b21e9c4098f49008a03049808c8f055e3d1c796821f0535032605f8e251ec23d8c0038f5f000a39cc0968f5d02823d6c25780c9028905067b08f63017e389404c8e131ece1a5c7b2847f028105162579630828302fc06b412d813207bc28880ed05ea3d22084c44508b6113c7ad8107a3d23d7206bc8c91c4902fe0028e73032a014a05cc409002317644bb400f850a1a5c7a48eff1ecd00261e6876d0ff24802003c00f1c4a001c02680b900123d6c26684732559002605f818d01720fc4285800700223be40048f6303aa001473980ff001e38948e6875904921dbcad081711d72156c25184c91ec21d5409640bf801e3894003804d00123d8c0088ef9000a39cc05f84c9099a3d847ad845b0b4615142a980051ce603fc40d8819215e09248e695a1031e050205cc00f1c4a001c02680051ce63d7405c80bf095a13242668f61028a3d6a05cc0091ec63d745728007000a39cc0088ef901fe003c712818d020a3d6c26681911ec20a942d18077126a11fc2ad8f651f9618043138a2b2a4e31ca003c0091ec6004477c800f1c4a123c6ce80071ec23d2428184c915a6323c7ae8457010a0634b278106810b0014739964701863d6c2a28c892b3d00260028e7300223be407f800f1c4a345c06b84ad099213342688f611eb6021405d80b91b3a58ec07b87390eb61f9c0c796311e2a3d7417681e320a21234084800919d615ac81340b981ae003c71284cd1eb613247b084ad000a39cc05c8f5d028b58c43f287ef2b39050675c812da3423c5205cc0d7001e389404280b90176001473984cd1eb6151402484c91ec2116c26884ad00223be407f812d1e5a05048e68a790ec211e43f68f650bba103a0a0c0051ce6063c78a81e311060014739818f1e2a3cb47ad85451eca17f492185dd01623182096c0d7001e389404280bb042502160028e73001e389406b84cd1eb6151402484c91ec2116c25680111df203fc09680bd031a47343b087ed081e176412d8005001e389406b84cd1eb639cc0088ef901fe12b42648f61025a02f40c680851e2a47343af873d2c763674024845b0a8a1d843f6840707c658c47ae840f0eb21dbc2c4848f1a2a3cb42ef85dd1eca066c23c81710522074475c412d800a39cc2a2804908b6013402b8d9d1e5a58ec39c87e7215e103ca30933a81af035c011945681af571c7ad80d70a1a001473980111df203fc0078e251a2e02fc0c691cd0eb21dbc0428f15036a129cae0855b02e207440e98eb923ea3d62042c0051ce6004477c80ff239a1d740e487551ec206c40f68156804f16cc2974011804e3d8c008818d059d00460088f61001e38940138f630a1a15cc9d38f5b000a39cc0428eb901fa47343ac87ef2b3a363c7ae4085801e38940138f632b22068c78a85730a1a4e9c7ad80111ec202142568d1f08b60014739854500920f741f884071eba03263f4880f1b9d02160138f630ae65342013c0111ec2003c712848f000a39cc2d180c90282068c78a81cf004e03e40fc87890f0a1d9c40e95a11d7207940428f5b099a0a94252850b15b604b2042c0f90b46073c0fc8789103a1d743c2809f091e0014739845b239a002c006812d054602120a0c0c9001e389424780111ec2001c02685a30b1200147399251099a133c7ad8545150e17042dc871b05622a245238eb90c8609bc7b288831eb903260078e25091e00447b08007009a168c279809f000a39cc0c69251095a13347ad80490a8a116c0648521101e437c3b387e92b3e56842038f5d1d720f7428592491c863c62064c0111ec2003c712818d091e001c92884cd1eb6116c0028e73009212b439685a309e605a406480c701f23c547a482b1057e439c75c8f471e5a087c24387211d75001e6ce80f7000d00460078e250a061324008818d028100460078e250992140c0088141817e008c2524011801e38940088f630992140c0d18f15094a009e2d280051ce60f741f583f11eb63d742a284490f3900462b9835e801f001473980a10086003c78a80f1032a05340298f6300223be42b981e9201e3a247ad8545004e3ae4a5985a10565009e2b99591040e062c1bc92571d2100460078f15029a3d8c0028e73032a014c07f81c902ae07b40d8875d239a06247ad8787201e1dc4013400f813e001473980111b3a03bc0078f5d08ae37740a08ef903261d440a2805302ca3d6a0a0c011091e076c7b18573208a123c00881db1ec615cc0078f5d0a1a3d84029818d2b22410c18f8eb8801f123c00881db1ec636740078d8f1df1003e1f880051ce6064c007825c802300441f8900d0022368c7ad850b000a39cc7b08053096e06340c98ef905623ae40a08d8f1ec5050607984f3049900460088f5b03220502008cf5d00220a4475c80051ce609bc0a080d5a0563d8a008cf5d000a39cc22281410a3206442408f5b1eca151406a8eb900223d8cacf87f5103e02c42aa401182a23794820801081ab3d741ef80051ce6)) (q (ReplayFast.packedGroup 6 0x3246ce80051ce615141f0844508ee1e6c7ae40cd80263d6c00580051ce615142d280cd103203ec222855281f7033440c80051ce6001c7af800b00263d6c27c85450b4a0f843c88553105e11243fe8f5d092e034e282916c819b001c7af800b105a1e42056c0ff031e15748e68d851ba100be06680051ce6004c7ad8049000e3d7c0568eb901a6367407d802f1eba4da4130402f85c614148ee844100ee00bc23292291eca3d6430982ef1ecd03ee0028e7300263d6c024800b088a01ec39e881f0b4a4b62069c0071ebe004c7ad83e10016001473980d3088a11dc1e48f5c81a702b475c82e300263d6c0028e7301a603fc77c809b03ca22047ae844900ed034e0568eb901123cb406980cd00263d6c00581cf000e3d7c0028e7301f63d1c6f682e9043e3d647b38dc7234a28ec3c5809b0132168470281f881f702b475c8f4905c6004c7ad800b000a39cc04e80fb1ece0bbc7ac81eb11023d7408280051ce606340ca82891c4903ee0038f5f001613e40028e7313ae28ec0f285a11df2063c48d40ad800e3d7c0098f5b000a39cc005813b015a36740e08e251192001473980fd000e3d7c27c844508ee00247ae40ada0ba1cf43b38789019a0b8c0028e7300263d6c024800b039e01d403d9369088a141429885a1094207ea009c00b039e0014739801302123ae409d87670f1202b417180cd01f502b600581091d72001473980fd015a11140038f5f09f2073c04b90cf01ea06da084c013202a36740848ef90136079407a8065000e3d7c00584f9039e025c2d282710546276a084cd9d01ea001473980650026001c7af800b09f2073c04b855d1ba21dd43b791850f0a0b8c07dc4a103ed02b6009800b039e001473985a5035202ae01e886721de4a42009c0051ce606340ca96471c49002e0038f5f1ec6002c27b84ef1eba3d8400995971eb5004e7b180071ebe002c27b8f5d09f63d9c00980051ce602ac6ce803d10ce1ce43f384ed0a8a0f8420384b3092238946f48099025902ae7b180071ebe002c27b8f5d09de3d8427d8f6700260014739847723d23d6c2a28bc30dc63d940588c1480870014739854503e2001c7af8eb902c203f49da814d1c49004e22291e91eb61184021400b9ec6002c00981091ec1004e0098f6700160db46ce80ab202a3d6a055c0131ece002c222844908c23d74021cbc31ec9002e0098f6701563d640e68f63000e3d7c04b80051ce6002c6ce803d01ea219c08387390e7a37b43a2878b1e92006c02180fb03d238942d48ef9057e3d840c7875122fa3d6a005c0131ece02ac7ac8f6303e2001c7af80051ce6345c0a2800b015a37b47a4801b038e07a40f68f2d1df2058407f818f024a10c43a98f651eb617741f091cd19be1fb43b04125800a39cc7b180131ece02ac7ac8145001602b46f6801b03d23be40c780ff03da3ae40e68f610b521d540b98f5b02963d72005cf63000e3d7c0028e7300ce002c0358eb91eba055c7b0814b1eb61514257812482af01ac7ae80051ce6565c23b8f5b0a8a250a0a2cf6303e2001473980f901e23d847128f49013201344eb8ef505a207a40f68f652462058480a8f2d0bfa3d6c2ee8545143902b67b180131ece14540558f59039a001c7af8097000a39cc3a787fb0e8a1e140218e25013202b40c7812d9df207a40d780ec815b07340038f5f012e1d3c3a287fb0f0a010c71290e30fd2473c8ed85a11e923d8451d8ef508fa3d940968f5a808707340028e73032a418c0fb82af1e920eb490c401381563d640e680071ebe025c0028e7305de004c7ad81451c4a010c07880bf015a06a4083c06502c902b60098f5b1ec611140568d9d08ae041a056c1451c4a02fc0028e7301e2004c7ad80ab1eb20bbc0e68f63000e3d7c04b95971eba01ac22a874f1eca1d1486a80ad20c505160098f5b1ec6345c0a2844502123d84283917d2c8e135c0ab414581563d6417781cd000e3d7c04b80051ce605146ce8065007a03d40b2d0a710cd05160098f5b01563d641778f631a2e052c7ae806b028a3d84283917d2c8e135c23e815786fe09ac80c852a828b07340038f5f012e03e42d49605239e204c022c18d008a49b2009c0ab1eb20bbc0e680071ebe025c0028e730a8a03246ce801300ce002c0358eb91eba05347128145024a12bc7b08477128504960038f5f07c200147398049080e1f943f587e30ebe125c092855b031a063ca0f8ef8829b12cc6524013800e3d7c04b80ab1eb2073417780c91b3a00147398013028a389407884b32ca21d3a0a2c4451191004e0038f5f012e02ac7ac81cd05de03246ce80051ce615141fe801301f203c47b08e251e92013477a82d11eca04b43f287ef1a363d7423b80891e5a17f448e412d800e3d7c1f080051ce615140248cdf080e17742568c8f1e59004e0038f5f012e073417780c91b3a0f840028e730a8a0124871874f0eba1fa48728407095a12cc712804d24a235dc0c682af239a3d24009930105363d1a064c06508c603d4853808681573d8c0038f5f000a39cc0f780c90a0e38ec7a380ab1eb601242a283e1025a3674032846301ea021c39b87390e761f8c3f384070966389404c8e131ece251c74181c90396156c77c8eb9073e062a096c0051ce602ac7ad85451ec6001c7af812d1ece3e847098e25013612cc652814181fe3be2096c0051ce6) (q (ReplayFast.packedGroup 6 0xde0088f6101a60002008c0071ebe004c7ad83e10012367407b845f095e00449ff402780263d6c0048d9d000214147b0845f00ed004e0048d9d0002002c78a83e92bce41847b080eb09da14447b1810108d2168c0098a0f041236fa004c0011b4600247b08001000e3d7c0028e731eb601241f0845b095e151420393030fd6156c40f802708f23d9405885590b423372013c0051ce63d6c0038f5f00123d84257854508b629b46044009a02a000423b850500163c540048eb903be05448ff40099eb6000423b80891e5a035c0028e7301fa019c0038f5f07c201240058f15012e009c39287650011009e0038f5f07c212cc0028e730a8a012401b840d01fa002c78a8241024e009c3ac4037800a39cc0058f150fca009e1248009ab420352000c00b1e2a00147398001004e00240a887531eb6151450c40099eba367422b80051ce600f40138009031a001c7af8f5d07ca01ac0058f15012e345c61695990f3238943fc90af03461d0477c807f01fe1c940918f49047a0f3c796805705a1009e013800b1e2a000422282910c09009e004800b1e2a06340298e251ec2000401b80f7004d00de0038f5f1eba56643fc87410012002c78a818d00a6389400080051ce654fc013d1a11b3900260008f5d00163c540038f5f000a39cc0048f61004e40f46ce8605007a03dc130402780123d840058f150002077c7ae80071ebe345c2d0802702a200dc71280f30962592c2228290806f494460d84dd18c5009e0048f61000e3d7c7ae84f71b3a18140094009804e000468b800900163c5401385b31ec600047ae80071ebe05446ce8c3108ae389403b852928a60212013c00b1e2a00040038f5f1eba0f940028e73207a367401e8c3108ae3894acc87992c8e1fd43f38f5b103e58c42a284ad0aaa514c0c140098cee0022009c0071ebe0014739803d01ee00ec03d8f5b0e82204c29084ad0962040a004c00b1e2a077c00382112aa641dc77c8cad137628940b589fc8003002475c80071ebe3d74009959900023d8c0028e7304de11540218f5a80033d740038f5f1d72000400980270eca1ff46f1855b0ed61f543b8959900163c540f1803700363d1c02680450e163d640368ef9030a394400f803306ea2d32036c2e7075a07441c3404d831a01b40268ef880db002c78a809b1c9a3d22026c00b1e2a078c00d8f47000a39cc07e920f0e163d6201bcf5d000e3d7c1f284f71d7200040098435004e1d943fe84990b92378c3b587d52b32111400480051ce603f403580971a2a34647b393670d1a181c32c80891e5a011c3928221006e157c77c4045801601b478a403780d6001c7af8097000a39cc07e83e5008e1c9410d800b1e2a078c3fe8de30ab6111401b8f5903ae0114026806d9206113c7b0404d800a39cc02390af0e8a002c78a818d0346048c712823f016501161d6838906a6558c0c3801f042d00de1b39548804f3ae4002811d1ce5004e0028e730fea417408e40099d723d740038f5f000a39cc6ce803d00120114acc40099b3a115c7ae4001800a39cc75c80fd000e3d7c7ae84f700163c5425680011ec2004c7ad84b31c4a00dc9b480091ec6141c01340458fea1fe482e874112b6552a01bc0051ce603f40038f5f09ee002c78a804d24a223d40c68ef903a211248e683450eb1004e75c80011ec212b47ae800b1e2a004c71280371b3a11f40368f6303b20112036c5b32a61011601b8d9d000a39cc0038f5f2a961db43fc959908aa010e8118f64806f001c56e40139d7200047b0800b1e2a345c7a4964700b20b441e74001895a001473980fd000e3d7c7ae83e500d6002c78a8097096212bc7128f5b00b24c5c47a8ef903a23d2415f82cb1e8e3cb4000821f23a9002e00980bf1c4a010c00580651f19002e00580131ec2169c07c80071ebe13e40e78097000a39cc05590e30e9e473c3b390e5031a063c77c806d008a3d6c00580051ce60fa401b95a11d7100de00980bf1c4a01147ad8059017a0abc04c810b283e492401b895906a60d9c10d90931e8d02ae0228f5b008602b475c80c900da3c3c7b380ab1e9101b60098f611eba113c0038f5f07ca437c009806d1ec1032600980bf1c4a01147ad80590132002c7b085a701f2073c2c48007000a39cc3c481f9031a063c05e8ef11df23d2415f82cb0216507c08a93c30ae902b6171801300163d842d380f9039e3d2405687670f1240ba056c0051ce603f41e6800a81570b8c00980bf1c4a01147ad80591a2e0bbc1748f591e8e4c0415f84df09ba0ee418640458086004c05f8e2500163d842d380071ebe00ec7c640438016004c7b085a701f2001c7af84f9000a39cc22280431eb601241f084af0a42203c3f4958c808701147ae8445002602fc712800b1ec2169c0e780071ebe025c0028e7308e6367403280ab034e010a022c445002602fc712800b1ec2169c07c81cf000e3d7c1f280ad1eb601b43fa90df0f16203c02291da815b001c7af83e50016004c7b085a701f213e42578521101e437c0364043831a49b2017c4db04d60302009c02f000e3d7c0098f5b001613e40e780970192367407d807708923d7480580131eb6001c7af80051ce6002c0568ef901f6025c27c81cf005e03246ce8043019a156ca0f818b00ee11847b2837903e23bd492b40fb800e3d7c04b80131eb6002c27c81cf005e) (ReplayFast.packedGroup 6 0x180c1da87db10e61b743538049133600eca4a89a11e05011e12d83111e623c5c30183b50fb21f6c3dd88730dba1ab40238117064e2e62023c25b1e6239dc023899b0093152c57a40478416293457a811f1731011612d80448003096c1888001008b0d44798801793ce27d412189d88003010c32b84450ca217fc007825b0622011400080471b22012443387370e721fbc85f87e700a63ad419a814f06663cac7378f3305d609cc00b8cdf1e6a11ec2388f3b10fa3cda029c44500a6219a024c041007a3cd4737847b08e2053c79d8f37027a3ad2023c603008e0914556824f1575011e222800103e217fc023815f066a0ccc02480f510ce038439c873d1ce23d2c3f3878b039a01547a9847b08ea3d343bb8f4e80ab07c412d85a923b6266c0c78e53009b00ec781404983e2096c6ba8d9b1b56087417582730f2a1f9c024844508f611d46d687771b5d011e02380f901e203d40fa8db31ad6266c02a85290181011e2228001029e17fc023804d00ae35fc6dc8daf0c2a33fc6cd876b0eda087485687f9260e09ca02bc5ff10ce038439b824900ae185467f8ece809b17fc30986171b7203847ab4047888a00040a785ff008e35fc0e5833d1b5e07c412d8475009336cc2d4899b007604ba023c14f088a17fc43380e10e6e0924023804d0092185c02bccff1d6d013627f8cff24aa3b1a024c8670e6e09240244047849211140a78471008e012667f8ec8808f1fbc2ff85f2800317fc12d8f311b5200fc07a886701c21cdc00087ef0c2a185c7c385f31efd01160218657088a19442ff825b062211fc2408479008a3cc47be8f831efe012c1ab875707be38c43f891d11aed0116021865708fe096c188815b02aa011475a8e471d8e151457a40458622010c32b847902aa255c0ad848108fe19442ff825b008a04ec3b687f9009201340238602809b3cd479d87571e6d011e09d87670396010c328800f002250ec0238aad11c23f7c56188991c664aba024cd2b1a6a1d5c69740459cf639f473f826d0ead010e008800f2876096c1888f3d1f0a34ec30183510086011457e80491d9a01340ad8046809b096c7c280491d9a3cf41228db711b20cb407a804d00f6014e39b824919fd013669c844508d2115c7d58f051f45012619a815511b1011e0f8943b0272057c03a85ff008e19d45ab40478dde40249578fe10f4a13d407c8df30515011618880111f0a0d4412d8f3d0c060ed478f87dd224a054c0ae87351d023b346db804701fa04fc82e873d008a2ab403c80f71fcd011600883111f0a0d4478f81531d9a50ec007825b1e7a180c02185ff02ba36dc1da91251d0203f409f876b215a04647aa83311f1e075c3b380670fba1cd45ab824311ae3f9c48c80f71ac9010e12d8f3d00860ed43ed88730dba1b645b594f31755010e69d8043008a2c4c7ef890e808b096c79e804516d6090c5d540459f0a36dc0ad8e8102aa3b3409d905d01fa019c12d8f3d008e34ec36c8e2110ee21bc3d1828b04ce2d4459188fd06461cac2e586bb0a722bd2021c1f11f0a096c79e807500ca00fc07a804302be3b3408b81cb008a0994198931f1f1e3dd404a82e7009201345918bab0cea1b6460c92e70d1211a4083404d843e090c5b586d91c4200a46b888770f521adc42683ca80932c4c7ef90cb0db21a2460c404580ea23647aa8b131b1a1b64a3b4043866a0ccc7aa83631f1d00ee2c1858501850046058800f801e00445648ab080230c4412d86a9001e34242f292bf28761bbc7fa8b3d00221f843db87c3051e3f7444c83b505760ca418c8383032a0dac1bc803791da2a7a007c25b0d5223dc2f2943b001e00ec1888d09008600dc4458abe806f16842228d0911162dfc48f8923006d010e5928e5f156100ee12d86a9062223dc00785a1088a1794a1d8b6f162a26944d18c05006f34243778ff520123f6495787e10f4a1edc17384f50a320ed414682bb260a07344ed80a5020d003e188825b0d5223dc2228d090bca50ec377886b002200dc3f087a50f6e1f0c39a8b6f175a2c5464883b5051a0aec1948e4f03e6003a01bc31104b61aa468485e528761bbc4359055111600443f087a50f6e1cd455f8b2517520ed414682bb1fce07cc7d8402f9116176a013c6b32949004e5888c9516d22f7463f8ba880232b5c5bf8ce91809003e01e81b880173bdc004cf2b1e5e3ccc89a8eb4800f013c0ad8132800b0bdc09040018002003c7b1400180263d6c000801108de3d840038f5f000a12c47128059095a002c78a88f51df200246ce80f70aba01f2007c00b1e2a004c7ad8001002211bc7b084711eca078c0684005801236740088445000a39cc01e800100263d6c2378f6101ee01ec3a08813000e3d7c27784711eca002c78a85210b463d8c0f1800e8027004422280051ce600246ce803d0002002c78a80071ebe345c1f0854519963d8428284751eca05b479680130e72377403f82151c4a56bc0d983cf191e06f496a4013800a39cc2a280091b3a001c7af83e10002004401e844519963d8423a8f6502da3cb40058f150fce42bc20384ad09663894a29818d034605048e640118022004c7ad800908c63672008c0111ec200040139061004600246ce800b1e2a345c01b8ddd1c4a3d2401783cf241a02f201bc0071ebe00dc0098f5b07c2001473980091b3a00f439c87e70171))))) (q (q (q (ReplayFast.packedGroup 6 0x25444d88a1097a1f243d980fe8393065ca8f41c78126024494689ee838349dc411928c837b4a3449141b9a4ee25a20dbc7c7097906d60498097036749dc4ae41b1900e4cb20d7c6e1130506a60cb93da834f176400041a39876367c13e8b0110c906865a683d306dd067689782e0832b08d41d1870e814f029c387419387f6390a0c8c6ef211e1f0c18a8329159a090c595418f93d2275407489ee83173f5cab980b7291d062689383da815f2df40574183844e3ac20bdc479011905c60b891e682e71b545c54171a9fe47ca0a5c1312352456448b413d93de092c50b41159ace382a041c85d214a119a034d1a9232e0b82026d383222901169e78dea807b1b4ca28402581060094022803d016201a4334811512f22e6448380f3009a3eb208ac1151226241ca238633009b08ec02641159caa21ec1b8854515e101a601280b118f631545ce867104460e62012c083004a01a4061823b008a0d7405886cd107e21c436e80f30c66244c2f640bd8692254a041c0450dd21b9c4758c6c80d319f40228583007a02c4366808312be3154373866911d601a44ba8c4d110a20fc41488710dba3a3435586d90b12165c62985611d36123c2924083808a153403b80698e2e23ac2c185291ae6335c33e8417165216e481b850d236a2a9a012c045007a082c2c280b10db61b3447587170b8614640128c4d1f3a1ba433492ae804b00f4022858504161c5c31b80b11ae62d1c034809b003a244c09e802480d3011438b803d041635cc2c28637168e170c28c897511d602c43668ee11e060ea4387838f0d062f5c99e4045817a150404188f10cd21b6c2f386e7274602c4034804505e60dc40798a8d022e08ec0308fdb1d2e090c55c40458162241c07983710db208ec08f804518a502f601e83490db6179c45180b111f221443418ab901d23f6a041c5410cd6134a00dc37729320e8ca4b944d03d2006c387403d807a02c45128a2d0dd2020c514866b0db622bc4b682c1120e1ab436c8a19145627bc44f88091d3608044dd4083945a1b6c334803d144a1ba44b680b113de241c07986d9047628ac022d42300c100f636d88eb0581002e2c185290e2e00f400587111b8616fc90a832b162e19447c2400b807a14a42c185970e2e3b2c022865122ba0cb40b886c10d8a05bc4758163010604540a584e309c2466c2428e1f23e6008c9cd80bd031a440cad6832b04b6005c005414b807a160c294859702e21c5c76580450ca24574208841902961c0472180dd046e43d4756414b8b062f6c7214115ab9a10f42424083822a020c83a4045996a46a43238b55289100f6294803d008a53f46e1814b0e0223ac0d9849c829701148ae803d29fa0f142c1852902e20842022c5830a521c5c01e86fd17161c0458b8651029605cc1fe80451d0a0d441e285c2808b271c3d69387008a25c20b9c52905b646a4228414b8dfa1c041bf8f93000100f601e814a82e31c5c839414b8b0614a438b85b90b2e052c37c88532352191c81b414b8a521c5c5c58651289100f629484450e2e23ac2d086d52b62370c01e8b8b0b2e05cc364942b022a12141f7814b046605c20b9c03d0daa1c5c6e195b11716111447585a1293e36ec55181718dc2045434086db2b5a096c4ea801702e23ce2037c8650aa220643f7959900dd05c643284f707ca10b43fa881f0aad05b630991e72915059656a8a4f03e62c3a0b0c2f71639055e5ba865482ab26cc4ee81f313c9053628e86730da24adc804873514f5052e36a864f0bae1b220a2ce45076d050638d92b8827f504c4ea413d822e0dc209dc6cd0a3a537c35392e6826702c436e412f8dce3dda092c12513dd04b68428873064a1ab49a4412784862cf2092c24b13a9048e1d48c468243161431b411d802e2cf208cc6bf1cd504565ef8e94821f23ac750408788c6021a084c5cd169d041e0f38364820b3e2c1ed4103aada4002080c66d097503fe33a82b681fb047c29b816b1c122d0c6ac40fb8d0219f400040f990f203c4a0c89d081e71b3420e40f18c122b8a06bc6d315c2090c60640738b9201ca06ac34b10a1034e0698b3f1751034e9f989f281a31c5432d40a787460c6484092452931028e249866d02d6421c6ac9105039a1efc3dc87c110ae42343e287811fde1594941819d0d6a14ec29e8295052e029c051865f0a0242ea067c85511890336590852c8197253c3578ce88193092c446879e81831a145b840bf996e355c2268d508173322c1258b0c815b12b40c140ab8a2230a2052d47b07460c646c0810f04a9021632486de80fb1bbc95787e10a320ed40f895d080f3160c5e4406d9dc6522c41d85971e35015638b944d0746506418c8ca3188e165c38794e72aa60bf402a406b805a00749aa825880cf047c358406586320e4202cc70306d60dbc190960880af173c2fd4055873e51d2029c6a91a15005e31f801680934ed448b404794f62262022c6710cd231ea021c58706fe02ec0bd897a807b160ca17403b90c649e2008c63d0ce233a4a7d86af250d003e23890a4800300ec0008011001e19c4129403b8002003c008833f2c3221d2000c00f0022096c18880430ca2195c2ff8001008a011c01d8f11224a054c0ae8e6f1d6a364407e803d088a047482e873d00f6032c0679305058611d479b403ba876003c008804300020c44328804504b6) (ReplayFast.packedGroup 6 0x184a1194a9035605dc014cb6300522d820bbc24302ed06ae5858029161106965b28bd9034319d49c78b3c831f08ec0c78b6517b208bc646418f8476063c339867516822c9ca119101155240745b0418f847605de0588bd701e504ce59c8b9501d6309433a88ad01e2090c34d411b972a03ac08d88ad184a2ce433a813317720c540bb8a7d113e303a0bbc977084a2f34030413392ee1b5c04b411b82361b5c04b88f90d0606840588133158e03a4593413391f21a0c0588f0102661dfc4d5818e82670eec09988710f76440411d806102ee50ac66b41a18dae2d940a8cb0d02a2025e04b806304ed046e08d8b65161a322c5f3828f258605465ec8c7f1919046e08d8671048e37da08dcb0716be02c4b0980e881d701dc08d80eb0dc22dea075cab729ae2e8431e8671075a2e3436893e70c9a2e8c07580d11cb62dcc3338b8714b6299445980d30b0601f208dc07702361c549f3915d29ae53fc315834d13aa28cc2e28a3482371b8407cd3f3140d03ae28b94fb16f5031e143910102360bac1c683d904e502ce1bc951e815b19d444e404f85fa587200ac08d204a22dc0278fb31d0a02cc7e180151f720f7c2a2844904de1e6c76981511e4500560598fc3204a013c01c801f116e022404688c9002a3ecc74285451c7202b40a88ed32b421d943fe90af1b163c240ee818520a2156c7de84b307c213e424b40ad9f663a142a28e391e46209c0e785a5118247e42568f9f015a0abc28295a71f8d00568128023002a4182059d025004602cc8f38fb88167022445b9025009e3a147d98f3f0a8a112407c8b8104862cd49eb8976802b4094027808d119200540dd820b0dc64e8a00ac18d01d640940278e85116e3ecc01c801d004202344648e3903423ee400a8fbf018e140c7e18fbd096606943a3836101663c8c1578f8504120c220d2d0df2b3d005645b8fb3204a013c74288c91c72111c00a41a189da03ac7d98e390a16144c28885051f7a3f147e18fbf1f3e0f848f087430f9e1f8c24c9035055a0d9c1a9939f1f5d01ae0358ffe832b235455f417797a201820bacaf3020f3164125863d0ce2041c6c18c5c820f3164370801117dd031e28388ee812f3b8c47c83d1267d02560c38185003e0682021c1170085024e5c48a6b01522c92048c319292e051c1b986f710aa1c42047c5cd0dae03ac349827918a218a432587d0801b00940d7893d02ea00340478091018e23ea048c08f001a05dc44d408f82ea023c048809501fe1ed43c0927b020e06540498096832b023c1218096820f2374a0c889681271b4c04880950125025e5cb941913dd024e13486b303a100360ca8107001a06bc04980970122069448a8909116a034c486853703e63aea0d2c1a5032a023c08381af032e06b408f81ab036e24b20d6c961189e24e40da882324f506ae0498097012207020d2c08f020e00340498097118e22fc93b882b0f9a12f445c81978e2a006a0cac093012e065c3bd908d0f8a06cc0478715020e1b540068915097a24b41bb811118d65064a4c9497289a3bcc42a8bed0329065e00681771122071c4544177a832023a083c1071256065c04787150daa0ddc94794990ada5132083c10702eb00344614107820e024c04888eb01a605d46274107820e49ec3bd87c5097a2442083c00d035e024c0488107117905d633084bc82131b3c6c34107921212f43e58781251a24e2063c1f30c3a49ea047c9ad011e06bc4a0800d11961b9c33480c7110a1e0493d88eb1331031e3698922811f26344b4800d1196024c04881bd0126025c3bd908d037100364c181af039200340478062801b003404780c7012602541888efa818f1c547dd400d8e2a023c7dd81070212065c15994c70e2a1b540c680c7001a024404a94391c5e079c71583331bfa13949ed81a52232385a083c08f0e2a024c04b8095020e3eec77e4107811e041c084c7150daa06ac0d681ca820f1c5404b8091012a3eec716408f812e024404a808f021205d40bb81071c5a0a64a1c92890e4e5542083d4c702ee042404786d50362369c52d9439020e2c7a0d8c17702ea0424351948a82ef05d4084808f0126024404a817703d207bc14c8e070d4620ea0bbc10902ea023ca71817683530cac41d41778daa0a64850913311ce00c4364859f0122025c04a8e2d01d6145428889cd02ee25f20bac2f1021205d41fc84a907ee51ea0bac08f0122042404b80951c5a0a641b3817529f105de71e827b1c4d04261bf86d50e2a06a2047c37f0daa1c540d4808f017604240498095036205dc4a5892d1d4e24520bbc093012e1ba40bb92768363024c04a894912523a9c48641778d9e20a40bb8783121505de41587cd10521b3c25e8783124d04260478093012e04244988989123212f43e5882924ee2592084c08f03aa02ec0bb87150126025c04a94c918223bf2047c71503aa02ec36a808f0126025c04a81db29923bf46768cef058a0764084897d025225444ca81b12551076604786d503aa1c540ed80bb0126025c04a903103b22624332899e83b702d41bf8d69124212fc163859b06de0e9407641d981761b3c0498097012a40c4a648cef10fe4dfc846896724ee262a0eac715035a0dfc36a81cb832e1c120e4c1c90395074e47594c883930dfc0e441cb92220724a0c837903950746048809501fe19d47f941cb8122)) (q (ReplayFast.packedGroup 6 0x38540dccccd059a06e20bfc13902be1af436086290a1205fa0dcc01919b106de36b938304b64ccc00286fb0d7a1b04378960d24d2412c0ac862904524dc4284852f0b7a06c6709834682a702fc0028153036233820a9c153036b001466941538daa1b5c05f9383000a1bf4378815306a206d4199922f07ad06d636a8ce30a8a009451141538daa1b5c05f86510bfe00146708087800a34a419a81530dae096c157800519ea344c04387370e7242fc3a290f320c634848958cc28367001465541b18dae053c026402f80ee332401786d70a0a117483041af8dae0fac2618426832f017c00286d70dfa1be412d845d24b2109c26b819c817f0014691409d808200fc686402f817e00bc6a68cb2805f112c22c8cb0805b1b5c36a87fe800b001400e809d005a02649869322800b0014b2b81af0df60d0401780250daa1b5c0d68c9f1fb6179c6748c7c805f009436a862b0dae1bf411d81971fae525c36b86d50d963f04377802f0f862eb48808be0835f0bdc37882f50e1d06b636b86d50bce3f6c12581ab91e231f20d3c025138d001601286d5000a28ba055c0b1145d014e3128b16800b069c05580050dae1b5458b94670d22069c01286fd0de20d240298e61073a080c1ea40ab86923522002c025034e02ac00281a6806f1b5c36a8036800b001418380ed072e080c37e86f1222d001636b86bd0daa453c8ad830b033e001458b41a79642447437880ed05ea0bdc387410384a2590a06dc10301b506960128a2e80a71b5c36a825b00a5067e36b86d510c1066636a8b16832f1b5c15e418f8d523342059c0b300c505de44c94d31fb105d606e8eac82cb18f46bd40a78e2e0e8ca268ee3014d04de50e802527e63182008c011009f009464140118dc2013c0998b9d004a31940088af6809f04dc0128b19009d04dea6c804f8ce22e7401281750fb204dc64a8c071542238c0f98b9d004a019c994877d03320ec41fe840517c6067c0b4838318960284a4c8dff28ea1c0437b86fd0e0613a4a26870f1b76013a09bcb9d02ee04dc1258c5b11c904de5ce8137149e059435983150cf206645658e03155d05de38a86d5173a1b3c3df87c3210a212437785e10dd21abc37584050172178c1258845159624ec5764175973a1b3c3dd883f26421acc125813788020c9a079c60b1879038e3399588819b153c2a48c5c80c304ec07986e301e605d45cd86d300c230e40718c790c56193c03b851b072634940668d4481e70d3451540619736038c63c8c5300c203cc639406180c21c6c09d406181c631e403080b71522314c08f817517f21b5c09b8c730b062f245e787bd03e228ac6b980770a9a5064640413781c631e4079c54b0a9228ac6408a0100ed038e0718c81173610fc57f40e3945605d45fc8b9b283204dc6394061973603cc63c8b5902ea2fe40718c8100c203cc0bb8c7881e728ac5ac818f283203ca0c7cb59031e03ce0798c80831f31cc5ac817515fe28041a6807717360c4436986450a3e3494afa41778c7a2bfa0bac6e10277009464040f381e62e6a09bcc53026e004457f41378a963202079c67501e6090c57f4133826600945f841278cea049a099d3f3140502469439353020d023e36b85cd06321b241d1808f25020242079c0b101e61a9c35990e8825b1b5c82b40a3866a04da006c00d0145046e006840a8227165c0b1410799d2092c62d40f18e6a411a074d0150a5a02247b940d583ce07a4a1c40c7a832289205cc5d9017205d45c640b98172009c31d8549018e204451b941900222c12063c9ef004e1524a0c80d281731b8406385d901aa096c1238671004e18ec38a86d5088a2fbc5bd831108063cd405c841f1b9603a206ac6e115a1031e0638ad111b60352063c0c70dc2281a063c0c7004e2e345bd8549256a034a063c0270bb2041c20180c7032e03a60ff8bb2818f009c2a492b5069e0dec4c387f6817308e45394061911a044c3ec8d8880b319bc18a8358805304c40054027804a009c075802900b22f6400dc719003501660758b95288232343348d630dde1f0c03088d3145d00a60758c25004e2e546468029191601646018b0d12de3ed4a0d868510961f843d287c3076a0ebc0e680c680b303ac5ca8c25017200a66468c031ac600a46408129051e01641fa8bd880b3358c60180291902323433494410dde1f0c342867f0dae095c42f8061016e016461f4061953655e462e405986fe224ca558c86805319fc64686692882263c3258e1d26c653c462e823b20422cf42c88a9b17b20e0c6c94027972a03ac6b1811b0266009c5b28c25180600a402c944100c2260416440598d0601645b286751ac6510441f8c8116ca217c6f58635161901666018b651ac6508c349944100c22604131805880c351045b28c8700c602b454d4059991a30fc349898f0e2e41f42cc8059068201840f883b5109e1f62030c98f053900a60758000804f046c0148b950cea04cc075802701e2190c12180e9025a1a0c3d8813a804f00040588675004e018411d81770d4e03ca0bbc061047619d436e8c1910e21a0c3d7813b856a0a3c63a4027a846009c12181aa804f508c1c586750dba06ac43887bb004e03ca014c11b16722cbc0bb8b5f016204eca11802882772d04339813b09362d74a3b8c190e2e4d820bbc11b01d6069a099c0eb172a04cc000818f034a) (q (ReplayFast.packedGroup 6 0x8437d86d70dfa1bc436a86f9090211dca338b17003100e601780370042001436b86d508fe11cca338038806f02fc010804100a600bc01b848123021bc437d85bd004a1b546808c76806f00dc055401980320da201bc021017e010436b802f00a6460437886fb0b7a00ac01286bd0daa18ac01b84770c4a01fc64040378c56008405f80410dae096c8cb815b000a4604015802f004a1af436a8b171fd64afc312851308e6012c02492c1006e047c669404b80a6001437c86d70082008412d86fd00a249640ce86fb09c2012c9284053804202fc37c86fd00821b5c12d805124b200140ce9183266600ac36081b0809701040108051017e496411491810dfa1b5c8cb815b0df606fc9c193330d821afc2ba804b01da0c0c400404b804202fc37e8041232e056c37d86f11bea1c42024c021008200ac35e944b0c49010600c80210df61bf4020814b0df2001437e804905c2009436b86d5031d012602091a90041010605f8021000a056c669402f804202fc017815b003206d2017c041004a02fc01080050df61b5c37e86d50df218449da804905c2271c017818e808302fc5068020805f00840ad8130805b144c8eb4021805e00b400286d70daa012c2ff8053004232ac6908d13044a1e4c85f8737010211147db86571a71008602986f9000a1bf436b802f00d6096c786802105ba11749c1804b0bfe00b436a8d33195634846898225036e34e432b8445008234a43d089d319e634c405d9155026a1fe466987412a7d010602084450bfe01ec39b90bf21e5014e01680050dae014c12d822922560abc92c805f1a6632ac6618d29096e117c6784053805e00b400286d70daa01ac6998cab1a0e344c04380531a720abc7db80d90c722c0a043c0051a0e00bc6898cab005a089436a804b0bfe1b5c32b844501c101ae0028cab1a0e09f46894053805e001446c806b0daa1b5c0028d070d5218e4029406b804a067a025c0050dae1b54025402f800a1b5c36a802f0097194401ccb171a7100be02585ff005a001469c8d331956185c30a80f71a5a34f4229802f1986348c19883351a4e338417781d7023643640358d28805f001469c8d33005e341c36b86fd0daa1be405082e1004a1aa2017c0050dae1b540178d0f0306096c694803919860abc057404b800a32ac0168d3308d601dc31586970c3e34f2017c05f1a1d00b60028cab009600b401780051a0e34a414185dd00a71b5c57e403f8a8a4ca2016c02d08de00140d98053010e00fc07a814f19e900fe017804b000a1b5c36a8d2d1a0e0a0c01f817f24c9021e02981b3005e012c016846f000a1b5c36a852909ae03bc6968d07050600fc932807f8c5a06aa029c00500a6130c6984053800a014c035c9d31a61014e36b9191005e012c016846f00a601ac00286fd0daa1be4170807f199e030c6838cc319a63f1c0498103114901fe0028d310df61b5c37e83eb035e4e446de8e5d038901ae31586bd060218840c4402d805a012a029c04b0c561b5c35e86d500a5012e378804b0a12141c386404b83660664222802f000a01ac04380ab08f6012c04e80b10e6e341c0028d1304fa01fa058c0050fde42fc058813881b700945b440b19a5a344c69483df04fa06e204ec02f033202c40d9806b010e02ac23d804b088a02741988e3f01b61cdc3f78cf701ea350469f92552b3e13fc6a3870b1a95036e002886719e9027617f847b000a1bf437c82d9013a1cdc09c844510ce001437d86d70daa1be467a81e11c3e1aa406d8000813b11ec3f78445000a34b48fd8d28810f0664002815280d70664002815303320274244802f1a2217fc05880050df61bf40d685291396551403580870e163a3204ec5ff013902c601780050162341a09cc0051a0d02c60028cab032e00146968199000a02c423d8d38816302c40cb8199000a1224694803f088a17fc00283df1a4e06f413e8d231a26185469e84ff085e1fe43a0886719ea0704077813902b242a20e0c2ef000a046c0eb833519c106f601f84450bfe001403f87370fde42fc21781b909fe344c30a8d3c80ff111403f41b9843a4eda0ccc197000a32ac03b800508ae34b20cbc0ab0dae1b5423a8656829f00140778db10273006466940ef800a03bc66140b1800a34e404ec6d70daa1942025c09d1962012c65440ab800a34e2017c197005d021e65f8cfa805f00bc0cc8383029e02ac09c80bf0daa1b5c58b85ff0d8202c41a38feb010e1514658402f829e045c05581390c5600bc00286fb0dae1bf436a86f9044e096c0c192bf1e1a0be40588feb023e00dc17285050911066605f800503320cc46934199829e02ac09c80bf0dae1b540cc81b9162e17fc04341b9866632ba0dbc005050232aa0ccc6c1068e053c08b80ab02720a1431586bd03322b04311414f82721b5c36a8b17015604e431580bf000a1bec36b86bd0de21b540db8623036a053c0ac8cab19c233d468980f505023634693870b0b7a34dc0d585a50c7231da0dbc0050dae583466941998272062636b819882ff17fc58b40ab82721b540554139805e001409c815388ea34e209cc02f036612240178445017e001436b86c10dfa1bc436a9333270619442ff8153027205fc1a89115037206dc0c482de836f1b041de8e191c2905fe09c85ff0dae096c99980bf000a1bf437c81b702be05fc1138f0d05f2) (ReplayFast.packedGroup 6 0x14cab68ffa80a7021c036802d291616b438d812111d619fc029859d29ae01dc042960127ce17c4822805122ba18ac37080190dd20d340988ddb13da2a0c03e89b4810f00b4028806d27ce1c6c063808529ae19fc09085eb0be2021c03b960122ba04b41a680f8818f04dc2cc93e700da4ccc0678ed70ca502fe9c180bf02be031a067c06d2706117447580cf209202fa067c02d00da4ccc09b8edf0a521c6ca7f8599270632742d680cf00a223ac00c815f0196275407789ef0246034418989fd01fa044209bc0cf005a1424370871b20fa16f437f87031f2e3fea067c02d0a1201b438d85b30b6a4a2474c9333010a1a52016c0cf00da4f9c08d845d026a00b4a4541358e3605c208dc71b010a535c6be40cf80a2044c036805f27ce17c412f88eb019d045638d8ecb084d044e67e848500ed014603688eb00a2033c12f94d728321842065c37f2ac101b603681610dc20c3a036c5b100da0b5c0658e8d11d61664089403d95fa29245738af1007a2ad207bc83b0c1a1854055834681df27144e089b9085226da066c9c320ce26da063c131022a27144e089b9108626da036c06d0dfe1c0c16c85850b0616c405a8ee3018e165ca458395014d031e0768e3b29d502d62d6907d291614247fd406d8b621c6c9f380ef024217b4329806d23521204609406d8e3616c474c85970b3203b407788eb02c625ec03681d3016a04849f38653019a11d4a0c80c701ed033638d80ef024216c474c85970b3223ac0b1897b00da4f9c32990310c56457400c86e90ae2170c06690a906260cb40a3897313aa01c44f789fd02221514370807d03fe2822088c13725de287a036c71b01de04842d893e70bda194c036847b0ae22752036d15d0e363fdc07785b111d63a642cc859701da058c4bd81d302424f9c00c86db0b42194c007844508f615c40368301020701bc5098a29085228b2077d41901dd03d61bb811081df16c4370871b235203d4b2380ef026217b422286e10c8203e672296331ae903de0c9812281df3a642cc85970e361b8407a80ed11d6562c9f391a90db6168403b852908ea2acc347830101dd03d62c985c281df02cc4ea40cb8dfe3afa059c06f00e226ec08f89ee814f26bca45409183de23ac0c383a5249501865bc806117ee029c3578091159d029e5bc806117ee33a4567406181962fec5bc86d301662fa40538bf50a3a018431594a71409029e0998acf01662fa45bc80cb17f61b9c0e988eb014e535c00c8a7100ee124c4cb864507fe2cb418882431f2a3ea42f88f3880c3032c33486e7267a1a0c34288f300c102ce5bc8acf016629c45fd86e701dd02ce33e8bfb019602dc0598b2d18fe2ec2077c133014f047c0534043a202441411d8042819700945fe40a781962fdc05386b126520ff45d8902101ae423c11d8b2d0d5a386c88480d117f903ae4758018814f19a45fd4005800a029a04bc005012d03960028f2881c3001458f40d9800a2fb2067c005177903360028b84818f00140a440c3800a272205fc005093d02e60028f688163001444940af800a3e4a055c00502dd02760028c26810f00140724081800a1f4203fc0050ef101ee0028ee880f30014a4d406b800a269a034c00523ed019e002951c80a70014947404b800a0b52024c00507dd0116002822a80830014382402f800a1b22014d5010051009e2bf8019805e1b8400c80f9005d00665ca802f017200bc01380412832278c0208c69005e265c00c404198ce00bc07584452a464fcc0174039863200da013c027005e0abc36983ad0622275438a94f7069a18ac0224027805e009c15786d3075a1914188803900820d34022cd2502ed01060138645048619d400c8a31296e217c3d787bb056a54ec147814713f900e6063802e806f090c3698ca6805f009400c818b2882358c0178c3f004e146c5868645255d00be013802f019a321a017c0050e2e00bc5ec8019134e2d940d08ba4805f00146e580188043146c03b4019804a31bc0109419003100860108669146d008650d89ef003200bc5198025145e00dc4f1814100ee1c6c4de811f00ce4ca41ff8020806f26f400c8025145e00bc51989f10cea27bc38d8085265201544fe402f804a02e4517402193fa00ac50a401980422fcc5ca802f006e2a2c013854f0032147c9f3862b03e627dc3ee87df0e6a20f434f914b0b5500665ec801903e61ef201bca3127e60094643402f800a009c1d18025063200bc64380d3152e20eca1c8683160a191401b804116b900de121962d008900be0128037007200bc0f980491ac604bc6464049804e147c1d194390b1216ac8b78840808337fc708806501a2186c067402f94ca1b4c01740399072009c28f83a30072292c0f985ab0b1250e4637403990be1f6428f8645076a1a840f98669153100de01383a30042300c5ff883b0a3e1a0c5688645006e217c34f403780422dec369812f180100be0978a988057001403c40218dc20094010837b131e3abc5174021800a2d940a88ba48033047c62e40058df2008401591a90df600e437e814b003213ac00286f10dae1b5455e82c119a601a4000841b041a271a015c02f006e008437d86d70d7a1bc436a80bf02ba056c00c85c3008211e43288629035a00ac68e4041804202fc0ae86fb0de2056c00c85c30dae1b540558fdb0c7a06aa00cc02f006e)))) (q (q (ReplayFast.packedGroup 6 0x4ae012897e824700945d7411b804a234208cc025192504560128fdc821f00946054103804a3f0207ec025070103e60128a7681ef0094a5740f5804a2492077c025119903b6012890481c3009462b40df804a2f4a06ac02518ed03460128b9e819f00945da40cd804a30ca065c025169103260128b88818f009461e40c3804a2faa05fc025188502e60128954816b009452840b3804a2a72057c02514b902ae0128b7e814f00945bb40a3804a2e4a04cc025162102560128b5281230094599408d804a2f02045c0251655021e0128bc681030094537407f804a2b3203ec02515dd01e60128b5a80eb0094581406f804a2c92036c025156101a60128a6a80cb009456b405d804a2a5202dc02515f1015e0128a8880ab0094ab940438e5e21fc84287c50085014e1d182c91dc61c5c4758319277e03d40328fe900fe3ab2028c025031500a61bc80288093162421b403382562c6a016c58702f205f42414029a92e376476d401f8dea29ec2c8401d8706229c83e400f815e440c06f400b82d20a3c3324009823e3562002c00527ce002400783e908e205b2004d15d27ce0014771834d001220ec00e9123193a02ac197801f006617a430680690016109a00ec02d0dc24f9c8ae8009062250e4002834d17be3b8c02885a1003a015401480490b5a132c098915d069a4f9c36d8053034602ca014c055001220ec8ae93e7069a1b84475945b005218540614029a2ba0d3402a800910764f9c4a694390b5e16cc00e800517be0144475871b0db616841a381a30d8a01dc3278029186a02e405940558012161402481f122ba4f9c370806110761a0c1a6862b005a235c4f04053907653a430a805480930074004883b22ba4f9c002834d17be0144370802d0e363dac90c807713de30dc12189e0807b0c047564009a2ba0d344ea915d005a1b849f3803d0622001423d864f088a0024a45832b00920cc41a68bdf00a223ac38d86db0b42014c76595d1022a57a42c2805d0165014e016915d27ce001401e86e106220d341988bdf00a2018423d864f088a0024a4583a907060ff447580190e361b6c2d081f10b5e0ecc3ec8815115e0ae40148c3500de02cc29b9358807b457419893e7000a0d341c180510dc200b403b8bdf0c560c444ea81a30a320184a7689e080131b849f383830c561a0c3858009014e14640309511075d00768ae834d13a90026385802d0dc200148ae832b00920cc49f3834d17be014447580190dd21c6c36d85a1088a193c82c8dc306222d142c28fcb272202cc01e4005a2ba4f9c38d80050012015c5754009800a007401686e106224574a0c8ee300a24f9c47580190e36193ca7f817306260c6c196832f06560c6489982ab002e27bc4fe8ef7022203f40044005803a00b4370831128323b8c002805127ce23ac00c871b0db61684089805300ee193ca7f85290a4e01540e9810280af202430981a90101015655182752709014e8ae93e71696028c198832d01ee311a011c14500ed0076a0c89d4800f1b4c99c4005800a50640bd93e6800b45749f386e1005a23ac38d8005171e05748c3808d22b2395c108864f29fe002c02a85850552005c0e9802d0dc20c440288079000e3cec3d58e231421001e0168b4512e61b844ee93e70c5623ac00c86e900f900168ae93e711d60014240808d2066356c03b88c9003a007c011800700a606ec01688eb0e36016c2ca89750a5a01b45948a4d00ad01b6380940880b716b4574818080af00b437080770a3201449f3862b11d60064374871b0b2a14b40768b290ca655ec1c18057147e29646748a5280af53b403c8133080629d2029c8eb01aa58240878cc70309001e0c68a9301aa0612002c71b1d96574438185850b82001c47580332b7e014c0168d7700ae04c4002892f010d015e38d8ecb2ba21c0c2c285c1000e23ac01995bf00a6165c0168d7722ba3b8c0ad808702c6024404a4053803e00b40298a4d29ae50640454053805a35dc37093e700ea0144315805b00ee193c03640078dc200b47bd85c10b2e1624ae885850e363b2c6bb915d27ce3b8c03a80510c5623ac00c9609000e014c0438a8500ae293402d807729fe01e40368a55091e03842b08313104a42144238325148229a43188a66810f01449f3802d1526264c03b864f010d014e8ae95d1000e170437093e71dc658242c2802d0e363b2c6bb807500a218ac47595bf00a6193c0368993010f506400b406d8622293403c806d1e7501e61888f3480db293452a8e23150229140648a5e80a757442e0871b1d96457477196090b1216140168d7700a201dc6ad8a9300a6293402dc05b1e8611247a2405b889e116c7a0405391d62a1400c871b010a50640668a2c80a34f9c8ae802d24de428c12d85f100a2046c089918100f222ecae84051805a4f9c12d94d700ee1b8418885f10e36021485190d523760512016c71b00da00b40288099016a012a028c06d22ba4f9c0299383010e522c41d81ef11d600b4822933300a20cc490585890b2e16b422e8c9d209e031c067805b1dbe0bec182405ba7061174315801900ee034402d815f0a86032c0c280be81a3097c02281190ca5033e23d8422818f021ca45806d22ba4f9c029845d026a23ac01690450b5a20ec198868129fa13a432992d30baa18a2029c02d010e522c2d6859710764f9c036867f0be2) (ReplayFast.packedGroup 6 0x13c005800d01a6036c63f8098801b002c027805501d6003414980390192003c034816b1f9100e60058293002a03ac1a9910505a61efc1c1885705921a0c7fc80dc801b0054075800b00aa01bc06580ed021e441424987bf0f72003442b908d015e197c1be8585041a1ad42b38169016d00ce1be8153008100b609380648053066c02492968017002c01680290196032403e80390dd21acc07594a5006602fc3dd8a7f0fb227dc04b80c2807300a40658073012e030c1bc807d0192015401c40738052032436980cb00fa04ac02a8a7f012e0004061813901363fd4056838302760a3c05f831920fa2d9c42a94748053025c01440538c6a051c0b8402980aa014c014803306f2013c075807501a21b9c369867b0486221484283251fea20a435c831328dd014e068805300e601fe121807480e7015404880bd015e1b4c65183a310d61bbc42b87e113ee036c0758ee300e60b22029c31100aa01fc6848d0501020f0c08d83111a123414040886b0e6a1ecc1d1831900023fd44ff82bb051e02d4050836b00a602ec38080e8810301bc4ff806880ff0e8c0008311011e031409d807f00de01a40498cc1015101fe369807f00da02a405a407f80aa18d40298091015e01fc07582c90dd21a0c003407f81b603f447440538c6a1b4c054809b0dd21acc075832500a602ca016c00b00aa0234053808b00fe090c016813b0c6a020404dc6350da604a47ec40818dd21acc07583251796014e07887be805b01fc05381030136029c045807f0da6040c37787c3294a1adc43582430f660aec42b88851052013c2e6802d0962147432f8bcb0d0605b4075402d8206029c045807f048600b41fe80a7011601fc12186d313fe21ac377812d2bea014c04087b30fc2045c31580cf003e0aec1da85f5014207c438081c480a7029c369886b0e6a584c34e402d8206013c05386d3110a21ac7fa88070e6a2f549be400b81be006c01680d1009e1b9c02a800b01d6014c01280f9185d014e1bb9497051e37fc0b4802d01a21b4c02a86e701d61bbc3e18885102e051484781670d6e4e4c95184b3256230ba005c0d10da600b402786e700aa014c0058493019a0512005c05506ee37fc005949682f31a1409d4053805a014a0b6c7170e1a03dc976409d804e02720a4c1170bce00cc06f93290cea19cc3388079029203ca0b3c05702663f34627415b8cd2013a0a3d01f02750336066811f14fd04a6342804e815302a41888cc513fd043eb0980eb095a1a0c38b86d306a6013c24992cd05923eec0b683830622174c7b88293012103d62f3810f027603d42f6410f86a64fb402781230251042e05885e681df020408f80868113390c01740518b0e015400fc1530dd24fb437787e110d61cd437a8051003e04cc53d83ae803f054c374801f27da21fc846808901dd0416994803f022e25148a240518b0a054c37493ed10fe4234044801f00a203be455804e80a31474627401f8b0a054c37493ed0dde1f0c43587350dfe01442c386f5019202340618b3d0476164400f8383021e1c3c341807d1ade001c09b863501d3387409d40898b0e031c33986f50b121c441c181530dd2022406840738d063b5c09d8073009d0376065807d019231fc04640bb82e2008435040b78e7e16141068f2080c700b49354029805a00a406583790066018c594800080530c640168063005204ec019806f00021b4c5b3853501d60e8c83e8ee7009d00a601985ff14c600b40144063805a3102028c379016200ce031802d86f200b40a3828f2932056c0b4804f00a204dc05b8683285216243358032805b051c150829f051e0e8c34080bb005900ce1188fc9019900b664d8051026e013c01687d30e2500b603581fd1d8a04340bc8df9006600b205bc051026e16dc02740898b22018203bcce9013101461bc80d100a2041403b80890632051ca1483a7051e02dc76b813a816f1a0c3698a43009d022633f80dd0bee52c4187407786f219fc03b83fd0b1202c406886d3009e02dc07986e709264b7c42d8c4e80ef02dc0b683790cfe02c4068804f00a203a408584930cfe144428380ef0276386c9b18089021e375c7e880771fa903a61bc867f016203a2085c3790cfe02c41d09238820b056c6ff40ef8d0a1b9c467807281d302dc07940bd8dce013a00ac00f0dc200540d3409b99d204da00ac0150e3e083c6b986e10136003c02b811706920a9c9ae81672492494464b409b8dc2034408f86e1001e069c07780bc802b003c0bd86e1026a05c408b809b01de0d24370820f0e3e059c00a8657020a1c0c2ca80e90b8504160828089116e1bfca07409b801e05ec107811702fa4d740b388c91a86026c085924903ca0dd4b04810482fb0d240bd4015802a059a09ac135016905ee370800f034d05b6286816c8147028c04a824300b501de226807682ef118403b41738a9201da0b8c64500ed05be2ad854282db156c25340198af200620b1c57b0031057e2b7801882bb15a400c415b82fa00620acc53f0031054e2c0801882a319340b6414f8e2a05ca082c71f0209052e9a180a2829302dc09b40f98da620fc3ec89f701f1051606180bf14fe05064ce8dfe8107020c03b405980b201b209cd009018500960128c5e826f009463e4093804a024a060c025018104d60128194825b00940c84013804a004a073c02501cd)) (q (ReplayFast.packedGroup 6 0xec02d91e52862175c02c811716da1c24006400f802e0084a1880050036003c555802f02260144011402f803600ec0318336805b0ebc016402b802e0cc400d803f0c2a00ec01e401d802e017c01d8045003a097c01585ef082600bc044832b02e9004e00989df1cc500d600b802113de21b44fe401d802e0cc406c803e803327bc157801913aa04c40148cd501ad006601a89b10032015c4fc86e70cde27bc63f89fd06320014435883f006e21243ec86f7076a01849c3801d027d015e3d689b1055e00644f5863500ca1b9c4fc4053826227544f789fd00e24e1c6bd89f88063009c2738031008e014a027c0570ec500460088a3c806b013c4f7402b80564f4a018c035006205bc0ae815f09cd006636886d3003101a600b802100cf00144b5400f8fae17a4007400182c20002032d4930001018e0a8800080c30214000405d829e000202dd4ff0001004e009815480b30294000405780262c8202aca5b0001014e552800080a3004c84b404f80263bb2024d4e90001011ea6380008087535c000404180260c3a01fc83b000100ee38a80008073004c10c403380262822016c013136900ae32480008053004c18840258c9e0002010c34d0001007e0008017069a27ba00ec013166223fa00dd3e70001005600a89b8803300545304017a2ba000200ac01527e6000200ac015000a313c00986d3026627dc3ec812f144100564f78013000204cca0c834d189e07cc1da87e1002a04245c88a01279100560098cf920523492002c0050001004e3708000801f019ca90400d93de005c1e1400b80021b8410c8156800f020c2f88112800303440038001001a03bc00540018002006c03c804f0dce003c00686d30002056c43587b3002604d412194651fc5004e03f83c2801f0abc003800d0da6056c077812c800f1b4c0ad86eb062a001c37787c3064e003400080150049001e00686d302b6004c2c48001000e003c04e85a101ee158c6174013a67e0002006c6d30002001c38c842500d604dc02785c7001a059402c400d8002001c21280630e3201ac045804f026e0454622400b82b64ca406f400181a200340ad804f0dce006402b801f000203e46274001801a006402b93ed02b6013c37386ef0f9a03ac07b8001010e00743cb4001a7da003438b805700c2001c02786e70746002c74e805b012a004c000401f801a015c9f6815b009e1b9c030812f0fb2001c1e19329010e028c4fb800b189d006602786e702b6006435c908f001a007a00cc00d0032007e08f805c8033003402e93ed02b6013c373800d00c2221440b854701ce0e8c00c80d5015a050403c4019800e1b9c38b800b00323a7403c81771fb10066003800b1f120002009cfd9015a18ac0b88723189d0036003806301be03ec00680f506fe042a006c00d02b62cf2006c15b27da003400980190dee08ec0d286eb27da007c1288899026e0e0c38786831fb218ac1a1941102860c74623401fa7da056c375883f0fb2006437b800d0476008403683af02e20e0c74e803a8033056c9f686eb107e1f64006823b00a202c400c801f167600860008e1d082e01b409d8053018200ea00fd329022e0ed40f881bf02d209fc0274019a7da056c0068013805a0242006c6eb0085002e38b802a800f003400993ed000e1c6400586eb00aa038406880c70a3a1cbc842804f02e649e442b8805062a1bac880889f0476017400c803300ea19fc08381368027002c068800f80f2049c03a400d800e168407980e100161bac9f68055000e1cbc842800f220208ec009851d001a21ac42b8805009e0066080849307fa10144998147026d004e030800b00aa1bac00393ed0dde1f84009801913ee015a00cc013000e003c00586eb27da01542d0872f210a55e46174013800e1474007800b00aa1bac2d093ed10fe1f144358735100a004c2c480e303e200640a4803f020a13040b480a106b6043453d401980164fb400386eb0b42004c2c480e303e2015428e800f10fe1f144358735100a052400c816906b654a453d810d0d3a0284027865d2531006602a801f00161bac9f6886b0e6a110c0df80950dee011a009c055003e001c28e800b001e0c5437593ed0dde1f844358735100a423c08b801302d200642479299014206ec0e181f10dee29ec1d8401380161bac9f68055001e21fc3e2886b0e6a0d6c1c1910f0e25003e0a58006801b221c003c00d000e013c00781372876002c00980eb09261bac78989a9211a1a0c0b64013801603240b2807c801f1c5c00580550242003c06480cd2651003e38b812101d6002c0278055001e04ec9f680d10b9a19fc375886b179a20142fd8e1d07fa0084080400f81d6124c00586eb00aa1a14499885724f221ac03486a50e51001e005800d00aa034c59e823b000e18ac00781370cfe504408c8098801f034c00586eb00ed001e069805500162cf4375800d009e01dc11d92790e6a02fc37581370cfe026405d80071c3a05e2006c00b06a60034009800b009e01540078039019649e49948805022e03ac24986d301ee278408d88b1041605a40dd80a1005100e600780eb0e2e013c00582930da61bac02a927904ae54a456286ef0f66215c3ec83830f863a747fc86630172030c24a838501fe0ed4adb8730801f02ac075804f0192124c0058353024601bc38b86eb27da4a9c9b08898801b) (q (ReplayFast.packedGroup 4 0x4404092813d0066053451c4003802e008400d8005000600944b54003802e003401089fd13de3c1c08e4001802e008400a8017000e006c0108e5723522f7c008832b00ba27bc00689fd0706001401c8001003226ec0048d5f023e05a40018e0b20263392003c01700220cac02e802113de00344fe83150da60e0c00d800b04760c943dc87bb0f8a1f6401687970026009c007801d004a001a009c01700220e0c01089ef001a27f418a800b04760c943dc87c50f761f640168797006a05a4195805d07520eac0028015003e058c0ac80131ada044c021801d2666148a00fc09f0022011c7fd401d802e00844f786d30036001400780250a65004e00d803b077e11ec02f85f122fe007412f842700961a04018400b802e00844ea80050056002c00883a90081004601d803f00220bf47564011802e008400d8011004a019a008c017007e013c00d800d00420014015862b003e004c01189d513fa1c246f8801100a635ec11d93870785008e00b80212352465c16b4013802e008400c8005007200040148012801f005c006802113fa1bac6f7822c801b005c015801b00420c641d18059009200fc1a386c300f647041024001802e00840078043009a00ec02d943123ca00ac2eb80e500b248ec608800d05ae0004020400d802e0084015800f0086) (ReplayFast.packedGroup 1 0x803b00b601a2000c017000a00844f7800d13fa0c5437586d313aa000401d800300aa01a40218111001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35165 : (runProg 6 (evenMask 217) (s35165,get4 s35165 0) p35165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h43 h44 h46 h56 h64 h72 h84 h90 h91 h106 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,(R (R Z4822 u12 12) u117 117),Z788,Z788⟩,⟨Z1724,(R Z5628 u117 117),Z1724,Z1724⟩,⟨Z2619,Z6915,Z2619,Z2619⟩⟩,⟨⟨(R Z166 u12 12),Z3874,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z980,Z5006,Z980,Z980⟩,⟨Z1863,(R (R Z5809 u43 43) u107 107),Z1863,Z1863⟩,⟨(R u126 Z2818 126),(R Z7126 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4238 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5161 u43 43) u84 84) u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z6338,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),(R Z7345 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z644,(R (R Z4614 u43 43) u107 107),Z644,Z644⟩,⟨(R Z1547 u90 90),(R (R Z5353 u90 90) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2384 126),Z6757,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,(R (R Z7691 u24 24) u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R (R (R Z4864 u12 12) u106 106) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1760 u106 106),(R (R Z5678 u43 43) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2660 u123 123),(R Z6948 u24 24),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z247,(R Z3995 u12 12),Z247,Z247⟩,⟨Z1054,(R Z5052 u117 117),Z1054,Z1054⟩,⟨Z1902,(R Z5915 u28 28),Z1902,Z1902⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z7173,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨Z460,(R Z4306 u90 90),Z460,Z460⟩,⟨(R u121 Z1280 121),(R Z5201 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R Z6450 u24 24),Z2052,Z2052⟩,⟨Z3317,(R Z7443 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4680 u117 117),Z679,Z679⟩,⟨(R u91 Z1591 91),(R Z5391 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2454,Z6813,Z2454,Z2454⟩,⟨Z3510,(R Z7715 u24 24),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,(R (R Z4905 u84 84) u90 90),Z873,Z873⟩,⟨(R Z1816 u107 107),(R Z5734 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2683 56),Z7020,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4086 u43 43) u107 107),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1106,(R Z5102 u84 84),Z1106,Z1106⟩,⟨(R Z1950 u46 46),(R Z6057 u24 24),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2953 121),Z7233,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z4463,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5260,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u121 Z2128 121),(R Z6542 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7539,Z3359,Z3359⟩⟩,⟨⟨Z702,(R Z4745 u12 12),Z702,Z702⟩,⟨Z1641,Z5540,Z1641,Z1641⟩,⟨(R Z2505 u108 108),(R Z6845 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3569,(R Z7762 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨(R Z915 u90 90),(R (R Z4942 u90 90) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u44 Z1832 44),(R Z5777 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2741,Z7070,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z327 71),(R Z4167 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,(R Z5133 u84 84),Z1128,Z1128⟩,⟨Z1971,(R Z6190 u24 24),Z1971,Z1971⟩,⟨(R (R Z3120 u108 108) u123 123),Z7281,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4559 u106 106),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1476,Z5287,Z1476,Z1476⟩,⟨(R Z2316 u46 46),Z6710,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3420,(R Z7592 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4775 u12 12) u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5575,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,Z6886,Z2581,Z2581⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3679,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z796,(R Z4832 u12 12),Z796,Z796⟩,⟨Z1735,(R Z5653 u106 106),Z1735,Z1735⟩,⟨Z2632,(R Z6922 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3878,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z994 u28 28),(R Z5019 u106 106),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1868 u108 108),(R Z5824 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2831 56),Z7144,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4263 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5167 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u71 Z2013 71),(R Z6359 u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3247 127),(R Z7360 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z650,Z4627,Z650,Z650⟩,⟨(R Z1577 u63 63),(R Z5371 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,(R Z6782 u24 24),Z2401,Z2401⟩,⟨Z3471,(R Z7697 u24 24),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4870 u12 12) u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),Z5691,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2665 u123 123),(R Z6971 u24 24),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z267,(R (R Z4011 u12 12) u106 106),Z267,Z267⟩,⟨(R Z1073 u117 117),(R Z5065 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1922 u117 117),Z5974,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z7181,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,(R Z4383 u106 106),Z467,Z467⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5231 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2067,(R Z6502 u24 24),Z2067,Z2067⟩,⟨Z3322,Z7474,Z3322,Z3322⟩⟩,⟨⟨Z684,Z4704,Z684,Z684⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5401 u90 90),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u44 Z2472 44),(R (R Z6829 u24 24) u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3519,(R Z7721 u24 24),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z878,(R (R (R Z4912 u43 43) u84 84) u107 107),Z878,Z878⟩,⟨(R u44 Z1820 44),Z5745,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2694,Z7046,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z303 7),(R Z4107 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1113,(R Z5108 u84 84),Z1113,Z1113⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7241 u24 24),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4515 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1426 91),Z5266,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2253 44),(R Z6562 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3376,(R (R Z7578 u24 24) u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4751 u12 12) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R (R Z5551 u43 43) u107 107),Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z6858,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7782,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,(R Z4947 u90 90),Z924,Z924⟩,⟨(R u44 Z1836 44),(R (R Z5790 u43 43) u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7075,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4176 u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5141 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,Z6226,Z1975,Z1975⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7294,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R Z4583 u106 106),Z599,Z599⟩,⟨Z1490,Z5296,Z1490,Z1490⟩,⟨Z2322,Z6718,Z2322,Z2322⟩,⟨Z3427,Z7613,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z4782 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R (R Z5599 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,(R Z6890 u24 24),Z2589,Z2589⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z805 u72 72),(R (R Z4849 u12 12) u106 106),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1739,(R Z5666 u106 106),Z1739,Z1739⟩,⟨Z2643,Z6927,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3975 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1024,(R (R Z5024 u43 43) u107 107),Z1024,Z1024⟩,⟨Z1873,Z5841,Z1873,Z1873⟩,⟨(R u127 Z2868 127),Z7155,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4279 u43 43) u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5176 u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6394,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7400 u24 24),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z654,Z4651,Z654,Z654⟩,⟨Z1581,(R (R Z5376 u90 90) u106 106),Z1581,Z1581⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6795 u24 24),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3495,(R Z7704 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4876 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),(R (R Z5713 u106 106) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2670,(R (R Z6982 u24 24) u28 28),Z2670,Z2670⟩⟩,⟨⟨Z271,(R Z4024 u12 12),Z271,Z271⟩,⟨Z1082,(R Z5071 u84 84),Z1082,Z1082⟩,⟨Z1928,Z5998,Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z7193,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4399,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1372 91),Z5241,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z6510 u24 24),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3328,(R (R Z7512 u24 24) u28 28),Z3328,Z3328⟩⟩,⟨⟨Z690,(R (R Z4733 u12 12) u84 84),Z690,Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5512 u43 43) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z6833 u24 24),Z2488,Z2488⟩,⟨Z3530,(R Z7741 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z4919 u84 84),Z882,Z882⟩,⟨Z1824,(R (R (R Z5755 u43 43) u106 106) u107 107),Z1824,Z1824⟩,⟨(R (R Z2714 u84 84) u120 120),Z7054,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4124 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R Z5119 u84 84),Z1118,Z1118⟩,⟨Z1960,Z6114,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z577,(R Z4539 u117 117),Z577,Z577⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5273 u106 106) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 (R Z2263 u43 43) 44),Z6622,(R u44 (R Z2263 u43 43) 44),(R u44 (R Z2263 u43 43) 44)⟩,⟨Z3385,(R Z7582 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4756 u12 12) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,(R (R (R Z5555 u43 43) u107 107) u117 117),Z1653,Z1653⟩,⟨(R u121 Z2542 121),Z6866,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7803,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u27 27),(R (R Z4982 u43 43) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1847,(R (R Z5796 u43 43) u107 107),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7096 u24 24),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4198,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5148 u43 43) u84 84) u106 106) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6294,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3200 126),Z7298,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z621,(R (R Z4594 u43 43) u107 107),Z621,Z621⟩,⟨(R Z1498 u125 125),(R Z5308 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨Z3443,(R Z7637 u24 24),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z4791 u12 12) u90 90),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5615 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6894,Z2602,Z2602⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z810 u72 72),(R (R (R (R Z4859 u12 12) u43 43) u106 106) u107 107),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1751,(R (R Z5673 u43 43) u107 107),Z1751,Z1751⟩,⟨Z2651,(R Z6936 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3980 u12 12) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5032 u117 117),Z1044,Z1044⟩,⟨Z1894,(R Z5858 u117 117),Z1894,Z1894⟩,⟨(R (R u56 Z2899 56) u64 64),Z7162,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z447,(R Z4291 u90 90),Z447,Z447⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5188 u84 84) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2030,(R Z6411 u28 28),Z2030,Z2030⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7436 u24 24),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4667,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R (R (R Z5384 u43 43) u90 90) u107 107),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u127 Z2437 127),Z6806,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3503,(R Z7710 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z859,(R Z4883 u12 12),Z859,Z859⟩,⟨Z1794,(R (R Z5720 u43 43) u107 107),Z1794,Z1794⟩,⟨(R u56 Z2677 56),(R Z6999 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z292,Z4067,Z292,Z292⟩,⟨(R Z1101 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,⟨(R u57 Z2947 57),(R Z7217 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R Z4431 u106 106),Z493,Z493⟩,⟨(R u91 Z1379 91),Z5250,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2091 57),(R Z6526 u24 24),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3352,(R Z7516 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R Z4741 u12 12) u106 106),Z696,Z696⟩,⟨Z1634,Z5524,Z1634,Z1634⟩,⟨(R Z2501 u108 108),(R Z6838 u24 24),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3563,(R Z7752 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4931,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,(R Z5762 u106 106),Z1828,Z1828⟩,⟨Z2722,Z7060,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4156 u43 43) u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,(R (R Z5128 u84 84) u106 106),Z1124,Z1124⟩,⟨Z1965,Z6158,Z1965,Z1965⟩,⟨(R u57 Z3020 57),Z7260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z584,(R (R (R Z4553 u43 43) u106 106) u107 107),Z584,Z584⟩,⟨(R Z1469 u30 30),(R (R Z5280 u43 43) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6650,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4762 u12 12) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,Z5564,Z1657,Z1657⟩,⟨Z2560,Z6875,Z2560,Z2560⟩,⟨Z3615,Z7824,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u91 Z961 91),(R Z4992 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1854,(R (R Z5802 u43 43) u107 107),Z1854,Z1854⟩,⟨(R u62 Z2790 62),(R Z7119 u24 24),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4223,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z5155 u84 84) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z6311 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),(R Z7322 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z631,(R (R Z4600 u43 43) u107 107),Z631,Z631⟩,⟨(R u126 Z1536 126),(R (R (R Z5343 u43 43) u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2345 u125 125),Z6741,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,Z7671,Z3449,Z3449⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4795 u12 12) u90 90) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z5620 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6899,Z2610,Z2610⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z790,(R (R Z4828 u12 12) u106 106),Z790,Z790⟩,⟨Z1726,Z5630,Z1726,Z1726⟩,⟨Z2620,Z6918,Z2620,Z2620⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z986,(R Z5008 u117 117),Z986,Z986⟩,⟨(R Z1865 u108 108),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4239 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5163 u43 43) u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z6342,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3209 126),(R Z7346 u24 24),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z646,(R (R Z4615 u43 43) u107 107),Z646,Z646⟩,⟨Z1553,(R (R (R Z5354 u43 43) u90 90) u107 107),Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6764,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,(R (R Z7692 u24 24) u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z4866 u12 12) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5683 u117 117),Z1761,Z1761⟩,⟨(R Z2661 u123 123),Z6953,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z262,(R Z3996 u12 12),Z262,Z262⟩,⟨Z1060,(R Z5060 u84 84),Z1060,Z1060⟩,⟨Z1919,Z5947,Z1919,Z1919⟩,⟨(R u57 Z2935 57),(R Z7177 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4307 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1296,(R Z5202 u90 90),Z1296,Z1296⟩,⟨Z2057,(R (R Z6494 u24 24) u28 28),Z2057,Z2057⟩,⟨Z3318,(R Z7451 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z680,Z4685,Z680,Z680⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5392 u90 90),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u44 Z2459 44),Z6817,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3512,(R Z7716 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,(R Z4907 u84 84),Z875,Z875⟩,⟨(R Z1817 u107 107),Z5736,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2684 56),Z7022,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4087 u43 43) u107 107),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1107,(R (R Z5105 u84 84) u106 106),Z1107,Z1107⟩,⟨Z1951,(R Z6058 u24 24),Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R (R Z7238 u24 24) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4473 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5261,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6550 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3372,Z7541,Z3372,Z3372⟩⟩,⟨⟨Z703,(R Z4746 u12 12),Z703,Z703⟩,⟨Z1643,(R (R (R Z5542 u43 43) u106 106) u107 107),Z1643,Z1643⟩,⟨(R Z2506 u108 108),(R Z6846 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3570,(R Z7766 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4943 u43 43) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u44 Z1833 44),(R (R Z5779 u106 106) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2743,(R Z7071 u24 24),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z328 71),(R Z4170 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5136 u84 84),Z1129,Z1129⟩,⟨Z1972,Z6202,Z1972,Z1972⟩,⟨(R (R Z3121 u108 108) u123 123),Z7285,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4562 u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1481,(R Z5288 u117 117),Z1481,Z1481⟩,⟨(R Z2318 u46 46),Z6713,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R Z4776 u12 12),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),(R Z5582 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,Z6887,Z2582,Z2582⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z797,(R (R Z4839 u12 12) u106 106),Z797,Z797⟩,⟨Z1736,Z5661,Z1736,Z1736⟩,⟨Z2635,Z6924,Z2635,Z2635⟩⟩,⟨⟨(R Z191 u84 84),Z3879,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z5021 u43 43) u107 107),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z1869 u108 108),Z5826,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2832 56),Z7145,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4271 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R Z5168 u84 84) u117 117),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2016 71),(R Z6362 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3257 127),Z7365,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z651,(R Z4635 u117 117),Z651,Z651⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R (R (R Z5373 u43 43) u90 90) u106 106) u107 107),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6786,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3472,(R Z7698 u24 24),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4871 u12 12) u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨Z2666,(R Z6972 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z268,(R (R Z4012 u12 12) u106 106),Z268,Z268⟩,⟨(R Z1074 u117 117),(R Z5066 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5986 u24 24),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z7182,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z477,(R (R Z4387 u43 43) u107 107),Z477,Z477⟩,⟨(R u91 Z1368 91),Z5233,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2078 u72 72),(R Z6503 u24 24),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z3323,(R Z7490 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z686,(R Z4714 u117 117),Z686,Z686⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5403 u90 90),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6830 u24 24),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3522,(R Z7725 u24 24),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z879,(R Z4913 u84 84),Z879,Z879⟩,⟨Z1821,(R Z5748 u117 117),Z1821,Z1821⟩,⟨Z2695,Z7047,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z304 7),Z4115,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5111 u84 84) u117 117),Z1114,Z1114⟩,⟨Z1955,Z6095,Z1955,Z1955⟩,⟨Z2965,(R Z7243 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z573,Z4523,Z573,Z573⟩,⟨(R u91 Z1427 91),(R (R (R Z5268 u43 43) u106 106) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2254 44),(R Z6566 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3380,(R Z7579 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4752 u12 12) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R (R Z5552 u43 43) u107 107),Z1650,Z1650⟩,⟨(R u57 Z2521 57),Z6860,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,Z7798,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u27 27),(R Z4950 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1837,(R (R Z5791 u43 43) u107 107),Z1837,Z1837⟩,⟨(R u62 Z2777 62),Z7076,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4182 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1976,Z6247,Z1976,Z1976⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7295,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4590 u43 43) u107 107),Z609,Z609⟩,⟨(R Z1495 u125 125),Z5298,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2323,(R Z6720 u24 24),Z2323,Z2323⟩,⟨Z3428,(R (R Z7633 u24 24) u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4787 u12 12) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,(R Z6891 u28 28),Z2590,Z2590⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u72 72),(R (R (R Z4850 u12 12) u43 43) u107 107),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1741,(R (R Z5668 u106 106) u117 117),Z1741,Z1741⟩,⟨Z2645,Z6930,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R (R (R Z5025 u43 43) u107 107) u117 117),Z1032,Z1032⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨(R u127 Z2869 127),Z7156,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4280 u43 43) u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5178 u84 84),Z1235,Z1235⟩,⟨(R u71 Z2022 71),(R Z6406 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7412 u24 24),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z657,Z4656,Z657,Z657⟩,⟨Z1582,(R (R Z5380 u90 90) u106 106),Z1582,Z1582⟩,⟨(R u127 Z2430 127),(R Z6796 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3498,(R Z7705 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z4877 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),(R Z5715 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2671 56),(R Z6985 u24 24),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z272,Z4056,Z272,Z272⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5075 u84 84) u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z7197,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4407 u117 117),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1373 91),Z5245,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6514 u24 24),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3333,(R Z7513 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z692,(R Z4734 u12 12),Z692,Z692⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5513,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2489,(R Z6834 u24 24),Z2489,Z2489⟩,⟨Z3531,(R Z7746 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z887,(R Z4921 u90 90),Z887,Z887⟩,⟨Z1825,(R (R (R Z5756 u43 43) u106 106) u107 107),Z1825,Z1825⟩,⟨(R (R Z2715 u84 84) u120 120),Z7055,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4146 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1119,(R Z5121 u84 84),Z1119,Z1119⟩,⟨Z1961,(R Z6126 u24 24),Z1961,Z1961⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z578,(R Z4540 u117 117),Z578,Z578⟩,⟨Z1447,(R Z5275 u106 106),Z1447,Z1447⟩,⟨(R u44 (R (R Z2264 u12 12) u43 43) 44),Z6634,(R u44 (R (R Z2264 u12 12) u43 43) 44),(R u44 (R (R Z2264 u12 12) u43 43) 44)⟩,⟨Z3386,(R Z7583 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4758 u12 12) u84 84) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R (R Z5557 u43 43) u107 107),Z1654,Z1654⟩,⟨(R u121 Z2547 121),Z6867,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7810,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z943 u27 27),Z4983,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1848,(R (R Z5797 u43 43) u107 107),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7097 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4211,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R Z5149 u84 84) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z6302,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3201 126),Z7299,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z625,(R (R Z4595 u43 43) u107 107),Z625,Z625⟩,⟨(R Z1499 u125 125),(R Z5332 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z6735,Z2336,Z2336⟩,⟨Z3445,(R Z7638 u24 24),Z3445,Z3445⟩⟩,⟨⟨Z774,(R (R Z4792 u12 12) u90 90),Z774,Z774⟩,⟨(R u65 Z1700 65),(R (R Z5617 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6895,Z2605,Z2605⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4860 u12 12) u106 106),Z811,Z811⟩,⟨Z1754,(R (R Z5674 u43 43) u107 107),Z1754,Z1754⟩,⟨Z2652,Z6938,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3983 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z5034,Z1046,Z1046⟩,⟨Z1897,Z5875,Z1897,Z1897⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z7165,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨Z450,(R Z4294 u90 90),Z450,Z450⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5195 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u56 Z2042 56),Z6422,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3302 126),(R Z7437 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4668,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1588 127),(R (R (R Z5385 u43 43) u90 90) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),(R Z6807 u24 24),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3505,(R Z7711 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z4884 u12 12),Z864,Z864⟩,⟨(R Z1813 u107 107),(R (R (R Z5721 u43 43) u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2678 56),Z7007,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z293,Z4068,Z293,Z293⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5082 u84 84) u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z1945 u46 46),Z6031,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2948 57),(R Z7227 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4434 u43 43) u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1381 91),Z5251,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2100 57),(R Z6527 u24 24),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,(R Z7517 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z699,(R (R (R Z4742 u12 12) u43 43) u107 107),Z699,Z699⟩,⟨Z1637,(R (R Z5533 u43 43) u107 107),Z1637,Z1637⟩,⟨(R Z2502 u108 108),(R Z6840 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3564,(R Z7753 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4933 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u44 Z1829 44),(R (R Z5764 u106 106) u117 117),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2729,Z7061,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z324 71),(R Z4160 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,(R (R (R Z5129 u43 43) u84 84) u107 107),Z1125,Z1125⟩,⟨Z1966,Z6162,Z1966,Z1966⟩,⟨Z3071,Z7273,Z3071,Z3071⟩⟩,⟨⟨Z586,(R (R (R Z4554 u43 43) u106 106) u107 107),Z586,Z586⟩,⟨(R Z1470 u30 30),(R (R Z5283 u43 43) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z6654,Z2295,Z2295⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4768 u12 12) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,Z5566,Z1658,Z1658⟩,⟨Z2570,Z6876,Z2570,Z2570⟩,⟨Z3616,Z7825,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z966 u84 84),(R (R Z4993 u43 43) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1856,Z1856⟩,⟨(R u62 Z2792 62),(R Z7120 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R (R Z5158 u43 43) u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z6318,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R Z7332 u24 24),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z632,(R (R Z4602 u43 43) u107 107),Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z5344 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),Z6743,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,Z7673,Z3451,Z3451⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4797 u12 12) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1706,Z1706⟩,⟨Z2611,Z6900,Z2611,Z2611⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,(R (R (R Z4829 u12 12) u43 43) u107 107),Z791,Z791⟩,⟨Z1729,Z5641,Z1729,Z1729⟩,⟨Z2623,Z6919,Z2623,Z2623⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3876,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z991 u24 24) u28 28),(R (R (R Z5012 u43 43) u106 106) u107 107),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R Z1866 u108 108),(R Z5819 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2826 56),(R Z7135 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4245,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,(R Z5165 u84 84),Z1177,Z1177⟩,⟨(R u71 Z2010 71),(R Z6357 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7357 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z647,(R (R Z4616 u43 43) u107 107),Z647,Z647⟩,⟨Z1555,(R (R (R Z5364 u43 43) u90 90) u107 107),Z1555,Z1555⟩,⟨(R u126 Z2390 126),(R Z6768 u24 24),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,(R (R Z7695 u24 24) u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R (R Z4868 u12 12) u43 43) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u106 106),Z5685,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2663 u123 123),(R Z6961 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z264,(R Z4000 u12 12),Z264,Z264⟩,⟨Z1070,(R (R Z5063 u84 84) u106 106),Z1070,Z1070⟩,⟨(R Z1920 u117 117),Z5958,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2936 57),(R Z7178 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4308 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2058,(R (R Z6495 u24 24) u28 28),Z2058,Z2058⟩,⟨Z3319,Z7469,Z3319,Z3319⟩⟩,⟨⟨Z681,Z4687,Z681,Z681⟩,⟨(R u127 Z1594 127),(R Z5395 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u44 Z2461 44),(R Z6818 u24 24),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3515,(R Z7717 u24 24),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z876,(R Z4910 u84 84),Z876,Z876⟩,⟨Z1818,(R Z5739 u117 117),Z1818,Z1818⟩,⟨(R u56 Z2685 56),Z7026,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z298,(R (R Z4088 u43 43) u107 107),Z298,Z298⟩,⟨Z1108,(R (R (R Z5106 u43 43) u84 84) u107 107),Z1108,Z1108⟩,⟨Z1952,(R Z6059 u24 24),Z1952,Z1952⟩,⟨(R u121 Z2962 121),(R Z7239 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4478 u43 43) u107 107),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5262,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u44 Z2151 44),(R Z6551 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨Z704,(R (R Z4747 u12 12) u117 117),Z704,Z704⟩,⟨Z1644,(R (R Z5547 u106 106) u117 117),Z1644,Z1644⟩,⟨(R u57 Z2509 57),Z6849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7768 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4944 u90 90),Z917,Z917⟩,⟨Z1834,(R (R Z5784 u106 106) u117 117),Z1834,Z1834⟩,⟨Z2744,(R Z7072 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z329 71),(R Z4172 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5138 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1973,Z6206,Z1973,Z1973⟩,⟨(R Z3123 u108 108),Z7290,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4567 u106 106),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1485,Z5290,Z1485,Z1485⟩,⟨(R Z2319 u46 46),Z6715,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3424,(R Z7595 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R Z4777 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5588 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,Z6888,Z2585,Z2585⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,(R (R (R Z4840 u12 12) u43 43) u107 107),Z800,Z800⟩,⟨Z1737,(R (R (R Z5663 u43 43) u106 106) u107 107),Z1737,Z1737⟩,⟨Z2640,Z6925,Z2640,Z2640⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3881,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z5022 u43 43) u107 107),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z1870 u108 108),(R Z5833 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2838,Z7151,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4275 u90 90) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5170 u84 84),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u71 Z2018 71),Z6370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7381,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z652,Z4643,Z652,Z652⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5374 u90 90) u106 106),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2423 u43 43),Z6788,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,(R Z7700 u24 24),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R (R (R Z4872 u12 12) u43 43) u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R Z5703 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2667 56),Z6976,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z269,(R (R (R Z4014 u12 12) u43 43) u107 107),Z269,Z269⟩,⟨(R Z1075 u117 117),(R Z5067 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1924,(R Z5990 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z7183,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4391,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1369 91),(R (R Z5238 u43 43) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z6506 u24 24),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z687,(R Z4715 u117 117),Z687,Z687⟩,⟨Z1606,(R Z5406 u90 90),Z1606,Z1606⟩,⟨Z2482,(R Z6831 u24 24),Z2482,Z2482⟩,⟨Z3524,(R Z7726 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z880,(R Z4915 u84 84),Z880,Z880⟩,⟨Z1822,(R (R (R Z5753 u43 43) u106 106) u107 107),Z1822,Z1822⟩,⟨Z2700,Z7048,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z305 7),Z4116,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R Z5113 u84 84),Z1115,Z1115⟩,⟨Z1957,Z6107,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7246 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z574,Z4531,Z574,Z574⟩,⟨(R u91 Z1430 91),(R Z5270 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2256 44),Z6602,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3382,(R Z7580 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4754 u12 12) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1651,(R (R Z5553 u43 43) u107 107),Z1651,Z1651⟩,⟨(R u121 Z2535 121),Z6861,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7800,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z4975 u117 117),Z940,Z940⟩,⟨(R u44 Z1838 44),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2780 62),Z7077,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4184 u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u7 Z1148 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6269,Z1977,Z1977⟩,⟨(R u62 Z3181 62),(R Z7296 u24 24),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z615,(R (R Z4592 u43 43) u107 107),Z615,Z615⟩,⟨(R Z1496 u125 125),(R Z5299 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2325,Z6724,Z2325,Z2325⟩,⟨Z3430,(R Z7635 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4789 u12 12) u90 90) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5608 u43 43) u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2592,Z6892,Z2592,Z2592⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z808 u72 72),(R Z4851 u12 12),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1744,(R Z5670 u106 106),Z1744,Z1744⟩,⟨Z2646,Z6932,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3978 u12 12) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R (R Z5027 u43 43) u107 107),Z1038,Z1038⟩,⟨Z1885,(R Z5848 u117 117),Z1885,Z1885⟩,⟨(R (R Z2874 u117 117) u120 120),Z7157,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z436,(R Z4283 u90 90),Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5181 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),(R Z6409 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7413 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z663,(R Z4659 u117 117),Z663,Z663⟩,⟨(R u127 Z1583 127),(R (R (R Z5382 u43 43) u90 90) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2431,Z6799,Z2431,Z2431⟩,⟨Z3500,(R Z7706 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4878 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R (R Z5718 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2673 56),(R Z6990 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z290,(R Z4059 u90 90),Z290,Z290⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R (R Z5079 u43 43) u84 84) u90 90) u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1934,Z6010,Z1934,Z1934⟩,⟨(R u57 Z2945 57),(R Z7204 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4408 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1375 91),(R Z5248 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2083,(R Z6515 u24 24),Z2083,Z2083⟩,⟨Z3335,(R Z7514 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z693,(R Z4738 u12 12),Z693,Z693⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5519,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z6836 u24 24),Z2495,Z2495⟩,⟨Z3533,(R Z7749 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4926,Z897,Z897⟩,⟨(R u44 Z1826 44),(R (R (R (R Z5757 u43 43) u106 106) u107 107) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7056,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4147 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R (R Z5123 u84 84) u117 117),Z1121,Z1121⟩,⟨Z1962,(R Z6127 u24 24),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7258,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z580,Z4545,Z580,Z580⟩,⟨Z1461,(R (R Z5278 u43 43) u107 107),Z1461,Z1461⟩,⟨(R u44 (R (R Z2266 u12 12) u43 43) 44),Z6642,(R u44 (R (R Z2266 u12 12) u43 43) 44),(R u44 (R (R Z2266 u12 12) u43 43) 44)⟩,⟨Z3388,(R Z7586 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4759 u12 12) u43 43) u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,Z5560,Z1655,Z1655⟩,⟨(R u121 Z2548 121),Z6868,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7818,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u91 Z954 91),Z4985,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1850,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7107 u24 24),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4214 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R (R Z5151 u84 84) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R Z6306 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),Z7300,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z628,(R (R Z4596 u43 43) u107 107),Z628,Z628⟩,⟨(R u126 Z1530 126),(R (R Z5336 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2342 u125 125),(R Z6737 u24 24),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,(R Z7641 u24 24),Z3446,Z3446⟩⟩,⟨⟨Z778,(R (R Z4793 u12 12) u90 90),Z778,Z778⟩,⟨(R u65 Z1701 65),(R (R Z5618 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6896,Z2607,Z2607⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z4862 u12 12) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R (R Z5675 u43 43) u107 107),Z1757,Z1757⟩,⟨Z2655,Z6939,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3984 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨Z1898,Z5887,Z1898,Z1898⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z7166,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4300 u90 90) u117 117),Z458,Z458⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5199 u43 43) u90 90) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u56 Z2044 56),Z6442,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3303 126),(R Z7439 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4678 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1589 127),(R (R (R (R Z5386 u43 43) u90 90) u107 107) u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),(R Z6808 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3506,(R Z7712 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z866,(R (R Z4890 u12 12) u117 117),Z866,Z866⟩,⟨Z1814,(R (R Z5723 u43 43) u107 107),Z1814,Z1814⟩,⟨(R u56 Z2679 56),Z7016,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4071,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1103,(R (R Z5083 u84 84) u90 90),Z1103,Z1103⟩,⟨(R Z1948 u46 46),Z6039,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2951 121),Z7231,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4435 u43 43) u107 107),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u91 Z1384 91),Z5256,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2102 57),(R Z6530 u24 24),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,(R Z7520 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z700,(R Z4743 u12 12),Z700,Z700⟩,⟨Z1638,Z5536,Z1638,Z1638⟩,⟨(R Z2503 u108 108),(R Z6841 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3566,(R Z7757 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z913 u84 84),Z4935,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,(R Z5766 u106 106),Z1830,Z1830⟩,⟨Z2735,Z7066,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z4163 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,(R Z5131 u84 84),Z1126,Z1126⟩,⟨Z1968,Z6174,Z1968,Z1968⟩,⟨(R (R Z3093 u28 28) u64 64),Z7276,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z589,(R (R (R Z4555 u43 43) u106 106) u107 107),Z589,Z589⟩,⟨(R Z1472 u30 30),Z5285,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6678,Z2310,Z2310⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),(R Z4771 u12 12),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨Z2576,Z6884,Z2576,Z2576⟩,⟨Z3617,Z7830,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z973,Z4994,Z973,Z973⟩,⟨Z1857,(R (R Z5805 u43 43) u107 107),Z1857,Z1857⟩,⟨(R u126 Z2815 126),(R Z7121 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5159 u43 43) u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z6322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),Z7337,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z635,(R (R Z4603 u43 43) u107 107),Z635,Z635⟩,⟨(R u126 Z1542 126),(R Z5346 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2377 126),Z6745,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R (R Z7689 u24 24) u28 28),Z3454,Z3454⟩⟩,⟨⟨Z785,(R (R (R Z4817 u12 12) u43 43) u107 107),Z785,Z785⟩,⟨Z1712,(R (R Z5623 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2612,Z6905,Z2612,Z2612⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,(R Z4830 u12 12),Z794,Z794⟩,⟨Z1734,(R Z5648 u117 117),Z1734,Z1734⟩,⟨Z2630,Z6920,Z2630,Z2630⟩⟩,⟨⟨(R Z189 u72 72),Z3877,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5014 u106 106),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1867,Z5821,Z1867,Z1867⟩,⟨(R u56 Z2829 56),Z7140,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R Z5166 u84 84),Z1210,Z1210⟩,⟨(R u71 Z2012 71),(R Z6358 u24 24),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z3245 127),(R Z7359 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z649,Z4624,Z649,Z649⟩,⟨(R Z1574 u27 27),(R Z5365 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2394 126),Z6772,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,(R (R Z7696 u24 24) u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4869 u12 12) u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),(R Z5689 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2664 u123 123),Z6965,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z265,(R (R Z4010 u12 12) u106 106),Z265,Z265⟩,⟨(R Z1072 u117 117),(R (R (R Z5064 u43 43) u84 84) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),Z5962,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2938 57),Z7179,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z464 u12 12),Z4379,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5227,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2061,(R Z6498 u24 24),Z2061,Z2061⟩,⟨Z3321,Z7472,Z3321,Z3321⟩⟩,⟨⟨Z683,Z4688,Z683,Z683⟩,⟨(R u127 Z1595 127),(R Z5397 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2463,Z6822,Z2463,Z2463⟩,⟨Z3517,(R Z7718 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,(R (R Z4911 u84 84) u106 106),Z877,Z877⟩,⟨Z1819,(R Z5743 u117 117),Z1819,Z1819⟩,⟨Z2690,(R Z7042 u24 24),Z2690,Z2690⟩⟩,⟨⟨(R u7 Z302 7),Z4091,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,(R Z5107 u84 84),Z1112,Z1112⟩,⟨Z1953,Z6082,Z1953,Z1953⟩,⟨(R u121 Z2963 121),(R Z7240 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4480 u43 43) u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5264 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2161 u46 46),(R Z6558 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,(R Z7568 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4749 u12 12),Z705,Z705⟩,⟨Z1646,(R Z5549 u106 106),Z1646,Z1646⟩,⟨(R u57 Z2512 57),Z6856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z7780,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,(R Z4946 u90 90),Z921,Z921⟩,⟨(R u44 Z1835 44),(R (R Z5789 u43 43) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2772,Z7074,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4175 u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5139 u43 43) u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1974,Z6214,Z1974,Z1974⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7293,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4575 u106 106) u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1487,(R Z5294 u117 117),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6716,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3425,(R Z7596 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4778 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R (R Z5589 u43 43) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2586,Z6889,Z2586,Z2586⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z803,(R Z4842 u12 12),Z803,Z803⟩,⟨Z1738,(R Z5664 u106 106),Z1738,Z1738⟩,⟨Z2642,Z6926,Z2642,Z2642⟩⟩,⟨⟨Z194,Z3898,Z194,Z194⟩,⟨Z1023,(R (R Z5023 u43 43) u107 107),Z1023,Z1023⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R Z2851 u63 63),Z7153,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4278 u43 43) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5174 u84 84) u117 117),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z6382,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7383,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z653,Z4644,Z653,Z653⟩,⟨(R u91 Z1580 91),(R (R Z5375 u90 90) u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6793,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3489,(R Z7703 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4874 u12 12) u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R (R Z5708 u43 43) u106 106) u107 107),Z1788,Z1788⟩,⟨Z2668,Z6979,Z2668,Z2668⟩⟩,⟨⟨Z270,(R (R (R Z4016 u12 12) u43 43) u107 107),Z270,Z270⟩,⟨Z1076,(R (R Z5069 u84 84) u117 117),Z1076,Z1076⟩,⟨Z1925,Z5994,Z1925,Z1925⟩,⟨(R u57 Z2942 57),(R Z7191 u24 24),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z488 u106 106),Z4396,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1370 91),Z5239,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z6507 u24 24),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3327,(R Z7501 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z689,(R Z4716 u117 117),Z689,Z689⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2484,(R Z6832 u24 24),Z2484,Z2484⟩,⟨Z3528,(R Z7739 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R (R Z4917 u84 84) u117 117),Z881,Z881⟩,⟨(R u44 Z1823 44),(R (R (R Z5754 u43 43) u106 106) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2706,Z7053,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z306 7),(R Z4123 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,(R (R (R Z5118 u43 43) u84 84) u107 107),Z1116,Z1116⟩,⟨Z1959,Z6111,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7247 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z575,Z4536,Z575,Z575⟩,⟨Z1439,(R Z5271 u106 106),Z1439,Z1439⟩,⟨(R u44 Z2259 44),Z6610,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3384,(R Z7581 u24 24),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4755 u12 12) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R (R Z5554 u43 43) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2541 121),Z6864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,Z7801,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u27 27),Z4977,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1845,(R (R Z5794 u43 43) u107 107),Z1845,Z1845⟩,⟨(R u62 Z2781 62),(R Z7084 u24 24),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4190 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5146 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z6271,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7297 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4593 u43 43) u107 107),Z620,Z620⟩,⟨(R Z1497 u125 125),Z5301,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z6732,Z2332,Z2332⟩,⟨Z3441,(R Z7636 u24 24),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4790 u12 12) u43 43) u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5609 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6893,Z2596,Z2596⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z809 u72 72),(R Z4853 u12 12),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1750,(R (R Z5672 u43 43) u107 107),Z1750,Z1750⟩,⟨Z2649,Z6934,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3979 u12 12) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,Z5029,Z1041,Z1041⟩,⟨Z1893,Z5855,Z1893,Z1893⟩,⟨(R u56 Z2884 56),Z7158,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z440,(R Z4288 u90 90),Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5185 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2024,(R Z6410 u28 28),Z2024,Z2024⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7434 u24 24) u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z674 u46 46),Z4666,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u91 Z1585 91),(R (R (R Z5383 u43 43) u90 90) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u127 Z2435 127),Z6801,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3501,(R Z7707 u24 24),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R (R Z4879 u12 12) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,(R (R Z5719 u43 43) u107 107),Z1792,Z1792⟩,⟨Z2675,(R Z6996 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z291,(R Z4060 u90 90),Z291,Z291⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5080 u84 84) u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z7216 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4416,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1378 91),(R (R Z5249 u43 43) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2089 57),(R Z6522 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R Z7515 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z695,(R Z4740 u12 12),Z695,Z695⟩,⟨Z1633,(R (R Z5523 u43 43) u107 107),Z1633,Z1633⟩,⟨Z2500,(R Z6837 u24 24),Z2500,Z2500⟩,⟨Z3534,(R Z7751 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z4927 u106 106),Z909,Z909⟩,⟨(R u44 Z1827 44),(R (R (R Z5759 u43 43) u106 106) u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7058 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4154 u43 43) u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,(R Z5125 u84 84),Z1123,Z1123⟩,⟨Z1963,Z6142,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7259,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z583,Z4548,Z583,Z583⟩,⟨Z1464,(R (R Z5279 u43 43) u107 107),Z1464,Z1464⟩,⟨(R u44 (R (R Z2267 u12 12) u43 43) 44),Z6646,(R u44 (R (R Z2267 u12 12) u43 43) 44),(R u44 (R (R Z2267 u12 12) u43 43) 44)⟩,⟨Z3390,(R Z7587 u24 24),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4761 u12 12) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R Z5562 u117 117),Z1656,Z1656⟩,⟨(R Z2556 u117 117),Z6869,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z7821,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R u91 Z958 91),Z4989,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1851,(R (R Z5800 u43 43) u107 107),Z1851,Z1851⟩,⟨(R u62 Z2789 62),(R (R Z7118 u24 24) u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4220 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z6310 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R Z7309 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,(R (R Z4598 u43 43) u107 107),Z629,Z629⟩,⟨(R u126 Z1535 126),(R Z5338 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u125 125),Z6740,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,(R Z7650 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4794 u12 12) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5619 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6898,Z2608,Z2608⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4863 u12 12) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u106 106),(R (R (R Z5676 u43 43) u107 107) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2658,Z6941,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3988 u12 12) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z5045,Z1051,Z1051⟩,⟨Z1899,Z5899,Z1899,Z1899⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z7172,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨Z459,(R Z4305 u90 90),Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5200 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2047 56),Z6446,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3306 126),(R Z7442 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4679 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R (R (R Z5388 u43 43) u90 90) u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2449 u107 107),Z6811,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3509,(R Z7713 u24 24),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R Z4904 u84 84),Z869,Z869⟩,⟨(R Z1815 u107 107),Z5730,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2681,Z7017,Z2681,Z2681⟩⟩,⟨⟨(R Z295 u72 72),(R Z4083 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1105,(R (R Z5086 u84 84) u90 90),Z1105,Z1105⟩,⟨(R Z1949 u46 46),Z6046,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2952 121),Z7232,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),(R Z4455 u117 117),(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5258 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u121 Z2126 121),(R Z6538 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7529 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z701,(R Z4744 u12 12),Z701,Z701⟩,⟨Z1640,(R Z5538 u117 117),Z1640,Z1640⟩,⟨Z2504,(R Z6843 u28 28),Z2504,Z2504⟩,⟨Z3568,(R Z7761 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4941 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5772 u106 106),Z1831,Z1831⟩,⟨Z2740,Z7068,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z326 71),(R Z4166 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,(R Z5132 u84 84),Z1127,Z1127⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R (R Z3118 u108 108) u123 123),Z7278,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4556 u43 43) u106 106) u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1475,Z5286,Z1475,Z1475⟩,⟨Z2313,Z6682,Z2313,Z2313⟩,⟨Z3417,(R Z7591 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4774 u12 12) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z5573 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,Z6885,Z2579,Z2579⟩,⟨Z3618,Z7835,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3873,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z974,(R (R Z5003 u43 43) u107 107),Z974,Z974⟩,⟨Z1860,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1860,Z1860⟩,⟨(R u126 Z2816 126),(R Z7123 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5160 u43 43) u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6330,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),Z7341,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z641,(R (R Z4604 u43 43) u107 107),Z641,Z641⟩,⟨(R u126 Z1546 126),(R Z5350 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),(R Z6753 u24 24),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3455,(R (R Z7690 u24 24) u28 28),Z3455,Z3455⟩⟩,⟨⟨Z787,(R Z4821 u12 12),Z787,Z787⟩,⟨Z1723,Z5625,Z1723,Z1723⟩,⟨Z2613,Z6912,Z2613,Z2613⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35165 ok35165)
