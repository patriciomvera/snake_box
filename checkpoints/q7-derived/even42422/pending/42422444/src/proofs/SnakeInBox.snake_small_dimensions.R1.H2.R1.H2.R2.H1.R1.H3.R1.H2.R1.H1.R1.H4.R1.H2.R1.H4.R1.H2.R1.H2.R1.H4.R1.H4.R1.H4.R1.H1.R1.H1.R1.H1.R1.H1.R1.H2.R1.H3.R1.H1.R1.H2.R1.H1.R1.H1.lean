import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7969759133148945661972) (lf 90117)) (node (lf 123708011454621) (lf 85769020735512) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 918828889097732140) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084331) (lf 1130512368053829652) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 109960827576452) (lf 10470121500) (lf 7969714100451206758426) (lf 109960827576452)) (node (lf 95668988559498) (lf 1035953265466703896) (lf 95668988559498) (lf 95668988559498)) (node (lf 927853687049044106) (lf 9150503894947532996662) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 1130512369261789222) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 3892740107) (lf 8781505954281794551846) (lf 10805715081)) (node (lf 12282388643) (lf 1116978477548781596) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 981890280339488832) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7010429355525432049672) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 1026930675532202056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098144) (lf 9150612004428334268512) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3424565) (lf 5534689831825006821388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3375485) (lf 6051252714582900473878) (lf 1204363)) (node (lf 11476967587) (lf 16643981336) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 119852807700532) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 1130512368188047382) (lf 7315693645) (lf 7315693645))) (node (node (lf 95118293082253) (lf 85770362912779) (lf 118757591285786) (lf 95118293082253)) (node (lf 130304007577765) (lf 126454307012636) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9150620988537844842550) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 1130512369932877872) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 8456142859) (lf 130853695766576) (lf 10403111059)) (node (lf 105015777091751) (lf 12214255668) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761350267028) (lf 1008916274136924232) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293453) (lf 84671522357256) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875817996) (lf 112158642372619) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197695649) (lf 15301640278) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 1130480481410842632) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 84671790792716) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 1105944) (lf 91269531746326) (lf 4630683653)) (node (lf 125905692565637) (lf 136347495383064) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416009) (lf 8456421428) (lf 5436416009) (lf 5436416009)) (node (lf 69826438324303) (lf 1130514567479771162) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385055) (lf 13690830859) (lf 12349341728) (lf 385055)) (node (lf 4228243499) (lf 864776894657544220) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 119852807929914) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315055288) (lf 12751642686) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47830836387863) (lf 112159514787898) (lf 1071971072872398928) (lf 47830836387863)) (node (lf 136352328261814) (lf 112162400469046) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106505241) (lf 9150593979034708475980) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522841) (lf 90169080578056) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 1026940568519524363) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (node (lf 129757741613220) (lf 1130522262853320712) (lf 129757741613220) (lf 129757741613220)) (node (lf 3342663) (lf 7969885229540465754124) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 5771558923) (lf 104463671476246) (lf 581639)) (node (lf 819750800901554310) (lf 1035940071326973976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211819656) (lf 981884780365168694) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 663601) (lf 16845635616) (lf 663601) (lf 663601))) (node (node (lf 1695919) (lf 1106046) (lf 7305676355290286866468) (lf 1695919)) (node (lf 4362477613) (lf 8486421093999130017820) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 8456585274) (lf 6510223437) (lf 6510223437)) (node (lf 2105533) (lf 1130522267685158992) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346057) (lf 900825487919087680) (lf 130855172161606) (lf 48929945346057)) (node (lf 35738356244535) (lf 868410) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696388745191309338) (lf 1117019159478976598) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260711) (lf 7305766411889671651336) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793625) (lf 125351439925259) (lf 53328528793625) (lf 53328528793625)) (node (lf 15369543875) (lf 819749698637578284) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720846534) (lf 1130512367516958732) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 7969687075554907602964) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 909828289731313684) (lf 286739)) (node (lf 8265006124671624773776) (lf 426008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768226848774) (lf 8265123224305089069100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261609034) (lf 16845537300) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 614411) (lf 85765799510027) (lf 828755800259641370) (lf 614411)) (node (lf 24741897609229) (lf 136347898544152) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 100064014549046) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 1130534359494672422) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 9060401204) (lf 130853024677926) (lf 14027071633)) (node (lf 1387172460461703188) (lf 11543199788) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586627) (lf 1008911878103760960) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 81372987424776) (lf 3449251) (lf 3449251))) (node (node (lf 711654513434574986) (lf 112159246434380) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926222913568) (lf 136352864600136) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345441489) (lf 1117015861346893920) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 7969660049559096819724) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3473789) (lf 7231844335302459260950) (lf 1597587)) (node (lf 12013854883) (lf 1026915279751708696) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 918844280247222324) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 1130522263792844822) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 425995) (lf 90170691190816) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 7527046286976412385308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 900825483422728250) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 16845766704) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 1071961177267748926) (lf 14161240211)) (node (lf 135802102669463) (lf 13690830900) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1035937872572366920) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 828750301493461000) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638235) (lf 123151745466379) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545760) (lf 1032278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789603) (lf 1130488177992351752) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 7969714092754625363980) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 9328558104) (lf 828759098526138390) (lf 13221568645)) (node (lf 125355399856260) (lf 1026926274868150296) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 1026943867054456884) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902830) (lf 16845586458) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187975) (lf 14630871130) (lf 104464342564896) (lf 1187975)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1026940568519524410) (lf 14027448519) (lf 14027448519)) (node (lf 1040507) (lf 1130517868833275972) (lf 1040507) (lf 1040507))) (node (node (lf 84023517438318590189256710) (lf 119856096297018) (lf 108864402407486) (lf 84023517438318590189256710)) (node (lf 16644571321) (lf 125356540198966) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769369) (lf 9150611993433217990732) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440925) (lf 828759097586614280) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 119856096428122) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 15435907174) (lf 15235342531) (lf 15235342531)) (node (lf 7449927719) (lf 1130484879725854732) (lf 7449927719) (lf 7449927719)) (node (lf 3457357) (lf 5903633724897170210836) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 119856096296984) (lf 7674737329858134196246) (lf 1630343)) (node (lf 8486322024707295297670) (lf 125351037157400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060803) (lf 1116992771199549494) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 1130500274499485732) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 819749699509993516) (lf 7969786163542802956324) (lf 2214731789)) (node (lf 864788446912544912) (lf 1026906483659030556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 8265042170506912530496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884832141422) (lf 16846094424) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 48930482233353) (lf 1116998268757737479) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705567) (lf 112163071557696) (lf 69823216705567) (lf 69823216705567)) (node (lf 137453652033738) (lf 8486511200076538052698) (lf 137453652033738) (lf 137453652033738)) (node (lf 3309867) (lf 7305793433487435923464) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 126450951569419) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495621) (lf 94565114003500) (lf 13490495621) (lf 13490495621)) (node (lf 1108016365720617126) (lf 9396199436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408225) (lf 828750302298767380) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 7969876226739257507860) (lf 1106053)) (node (lf 2617548835) (lf 13422362648) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 9150611975841031946284) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941613) (lf 1130491477466808342) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 85771235803164) (lf 7674611231267590848538) (lf 1663115)) (node (lf 11068532857727317475340) (lf 10469457948) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132458639373) (lf 981884782781349942) (lf 51132458639373) (lf 51132458639373)) (node (lf 958565) (lf 1130511270018580522) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 119856096297012) (lf 855785096081817648) (lf 1812111379)) (node (lf 34638307680279) (lf 11543429164) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698569923) (lf 105561572851776) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 828744803935240200) (lf 3178761) (lf 3178761))) (node (node (lf 981871590588432522) (lf 1008918476045942860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389089) (lf 123158993305676) (lf 106115691389089) (lf 106115691389089)) (node (lf 140752589619408) (lf 1117018060370149476) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359035) (lf 6272568601973985820684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3383707) (lf 87970996813846) (lf 872488965)) (node (lf 8338730055520019054755) (lf 123151745187864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1008918473160097844) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 1130493676758532122) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 12214951990) (lf 7969786161343779700768) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 981870486713958428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 1116998268757737530) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136356019617974) (lf 138002266783818) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29139004497941) (lf 981884783385329718) (lf 936857586492899398) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 15301640244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788950) (lf 981896874993303628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3424531) (lf 7674566185375712411656) (lf 3424531) (lf 3424531))) (node (node (lf 103914654638229) (lf 126453166162006) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 14630600794) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1130496974085505032) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 7969759128750899150860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3892510731) (lf 855785094336987158) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 918844280247222296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119311039013061) (lf 1117018059967332404) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407076245678) (lf 1130500274231050272) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302667) (lf 15301927012) (lf 107762877497376) (lf 1302667)) (node (lf 16040468655) (lf 7527172387765978988572) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 119855223881786) (lf 16040714439) (lf 16040714439)) (node (lf 2056411) (lf 1130517868967493702) (lf 2056411) (lf 2056411))) (node (node (lf 100065692762246) (lf 7114014727) (lf 7969885260326791331908) (lf 100065692762246)) (node (lf 11585104751532957909018) (lf 12214845494) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885001) (lf 1117004866230616140) (lf 16711885001) (lf 16711885001)) (node (lf 3211553) (lf 855785093397463048) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 119855828156506) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1032298) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130493675819008012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 7010438369321756573716) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161944) (lf 7969930271034297679894) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 1026940568519524376) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 9150449851752004452406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 94563771711499) (lf 118758262374436) (lf 5435957257)) (node (lf 105564995960976) (lf 9150566931048665137180) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 8412634137495366893632) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018081) (lf 5903588682303826657288) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029725442067) (lf 105561572507659) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372719) (lf 125357211287616) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321755) (lf 1026940568922259546) (lf 6510321755) (lf 6510321755)) (node (lf 3522861) (lf 7674737322161552801800) (lf 3522861) (lf 3522861))) (node (node (lf 87046200935750735069642768) (lf 136348770959466) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 8412580083304722071596) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040457) (lf 1130488178797658132) (lf 6913040457) (lf 6913040457)) (node (lf 3424613) (lf 7674566191972782178324) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 6272586621870053474326) (lf 1597573)) (node (lf 6644097059) (lf 15033171992) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 1008906378532012084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742765) (lf 1130500273559961622) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 1026906486276390940) (lf 7453376403172240179226) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 10469687324) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 1026920777712959542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147495) (lf 16845717546) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 136348502523956) (lf 972878686393663536) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 126455380754476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14161584277) (lf 8486421118188385828936) (lf 14161584277) (lf 14161584277)) (node (lf 3178765) (lf 7969669054559328321544) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 112157300195339) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 136353133035596) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214162190496) (lf 137998105485324) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3506491) (lf 6051225687487578062860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 7969732112650693017622) (lf 1409392645)) (node (lf 55528894275589) (lf 112155286781976) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166948361) (lf 119852807929908) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927759) (lf 138001058578458) (lf 7449927759) (lf 7449927759))) (node (node (lf 253969) (lf 12885426187) (lf 882806692772347936) (lf 253969)) (node (lf 3288719399) (lf 7527091322972686172188) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 981896874993221690) (lf 1695823) (lf 1695823)) (node (lf 136905775325369) (lf 1130511271360757822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537312389) (lf 100064887128118) (lf 972888582535184458) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1032244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 8412697194487219961932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 6493992579054663139336) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228692) (lf 9060728918) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6644359235) (lf 126458870415456) (lf 6644359235) (lf 6644359235)) (node (lf 129757741859012) (lf 1130511267736879112) (lf 129757741859012) (lf 129757741859012)) (node (lf 3211591) (lf 7305703363693911605260) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 109955994812427) (lf 12349259798) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 112155958018072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 864791188308705334) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 909361) (lf 1130514567882424352) (lf 909361) (lf 909361))) (node (node (lf 1433735) (lf 1106026) (lf 114359947362336) (lf 1433735)) (node (lf 12819226791) (lf 900805695837372444) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 126450951569466) (lf 5436465225) (lf 5436465225)) (node (lf 2105595) (lf 1130517869235929162) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 136347495383051) (lf 118760409858116) (lf 13745439023113)) (node (lf 12953559197) (lf 14630469690) (lf 12953559197) (lf 12953559197)) (node (lf 51133398212635) (lf 123153758814294) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227941) (lf 936849886690279432) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 1026943867054456843) (lf 12819095703) (lf 12819095703)) (node (lf 13490495683) (lf 819749694074175532) (lf 13490495683) (lf 13490495683)) (node (lf 135805726941383) (lf 1130500272888872972) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 5903651739295679725588) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 8455913483) (lf 130851950936086) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 1026943867054456856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 8265060179407863906358) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056439) (lf 1130534359360454692) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 94567328989228) (lf 972878685722574886) (lf 9731940489)) (node (lf 3959857203) (lf 1008892086894460956) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1008911876090413120) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162371) (lf 5534689829625983565832) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 981894675969933323) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 12885934144) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321693) (lf 1117012562409242714) (lf 6510321693) (lf 6510321693)) (node (lf 3260721) (lf 7969930263337716285448) (lf 3260721) (lf 3260721))) (node (node (lf 123705863954589) (lf 10469212184) (lf 123705863954589) (lf 123705863954589)) (node (lf 47833655337027) (lf 8043681230626878980140) (lf 47833655337027) (lf 47833655337027)) (node (lf 827465) (lf 1130500273425743892) (lf 827465) (lf 827465)) (node (lf 3391851) (lf 6493992585651732906004) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 7010555462912068419604) (lf 155653)) (node (lf 864779649745649808) (lf 1116978477548142616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98530627489893313900199942) (lf 9150503889449974857772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076801099) (lf 1130514567077117972) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 106507) (lf 85771235524636) (lf 87971265249306) (lf 106507)) (node (lf 1417261) (lf 125351439925272) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 1026920777310191670) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 1130514568285077542) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 105557411659787) (lf 7674737338654227218470) (lf 11879456905)) (node (lf 12282388627) (lf 1116978477951549468) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 8412724209487914467392) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7305577260705321746440) (lf 3293443) (lf 3293443))) (node (node (lf 87421711769747) (lf 1035937874518523976) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 125357748158536) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401323032608) (lf 1026943868799320160) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3391869) (lf 6493974572352735019030) (lf 1335435)) (node (lf 12013838499) (lf 1032216) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 136347495383092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1130514567211335702) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479126669) (lf 11543085067) (lf 828752502127362080) (lf 112710479126669)) (node (lf 130304007577741) (lf 10469851164) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1035927978309894198) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 1130514568956166192) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 100064618299446) (lf 891817192172601406) (lf 12013723795)) (node (lf 105015777091735) (lf 475188) (lf 105015777091735) (lf 105015777091735)) (node (lf 14094467220) (lf 1117002666804428872) (lf 14094467220) (lf 14094467220)) (node (lf 3326221) (lf 6051252706886319079432) (lf 3326221) (lf 3326221))) (node (node (lf 10478164980977407000588) (lf 119855827861590) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197630113) (lf 15435874390) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459523) (lf 1130484879457419272) (lf 7181459523) (lf 7181459523)) (node (lf 3309887) (lf 6051252709085342334988) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 196619) (lf 6494019608349008805910) (lf 9463472261)) (node (lf 94569074278532) (lf 918839882200645656) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286921) (lf 1026940568519524404) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324271) (lf 1130517866014703642) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647199) (lf 13691347020) (lf 1071957877122252832) (lf 647199)) (node (lf 7449468971) (lf 1116978477548388380) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 136347495612474) (lf 7449731147) (lf 7449731147)) (node (lf 136905708208312) (lf 16845881406) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 47832447000599) (lf 9060401210) (lf 14497022040) (lf 47832447000599)) (node (lf 136352328261814) (lf 12214517814) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 1008918475173527628) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 7674593206973476683784) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 1026940571136852058) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 15301689444) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 9127763976) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 8781559983183671934988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 9328836632) (lf 7674728322658879438870) (lf 1122439)) (node (lf 1035923583015338118) (lf 1117004865827602456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211803272) (lf 1008906378532044854) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1657385143260282928) (lf 1130534359092019232) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7600842271574581133446) (lf 1032203) (lf 7969759141945038684196) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 918820093004709916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395921) (lf 136347898544186) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941693) (lf 13959602256) (lf 1941693) (lf 1941693))) (node (node (lf 18143619751945) (lf 981890277923356679) (lf 130855440597066) (lf 18143619751945)) (node (lf 69823350956091) (lf 16643981370) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584816600607743361050) (lf 126452293746774) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309863) (lf 7674701293364533772296) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 125353654567012) (lf 35736342732825) (lf 35736342732825)) (node (lf 13758963909) (lf 864785690750566444) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365720846502) (lf 1130514566540247052) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 6051252713483388846100) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 972878684514615316) (lf 548883)) (node (lf 1008911880453079184) (lf 12214255640) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007083520195) (lf 8412724198492798189612) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133265261609002) (lf 1130534358286712852) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155211) (lf 85771235573788) (lf 7231889373497756303386) (lf 1155211)) (node (lf 26941055082509) (lf 94568469331996) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 8265123229802647207990) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 1130500274902138922) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 5771788299) (lf 7305703380186586021930) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 105564659515436) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794259) (lf 8486529200181396406336) (lf 1794259) (lf 1794259)) (node (lf 3482023) (lf 5903633718300100444168) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 112159514869836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 13422805064) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709622460577) (lf 1035953267077333092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408183) (lf 81373255860236) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3506557) (lf 7305631311597431685142) (lf 1597603)) (node (lf 15235080355) (lf 1116987273641295896) (lf 15235080355) (lf 15235080355)) (node (lf 5973286983) (lf 109956934729780) (lf 5973286983) (lf 5973286983)) (node (lf 15906480301) (lf 16845553686) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1138740) (lf 91270202834976) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 9150359765465805717532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 981890277923356730) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130791) (lf 1130534360165761072) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 100064618528822) (lf 891820490707484740) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 704564) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 1035937873914544200) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 7010483398720960593928) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 125353386082390) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595480224) (lf 123159932829786) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1130491476527284232) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 7305649320498383061004) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 100064618266648) (lf 7010555464011580047382) (lf 10000375941)) (node (lf 1026915284114751620) (lf 105560230330392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 1117015860944044084) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407076245678) (lf 1130534358689366042) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 15033491552) (lf 8781505950983259668512) (lf 1302673)) (node (lf 11879702699) (lf 864776897476165660) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1035947767908483130) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 16845930564) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488019) (lf 125353654517818) (lf 8781541996272953114686) (lf 100615985488019)) (node (lf 34638576115739) (lf 126456051843126) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426767385) (lf 1026932873683042380) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 7010555456314998652936) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 1117012562409111559) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 136354877866086) (lf 14161633475) (lf 14161633475)) (node (lf 6912794663) (lf 1130485979237498892) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 6272568606372032331796) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 123154362794008) (lf 7969885235038023893014) (lf 1122313)) (node (lf 1400875) (lf 7114244120) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 7379562420672666271798) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 138001058660388) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 94561892663303) (lf 96768029491236) (lf 3288473613)) (node (lf 105564995961004) (lf 1116978477548617756) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858317001) (lf 900825485704495168) (lf 114912858317001) (lf 114912858317001)) (node (lf 14093884496544902529086) (lf 15972868206) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573015638421454868) (lf 1116998269764829248) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 96111964126363120197550110) (lf 12885606464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 137453652033690) (lf 1008926170412744794) (lf 137453652033690) (lf 137453652033690)) (node (lf 3375405) (lf 7674728314962298044424) (lf 3375405) (lf 3375405))) (node (node (lf 53328528744465) (lf 126452897923174) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571875973) (lf 1116987273641410604) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 16845471756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 7010483405318030360596) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 7969885233938512265236) (lf 1138821)) (node (lf 2885984291) (lf 13690830872) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 1116987273641803820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893035) (lf 1130493676490096662) (lf 893035) (lf 893035))) (node (node (lf 1155085) (lf 981870486713761803) (lf 7969759136447480545306) (lf 1155085)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 8412724203990356328502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958517) (lf 1130512369530224682) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 123154631229492) (lf 882806693846089776) (lf 1812127763)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 1116998269160849472) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7010438362724686807048) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1026932871938015239) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 125358016593996) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709555343520) (lf 1117019159479009382) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391803) (lf 6493929530858903093260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 6272631657866327261206) (lf 1409359877)) (node (lf 1351717) (lf 125351036878872) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1026932871938015284) (lf 5436416069) (lf 5436416069)) (node (lf 8523735147) (lf 1130494776270176282) (lf 8523735147) (lf 8523735147))) (node (node (lf 7527046280383705464964) (lf 475147) (lf 96767761055776) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 1008892084880834588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 918844280247222330) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 138002669437008) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029701) (lf 981884783653765174) (lf 972886383511928902) (lf 29138736029701)) (node (lf 9076653869361651925158) (lf 15435874356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 1026932871938097228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195157) (lf 7969714090555602108424) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 7114244107) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1130500272620437512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195205) (lf 93467883945996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 9328607256) (lf 882806692101259286) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 109956934729752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 125352782102580) (lf 114912455598217) (lf 114912455598217)) (node (lf 909421) (lf 138001058627616) (lf 909421) (lf 909421))) (node (node (lf 1433739) (lf 15301959780) (lf 7674737335355692335136) (lf 1433739)) (node (lf 11745452199) (lf 8043681221830785957916) (lf 11745452199) (lf 11745452199)) (node (lf 1071971074416656582) (lf 1117015860944044090) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1007709) (lf 13288513606) (lf 1007709) (lf 1007709))) (node (node (lf 100066162565254) (lf 7114014731) (lf 108864805060676) (lf 100066162565254)) (node (lf 11585104751532957843482) (lf 12885426234) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930377) (lf 1026940568519524438) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244321) (lf 882806691161735176) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 119855223881739) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 16644030584) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 1130494775330652172) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7674521155976508391444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205138888510980100) (lf 9329000472) (lf 114359276273686) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 1035947767908483096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 900819988146356278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1130517866685792292) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 94567328825388) (lf 828759099599880230) (lf 3288604689)) (node (lf 105564995944592) (lf 8412724189696705167388) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 918839884214009920) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018049) (lf 6051162634893771505672) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738724379) (lf 918844284475113544) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 126456722931776) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869901) (lf 9150612001129799385178) (lf 6241869901) (lf 6241869901)) (node (lf 3178801) (lf 7969885227341442498568) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 8456585227) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 9150449846254446313516) (lf 15369543813) (lf 15369543813)) (node (lf 991335) (lf 1130491477332590612) (lf 991335) (lf 991335)) (node (lf 3457381) (lf 7969714097152671875092) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 7305604289999667413014) (lf 1204359)) (node (lf 3422904355) (lf 15301640216) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 1026920777309929524) (lf 1646665) (lf 1646665)) (node (lf 893029) (lf 138001058545686) (lf 893029) (lf 893029))) (node (node (lf 81000833945388945089052676) (lf 1035913685531148316) (lf 7674737332057157451802) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 119857237147676) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114897932) (lf 9150611981338590085174) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147479) (lf 1130534359763107882) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 136347495333899) (lf 12349472816) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 11543593004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564237461) (lf 918844282260521032) (lf 14564237461) (lf 14564237461)) (node (lf 3195149) (lf 82472499068936) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 112159515033676) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557105825) (lf 13691240524) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 137999716098084) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 828747003226963980) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 90170020102166) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 119852807700504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4899512329) (lf 123151745466420) (lf 4899512329) (lf 4899512329)) (node (lf 8523735119) (lf 1130507970409906202) (lf 8523735119) (lf 8523735119))) (node (node (lf 385041) (lf 12886040640) (lf 891813892027105312) (lf 385041)) (node (lf 4228259887) (lf 8264961085922410414108) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1008918473160097850) (lf 5436465227) (lf 5436465227)) (node (lf 141303956054201) (lf 1130512370872401982) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771907383428) (lf 100064618856502) (lf 13557497930) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 12214288438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 9150566957436944203852) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7231862342004387381256) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 8456421387) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6644392003) (lf 15033253984) (lf 6644392003) (lf 6644392003)) (node (lf 129757741858980) (lf 1130512367248523272) (lf 129757741858980) (lf 129757741858980)) (node (lf 3227975) (lf 7453277316283856453644) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 109960491499544) (lf 1071957876451164182) (lf 73735)) (node (lf 127005338427555) (lf 981896874993221656) (lf 127005338427555) (lf 127005338427555)) (node (lf 7969930299079227113608) (lf 900819985864540214) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449747505) (lf 1130517866417356832) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695879) (lf 1138794) (lf 8781587015776552484896) (lf 1695879)) (node (lf 16040452263) (lf 8043699236229295472668) (lf 16040452263) (lf 16040452263)) (node (lf 6510223439) (lf 1117019159478976570) (lf 6510223439) (lf 6510223439)) (node (lf 2056429) (lf 13556949066) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346069) (lf 9060728890) (lf 7969930297422576746566) (lf 48929945346069)) (node (lf 12684992669) (lf 15033172026) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 125351439925334) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 972878683709308936) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802187414) (lf 1026943869671735392) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125907571876035) (lf 7084369473998944649260) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 138001058463756) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 6051225691885624573972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 9329164312) (lf 6051252716781923729434) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 123152416636952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416455883) (lf 8412634131997808754742) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 1130496976098770982) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 94566456066059) (lf 12349390886) (lf 10805715085)) (node (lf 3959873587) (lf 1026906484061798428) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1116998268757917760) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3187075) (lf 5903624711100845686792) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 981894679258415176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 112163608428616) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241755165) (lf 119855224012890) (lf 6241755165) (lf 6241755165)) (node (lf 3309873) (lf 114358336749576) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454623) (lf 85765396856856) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834058006599) (lf 8265042159511796252716) (lf 47834058006599) (lf 47834058006599)) (node (lf 991305) (lf 138001058529300) (lf 991305) (lf 991305)) (node (lf 3441003) (lf 7969732111551181389844) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7969786154746709934100) (lf 286725)) (node (lf 1008894837821505680) (lf 85770362912792) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217785703672605851654) (lf 981879282807259180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 1130517865612050452) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 221195) (lf 819740903148535836) (lf 7305649328194964455450) (lf 221195)) (node (lf 26941055131685) (lf 1117018059967332376) (lf 26941055131685) (lf 26941055131685)) (node (lf 981896882577490058) (lf 1035927976699150390) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 1130517866820010022) (lf 2056371) (lf 2056371))) (node (node (lf 14026940553) (lf 109955995041803) (lf 108862791794726) (lf 14026940553)) (node (lf 100067571941522) (lf 11543150636) (lf 100067571941522) (lf 100067571941522)) (node (lf 5839151171) (lf 1008911876761583680) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 7674512142180183867400) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 109958276907019) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 126457259802696) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401054597152) (lf 9150621011627589025888) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506485) (lf 6272559594774731063308) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3416479) (lf 828750302432985110) (lf 1597579)) (node (lf 15235063971) (lf 94561892663320) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1026926274868150324) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 1130517865746268182) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 11543863340) (lf 7231862355198526914592) (lf 112711552868493)) (node (lf 103915460010125) (lf 136349911810076) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 1116992771199942710) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798679) (lf 1130517867491098672) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 100059450884107) (lf 972881985465417790) (lf 14161207443)) (node (lf 101717107859607) (lf 12885426228) (lf 101717107859607) (lf 101717107859607)) (node (lf 14497120404) (lf 1008916274808094792) (lf 14497120404) (lf 14497120404)) (node (lf 3162383) (lf 6125039683181291503624) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 119856096297046) (lf 88521223397525) (lf 88521223397525)) (node (lf 7121298999747529801888) (lf 868438) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 675614719150833672) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 828750301761896460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 1138712) (lf 7969759134248457289750) (lf 10000343173)) (node (lf 125355869642914) (lf 105558888153112) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 1117012562409111604) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291535) (lf 1130522264061280282) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 1106006) (lf 7305766425083811184672) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 864776896133988380) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8456421434) (lf 7449731143) (lf 7449731143)) (node (lf 140754200232120) (lf 1130534361105285182) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 47832446984211) (lf 5771837451) (lf 15973417070) (lf 47832446984211)) (node (lf 16644513974) (lf 119858981978166) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769417) (lf 8486529206778466173004) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 6494019600652427411464) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 1035947770123173978) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 6913024039) (lf 16845438984) (lf 6913024039) (lf 6913024039)) (node (lf 3342667) (lf 114358605185036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 119855827861528) (lf 7969876227838769135638) (lf 1237127)) (node (lf 1035927981061849222) (lf 119852807929880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1035927976698921014) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 1130494776941264932) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 1138814) (lf 828759099465662500) (lf 1187857)) (node (lf 106114751783085) (lf 9150503880653881835548) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 7527172407557188288576) (lf 6510223433) (lf 6510223433)) (node (lf 140754267504828) (lf 16846028880) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 48930482233365) (lf 1026926277485690944) (lf 118761215164496) (lf 48930482233365)) (node (lf 69823350956087) (lf 1032250) (lf 69823350956087) (lf 69823350956087)) (node (lf 12765696388194831515674) (lf 136347898544214) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195179) (lf 7969849198544423469064) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 125353386295396) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 900814488306401324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 936825696159399948) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3506547) (lf 12349243412) (lf 548899)) (node (lf 1008911880453062800) (lf 475160) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127007486189767) (lf 9150593961442522431532) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261412394) (lf 1130488178931875862) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269899) (lf 900805696709787676) (lf 7305676349792728727578) (lf 1269899)) (node (lf 11068532859376786292772) (lf 10469408796) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 8412697182392592056374) (lf 44535388921869) (lf 44535388921869)) (node (lf 1126035161941164210) (lf 138001058709546) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1204243) (lf 119855827861556) (lf 7969786166841337839658) (lf 1204243)) (node (lf 1387172460461588500) (lf 109962706092076) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728707) (lf 1026926275271098432) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 6051207670890045292552) (lf 3547567) (lf 3547567))) (node (node (lf 981871590655615114) (lf 981896874993221643) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691421857) (lf 13690912844) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345441441) (lf 1117018059967381604) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424567) (lf 5903633720499123699724) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 109955995041816) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1008916274136809524) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307430383788) (lf 1130534358420930582) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552966797) (lf 12214919222) (lf 7010555469509138186272) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 864776894657495068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1035933474257109050) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 138001461477438) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 100064886964278) (lf 936856486981271620) (lf 1220629)) (node (lf 100617327796375) (lf 14630469684) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1117002666804592712) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293455) (lf 7231844327605877866504) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186389) (lf 125353654517846) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933327044768) (lf 125358956118106) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 1130493675550572552) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 7969732107153134878732) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 100064886702104) (lf 7305703369191469744150) (lf 11074117765)) (node (lf 125355869642884) (lf 1116998268757737496) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614601) (lf 1035953265466703924) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040706222) (lf 1130493677161185312) (lf 16040706222) (lf 16040706222))) (node (node (lf 1433745) (lf 15033171979) (lf 7305793446681575456800) (lf 1433745)) (node (lf 11879702695) (lf 9150449837458353291292) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 119853881704506) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 1130534361507938372) (lf 1007707) (lf 1007707))) (node (node (lf 819742003734659206) (lf 126452897726522) (lf 118760007204926) (lf 819742003734659206)) (node (lf 34638576050203) (lf 12214681654) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 1035940071595622476) (lf 15101272265) (lf 15101272265)) (node (lf 3522845) (lf 7969786148149640167432) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 15436071014) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 1130488178260787212) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 6493929535256949604372) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852274697) (lf 125353654517784) (lf 108861718052886) (lf 40133852274697)) (node (lf 58827026571307) (lf 136347495612440) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979639883) (lf 8043645207327418089526) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 1130507971080994852) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 94561892663307) (lf 12349374500) (lf 2214731785)) (node (lf 97318457409680) (lf 8265123215508996046876) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573325) (lf 9150485886046581620800) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884832141374) (lf 16846274670) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 119859653066816) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 137453651968154) (lf 9150593986731289870426) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440941) (lf 7969876220142187741192) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293657) (lf 126452293746699) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369609413) (lf 94566456180780) (lf 15369609413) (lf 15369609413)) (node (lf 843877) (lf 1130534357749841932) (lf 843877) (lf 843877)) (node (lf 3490145) (lf 7231844334202947633172) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 108861583835156) (lf 1204357)) (node (lf 2886000675) (lf 704536) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 1116987274044571692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742821) (lf 1130494776001740822) (lf 7315742821) (lf 7315742821))) (node (node (lf 42333143932933) (lf 981870490002604060) (lf 12349292570) (lf 42333143932933)) (node (lf 97318390292621) (lf 109961632350236) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 8486511180285328752694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 1130514568553513002) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 126452897726516) (lf 891813893100847152) (lf 3422740499)) (node (lf 65425170161687) (lf 123156845821996) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564352197) (lf 8043699260418551283784) (lf 14564352197) (lf 14564352197)) (node (lf 3227913) (lf 7305586267904576503816) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 1026932871938015243) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 126457528238156) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589619360) (lf 1117019159881777254) (lf 140752589619360) (lf 140752589619360)) (node (lf 3440955) (lf 7969669056758351577100) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 6493992586751244533782) (lf 2483101701)) (node (lf 55528894275619) (lf 918834384642424856) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120437257) (lf 1117004865827602484) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 1130496975293464602) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980976582794) (lf 1138746) (lf 8781442900588476366880) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1026906483658752028) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1008916274136809530) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 2056376) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182728842672787832836) (lf 1008906381418037302) (lf 13289062470) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 868404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419007622332438) (lf 1117004865827684428) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227925) (lf 87970057289736) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 136348502523990) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 14630764634) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 138001058430984) (lf 130307497681093) (lf 130307497681093)) (node (lf 3342661) (lf 828759097855049740) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 105562176487448) (lf 909828289865531414) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 1008916274136809496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 136347495776308) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976913) (lf 1130507970812559392) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695883) (lf 15436144742) (lf 108862389141536) (lf 1695883)) (node (lf 12819226795) (lf 8265042150715703230492) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1117018059967332410) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 16845946950) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 9329000506) (lf 7969930296323065118788) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 13422362682) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136354476007624) (lf 1026943867054456918) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277089) (lf 891813890416492552) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 119856096591962) (lf 10671579287) (lf 10671579287)) (node (lf 11953832472922519257092) (lf 900814488306352172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526567) (lf 1130496974353940492) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 7969669061156398088212) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143287027277830) (lf 136348502523928) (lf 118757322850326) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 119853881704472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 900819989488533558) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 972867687720615972) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 981879282806915083) (lf 855785095410728998) (lf 5436088337)) (node (lf 1466419) (lf 1008892085552283676) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 9150503900445091135552) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17248821441) (lf 6272523563778688778248) (lf 17248821441) (lf 17248821441))) (node (node (lf 50029859659795) (lf 109960223178824) (lf 50029859659795) (lf 50029859659795)) (node (lf 864796144030826654) (lf 12885770304) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869853) (lf 1035947768177016922) (lf 6241869853) (lf 6241869853)) (node (lf 3211569) (lf 108860778528776) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 136348502573176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412634141899923931268) (lf 864785694911365164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843849) (lf 1130494775867523092) (lf 843849) (lf 843849)) (node (lf 3309929) (lf 87970862596116) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7453178242589612261398) (lf 1335431)) (node (lf 6644129827) (lf 15435874328) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 1116992771199516724) (lf 44535120453701) (lf 44535120453701)) (node (lf 893005) (lf 1130507970141470742) (lf 893005) (lf 893005))) (node (node (lf 81000834017446539126980612) (lf 85771235967004) (lf 108861986488346) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 123155772080156) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 1026920779055136822) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 138001058758704) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 136348770959412) (lf 1071957878195994672) (lf 12013707411)) (node (lf 101717107957927) (lf 136350985551916) (lf 101717107957927) (lf 101717107957927)) (node (lf 14497235140) (lf 9150503904843137646664) (lf 14497235140) (lf 14497235140)) (node (lf 3244301) (lf 5903651732698609958920) (lf 3244301) (lf 3244301))) (node (node (lf 10477894764999764770828) (lf 1117004867103031372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288670369) (lf 14630469718) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 138002266234954) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 7305604284502109274124) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630618117) (lf 9060401163) (lf 7305658333195195957270) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 123151745237016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352521) (lf 125351037157428) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 1130511268944838682) (lf 8523735087) (lf 8523735087))) (node (node (lf 385035) (lf 13422878792) (lf 909828290536620064) (lf 385035)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1026932871938015290) (lf 5436465223) (lf 5436465223)) (node (lf 140754200477912) (lf 1130514569895690302) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1237015) (lf 105557411708939) (lf 972891881070067792) (lf 1237015)) (node (lf 136902151184567) (lf 105565330604086) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348761) (lf 981896877409255500) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 7305649318299359805448) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 1008926169741606923) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 136354475212896) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 1130514566271811592) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260743) (lf 7969786150348663422988) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 112159514787864) (lf 7305766419586253045782) (lf 188423)) (node (lf 127005875298467) (lf 1008918473160097816) (lf 127005875298467) (lf 127005875298467)) (node (lf 936859236700815496) (lf 918834384642457654) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 893009) (lf 972865488697360416) (lf 893009) (lf 893009))) (node (node (lf 1433759) (lf 16644104312) (lf 118757993938976) (lf 1433759)) (node (lf 16040583343) (lf 8265060165114212745244) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 126452293746746) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056381) (lf 16845979722) (lf 2056381) (lf 2056381))) (node (node (lf 18143619768329) (lf 8456192011) (lf 114362497499206) (lf 18143619768329)) (node (lf 105565801250972) (lf 15301640250) (lf 105565801250972) (lf 105565801250972)) (node (lf 12765696388745191374922) (lf 1117018059967332438) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3211559) (lf 12349145096) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 123152416636939) (lf 1318945) (lf 1318945)) (node (lf 13758931139) (lf 8043600165833586163756) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 1130507969470382092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 6125012668180596998164) (lf 3440987) (lf 3440987)))) (node (node (node (lf 109960357789828) (lf 10469212167) (lf 828750302701420570) (lf 109960357789828)) (node (lf 95669055742090) (lf 1117015860944044056) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410282221763) (lf 8486421108292781178934) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1130500274633703462) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 100064618266676) (lf 1071957877524906022) (lf 11879456909)) (node (lf 3959840803) (lf 9150611967044938924060) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 8265123235300205346880) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195139) (lf 6493920521460625080328) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 1008916276754251848) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 13422477384) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 8486529217773582450784) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 118756383326216) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893777) (lf 85767678558232) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630151028807) (lf 900814490588217388) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621361843396968520) (lf 1130507970007253012) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3457387) (lf 6494019607249497178132) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 855785094202769428) (lf 548869)) (node (lf 1008911880453079196) (lf 11543085080) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821732469624815622) (lf 1116987273641639980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 1130522263658627092) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 819740903416971292) (lf 7305658335394219212826) (lf 352267)) (node (lf 26941055131661) (lf 136347495776280) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 1116992771199778870) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 16845684774) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 112159514787892) (lf 118758396592166) (lf 11879587985)) (node (lf 1387172460461703204) (lf 100067101294636) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5839151123) (lf 9150593972437638709312) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 7969660047360073564168) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 109960223506504) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 13422641224) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944727638820388896) (lf 1117015860944126048) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522869) (lf 828743704692031500) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3441021) (lf 7010483406417541988374) (lf 1335443)) (node (lf 11476983971) (lf 981879282806915096) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1116998268757737524) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 972859991139221526) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 1105972) (lf 7969732118148251156512) (lf 95118293049477)) (node (lf 130303739076749) (lf 10470015004) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1116992771602710582) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 11812118576) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 100064886734902) (lf 12752191550) (lf 12013756563)) (node (lf 135802102669479) (lf 13422362676) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 9150593976835685220424) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211535) (lf 6493974564656153624584) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 123154362794070) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545776) (lf 16643981398) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 1130485978969063432) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 7305631306099873546252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 9060122648) (lf 93468555034646) (lf 11074084997)) (node (lf 1026915284114751620) (lf 981890277923356696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 119855223881780) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040902862) (lf 10335723546) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187979) (lf 1138774) (lf 7969849211738563002400) (lf 1187979)) (node (lf 7449468967) (lf 8043645193033766928412) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1008926169741606970) (lf 14027448523) (lf 14027448523)) (node (lf 2056315) (lf 1130512371275055172) (lf 2056315) (lf 2056315))) (node (node (lf 84022336846697872777953286) (lf 119852807700491) (lf 7674737351848366751806) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 123157516910646) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 1026932872340865100) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375389) (lf 7969759126551875895304) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 119853881704459) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 15301853284) (lf 14161600707) (lf 14161600707)) (node (lf 7449927751) (lf 1130534357481406472) (lf 7449927751) (lf 7449927751)) (node (lf 3375437) (lf 5682272796012252938260) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1368199) (lf 119852807421963) (lf 107762206408726) (lf 1368199)) (node (lf 1035927981531652230) (lf 123151745466392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829174317131) (lf 100062672142390) (lf 58829174317131) (lf 58829174317131)) (node (lf 1007735) (lf 1130496975964553252) (lf 1007735) (lf 1007735))) (node (node (lf 1140957193) (lf 94561490010123) (lf 7305703376888051138596) (lf 1140957193)) (node (lf 106114751766673) (lf 1008892084881113116) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 900825484362317888) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975227967) (lf 1130534362313244752) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48929945329673) (lf 105560230330379) (lf 130855843250256) (lf 48929945329673)) (node (lf 69823216705591) (lf 109964048269376) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 8412724223781565628506) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 104462731952136) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777233) (lf 125352782102539) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369576645) (lf 981879282807029804) (lf 15369576645) (lf 15369576645)) (node (lf 1108012517094375590) (lf 1130517865075179532) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375457) (lf 6493974571253223391252) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7969849205141493235732) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 12885426200) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 1026915280154820652) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288167125515646877738) (lf 720658412006014998) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 918820095219302428) (lf 7453250302382673575962) (lf 1400971)) (node (lf 11068532859376786292748) (lf 100066027552796) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 8486484158687564480566) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 1130507971483648042) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 119852807651339) (lf 12349423658) (lf 1543675923)) (node (lf 1499191) (lf 112161729380396) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1035933475868033088) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 6493929528659879837704) (lf 3383707) (lf 3383707))) (node (node (lf 981870491076804746) (lf 981896878281670732) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691389105) (lf 119860458373196) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 125352782151780) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522871) (lf 6051207673089068548108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3359103) (lf 7969714098252183502870) (lf 1089541)) (node (lf 15235113123) (lf 5771788312) (lf 15235113123) (lf 15235113123)) (node (lf 4899528713) (lf 109959619084340) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 1130491477735243802) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 12214255627) (lf 7674638256163890004000) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 918820090991247388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 105560230330426) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 138001998348358) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029715) (lf 981884780365135879) (lf 13154844740) (lf 29138736029715)) (node (lf 105015642742935) (lf 15033172020) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419557713788998) (lf 109959619362888) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326223) (lf 7305631303900850290696) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 126452897726550) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602263833815416992) (lf 126458467762266) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7305676342096147333132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 9060171800) (lf 7969786155846221561878) (lf 13221601413)) (node (lf 1368103) (lf 105561572507672) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 125351439925300) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407076245678) (lf 1130496975696117792) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 15033524320) (lf 7674728328156437577760) (lf 1695889)) (node (lf 12819243183) (lf 864776898818342940) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1117012562409111610) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 1130514570432561222) (lf 1007675) (lf 1007675))) (node (node (lf 86871553228934) (lf 126450682773515) (lf 7674737355146901635140) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 136351656640566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 1117004865827848268) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 96766150443016) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 1117012563684425818) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 16643981418) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 1130491476795719692) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 828744804740546580) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 126452897726488) (lf 7969903249436533407766) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 1008926169741606936) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 8486367065097252634678) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007667) (lf 1130512369127571492) (lf 1007667) (lf 1007667))) (node (node (lf 3288473609) (lf 900814492802809900) (lf 107763145932836) (lf 3288473609)) (node (lf 864788446912544912) (lf 8412697168098940895260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 900825487046672448) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902529086) (lf 5682227753418909384712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437539397651) (lf 105562176995392) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251522628260181950494) (lf 123158187999296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1126020317460381850) (lf 1008926171754922074) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457325) (lf 107761266884616) (lf 3457325) (lf 3457325))) (node (node (lf 87045020344130017658339344) (lf 136347495776267) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758931077) (lf 8043645201829859950636) (lf 13758931077) (lf 13758931077)) (node (lf 8121016421) (lf 1130485979774369812) (lf 8121016421) (lf 8121016421)) (node (lf 3514795) (lf 7305631310497920057364) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 118757188632596) (lf 1335429)) (node (lf 3422871587) (lf 14630469656) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177416278150) (lf 981884780365135924) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742797) (lf 1130496975025029142) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 1008892087766876188) (lf 7305793443383040573466) (lf 42334217805837)) (node (lf 130304007577771) (lf 112160655638556) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 9150593966940080570422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523817079) (lf 1130517867088445482) (lf 8523817079) (lf 8523817079))) (node (node (lf 82814444134824463330082835) (lf 126450682724363) (lf 936849889374634032) (lf 82814444134824463330082835)) (node (lf 11437512784544503578662) (lf 125355869110316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352149) (lf 8265060189303468556360) (lf 14564352149) (lf 14564352149)) (node (lf 3293449) (lf 7674521149379438624776) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1026932874555457612) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 13691076684) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589553824) (lf 136347898544234) (lf 140752589553824) (lf 140752589553824)) (node (lf 3473723) (lf 82472767504396) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 7231862349700968775702) (lf 4630585349)) (node (lf 55528894341157) (lf 1026920777309929496) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 112158642372660) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 1130500273828397082) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046286980775231620) (lf 12886007872) (lf 855785095008075808) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 1116978477548339228) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027648652) (lf 109959619084346) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303956299961) (lf 138004682702958) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312403) (lf 100064618692662) (lf 1071965575314260038) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 16643981364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 8265123241897275113548) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 6272631650169745866760) (lf 3162391) (lf 3162391))) (node (node (lf 720662262378037388) (lf 136348770959446) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1130507969201946632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 7010555458514021908492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 109960223064088) (lf 972878684648833046) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 1117002666804314136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013001) (lf 136347898544180) (lf 119311039013001) (lf 119311039013001)) (node (lf 909393) (lf 1130512368859136032) (lf 909393) (lf 909393))) (node (node (lf 1302663) (lf 15435874315) (lf 7969930276531855818784) (lf 1302663)) (node (lf 16040452267) (lf 900805694495195164) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 125352782102586) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711434936395595868) (lf 1130534361642156102) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143619768341) (lf 136348502523962) (lf 114362363281476) (lf 18143619768341)) (node (lf 12953559213) (lf 704570) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 1117015860944044118) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 909828288926007304) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1026943867054456839) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 1116987273641361452) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008828350631) (lf 792710508083281932) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539287) (lf 82473304375316) (lf 3539287) (lf 3539287)))) (node (node (node (lf 79174032212100) (lf 9060728856) (lf 8781623039076013375510) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 1117012562409111576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 8043699250522946633782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111830139851395718072385586) (lf 16845668388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 1026915282369413164) (lf 891813892429758502) (lf 5436219409)) (node (lf 3691421747) (lf 9150593952646429409308) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 981890277923536960) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303889002688) (lf 6493884492663606050824) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738740763) (lf 109960491614280) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 136352327729216) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510321741) (lf 1035947769519194202) (lf 6510321741) (lf 6510321741)) (node (lf 3244337) (lf 7969903241739952013320) (lf 3244337) (lf 3244337))) (node (node (lf 106113677910173) (lf 136347898544139) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 900814489246040108) (lf 1630279) (lf 1630279)) (node (lf 991333) (lf 1130496974890811412) (lf 991333) (lf 991333)) (node (lf 3359083) (lf 6272631656766815633428) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 7969687076654419230742) (lf 1597575)) (node (lf 11208532131) (lf 868376) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 109955995090996) (lf 48933166964805) (lf 48933166964805)) (node (lf 892973) (lf 1130511268676403222) (lf 892973) (lf 892973))) (node (node (lf 112709673787525) (lf 1116978478555529244) (lf 114359544709146) (lf 112709673787525)) (node (lf 97318390243469) (lf 125354795368476) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1035927976967716918) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800679) (lf 1130507971886301232) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 9060728884) (lf 7674737344151785357360) (lf 14161191059)) (node (lf 101717107957911) (lf 11543756844) (lf 101717107957911) (lf 101717107957911)) (node (lf 14497235092) (lf 918844283602698312) (lf 14497235092) (lf 14497235092)) (node (lf 3260685) (lf 6272586614173472079880) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875818004) (lf 112159246762060) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197695665) (lf 15033172054) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 2056309) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 7969687071156861091852) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 85771235328024) (lf 7969741119849947774998) (lf 2483200005)) (node (lf 125905692565667) (lf 7114014744) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 136347495612468) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 1130512368456482842) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253959) (lf 13422911560) (lf 972878685319921696) (lf 253959)) (node (lf 3154468903) (lf 9150404801462079504412) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1117004865827602490) (lf 7449747535) (lf 7449747535)) (node (lf 140754200477880) (lf 1130517868430622782) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 47830433718291) (lf 109955995090955) (lf 13960151120) (lf 47830433718291)) (node (lf 12886417590) (lf 109963377180726) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882121) (lf 8412724216084984234060) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408153) (lf 7969732104954111623176) (lf 3408153) (lf 3408153))) (node (node (lf 846764701413179532) (lf 1008926172627337306) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 15033417824) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 1130517864806744072) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293511) (lf 12349177868) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 9060401176) (lf 7969849206241004863510) (lf 319495)) (node (lf 127005875364007) (lf 1026932871938015256) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 100061329965110) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 892977) (lf 10738376736) (lf 892977) (lf 892977))) (node (node (lf 1695903) (lf 16644137080) (lf 130852622024736) (lf 1695903)) (node (lf 1450033) (lf 8412634117704157593628) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 136347495776314) (lf 5436448841) (lf 5436448841)) (node (lf 2105581) (lf 1130534361910591562) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233367) (lf 900825487650652224) (lf 118760544075846) (lf 48930482233367)) (node (lf 1564735) (lf 15435874362) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191374874) (lf 125352782102614) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3227943) (lf 1071957875511640072) (lf 3227943) (lf 3227943))) (node (node (lf 53328528793629) (lf 123153758814219) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311491) (lf 9150404810258172526636) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1130511268005314572) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 828747003763834900) (lf 3473755) (lf 3473755)))) (node (node (node (lf 109960827576454) (lf 10469212171) (lf 7305631313796454940698) (lf 109960827576454)) (node (lf 94569476931722) (lf 123153758814232) (lf 94569476931722) (lf 94569476931722)) (node (lf 8043708269824413548682) (lf 918834386655871030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 100064886702132) (lf 7305766428382346068006) (lf 14026940557)) (node (lf 3959840787) (lf 1035913683316555804) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229187940496) (lf 9150566950839874437184) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3219847) (lf 828743704423596040) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 1026930675263766600) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015575691422) (lf 119860189937736) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401323098192) (lf 1026943867457142880) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391797) (lf 130851011411976) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938193) (lf 1026906483658555416) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 8043699245025388494892) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084363) (lf 1130511268542185492) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539307) (lf 828755799856988180) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p33201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca406252ad818a1c9439486fb0e021c443dd9271a4e201ca955c0c5080a1ca440787baa553017c0308e80a54f083c140522f9cc248bc75a52a5842a094a91dc08b0da248ea951c1af04054a860138280a53f017c128922b041e3a2c94ec2d505014a6e92c8e50a5331b4426184c5252f3a8c8df8ea0a45302349145295a37e3b52949c739028d3a7608992828dff3bb474e86ff1d694a460378003028d4a3e04c82e30e364a3640f8774a4e7011403b526f8122131c07146ffa4aa093416c80670da20c84921837f04c2034406f81c10056083c10f848724de3aa402e8e991dba1bfc14282871ba13a7616c80671d3a087c9398eb4a5074a0c062528b901e1ce2944cb750c662de2943c739250b203c39452838e564a068d68146a4ff196c721527b839238aa938c0070809499e2648ee4a4cb02140438e34a42f03dc0778dbe9d3b0b64045926500ce3bb436e86db0db21a1434182ab24ce49c41bd837f07020c841979217075e038c92c927d025649ec7468e1b1d3a38e416181c9010a12e404586830d02017491380f701de3acc6da8043098e132405991ab09520f3a93dce9d24f639aa93ec08b035e488293dc2851d1949c673b92711d5149e60338076a4ef017401a80ed02ba01bc93ac0c5244b489438852719dda0b64045926524ce49c410981d303b2070406f8067050a49cc04586d10cb6386c759805d0dfe48ec758527386420982938c2d900ce09841908e8c8dff0b0c04384c30c0e09d43b286ff0e4e03140798e60a4df076471552678dba1b6c16c808b24ca0aac776926706420974934926f24d63a3290bc6dd0db2032c07d9216a4df2f24936c63717a149ae1378b650c7e2d7a934cb1b163e18fc58c526780560b6404592650da20dfc06f84870dba1b6c1558e991dba181c58d8e77050a3aa2932c2270501498e1c7926186420dda92fc30f0702495a8dad1b505c5497615c805f018a489c39483810e020ddc3af830f04a1496e1c0830f06ed49660d39248a4af0b8c8da8250a4ab1b7436d82af0566023c16a9250a4a70acc928c2210501493e40f8726a49b074c167839506f548e691c872ca4970dec0718381097207bc06292250e9d49263689247811a0632911d223032e022c6f6524586fe0b3c1d7521d8d0a19e40328067066e4872921c1d307220dea916c0f900ed13660eb920a87fb03cc916805f03de1d3c3a986fb0e021c943ad8715018a094c03a806f0b860ff426c80371dae3b9c8cb8ecca4831cec4008760a47f051c0378737103a1c4291ec48908e10936047824ca4771284241523984a248de3828762a46b010c03b523390661fe641287f8a4631d8c06287050e5948a63689228849b0b5413e4245848a005c126522f86460e441bb522d83821b440e181c51c9638b40469228817f030405f922b842a0942914c1210321489e17180c50ee6489640e8724a447064c0ca81971c1637b4910c04b015d487e76b91bf1dbd487606b80d906fd486e06580cd06fd486603382d91007087c130407d80c601f2385c70b1005485e1d7837aa42b01a41de8414a42700640158242a32b01248ca46eb8dd61c3e417870f1043208436b52118d064832907c10100ed48361f3851ca4171b448f0c08d03210de634086790bc50dde1bc80dd06ed1e3e06f837a8e1b1c343c7422ba3c21e42114c22904561a32904c5510d79481e2bc81e50b01481605184b6a40705cc0cf52018d2e1e028ffc81323fb20943bf51fb8a1647e61f1851ca3ef0b7c1c251f58d4a0ffc29751f38a16147a8f2c6d70b06479441151f18d5a1bcc19e86c0a3df088c01651ed8e1e1e9a8f5c6a30dd947a60f68386a3cf1e9c3c4c8310f11479641287e88f031b2437647098f020e1c38487aaa3c720bc8f0c8310ef9477e18482258dae08943c051dd8d1e1ad28edc1430631202e40586768fb31f644188746a3b3014412351d790621f628eac2010b31474e384878d06311f3e41887cea3a31d248e7c8170f014736354853d2397050c29851c98d0246228e3c2d304f5471631383ed095d1fae2a786f10d7913fe40a88170fd513d627a80cf09fd470e03191c1820601da8dfc091099a0f1424351bd823204ea8dcd1b91ef2109c7b951bb8de21b128dcc43d08563dc28dbc13b004e09228dac75b103a1dca3cec81d0f3946ce1ab86e4a363033c06f8204a35f01a4208407980c6040403c51ad90021cea8d5c0d501b600b2112c817104d088e11182250d1946a603484cd0821469e80b8fd70a5240528d2c6ab0d85468e08091a180c601da106c10100c6115403c4207841a032c103519f8aa61b128cec10723370e74178458f8b1e1b928ccc6f50dc9464e04883bf2325465e2648069088a0ef42095191899246428cac063020a114c03c5193893a131c23f5191889a13f28c7c6d7070a208c41287a8a31b18ac341918b86b61b928c4c3590dc9461e2b986cd08d6185c8c2c55d0dae1f648c1c8311041460616b827ca2ff1b5c3b78805105145f631586e4a2f71a2c33e81d503ae0cd28bcc5710abd45de4089175906220ba8b9c68f0d36150c35a51718252062a8b7c6870cfa179c2f082db04c145b6347869d0d6945ae286850f005933ee2b88cf98d9a140c2ae4ce98c3a15dc2494ce799ce14ec29f8ce899cf339c2a28cf899db33ec683853919d945a626f84e51a81) (ReplayFast.packedGroup 6 0xb3c987524f801e031492786fca4a31cb413987698fca1da2734ce691d16023c9285373a6e6392a149c221052505460328150a6eb038427e5373869a3a6a9b3c1cb010a4d9a9b5c06502324daa9b8c24926df0884157536d80ca4dae0e8814e8f831e943e0429581160a5413e536985a219329b3c36b02f61e8c3f28744a6cb4acc06253639d160d3474f5361811e4cea99ed33d07110a4e047829304fd4bce02892f2a6bf016c073935e9bf705646fd535f813201c496e871ca6bb044c0a3535b8ae2140c2af535983ae0b3c1bd535781ba4d2a9aac08704e54d4e905811b037d4d461b18384a69f0f9c2dc534d89523b92945c8330f2720943c94dc980b603b40e281ef028e4a2c3a9418d8dba0234368818d2416046c0df8093245237246f781631c214d2e06582f0a693018c022920ea383018c02291c0a68f041c178534580d213241de8410a6871da4390c7e50e414d0607e829f05d14ade04580fd053e4ada99fd24d1c6d4cf640a87aaa677089c1698280a6731da400787e50e054cde1668260a66b1b5c409882510454cce1f685bea66310a4912c0c5244a01c2997c015008606fc0c7532982ba398298fd31f1c2205a46d3531f82c2057c6d552738196035c93951ff80ca04640a84da385a248025bad2291c552366166880289ff13fc2c047db871e0dda3c8c1d3249a136492c8027002a4954121477f90661bb641287da8d6b47fc5b086b516ea2f441b181dd070e4c7c3d446b5a3fe1ad43768e3b072238e2376c6b50f2247fc0ee86d117622f4446c88db0d8e073c0c8818d002a046c10081fd143e2eec03b85710dda16040b0815b1b451bb63f487ed104a1fbc3ed883922f219ac37646b58f2204f48ff81dd16c21b445d88bd111b61a1433c835f06ce2d3419a833d073a287c5e78b350d1e1a5c3bf81cf031a08045dd85710a92160427f86b4902b205c40a477f96c20be45e886970d1e1b7436386db1c6e4ca435a8813104a1dfc3c9830706aa08cc142826b05562c6a994ca1f0f2247fc46c86830a6e152c0b08b871b5214741f4920ea64b1cb40624791966a1e44990d2291c911e465b082f90d261e449968309025a0c1c11991ff0dba1b6c3418e0d039e49646e5851f26420e7470c82b305162c6a990c53716c21b445d88bd10d8e2dd41b1932917494c1692692548f234cb45e88b6105f21b1c3be88310f220d441b18b75260e2d343c387b110361a4c8ff88db0da21a0c19e8bcf143e1a5c35a85370a92152c5dd8b870a3e14740fd820107d206348de8e0ca3ff2d845e886dd0db24c141af836306ce2dd45a683ab07520cf45e78b35143e1a3c34b82f91cc247fc99083090f0e1ec440d86b50a6e152c5c392110bee2f0a990ca1f11b21b74341812d0262058c5518523037206fc027922901fa01dc6d351ff867a2f3c3478a1f166a4c848ff9324a65b386c995d2291c714ca635085030a621bb4993c7d50fde20e2982cb6117a21b1c5d286a10dda20cc412879326094c7e4128793263d4c96349815706114c8e34982f906114c8619e8bcf143e1a5c0af86b4a63f2d843639304a63b121c75e531b871e38e28f6d1ed0f214c6613c8767101e1d7c98bd2a5262b170c32353138d421bb2988c2f9060d4c36046930ca61f075c1bf530d84fe09f401380dd24154c2e0e79258a45307549145309811a1b4408d81ab031d4c1e17d836706a149f607d927c9b9305740ac8df324b23722982c35105f22cd2900c4cb0c9920be418882f24014c0e71a86071c814c06270846b1db14bfe0bb8e48a36b46d475a52fd8996038a97dc2b7057239ea97cc3b7001d4b8e971837e86470764191837ea36b46d496b92f905ba037c1bf83211d0d4be696b92f785ba193297ac11b09b14bce10f8242a443032c0689220a5e34bc49798dc9032a3732979c19b032e37c2978cdf31c5e06646e752c78d264b1a8dad1b525ae0b7434192f1008a012429152f180c601dc067864ca36b4b5c16e91b525c7037c32651b5a5ae0b7492192c9236a0ae402f837b0702228c91384b90c9946d696b82dd24860ae412681c1017249b41bf837b061e0e048da80bea5a739640e28e22a58f0be49695281a58e38340e18e10a4db070472781c3038a38d49148e168c8b4a0402f872b0ec2031432282589ba34b8c6e88dd4a4bb1b4474a91bf1d251c0602f82bd018a1ca4380875f042a4a9492e85c324d649b2977c08f05aa09f41408283041e4972976c0c525d74a1491552e9901e1d7a973ce171bee36c4972c159028d4b8e14582871ccd4b860ec832325b54b7e3a992dd901e1c5296dc06502a54b663688dbd237e36ea962c05f25894b5e32c8eeca5ab3a0c8df8e80a5a70c1c1158350a5a320c43c852cf8b16082a90bc0ef01d6485c91d8da0a59b037c1bf52cb8da202448df84831bc2128476852c981e603bc6d552c7838a07247174dd1850a374203cc04500f14b16019806ea5871a1433c81d324860cdc1bf52c19d061744767471b903e1c6a95fc30f24554af63688e331c8217448df8e3ea30719dc36b9183100d1c3e38786eca57718dc3188d7aa57303fc95bc04d015d4a16942875ea56b031404d92b38e4a207438c52b199ba18cc66c52718dba010c02281bca477131c91d47078986131476747058f820314383872e8df71d6c3b186fb0e0a1c443df9270a55f)) (q (ReplayFast.packedGroup 6 0x121c76a83b1077e202218ac6d11a010c461a686d119a21e7c0a2800126c249940e0805b0d8e031439387290e56207c40788010e861eec3d0836f061e335c40181d1062a044c0bd85750622140c6624803a6c21b7436d88031c9a0aac1428bec862b000470f8e2286230c54188918299af037c06886d10d021b6c3488d9d19ae200c241848707be16fa944ce491d320d345b04eb7a37e3b72688c00126c23a3c0a2926501be034402d86d1006a084c00782750762181c98e479f8002037c06e864d0dfe1e7c1c186591d891e7e00080df01ba193437f86d90dba07741d5928926c231640a286db265234447258e9b1cf20aac10f800126c205149b98e4b0382037406b805b04c23adc187832506d638b43cf815d0226203c9494d11828a00049b092650382016c6885329828a00049b092650382016c7628d11a44e18d431d8d10a513037c06e864d05c24ca49448ec4a6530b845a982e101be0374326814500024d849449372a53305746e4529582ba4d72383c7071dae130476f52318e4a031273cc383069a2f8a62cc40705763a3a000c0df01ba193400047b7a4ca38d410a8720800300040ec87b70fb71f6c16382c91cfd1f6e74482c51d891ede77687db000207640a286d11d0e3b0c72487b71d320d3462c8ddb898634062628c91a52a3b7262cc7b71d3208540a28e49010a070406f80d100b61b4406287270e52207c40787650f7609e43038edd237e121c76a83b1077e1744404d3291d951ede0a28e49010a070406f80dd01ae034402d86d1050200ac1078221090e39dc76e803509861c8406285c30ba21c9476a881d0e221eda3edc00103a21cde0768e60800300047154721a462094a000c6850cf204f4743873700020d7c19d880906261f6c09e835f028a076c75a8ea9073a07d43908c5890133a1c39b8001062604f4342867906be0cec3ed805b01de49dc7768085058a202474c834d167520260e080df01ba0344368828104fa00ac1418487244e130c76e47db828a39223b0c6071d1d000606e813d00021d8239bc0dd027a000439b87608f6f104c20d80728ef7209440486768ec33b0c9618e608e6f3a1c09e86850cf20d7c189833b0e6d1c8604282c501ba034402d834d02e63a64140827d052a083c1418deb04a2039c01880990e421d8a39bcb510e2b0d8c59d4639842a0d3426bc28304e50ff62c5844b09f909563688c9106c20d9466841f58da231b468083671955000673c92991d0e0574076805b04aa07d43a98755101e200438a875f0e561de4037815d1d5200c40028001005e03b40e080df01ba016c15c84d7018a094c0c986390c9a0ff226bc1c101be032c06e80d105720b8c0628253050618e4057864d1bd907d60e080ed02ba07bc0c981f50ec209540a280cb01a2016c7248085032e1cdc3bb877b101e1f947548deb1cee1c5439682b9009a02c40378075018a00dc26b934d1d951d8612a815d01da05140e080dd01a239ac38a880f0ea61ddc0f787371c6e0ae41718283050a09f471a4737832606540cb8ea91bd6382415c82e30506488212ac255061e1f6c75a4255828a070473487371c6e38e41c782548e6f0704734815d01da016c042811326ba372439b873b0326065c40e880104aa1c4439587611cd61edc1c78dda9cd7016c01a806e9bb7376c95b8e6aa6130d341b5527781be03743264e79870249dc73c529983ba04f40a281daa4ef0514187837703ba04f40ed4e7987023a1c12ac1450382032c06e8e6904aa0bc471b4255838239a412a815d01da016c9ae8737103a1c449ab8dd9006201ba734c15d01da0ae46f94dcf8b8619425bace9b052639e23dbc1c101be03747348215057e031412c92990b861944755425580b605740e087b726ba1cdc40e87110e7620043b0815d01da070406f80dd00b637cc03782b9057e0b1c00280351cd2095414a85c30ca23a6a3dbc15d01da05140e080dd1be60ae415f8e37052a38d20a2cdcf028a3a1a203c2c1056e3a7a0a2d361028a2dd40e781d70382032c06e80d100b61b447618e611d3203b40ae80870582101c06287250e52207440787190e9e1ce49bd814707020e0c0868003021e3aa40c78e0905d2064c9848283013237aa203c0df01ba1b449c28edd237e3b5426282698c9a3bb20a2cb751b9e073c0eb81c101be037406b80d100b61b441878e871d8639849b080ed02ba3a6404382c1100639dc01a821324ee01bc388881d0f6e1be49c28edd237e121c76a802b07620efc134800f1d96170c0a28423080d4e1606f80dd0982130c76a8eed2707177432853818c0e3b729bec0310066374c9848df4a6f30b2474d480381ba035c4014e1f81be037406b80d100b61b448df84871c4200ac1d883bf04d2387c2e1932988461012948c5c304c548fe1c082f09b9f48a471581cf00d6373c91f80ed2592394291fd37d039e07049bc82c5265237ce02d873d0fca1d8c1288009000a48fa6e7d37d039e070406e80d100b64de41628dcf1cc2057439e87e50ec648ac12892a71d311cf602d87170e7a4a426e7d379058a4df40e781c101ba016c07680e71b9e4c2414a8df31c9e0564087922b2482051a942d28504ad32463688c9106c631829bdc1c101a2016c368815d028e07bc086937aa6fb4df45ba537f87020a0c174537d86264de29bdc193031d4de60eb8ec2a6ef) (ReplayFast.packedGroup 6 0x1c9c40f87430eca1f0c93b8ed5237e3bb47158d11022605ea688cedd100715d41a686c70c0e156c2378ce104ee09e42398d9f0dce200a680cd0105820b0c75d93831d8934069b08e8f1d264e0c94448d9a512344226bc1931cae06540cb8e011bc24adc91084d71cdd1e7e0b7814500024d8493281c100b63a6466288d903b6340477682c3018a1c94394881d101e1d3c39c879f1c56399c730479f828a00049b0926502de33140e0805b1d3223646808eed05860314393881f0eca1b440c981730f3e3b52680c311000205140ed926302de037c06e93831d5d2366000816f198a4d8474c814524ca070402d86d103b23b0c1a682c1018a2364393881f0e861d9493b817b001209e476a8eed19af46fc9c04cc58da23b549c28eb691b3064c000936102de3a640ec8ec305820d340a292650382016c36880c50e4e207c3b292771daa3bb43cfce61237e06540cb8edd1c1237ac3039221050609da274c6d1243d05be0a2800126c249940e0805b24ee34040b78e4b1c6a387c16180c482df1b44274816f0f3e333466892770c663bb23cfcd0124ee0514000936124ca070402d88d90f3e13a466b479f89d205c43cf44e989d233120b7c16f1a0249dc0a2800126c249940e0805b19ae236646c80c49a233a3c1618ec491b300049b088d91dd9335e394880f0e721c9440e874f19ae0c4400081450382016c0ed92631ca63444733c15d03de496c9ae4d119c56335e27481d91d8505be274816f0f3e33160ee8cc491b30b0c74c479f8f3e0c4440480008f3f064c2748d0124ee0c440a2800126c249940e0805b1d1e3b1472a82c3032a065c0628dfd1bba1c9c95b9221103e39b414186fd0eca3442274cd0124ee0c440a2800126c249940e080dd01ae016c1af9289018a1c9c40f87430eca387c27481d11bbe1e7c66b817b1d320024088811304e637bc14188d924fa384c1448dca99af00049b08cd69bbf499466b8181022638aa66bc34d1d311e7e0c9814500024d849328d010382016c93b9289018a387c27481d10f3e1c9c40f87650e860c440b98e9919ae377c9a68ec90506399a764c0df0196034436886db015e02d400c804f090e12ba6efd2b72699335e06b80dd01960704000814526c249941888d0124ee4a2402d80c51c3e13a40e88e9926e61e7c393881f0eca0d7c06f80d10da21b6c46c8cd727124e2c73382832442377c9c384b29ccf0514000936124ca09cc1098e7699af1b7406b80dd00020c4493b835f028a4d849328d010382016c94480c51c3e13a40e888d90db6024c15880cb1d324dcc3cf8cd7085a10a4770851b1d91335e0a2800126c2499468081c100b649dc94480c50e5620043d08729101e1eec18880cb01ba035c9bc85c319ad2366342867911b2467419a4e1f9a0249dc000814501be037406b80d10da24ca42438e1f077e38f2274c00126c23a64274814500024d849328d010382016c93b9289018a1c9c40f87650e860c4406580dd069a05ec004827305060bb26ffc489090513a60a2800126c2499468081c100b649dc94480c50e4e207c3b287430622032c06e80d701a2064c9c684e925e239341a693730302002408882731bfe0a0c02780ae9c9b393c0ca8df689d34e340c9879f028a00049b092651a02070402d92772512031439588010f421c9c40f87650e860c4406580d109d20d3494981811c9a002c004938904e60a0c057937b0852379a274c1930f3e0514000936124ca34040e0805b24ee4a240628725103a1f3438883110196034474b8e4f0852065c6ea92b7009602c47338489006a13a40f28070a71f122427444d78426135a726c1971c9e3934109828904e54e360a2817303260d7c0ed8e61032a065c7048119271204ea9c5c0cb01a202c46f5538980024d8493b92891a020c440a292650382032c06e80d700a6012c6ea93731bbd4e1e1df8486a52700049b092890382032c06e80d7043e4e223cfd29324ee1e7c994814500024d849328d010382016c94480c50e4e207c3b2834d271609cc1419386a71749dc3cf9329069a0514000936124ca34040e0805b2512031439588010f420c4406580dd01ae083c9b0928927130984187923f06d54e1e188937f81960374176537b828a00049b092651a02070402d92772512031439588010f421ca440787bb0622032c06e80d7080a170c9bcc26705d20c3c1c0836aa6e7016c062872b10021e84394880f0f761c9c40f876508460ecc20285c304c6099c107830f04e64dfc1b5534d9c5638246f58113033205ea994c00126c2051498ec6b52606392a956c60708ed4a4e0009291a6c23a62944c2c126f11e7e6809277028a00049b092650382037c06e80d701a2016c36884650906121c24e879f1d363a441648e1f01891e7e015879e9c3f1ca440787bb076200ac02d8423252210123cfc14500024d849328d010382016c16080c50e52203c3dd80dd01ae4a443cf4d9d861e0982680d277098a3bb266bc05b080a0edc3cf4cc59d86074c7304809a4c63ad2188c3111d51200e10e821b0c4a460a237c2c1069a002c006818108de09e2188c0df01ba19341884605885e180602d92ac862b130c18a43119dda016c0a280010dfe4d8462c8ec324ca07049448e990c02181c3028315018a1ca440787bb10060c447244803862a18fc3cfc0df01a2016c3688edd237e))) (q (q (ReplayFast.packedGroup 6 0x1be42e1826304ce083c18782790c7e0dba1b6c2cd0586024436883b1001a121c13c80cf0c660db2396ceed05863b54000805b0d0219e474385eb042a174412c894d061e0c4c0a98e2a8c0305d477686d102e246fc76a84c50122021474c933b1d0e0b1c2e88ec50e5a3b0c0e586009d8b3a640b880ef1d8a0b2c75446019d961b448df86011da93b2e36891bf1daa108c2148ecb23263b920b8c1751dda3b740b880ed01de039c7308ea91bd6493476182951d32181c1a6922324730b348ce8eb4a447338477686370d0219e42f18cd89a033a1c77686810cf23b542f585d119b10a56165829482e305d47768edd098605c4761872d1d32181c6808e1f9d0e202437f4d0182ea3bb43968e99010a05b44018ea90e024bfc5b0480380020b3c70f837a8e5b0214000805b011e4cec16a824d1d0e0a041bf837b05060b1c107830f070209443b1875b0fca20743968773018a0b8c0e18ea9249a39820b8c1751dda130c042805b03960b240628727103e1d0c3b287c302e24d8474c8607069a200c13c800902f505c60ba8eed098602140e5805b05920314393881f0eca3a1c0b88e990c0e0d3410a827882e305d477684c3010a072c02d82c9018a05c432c8ea888d3180c8c14171811e1c9c40f86fd0e4a207438c808500b60b2c14a827d050237ac141820f0062340404c846902e2003a6ffc2871bfd48869c784849bff37fc6804e7181221b44738521f81fa12da738c4c7021639c4243436da6c24a2491f836c9d8b024400080e501de039c0788e990502007407184c71d4a0a546f34d01806202723b3c0ed01de340472c4177819e0bc20bac08500b61b440bb8175012246fc2678737090e3b5474c83bf1d9600dc2118ec51dca48ec6f580e7198a0ad416882db1d523a1c143821504e601cc96e87669d8b021402d80f1097a193415a82dd1d86072c05d417582ee021402d8edd02ea132c76282b505a20b6c16e82d71d523a1c7618e9901de08540e5921f08da4c6290fc4cb1d93016c7334ec5a40205d275bc0ef098218120bacedd010a016c77280f1097605d407082b505b60b7416b8e871d863a6410a81cb1ccd05d60ba864c864712ec02d83b706451be602d8323885210120bacedd1dca03542688ed5076e10a47628ec302ea3a6437c832324f539de9158eb10df51be6000837f08523b741db84bb00b61be475b4e1f871e3ad237cc30f1dba12ec078808500b61eec3de880f10021ca439d80c5056e0afc7548e87249a0cbc73092951c5505d6000837f061e3b94078808500b64cec1408e87041e088473b803500e61c4440e86f9001e05d40b88e1e9d8b134476a8429076e035425d80f1010a016c0e58eaf1d320b040628729101e1eec75bc4051d63170c3244eaf80b64cec1408e8704420b140a28e769cf303bc0738dd8817702ec0624e67a62a1c82680d24d1d4505e60478281003a05e23cfc2871cf105e636e86db011e09f414080e304421e7a0bbc17702e605e47338eaf05ba34047614eaf9c5600046808ec306fe0dec1878381253239849218eb49ce3007c0714e6f850a46d2733c17902ee340476182dd06470c8c75a4e1f9dca021425d8e1f1d320afc9764e1f9dca12ec232808502da1b7436d92ef1d520a549268deb096606ec2468a969a0302141a68e99011e4cec16b873705023a1c76e820f04420b1473b80351a0234469008ee49a03016c07884bb0e4203142e187270ca2207c26886fd25f23b52662c4cf0c9928fe91c80c48f3f03fc1594737811e0b5c140802b0da2133c243416f80b63a5476c808f26760b5c078816e89af0ad432643fd89960c4616b864c82df0a042148e8304420b147388145818a00d405dc72925ba01ca000c0dd01be05140b780e701e200046e68e4324761934994400182de039c07880df01764b2c76e80bb0622037406f80010c9a3bb49b08e9903a63b0c1a681d11c56181c76a83fd1dd2058451f43fd82de03c477280df01960ff205dc16f01e2039c07781c11dba02ec75441c19bd648ec77240bb80024d840b780e706223a640e98ec3069a0744715811324ee02ec0a2926501ba0edc7768deb0c0e070473b92b703ee4d02188c73702dd070602d803504264ce413c416f8002051406f80dd0da205bc0e08e3f237e4e0c99441c182de0514000936124ca070406f80dd00b61e7c18881d103a6340466280c50e4e207c3a187650f8634449c186d11a2246fc74c8cd709ae044c0c0834d1d85335e7168cd71d8934467108e931d76335e089834d0301135e70e8e2308de4ab2188c00126c2135c93b80dd01be05bc6808eed05860c449318e8c89af49dc000831102de33143cf814526c249940e0805b018a135c93181d91dda344466b8e530da246fc0a2800126c249940e0805b018a1c9c40f87c30e4a2074388879f1c36057470f92ad1d61387e06f80d700b60ec40038411083601c2688c16f1d5d335e00093611d19135e393881f0f861d943a1926503821b4426b817f02fa002c74c834d1d763b148df92ad1d79135e0e080cb01a21b440c98e991a22135c75d8e55237e06540cb8ebd1bfa3774303804b08ea122405844d78da20d3426b8cd7199934467318ec524460d341418181001209ca397c72f01891e7e0b7814500024d8493281c101be037402d86d10f3e07440e98ec31a023a64662834d018a) (ReplayFast.packedGroup 6 0xdb60b880851dda3a641b6872d1db909e613c83b09ca7388494a8e569013021402d8e8d05860314394880f0e72386c9ae815d1ca51cb61db92ac8df31cb474c448b891620241d8448b9dbe3b0c1d893611d5e2364042805b018a1be40b886d109163a641a68cd1999a18cc66846f98762000437c81cb03923ab470e46f99d860ec49b08eaf11b2021402d80c50e5620043d08729101e1eec393881f0eca1d0c06782cd00ce05c4948834d0302002c00486f904e6170c14193789d5b3ab40338325266e009c0aa4eaf89a23b7c7578ed49dbf072c7614eaf899e0ec49b0808500b63abc0628ec31d9b0b0474c4eaf87620b34726ceb110071ca440787bb0e4e207c3a183230df24a0475e44d3897a134a1d8c8030761376e00082cf06f60e3c9268e5299af4a1406243b187623b0a3b0c6d1011e1d844e44ccb9dda39fc5bac6d10d0219e41fb8e4c87630ec43688b751bb63bb25bac4b926d10ec674383b119964da43ed81710da2335c1fb91bf16ea3abc763c34d27023332757c069000237867728e990216120a6bbc5e308312dd60e5808500b60314393881f0f861d943a181710da23b9c5ba84e902160d3410a846f08e225240bf82730912025c0c98283016a37b266bc1710da21a0433c85eb1aea3b52665c3b119ae1f6c66592671da9332e340867907ee17ac74381cb010a016c0628729101e1d7c07080d502e21b4477685d1199635dc1a683671d324a9c12c4cd787621ee62658ee48c731ee440f87c28907023c16580e28803024424143b18802134c1d88ec289a71b4425d8c908763134c20093690fb63b5436891bf010a072c02d80c50e4e207c3e181710c720ec46f08eaf039602140b88727103e1d0c1a68181021a01a4000814f19ad0ec620d80690762104231cc6d1237e1c9c40f87c302e2021431c8ec71d5e3bb2763c6d1237e3786393881f0f8605c40428de09bbf016c0628725103a1c4403980050e41134e76184b9080205c4042805b0da2072c26987db018a1c9c40f87c31daa46fc2458ddf1bc23abe9568edc9bc33b7474c8471052a12346f54ddf8802016c0b884d3097202140e587db018a3b547438ddf08361ca4407875f01b60ec400684150b86094a245c727103e1d943a181cb010a13a45ba846f0915377e36891bf0e4e207c3e186390916072c25c80e101aa05c40428dde89171c9c40f87c30e86072c25c80cf01aa05c404284e916ea11c41a68489091612340bf8ecd1bda064c02780b09bbf3abc76e92ad1d3118e6392881d0e22016c003807289a7072c25c80e101aa021426784d11d9e3a0416280c50e4a1c9c40e881f0e321d0c3b287c309a611c4003846f1d260a5413e8de105060272269c2c5019e03540428489091612347638de1052a013c7498639016510060b886d10d0219e41fb84d326d217ac2008e7f1aeb35d4776440189a64da43ed84bd02e202140b6800100b61b440e580c50e4e207c3a18401020e3b7c0488487003e00a407182cb029e377a76fc729101e1eec393881f0f860fdc25e8171010a3b7c37c92212582174423892ad091a4a4e73d82951ba54886394880f0f7612f476f86f90b963a2276fc3b71db9100602d84bd08520fdc9b48729101e1eec76f8727103e1f0c3a18725103a1c440e586790d0217ac0b886d11dda1004048848707624aec37c440189aa1b642cb8429097a0fdc0b8808508021be4960863108ed10060b8808500b61b44003800b076e1004038817d1cb207946b44edf87ee100c20483b1076e48bc9608ede89a7134c7614e4d8bd635d62e887cd9aee18cc6ba44d3885212f41fb84d5010a000402d81cb25261f6c26980c50e4a1c9c40e881f0f9a1d0c9768e4d01b60354368814f259600a42be92209c9b036c0b880011c994bb604281cb00b60314393881f0e86038406a817102da3abc6ef5293839612f4042805b252603141628e86a597033c06d86850cf2054c105839d06654a4e26780e1097a1c9c394881f101e1d0c3dd92811d621be2726c14f0396038406a8085004e043408c8281030205f41a68e4ca503072c0b8808500160edc0c0834d02dd496e97b8eec9cab05b40e192811caa48fe197837e9d9703f4765522f8da2488e0488486a43b4874071521f9cb24a6471142c7857a0b1c73e4ecb80ce0b340714ec59bce0a5474b4d9b9d360a546f6421b8e861d943e1821a9b3302443688487077e007c24186db059a39c490f80e288e70b6c9c14279859a193213bc05b0b861c8210ec0cf01c20bb210dc34d0582072c04286c70ab61564237860708e609e44aa827719c2122431280090426087410d82830dce05ec0c98097230636646cd804d016d387e16d864c86df016c1b74b758e52203c3af8e9b011e4cec744835f0fb6000402d8b75059608441408251003a009c1878313029a38b2300c2bb058a39f20bac05b1d023a4c04782d70502083c129416f9d2a0ff40b741718da205d40b891bf1daa18040e0836d1d861cb493d81c3245d1cb67768e1f05861314042805b042a0dbe2e8872086db070404281cb069a0db20e0c0e701e207021b6ceed05861b448df8ed5098a024402d80c50e4a207438c836d1d52196c772923b098e37fc6f5436d8da246fc7768ed5098a0b0c02d80c50e52203c3dd875f0e5a019c39588010f421c9c40f876500020b347388ee506da)) (q (ReplayFast.packedGroup 6 0x5d400193610cb23a6a088c1451dbe021402d817504d2000c9b08c59018a1c9c40f87650e860b6c0b781111d7e132c32884730b86181475d411185b605140b880850da20d344a4818102fe0024088819304e60a0c1438285240238146f38e731c3e014406780ae82df0b6c9b08e970996194423985c30c0a3a4a001c277028a3b7c042805b02de1f6c0628725103a1c440018ebf1d7639540348379232e3ae401b847080073a1c13b8edf010a016c0b787db02ea05c43688403011e09441fe80d901c2170c95d8175010a016c0628725103a1c442748ed7000611c6039841b082d100e13b816f1d5d0ff604780c50e4a20743b98cd70e420c3c107825504fe0a0c1714251811e09440ba42779d0e05bc33c868107ee17ac0b886d11ae90946140825104f905be0a28edf04d202140b786f904ee101c1fe8471080639fa238c08500b60314393881f0eca1d0c0a286f902ea05c4368834d129206040bf8009032609cc1418287050a3b2426b43fd828a3b7c042826904ee101c0b786f908063a1213bc1451dbe05bc37c827706223a3a13bccd1028a3b7c0b786f902ea0aec188925d1cf612f420d808500b60314393881f0f86051437c81710c9a191c066827709f2003491e416f82de0ff4134840702ea05c4042805b0da20314393881f0e861d942388e7f069a25240c0817f0012064c1398283050e0a1426bcdd325723992238c729101e1d7c265805b262d0ff60a281710da20ec475f416f82e2021402d86d119a2132c1fe84d71d1e072c06284bd0e4e106c211881f1d221d0c3e19193250219340b780cd08e2122427c4cd182ea05147428e971d7e0b1404782d7050209f40e58251841e0a0c1284b7589922dd42458e8a96eb0b540bc44d38dfe39f45ba8eaa828b134c0a249d58da24a5a245c6071761000e042805b018a1c9c40f87c30e8605c4017800700060014018847102fa09446f6848903260a0c05b4145828a37240ba4251810a016c0628729101e1d7c0b8922704a20c3c12a417584d23aa20a2c14502ea122c97b48039d42134497b4175828a05d470f848b89a23b520bacedf028a122c0ba8085100639fc18882b908063a3a401c08500b6051424582bb018a1c9c40f87c30e861c9440e871102ea05c4368864710060d3466881810016002426f827708e24b52401c14502ea193416b8441097905d6042805b01c2134476f8e811d760b140628729101e1d7c7588e8100b64a940ba448b84d2021474f8ea10396134418884731d1639f43008403842a3b220a2c2691b32051497b81451c3e3b7c0a2842904d20214000805b0916101c06287250e4e1ca440e881f101e1c443a187bb0ebe33441a68e7f1bbe48ac03980750b860c3c0038651080603640a181531c39122e134848b1006180415c8e7e90070514214808500b6031425e873705ae373c40144bd810a39ec98a8dde891709a474f8e8b0e6e0b5c4ea414582e209a40a2936109161bfc25e8dc98cb63bb2668c171010a016c0c0800300e512f6368936319a23aaa245c14501c200042458edf247e49ea245c14501c20004245837f06423ad2245c4cf01c209a4042805b097a133c0a2936101c209a4042805b1d1e3a2c15d848a828b09a40a28d999dda196c75442c7858e3bb20a2c0e1085209a4000805b028a030476f8e871d520dec1bf8381061e09e473b8e9884f3038406a828104fa083c1419256828b038413480850002016c0a2837f061e3a1c75482b9018a4bac13c49c9a5f60afc73e427981c20354214800106f60e0413c827d0506016c0628729101e1d7c913800101c20dfc18780d5253e39f213cce8b1cf60ae413c43b1869a2d620a2c4cf01c203542148269010a016c4e483b1050208844ea8e7f1d3e39b415c814493ab09a4042805b0c02122a4e4c4cf01c209a4042805b097b101c245ce4d01890ec60708269010a3a2c7478e7b057609e67588dde84d305c400086d10762019c1668269097209e43268eed0986122c08580e313aa19044e4448b9b323b6213cc4b9097a12fc25d84e908e63664767426987620b34000827904d20ec4166936100ce05c4042816d0002016c36e86d10916395c926837b06fe0e04187832f1ca619347768dc905860314394880f0e723a340858e7101c6022c4e481bb0c0e225472c81971bc537260008e971c9e385c085815d0226038c6e4808b032e3752729c08500b6202446c82c3018a1ca440787391d1a13247294e8d80b6396c94a8e249caf122c13483b1059a4d8403381710002395c3268ec71d7e3bb40858e712442038a72bc6f91d5a395675f84c91d75236637c8ee709923b5a404ce9709923a4a37cc4cb09a23b42245c3b126c2122c40493690df1202624583b104d24d843dc86f8891709a41d882cd26c205c4042800100b6202432688d9018a1c9c40f87c31d1a122a404c26907624d84042805b0f7223640628ec30e4e207c3e182690f72395a245ce8f1d7e3bb4738872d1d7909a61d882cd000209a413cc1cb1caa493476f426984f20ec400082cd06fe0cbc1879263249a122c9b0880904d109e624583b104f2387c7638ec2a4431d8475e4ec7a6c23abe0b88ead8da23b5474c8eed237e3b1a13cc48b07624d840b880850002016c13c88d9018a1c9c40f87c31d1a3a3c776872d1b323af2746c727103e1f0c72bc3b126c2) (q (ReplayFast.packedGroup 6 0xc7208e1f000e000c71b80031c66193416b8e35042a130404482bb01de016c0888e668017001c001800100b61b4406a80db01c212e426584d104a2044414a92290322009c086811b05020de40058ecf1c4238040448159018a1c94394881d101e1c4439c92c5028e3674740400b800e038406a86d100020a540c8802705020de408d92290006044426580db01ca098c2e1800a86f3101c62c8e8a8017002c74b8ed91d4a021c75b40e581c203543688001000e0a540c880270502046c08692290006044426582510972016c3008379010e0314392881d0e22100c0728e831c460ff4701440384a23a147128e0507fb056496240e58972001c30080030222132c12880e101c90a5600181110996094426884b901c238dc7208e431c7e0aec0724007800e3b0a0b8c6d1011a00040c8811b021a48a400186b500b6022426186071cf637dc70b81590626051c39d88010e56031407680e71c9e49646ea4007800e000c00086d102e202442438029241639220b8c171000e000c35a800103ea060416582939d324e0477641818dba1b440c0427380064c72003c00704e6038406d817126c20a5491486d101aa00040c88027021a49240c986850cf24cdc18783350526033c07080030d6a4674178838106de0ff4303921e87fb38b494c8e6286df385c94c8e4e852b000c35a80011c86392c738930284e7000c003811101c203540b886b500021b443ed827311b20a549148191004e043408d82811012181c1b791bf1ce23b421b7c3fd04a2132476742959c86132471f4273800e03840008273052739c47724273800604440b887db01c2035435a80010da20a4c9148191004e043408d828107fa03b40738e9904e6181c72c92591bc50a4e25c80e101aa000c35a8e4b1c6639049818089052a0a046e6820f01ce0dba003c0d502e2000c00086d1000e0444201936125120a4c914819102364d849448003022203c425c805b08e2021c0628725103a1c4432b80f100b638b4705803302b2110403844718cae3a6a201c003000e04440b887db01e212e407080d50002016c368829324520644013810d02360a041fe8465237e49747408e211c02021c189815925050ff625c80030d6a016c1bc8087018a1ca440787390762181c7418e2304f2380a1d8c05b1c5a382c13c8e8886f312e407080d500b601ac0bf8e7b1c2e022418980c5250e4b9a149c0f10972038406a80030d6a016c3688e3f1c9646fc9818e4105260a5413e80891c62373414180c5006a1234959809c801710a407884b901c2035402d800b02fe388c70180870066056491240078d0a19e40b881f5245209a406d86d101aa00040c8802701c2098c99b83350b860a04944842901e212e4001805b02223a6404380c50e4a1ca440e880f0e221eec2028007233a0634038436d839a38b471183158c0e385a13cc31325c909a691486850cf20cec07080d50da200040c880270502046c08680f104d109ce73192591bd909a6001811107ee19e434085eb2512016c7768e991d0e38ac70480870ba2085418981590c8a328a0fac0031c9105c676182d10c9a05c413487b882e3000c08884d10972036c06a8da304a20b44000805b0da205c471f8087058248a40c880c51c42043408d87291c02203c0ac8739028e07d41898e8084d3133c76e826926c2000c08884b901b603546d1825105a2000436882730322009c13185c31d9a002a139c26926c2000c08884b91b4609441688e3505820392134c4cf1dba000c08884b901aa0b4400086d104d20644013828104e60b0413bc2c51cf509ce6d1825105a20392134c003022212e46d1825105a238cc16280e48303023492481910036046c0c080e284a3000c00080ed01ce03c472d8de724b2390a0fac0030002016c3688e3f245206447108027021a046c7008159028e0c3c99b418181fa041c0df4171800600043688e3f02e23a4a0bfc00300021b447208e9502e34a840c84111839a4c8471540e59d62002e02d80890e0a0c8a001c0010da205c400180e501da03bc078800b022239e47288ea5011648ec3b381451dda134c5ba8ea0828b0b74265924324390446005800301da376a005c11102e2000c07380f100163b9436881451bba3bb491d848b1d79051636881710762044600180ef1d524a4400180e7252603c40058d9b000205c408881451daa01a46f041458da21a0433c83f70ba217ac4e28de0822305c400180f100163b943408679099217ac76a85d10da21f32005c00b09964da400180ef00021b440b880f1028a0ec474f400b800603c407380ef02e21b447528ebf07623b12001c1710222002c76186d102e20ec4001417584aa07d2001c00302ea0c5477641798da232420bac0031d3205be25c8310828b3a9474582d702f1000e0b8800302233bb43688bb50c662ec2006c05b04f1000e001800b85ba0514688400382ea05141348171010a016c3688edf00064d8462c80c50e4e207c3a187650f8604440b7817f1d5a3afc7768ebb237e3af43b08607255a11d4005800d091205f413a819305060a1c6ee80ff016905fe0b78111028a3b7c042805b02ea09a4001936118b20314393881f0f861c9440e871902e21b440bf8ebf1dda1cb475e80912476131c6ff8ddc82ff044476f808500b605d4134800326c231640628727103e1f0c1b6416f8222) (ReplayFast.packedGroup 6 0x2e406080070006000402d8e331c6e01ac047824d05aa0a04141837b06fe083c92f406b800639040058007000209cc71a82dd06fe0c3c05f87630c9a19243f284cb09a2170c3df8e43064638fa005c007017a0704035800b02e21bfa005c007017a0704035800105b20dfc197830f06f60e049b080910da249340a292490322002c0c08193021a133c1b782c31dd9051600080bd000e070413c806b817a024400086d101ca01ac0c88029090e038425c84cf058e095a035c0bd01ca1b448df80070006016c34086791c6638fc71b82b900d63bb42f584c50ba21edc46b92ee817b001c00186b500021b4412a936105b20dec1bf8381061e0cbc05e82510ece09a404692490322100c0c9810d249a368c203836e817b001c12a800105b20dfc197832106f64d8436e86d902fe07d4046924925ea064c0c686ff075e49640fe814504e202f415b8e98817b02f400380030d6a37e47458dd910063a94019815904da10a49af42719c320adc70b418d8da207d40468001032204349248193000e4bd41bf830f06f60e0400186b50dba1b64926818d06de06fc161827104da3bb451d8a251b4602b42cb8a39260228f20bfc00704aa000416c837f06420dec033805b0dba1b4436c8293011a49240c892f5021a002c1d781fd01c612e414a80c5010e02240bf4295800e000416c837f06420c3c02d8729101e1ce414a8dfb028d0a56003800105b20dfc19080032659002e368808d0002064408680272492064c00382d906fe0cbc187837b07024d84033805b249a06040c6836f019e12e4043924b018a002c7084293800e0954000827985b20dfc19080031c71095600386850cf20954134922908064d649bb838f066d09a607780ed000e000c99f8e2e84ab001c00086d10d0a19e412a82b506f60dfc1c0830f04d20234914924903224b0c19b8193004e04341c7828113920dba134c00700020ad41bd80031c660ae498d8e3684ab095400186b504d218d4776426984aa12e497b800684ab0954003825705aa09a404380891d2909a600186b501ca001c12a825705aa0b741fe8eed00b60314392881d0e220a5430387011d05095e368808d0002064408680272492064c914800700b60dec1bf92c305020e04187818d06de021c06287250e522074407874f0e7207bc0a38e1084ab039400380031c6e390471982550972130c92d42558006390404480070002016c06292ef0e5209cc71a880f05ba1d7c95f837e81cb001c00180010d0a19e4167837b06fe0e3c99583368017016c394880f0e7236740a340079d86001c001800b01ca019c9b0837902e2044436891bf01221194001800104aa13a44ea8e3f032200a424384c70cb63b4212ac6d10122000412a81f50322100c014811b090e12e42638ea904ae196c772425780b63a6c7168e0b1dce021c019815926610956000922904aa48bc014814e84ab000c7258e37098e49fa0b8c4cf1c3d03960018111000e1804368800b237e02442328003000203944ea8e3f1d0203bc9148191023611c2072c0070016180403586d1012200040fa81910052121c13484c71dc901ae36891bf0006000402d84cf0e6e48bc01483bf241638f471b8e3f1c6638d401b842301de01cc388881d0eb64c5a005c0030d6a002c0b8936104e648a41b68edd001605c49b082730da202340008191023604340148027000e100c914928901ca016c044806b04f20312035c0030d6a4d8418a806700b601ac3928729103a203c388873904aa181c7498df725ce00cc0ac830f00e2106c13080e108210956392881d0e22016c705803304ad05c60018111000e002c07287db05261b4404680010322046c201922908ea002c3ed800701ca0a4c91486850cf20cec0b8825504f3130c7764255a61a0224368808d0002064408d810d080648a402d80c50e4a1ca440e880f0e221ce41d8827904aa4df470a8df504af056403742558112016c0628729101e1d7c392881d0e320a0c00186b5244e18c412a872104ae11ac00282110626027470982991b9509e602d8e191bf209e473e417182e23bb2149c0031c9609cc71b8e411c7e38cc04484c3022203bc00186b500b60314392881d0e221dcc1498e0d062618c466b429381de023c00180010526009c08c827f050237c414180cd258a0b8c0b181670cb60e047178e45259e390a149c00100d2053a072c00b01ca4d8400182930d69101e3038eec862b0c5471643fd9d463a2c3038eaa81cb000c0888e870016001c3ed81f5080e100c1fb870701ca3aa4986828307f9101e0448edc87fb0fdc33c86810bd6016c77692270ba24ac41b08cd681cb07d420183f70e0e016c1fe8e991dda021c10a92c10e41002e0058e1f080e3a1c003800b01ca07d404692290002100c36881910036046c32682d7005218042458471091a1062238ce2108e23802246c05b0b864a943b18e2b1c121f9418981590e79122e6fb84711c2d03960058e1f001603949148407000e100c368808d0002064408d86010c9a0b5c1fe84759d06388c7018471862605646f9440780060442201c00101da03bc94d8e7887fb0edc26080890c02016c06287250e4e1ca440e881f101e1c4437e875f052a3a1c368808d0002064408d810d2452016c10a800f006637bc189922a852b1b4404680010322046c9148df71c2e0ff473d40e58016))))) (q (q (q (ReplayFast.packedGroup 6 0x86e2d383ce841f20143b741f581de4b120c8c0fb011602c40578203032218ac1ab82aa8383074496d419181f6022c05880af040a080c31582a52331063615d80f307060b8a0c0d28d0ec905fe37a835722f905ee066864e82f318ac257417580d210620b8c7e50f45054e1d686e1074901de03b8eb4818b1e943e240b981ca01de00182cf071e4d2c1bd4003800602343688077039e064400d8015241e020203bc0030102054c06280630dba01dc91680cb0171054e08d9273241503d607e82f081cb00046da40c5808a023436e86d1265d02e60df92488007392407280030172031474f80011b6e04049b08e8f1d7a019c36e86db017a01dc73682ab008a010c9388049050a37f46ee80f51d71031600080c51b6d039605c800300ce02040728eb5020219e436c807f00ee49c41038349029b154c35e40e581720204080815300064d8407283790396499403386dd0db20e041d3807f00ee005c00a8045008605c40a68179061e4c243d187e50e8a05d20bcc0670d0219e436c834504ca1af422785e082eb0d340e5934c829b019c0e88325029905c6040800300ce02e408086d901ca1b741d380770086011400b93610702054c1a683790396499416d8261061e0c9498487a30fca1d149a641538172000c9b080e500ce00046d881011d2a3a2c36e86db017a01dc1558045008649c40248df71baa374474880f5896a06642478aa881cb02e491c8002818b039402180c481cb041c16693610dba1b6c0b88067008e483a062c10724f102e67618edd0006031436c86dd07564d8405c8e99069a3aa4730838301e902e600182db2402000c0a282db018a1b6436e83ab0102072c9b0837924ca387c06780e51d32054c754804301721c9c394881f101e1d0c3b287bb08de19240a2815300ce170c0ba841b00f505d60ba84050cc23b420bac4c109763b420b8c2b105d9031600180c50101054e0308ed4828b134423940c58dba030c08182cd26c2019c36d82ed246a0ac2061c047238502760479180800739240018ec280d7018c023807a80073b74001806b018a030c04786dd0db603dc06c80cd010202f4159809d04fd03d62038cae80d73b740018ea9000603d4035811181820202035c6d90dba0eac0dd8e610da21b1c1c18eed1b3e37ac0cb8ac715822b3c0358aca81ef023c36e86db24a609f207ac6db0dba000c07a808f05ae09f414082210566007400b922d010103d676e80c5800603d474c8ea9018a030e0618080818b0d3400186010396021436e86d10db60abc6f5828701d62f9c4758be908da3a1c062821524a103d636c86dd00060eac04080c101cb1b7436d82af1d323aa4730879f1bd5030e02191a28183010c031922c817b011c8d140b99dca12ec06280f701ea3942001ce49000602f405c808101be032c06b86810cf201dc00c8d76817b49dc00140b99d863b7400180df26d203740688081017a3a6405c8280817f140c8c340038006023c1658281010202e6081801d013b005c03b4007a6ca0272001c0031dbe044471d40038006001c7248e991d863b743428679067602e41a6840718cd01ae1a5855b0ab21b9c30185ff2305001e72480031d32001c03484d11b460b44342867906761b6c040810301c6022c2598ec30da20d34493894912aa2504715846b06263a0a003c6850cf20cec003926501023b0c9b48da3069a01ac06080bf1db90306368817518c233041ce8a3b0286386a05fc6db1c563a1c76a831318ce317c235852918ba3ba425984af00860832035d2a90db2165c03540b99d0e0c4c715406b897238ac7438e610f72044c18980f518c603143938729103e203c3a1873902f607940a34003810202e474c80031c9202fc04080071d860fdc72492651dda05e41a686d10986181c4a88ccd0436398440f8727018a03a407a8deb1dca113403540bf8cf21a042f580810206019405f8ebd1cfe3aec7768ccb0ba2181c66c817315fe49c403b40bf9dba02f6776834d0c0e3402040c0011b89000e0408002817301940a78015241d020608382d100ca1a1433c815323360cca001d369000e000c73080f50f7101ae021810300ca01ea006c0490101002e0718021029d001e00382c1057e39fa003c2771d1d000e26892a90972499406287290e56203c400875f0f423a6400180cf05a20bc2001c003061e033c0328001029a005403b8dc480070e0426892a9000e4c240018e32800f13449548e7f00070b4410a8eb104b10006003800300020b641bf832106f64d8436e86d903ea002c1d7925924aa00348da87911ba10036754800b83ea001c001800105b20dfc187837b0702493405e4003800e0004368806b0122000c91481910052121c07080be800701ac04880e5001602e40608007000600043688e331c6e030c71a82d506f60dfc1408381061e00ac0068486818703940018e330da201ac8df8e3f08ca002c06180b90182001c35a805b0d0219e40a28eed0bd64af49358b19254a495437d923b0852390a0a2c00705ba3312035c00700021b44035808d0322009c94e86d100d602340008191002a009c91480e5000e000c35a81451dda0ff40b8925924aa46d41218dd082e3002c00186b524da181c9694145800e000491482dd017f0dec1bf92c307020c3c05ec6d1011a00040c8810d2492064c9148e2b25323982035c0e50016) (ReplayFast.packedGroup 6 0x6647d44dc9809e02ca6e3c61904de2084968834e9b8b1b64116c22d045e1a326e0c6ed0fd216026dfc21f04c536f606584fa8c7318e423b4dbb821613ea6dcc107073a0ba26dbc69f0ddd20be41788109b6b167c2d94db38d1e36c699a916c9b5f16742d08c988eff1dfc2af4dad887e10d48324dab8c0e121a6d4c2d904c1369e02a802c9b4316ac6cfc6af0d19060615b82e303024d526cec1d5024205526cdc60510721f7c2b686330c1219a43744d9985460bce07e80b285d70bcc06682ea9aef473c3d54d75815a06fa688cb371a0317dc5984ced859e0dfa674d1750dd1339e303883899b31bcc3724cd782360622668c6330ddd332e1f185249983186c41049ed8d0e16e24f4c56d13a9207e4f68089010e27a44ea87ff0d6a207a657c50b0a3932462a791f298cf03fc27d4c638cf21af262fc49d09e9317607f80b298b30bdc33b830697d315c42c04be78c2a205a4eac61313a92dd6285852295ff0d8c1a94ac18d06148a554c50b147f0fb4291460d8c3220842ac860c947b0f9c2924a3b85ee0d9418c4a39890215b43074a258f2a473c99149d58c6618324e4c7e90afd25462d4802c929f195c37449178d2e4772475c4e10c3a125a46cc1390a45235e2d485a70059202e2bc880a9063142c1d8482d8a16100a40fc085010e207a415c1ff03f2038a414c2e1051d209e2a6920c904b15b424048238916199c8ee481f929e245c40ec2f906a9203604480831019205e0448087100d203e99a91dc901b138424b480b810a020c0f481a09013113c3ee881523b9201e2cf860e900b0b549874803811603ec0714801802a090a3fec6e3095d1fde1de8447235d1c6e0f7871b01311fd602780b08fe7014412447f1808602c23f7c4cb0c951fb60ea812103111f9631584b48fc3033c066864c8fb7046c0e781a503111f560c4924702520ec23e9c2ed0f9b038427c47c3820e1f0c95147cb810a017c16281cb147d1f2622b807e8f8b032c17645d983b2053a2e9c029023a047c0ba85d30bb21a323e1d27d05460e6a3dfc17508b90f261e483c70d191eee027852487370e8c1cd86e4875b13241d647b98e061f742ae47b782160bc23dac7210f67009c09d4397872e1b923d8c57108fd1ebe06e82028ea3053c01491ae8e371c6c3a8403b851200ea3d2c2f9069d1e8e22a807c8f4313248d74259a48209623cfc0cd01960dea3cdc2a7054a1b923c8c3930dc91e361de91ae8f0f00ac1fa4771832604ea3b7c3bd02e91d9e372862704891d96065837e8ec7088c1254255806609523b0c4730ef91d7e02391a0855b13240ba42a9855a1b8c154475b8c3612123acc2dd06f51d5e1f28627239216e223ac60308e91d560ec92da8e9f03fc25480b28e9b0e4c1bb403b8076084c04c934304e91d2e38e86e702690f0e24586c7070d0f061e183c10d191d0e02291a08e83121c303857e8e7b0ae439dc0eb00760a2c3984739821213da39ac4930e67180424343398232053a0c8c04b035e0642198c3310cfe0ce2398c083251d001e04180068e1f1b24387472d80a246da395cce719d91ca60e28e688e4f1b3c96347258d9e4c1a390c05104851c4636491ea80e7016c039406f80b601ba038c05b00e101d602d80748c1b1b2c306460f8d96183a305c6cb0c15182636586088acb1b342b245618d9a15822aec6cd0ab916ce34885b284eb021c13a417d810a05f2202c06108090266041809888130184204425980be0962129c05f04a5052602e8148828f01740a3409b8106026a383c4e119d10c2e349830a86131a4c184430d8d260c32183c693060d11de04484768dd31b24374434f8d9e0d3a2b1c6cd0ac5157e366855e8e0b1b348bc43558d9e0d521a9c6cf06a50d4636783508ddf1b243774703902e202a08bc817022d1c0640b87d28dfb205c3c646fb902e1fc2242c82509091be640787588dcf203c39a46d7903a48c2363c7b10f5d1ad63d8879a8cef1ec43c346518f621dc2322c7b10e9918d63d887408c0f1fbc3f646058fde1f82301c7ef0fa918063f787ca8adf1fbc3a5456d900a1ff22b5c8050f9115a640287f288e720c4239455990621fda274c7a50f69135e3f287f489a720043aa4471903e11c225ec81f0f65123640f8756891720b436b448790561b5a242c8230dad120641486d688ff209c36b4475901a19da239c8070ced045e3988116801f1c0c00744718dfa003a237c067266d11b63499310889f1b349ad444d8d924c4a20cc6ab2411105e04791c6882b04148c84413812211fa05bc08b016d02ce04580b284c3019c130441181221202203c09109090996033826484c7019c131426780ce099a140c08f050109ee047827a84fb023c13e427f811e09fa201c6d10ad50ff6368856c87631b442b443ad80d2104a0aac06502a901fe031807e8163022c05840af811602ba05ac08b0169053e032814e80f7018c03d43a5811a45c20c5c08d031506260468188831f02340c7436f8da215ba1b6c06908290cbe034841680ef119403b400180024b62191c3c523510836024820c862b00046e342c780023702161c0011b7d0afe0008dbc856b00046dd4299800236e214ac0011b650a4e0008db084f300046d74277800236b2139c0011b5509c60008da684db00046d04269800236a212bc0011b6d0956389881f0e6604d2128c6270dc9)) (q (ReplayFast.packedGroup 6 0xc4c8a34ec38882110c8ad4ebf80d2405421780631e11085e10c821708e53af6294885e9d7716942dd45e9a3fa0c322f2c5e90cf6179275cc0d70192082a75bc51b1d63414c0ae90b89d5f108c896474b83361d2a756cead20fe06647d34ead833606547ce4eab80d2019481581591fdd3aa634b86e89d4b18ac05684b69d47036406b838b06f93a864098e9fa3fa0c1a74dce9b1de2066478e4e9b833606547774e8181ae03241058e808e971d2c04d4e979d223d52456c7092645215e42b88ad0aa222f2456c8c5115912f625e87129d0301940318e809d2715c43874e91885210d48954e8f8c3638324afc6ad067a24b2462c06900c6109c2208f7490af22b426a806900ca018c4628e8f12be47c42308857125225d40a1907492bf035c064820b1d1e231445684d500d2018c230895f21b93a3e46288ad00d2018c7be842922bd3a2e37986bc918b22b426a806900c611844624e878ad20c1a723c3b307a9269e1af833a92fb40e479f815d214d2316462897d134e151c4ba497d8a7a15044be48c590d6215c29c885e915b3a1c72380651d1641d4462833d115923167238e8b00ca41d44628e8901ae032410590dd02ba2102745ce8b11893a3635586bc9d17210429e88ca9d1301a403280631efa3c6c2948f749d0f391c8a18069226a019482c852911893a167ad815f1e213a0673e8e811dfe01940318e8382ae3c42740c0651cfa018c7944e7d9cfa05740b18fce9cfb3fa40ac90249cf73c5c0ab8f049c8f154406b80c900ca391c73d820b067a391445690729cf721042a880631cf639147bd4e7b9cfa01a473d4e478aa2391a73fc15d218139ee0ae8e7b21a939e603280631e3639e479a4e7d80d201948368e7b885e22f273cc1571e1139de73991050b8e4422739c5cb0b924582738cce90fcd39b606d80d900d2019c3558e698c9a17a2733c0692269399631b86e89cc70d943888e61870a396e363883a9cb30d9c4274d7586b635d2724ce492399257e4be885703da257a72bc15d02c63f4a72ac0d901920bc2729c86f10ae0ffc42f48ad908223140a188ac9ca318a42e04e4f80d2019c726c5a50bcd39263e787e69c8f44fc722c0db019213f2721d1e7070d07560ea814e95d32ba429d8af29c5f010c71747a380921e8a71ec019003e0094015916b0a4138ee06f80cf041505ee067817a857b0af407592ae9c7308a41304e37879a1a32718c1ab19ad38be07c807a9c5b0fcc02885be9c5706b466b482b837606fc08d91e08fbf20ac2cb47d98ada1f7a2acc5590ef9002e032800a83431f640d04e258dea46ca156c45f055a118a399c04500f919c62a891f88cd7184c39986710cd6388e30492330dd11cce3098d9b0e65388637181bb0372012c0594e1d8b4a16e270dc625012e3866240856b0935385e36f84b70b12147270ac137037d1cce2b8855c8e0f15dc39987069c2718c42d0860887d70d6c31580ad055d0f6e1ed83eb005938461b283869c17013c05b4dd18d260892472c8b50632034c068837f01aa034c45888e506ce236c3268633225124e631489358b4a4d3a499c6ab125b1bcc35f415582aa22d2479c3e708bd221e82490f30626444243dc7cf0a6121362a786c082ab0c640aa884d06b2022c047808d037623cc7df9095221e0d341439127072a446a426c15506320ff4448808d110e26920aac84d0632055406980d106fe023c0469095224e0d9c1a6887b0286411a47fc3b7249d23a60a19058910f05cc84a484d927224cc49a88e91ba21b3c045808d0ae2382c4438359037624b40ee884d11fe14f43498e0d9b561602705c173126a15c44748dd10d9e0234496844f0c0a391c2434939863224cc441888702e623a4047808d211209bc49c4e098bee270a702c4ef0b31380e11b846c907f189441f4e019fd23f7c0cb8f869bff0c246fec6771036477247cc61711f124ce1fe89329bf715ec2ba898e9bf318a43724de78116023c15782a90c52379a6fbc54d0a3915a62b487829be70bdc09883089be30bdc184499b811602340de488386b2022c0468882924f473c23648c79fc6065c7c14225844a11b2445c81323fa11b218cc3190689220e10081ba907f18644cd43198de60c641ac8def0722080441f88ab01220d646f7839100060804379808b011a0ff437281bd025a184417b8693061219dc46486cd091615c4467485388d6157241fc92711fe24d434982f9107e0c2433b86cf0122000c1fe86e5126618446f8483f8116023409681bc86330c644408845026222aa18cc021002604ec0aa808f011a214c443888b107e220c17d83090efa1e2444882fb0631214e1fe8021002604ec069802304c2055445888c71be6214a463c8b511620084009813b02aa022c047808d1bee050c4634df79bee37e41c88fd086331aa40a18df7063137e67e38f81032e3f226fbcfcb069a3f1a6fac6a923b537ce17d808d109221a418481730efa3f1c7ee92d106260d424e7c9cf07fb024404683fc9be315c42454def811602340dd415581a200840aa4ded8ada1e5a6f5c2af01a6031c1784de78026008c1244de189021c2c3314ddf8c2618744cd4ddd8d9e12126edc6130c3e23e26e3c6cf1b8d278e30d861313c5374e34e8dd29bb3474c41a4dd386324774386881a9ba3186449c4dcf89fa12ca6e6c2f923bd1c0e38188349b97) (q (ReplayFast.packedGroup 6 0x8bc11085baa0930a040159222a08f0f9470e503d821213f2815c7091be1406e2d28fee9ccb1a7c73250158a6e47c27f7c6ab0bc11fee3fd91cf061917a62f488129fd335dc1c44fdda2ea38ca7e9d1d70fcd3f2e00c82489f8f073c1d54fa985ce0aca7d3c0dd041508ae40e822b08d920be41791dc9f3f13bc2a985909f3b0ffc8094f8387ca16fa7c0c613090d3b1e763916c9e870fc4792c2410b7d3c768e783089b6f18dc6db4f1784660c32782c3630e4d384e30d848a904b384c365861310493bb616582f0949307945244a398d2228e24fdc1ed13f53b5e1b3872525161bba768c35f075528e636586150b3e28e2767c6c90d2e203a762c61b1b193b0e29d880e989f186c3098c4e9cd707a43d64e1b8af6386a398c0eb0e61392e080807e83231b6c0c842bd81060af22e9c4d10ba539060838e6a9c7f10bc767466b8c6619aa6cdc6131b35159628185648ac315c42b0480d8c3a203271ac5710b0536d630a8db483ab04840ea4e138c26384a719c3650e212306378919e8e6f021436880891c8246fc71f80871c6a4d8471987371c961a0433c88c09d7f1b440c78029248e037c91181d700053af6031808091f3189447c4eb98ae215dc4c649f38802104428583bf0a4526160428087103923ee36f860c918317442f5881e851f0a3c454465189c215fa24cc12d0a450a3e14786510d2618440428089010623ec24088210ad6475c40684990ac227741e889c7118232ba47dc6c913e50a4611b829091830a3c2a6854f130a17ec4f74817825a0c32306c54d0b21125e1008596851f1844328828f0112021c24b881713aa1832451c21f04c1183647d862913cd125e30886cb0d262092147c6cb0d260224043860d0112020c043917f051e196c240856b092d194634986110112021c328862713321b2c41289d51341194632886930c22278436588250112021c4ea89e68ca31944451862b118119463088087010608dc148876d239e194434983070cde122a756c6a10dd13a8e16682669d37009c00a82489cd70e741044e53843e0992727c6890bcd391607f80b49b97184c30e861b1a8d1d4e3a98dcb210134ae352869b0d423652420c5f9108134a66948d2b0c6234ba694c6370c6634a26d5c6af0b4a1782462c5f3170922168dc842f1d8521ae5c188418bf62f123f8c0f90fe11be62ba92028c931a341e086478b5a00b220bc227082d16265458a9f046e2a32296c64701c2192224ac04f015d0a6e03f807d019e00648d7423d8aee12520f8c4fb08b501be037842f00ca018c0f88f1a842b1c7437c823c83e308540f84255834e02c20f8c1f100de018c2108f6e83e3231414d825500de3afc096886b0a5a05640f88e790836019c0318e451e86172c46a41f182b2106c031858903e23b247bd458981b6032403185891b5621020f8c1590836394c73580d70192019c031801f0036004437281f107ea393c3578ea306860e641ac8f251e5602c40c483131d3622120f8c41b02b239ac3728515025a39e406d80d70192007c7228399040607c40d484b31d57100c91145898b1216347984e6b80c63b5c139452d853614b4729c54f10ad14b614d841b0a5a1552435c29b083621ac2be855510d615f442b486b9d7e055c435852d853614dc037841b00d2019c2a7885f1ca621d429685e50c5e21dc72ac6e922ee47726d5c3a11d71210627e8f308f5b36ac2c347758b121b9238dc19b01d21c6a3a9c19b032a3e7a14dc21505351c4e42b887485373afc14d806f02b63af2373c6070f590a9633e868b06750a6e0318f7c84ab018c7ae8215885e01be0378ed11e0901be20d8f0500de3914034844122b907d6170838883e3035c0648eb90406163409ac1b30dc901be75f8f0500de04b4755884080df3c14034806500de085414d8135038a110483441359e0a3afc0b1806900ce019409a910320d2447c12a81f4826b3c1475f816301da00cc034806700ca13940f8875325ba1b9c15281f5026a40f2152c06900ca413409ac10f02690a6e7828441042a01bc7828ebf00d2019c0329131220641a40878e5507020e3c762929884ab043c0b18254842b01bc75f80d700d2006c0c98195042a062484d421588823c12037c06f038a1dd2037c41b01b6032427e8f051d7e058c0768033042a1d4c96e806e842b15f47828ebf02c603b406b8069003607c40c9821503123ab210ac1930192004405884a9094208540348063056a032400880b1095204b420d8eed0a4908560648193002202bc0ca816301da00cc06b806900ce019402c801b05360a940c49099210a423484b908720360ed4735810f0e26021c10a84709e0b018c0348f749de31af43a5c67d0a3d00e601c80e90e953bbe2dc87c38d0e148a0c8c7c324fa0a740c84eed8b121b9406d80c9095613e2774c3130e5139162c58e44872f0e7c1cb4ee78c6e0d946db4ee58cee0c3276ec69b23b93b6621584371ed13b5e06d80d9003e48bc76ad24300053b3e21d844322a13afe75f8ed51d9d3b2606d80c91d913b562178ed180d2110c8af477580d20194836448d891a1dd2767cebf00d2018c7be842b1ee93b2625384f89d7f3afc03480631d923dd42108ece800f00f414380069d9f146c7b74e6f9cde0a4a764c43b1d923afa766c84f1bfb37f49914ec980d210bc28d91529d8f204c8fe8df09d8b) (ReplayFast.packedGroup 6 0x1a3262acc2304de31529a1c30126854ca603380d926511d3e027874ea6870c0c0164b5386ca0d9c5a9534180de22f28bbc69722ed395634b8e54a67f32c41b38c70a67b061c1b74cdb99be18fc66d4ee9a0b243ec88d8f5d224e3ba4860533ba2d600b409b851ea67302b42595337a0be05647b2533586ca0d8c63446fd8dfa20d208ec11d023e1a32981c69726054cc635585e6a65f082c0db532d86c636da995c57322054ca603280d706f60cc2990c51308054a3e1a4928e9ac71a646b1531d89ca138468a531b893e1b928bfc46122fe468298cc3e309de14942c886df096e06bc2c953178cfa147298ac50d07ba1472989c69f1ac14c4606680cb06f9269e35089a6a613050c82b53078d5e178a8e5c5032395157e2af8820a6071a843518c86a603396c37752ff8d560536378814c8eff1a84281877f0dd1381637885531c094bee53c85431aa94be629d8a698a9229a28cdc2f725f24642761c68f1d8536d611b919b1b694be629b851f025a29aa323c5ab0c8d269e3e791750a0614c43c0813d134d4bd61ee8522a5e34c9c29852efa5a6113a417c697105d21ee43d88109d0f3a1c6da48098a762022609c6230c2a304a976c1ed07854bae25d924ea5cf157c3be525da4ba038a8e3c3650c66471a919c309246614c2972c6a10a061dfc3c052d9972215cc5d552d5846e2c7a969c16d037137062b8853d1b8233ea967c4e10f594a5e1709296a5971214963c7a903e939c629e86a10c6639c42c052c58d4233a2961c59f0c15303e3098c0ea5831b343658d70a57f17e458652bd820206fa6bbcd7706111cfe8fe873ea577133c71b92228fb31f64304473588d61cd2249c46b09254ae60f68a288fbb140c3ee844ea5670b6c71c5177a3ba45dc37748098d36202227bc0df09ed4ac60f68a26a55f04940a84e499c9215fa956c1090416037c27d52a9a30a33ea767c68f1d9d4a9e1708b6c939315c44e4855ca54b131c2004de185c237822afd1d70abd17f66bd804f0379135e26b85fca09b18cc82652a3962a0b845b752a18d921b2c6cb529f85b6098294ec2f714d54a6e2d285bca52f07b41c44d9f8d9646426bdc1b9037a03ec059481b8b4a367a407c6cb1af519be40d8677060e19bc336880ea52b17cc5dc5293825a07740df4dcf8116024406380d51b9d4a4634b869d0d32328a947c14f0661473628191cc9877155428e4a318a3a1b7c4f64a2f945e28c42a18c3a945f152429d8a2ea51b2cac8b98a08a51717ec5935289828641ba529c5490a7615145294d21818e03441058dee8a7f14fc2a1854b1a4114fe52a853f14cd477e0678dc88ca315dc3284a6b8d26477a52cca6b08d62962943c5770ae2296a411c1b9037a03ec105481b9036208a942c5770ae231da84dd09b09694a0625a927f81fe13f293dc4e10aee1d0293cc3ed24e30efc208526d8d2e37fa935c46b0cd5499e36586930e8149964e48cfa9d3b017474e52638d4218cc37451b98a8e46e291cc613247130063098c00a4bf14ec8798ea8a27744ec897848f1f7d49760fe83aaa4b719f428a86bc99d333a44104e619cc21bba92cc81122ea495e3198ea89e2f04b478b525384ba49462f385e3249713448d750478c4e411a924d04d06ca3982923c6330d461ba2920cc8b0ae631e274fce9f106548fe31383ed1c3935ee36486cd1af5464634e9190a47b12143d48388a473187c609523583ca3832919d1fd0fa11f763ee8701239948c61df84069803187430f8c00a30b1c043ee4db18d9a4612607c61f0c36303a333cdb10cce19bc6ff522d809602ba915c3ed244b189c2dc419f83ca067a3a4c6930e9219148e7848b0cde0c22910c237162940ae09881e32055487e35785ad0d193c766b985711b0135b678e8d6d0aea2bda78ec5710af22bc26d8c68f1e3934f63478db11939205e40b85710aee34f26b7c2f71bfd350e347880e902f350c2b98d6e8df715c454d45b3a3fa205a27fc4ff23b912668e786fb061612642d94f1da32211fc3368f1c8ad315a46da449987a2126290ecc4b0af22ada618cc310aee15e456f4d3f825a47ca618cd3f0af62bca557caaf186215ec5594aaf8aee15e4557520f8a16482602a920380a2148a62cc69318b146de16f91b6a347468c91991daa3d7188c2424b0b846e2c2a8edc63f0d3e1ba28e9c0fb015d254617b86a708e519ce339860887e317042dd83f112a115a62b4830ca38f398482651b983da1eb28b6c6af066d3a86750916ca36f07741c451b383d2078c51851a9846e0bdc1834e37879638da772cee50915468e2d0863f0c110ba608582e898b33164245519f8cfa100a8cec1e90785466e2b4830aa333131c2c8502b86ca40aa8cbc4c708214646349880ea3030f142668410a2ff116402484609d430bdc7505179893a131c28e850d0a16488a8b8c39d234203928b0c4c709f9447e0679222a22307a40f18a788bd317a48ee51038d421c3a879cce70afd426e91184c7096d29265248ac8a133037c1be4a0183d2280284bc3ef11b142261ab8cd8a10f046c09d50858d1e1a446284ec38d363b0a840c2cb050141fe013802905020384911504981ba037c82446e78dce0e224e4c6ed139120760b6881ca0d31bc43725053a67a4772403c615100d413635183650ddd3736096816d03790f361e69222845f1b3c3498dcc8443)))) (q (q (ReplayFast.packedGroup 6 0x215c4fa44ff8c3a1c1a0f5c9b90d3637f44ad417d919614f443b41719196215c0b8890902fa26d20f0d2df21f505f634b812d1286213c6fe417183c24e9c00d80110ee2151400d801102761a84465853b00ce441c032907500d2457c295887b1d1205c40ae80ed038a219429d86a1105e0b140f541718d42232c29d8067220e019483a806922be14ac43d812d01ae032486e820b034a0e0485081c9022613fc0be8745105e05c46fe82c506d513fe29d86a10ae213fa2a2ce890d42215c46580651232243429d857120ea211c0ae84fe83c3232c00d80110a16100c42b85d11d12078448c853b0276019483a81a51012211a0f0ce8910ae142c20188cb00ca1f042a2889f03c2069483a88751013057486e47c19d121a8429d850b0806019483a812d0036004409d81a521ba057476645d190ae04b448489b5128612fc17c926c8a8b006c0088770803b215c00e88dd097f279446543439cb64d3a0f0c8cb0a7a21d200ec01d03c2035c42b83431196032443a820b03da0d24860434390ae25aa0f5d1dd1032181c40887cf10261bb42b88503101233ec2bf8531010a12ec74e41e1803a07ac06480d704161acc032806303c20d0c0f8d0591cfe3d720f0c1e101ae00743598067003620bc1af928e83d7078400e8855105e0d94437884a83c3007406480d70416232c034806703c21abc4f5896f10ee07b485585cb21a9078600e80c901ae082c35988cb068625bc43b81ed2181016689485d12245007634a88cb274e229c00e81f100b226e44e888770ae2140c8b98813102220648fe87cf0c0e14c42c081572646256a02cc1f1003a229c46593a70d661a5402c892b107a268c2a2885f0ae215548ee882f1caa206416486070b0215fc0f081eb097e1cbc3e089310d5e18dc4d7493188361ac42e18409068a399a495c6b307021a544959173105e395440882c90f9e2714357893123963962498c065129a24c24e2c82f1caa0b2435983810d2a1ac41878e590c6e271272cd1731032181c90388110f9e204c8fe85710a0620242c08531027e055c9919366925724ac437c6af0be621ba495c84b1cb220ba2a2c06900ce441c8af85cb135e1abc495801f105d07c645393a7119614ec33e85370a8a25d48fc8989003a268c2b889b90d9207c44d786af12560bdc3a5812d0c3a29aa00ec8cb274e00744f2c53b109f152442f401d914e232c9d3867d003a26e443b917300de204c4c391fd13c9007e0338065220e0c4c83a401da74e007c34a91dd105e204c8fe93a70d66019400e83671286213c4a6c34511d1007606b919f0036062400e8922803f4e9c34a86af23ba204c40891fd22ea035c8cf801b03120074732894c803b229c9d386b30cfa007c008801d264604b4291851f0aaa0f8c8d553ab8f264ea24d5c3e30a4517be0b9844e83e301bc4ba867d01b6032403480630a6e47e40f8806f12ea0f9c2f789aa9bff0bdc6ff53a985f20d426ffc5491bfd27964ad86cf2646267e096852307c60f9c4cf89e50aee1884761487b905e0c4c43d8edca5bf0194189905883df03b40f792df00e14e9e42b88dca74b1b3c17c8472a7471abc9c1868906754cc62d2806900ce4cc29d0c6290f8616fa9cfc0ad0fc94b0e30a92c2892f1bd424b4f438c563d0a999c627266520362bb880ca6f718a49bd4ce18d923382842c69321093a3e3488e8ea50701749414fe99fd24c8a8f5c69123d5339e2bf8ce70f014e7617382e501c54e6e022807aa733042497e51d18df247449914dff826237fa6bbcd77269d4e5e309861d1a9d402e8058f5b02b2415a7d4c0a11f514e56024807ca7270d8c73053918116024425a533f9c7e4cfc7b6532f811a022c06380d1265d4e3e17c83630e114e3607c80b2a717169c1f085b8a713058c0ab8f0ea49b493400149778d1219ec19a454b8a86152c4bb538790ba15cc43451098d2e44222edc5db0d194e161ac8201037d4e0e35785e6a703142c28791e0a6fb101c001537b8b5208fc2dd422184420a027d3c0cd1f4d4d560e791e09ac74d546894d2b9a56358a9bcc57716513a0e596846b16510a36137828c9cfb39f47948e831dfd15662ac860aa36b0a548da826c9cdf0be4737537787da12da1a9c26b02da0d4a670c6cf0d9633829b1c57124c9331e1f0850d0a4532ee9b18cc70ae632ea9b1c5710aee32e2886c26b0f491e7e0e9879f04153ef637081be9f6302449b14fad9f5a44347de828921d13eb67d6828505163ec27d6cfad050e438a5ecc36506c62f62737c36306a109de14a80031cde09da990c18726414dce165827ca6a71b949a981baa6d309bc1a744f7819613da8dac24d236a0a1c149536583ae4782400c02710014d8e1df802ca6bf101c2d383bf0b7d4d769ad8ff31e0e05747ea535b9e663c640b1902e9e67055c0ac8f3285ab0b541404c5598aa2f5a737c24d1cdd136601580270da2478426c80df26b348bc00145d9866e176419953138a1630ea384c709060d442669593129eff060c0dc81d102551ca689090df22123dfc394907894771a8c51d535599c60d84653534f86c60e1a9a6c47d095d4cfe2108f72a3570ec42018411030e46aa99bc1850805403e99b900ea66b19f49284c5b8d5e4d0c3464b53a66a4cfa59ec36318b5294e5a88b6506c22de238acb530e2a2cf229fca530a7d4d2e19b8125824a) (ReplayFast.packedGroup 6 0x8409d808b115622044618845114a04c404b8f8691f34e1c47c857322e6262a47cd173134920fe41f88f9161d23de06985f711ed1f6623586170fb215727a2c6e11a413cfe045808f0dbe1b841584f3985120a1c7fc49cf8ae6273a79bc62b23153c3e33f86890bc127c630989f09aef15e48ce48ffa16e057482848e580621cc246fc2f91aed034e06988de918f231c7ed48b19f4641ec0cc8fe281a7239479b88e501a622d436786ad01a2031c010801311561a4c17c88b1025a04ec18483fd0fd6348433b88c9119e082c37186e106b615c435e88a509163c3c31188d29163211445d80d1018e022c04688b1110206dc3f5820a91630344063808f011a064c0f1813104063f647f2834d1fd5034e472833f11ca0344069837d117622c445a8361224d23964af88e48983130447f4f3781a603441bd4f258c523892787c08b004602340db8ef30e42146c2e04f0d8c4e373c77bc3e527213bce1ad8dee9d133a247868ef3050a3bda786c28705123ce2735c5791cd53bf632685e49c9f19fc7274ef586ce1c3a766c3651ea1096646d825904de22d2744cef51e6e0a2c7a24e8581aa034c32643f18c4e0fc2740c551199539fe0158029060939e61f687c3266539ce36586170af61212733c51107612be61ad8af89cb30f7423e87e49cab18a41f98f249c070ac407e80b09bfb16a411f93329bb34e2c84d4d0f8d96184c6a14d0986c64c049a74cad8af21212637c36303c24d3a633ca7d09c2298a5cbd221176d2be69ce925c9197128407f88ca959f08042ca4ac589521fd253fc36705e9293e07f80f908c12916357833a940b0be4137835493fb1b3c8c749eb85b238e24f2c333066e07649a5814e8f0f005c3c349d1809600b409b80b6938b473c70149b58c5216ea4d7c3ed0a39123636e86db055609da11dc0ef056e084c01a828505c6123411d49ab8dc606ea3f9c21f0fe5268e35092f10f01010e021938c933f4d641df800292df014c28e493186ce0bec1a748538a06214a495c96f125624c24c4c6270b8125d608d811f08050b5e04782d7273125be0cd893092d7448c2e590f492b711f41e7494f9a1e32b41b38c6e80e7039c039494d89920cba4a1c01900f524de7c48fe1032e3fca498cfa5032a3e6a495c19920f9245648a8bc50bda2f2a48fcbc5166e08dc58e49158bee17cc5e0477983e6134c3bc490d9d0a05a40ae9056921324240b4815d209d24264868f0e82fb24240b4817c921b057c7a649099e7e057c786432784ce098c1938228823b047409d48e986b206ea470c22d04f507be0e2815d03dd219624e88648317155c0c548cb898e13e2453c3f5005204ea44fc445268910161db84c1080921ee018807090eb032c06f84f890df153c2ca4865898e49c242bc6f50b2d1c8e00a8722842f085c9c48efc90ab2e5404b8b18909f015401683e10e050606109828503011c8e01483f4862743dc189912289d313a439147c9820a1f22423c0470492090c31485b8907b1bc42cc42d3844e0b4c130482f9146011c06691a09047099c06e92da9013208c0e881b88f83040410547bd899a0f140ba47718ee207b40f489fc8ee329140f28ac48e8b1d146848a4f03ca2b3a3a2c74515f2078c53f474583da07a45024713a3320ec2383c5371d411c0e02a824a8ba31c0c3c045cd8c663aa49238c968a8b45ac28e452b80aa3ec225fc4a118cd10263f48833129e15fa1d0c6130c3a2e5a17ac6a31bb21c4205dc05b01750966047808b0552229210bc16302ba3f320f5c4e123c907869d587a882fb057481c4171a1f20c4c89241498d3637f200fc12d16e9007600e806900ce019400f8537274e052476e881122ea05f448f844d1caa0d7c317817111fa0cec34485eb1cca24520b8c17d003e4e9c0a4891f0a6e3b74408917503c205c20bec1eb003a007c9d3814902fa14dc76e881122ea1acc034806700ca0d14470844d1caa0d7c317833b0d1217ac46a41eb803a007c9d3814902fa1acc1a288e10a6e3b7440891750d361a3c034806700ca1b242268e5506be18bc19d82f51ce601a40338065220a41042e6852b08e507869d3830f0d660d120bec5371dba20448ba806502fa05c4474887682fb14dc465806f0d36019c032817d1276261c19b895b0d161b3c4cf8dfc82fb3b74408917500ce01942268e5506be0cc4319893682e3019c0f0844c82934e9c00f85371212052409689b90d2e37f44a14149803e4e9c03789751372232c29b885f0292245c0ee88190c0e16042b885771346262428589aa8293019473c81491fea05747eb414982b2058c81841478d423764226401f803a232c032806302e2007c0a381490e2614f48054149936a217c36086f31d01051e0328063028e217c2a4900a828f14ec8a1401f82e201a4033806502fa1b240f5868f0d2e0e8448b881122ea05242268e8922be441c83a91a7003e0b1429585cb021e07340ac8147042e09620a4c1eb02fa0e840b8806f00d2019c032806322be441c83a8f7d202e395441785cb098a102408781cd02b21ef48d68148874312fc0f5c8cb03d60e8429e871283d705c40f583a190ae26d20f5c06900ca215c7449075234e056443a417d82e200744dc88cb01ae0324032806310ee14f49ae81dd04160e8435e89f51dba206430391f317d227420b8c12d02e2247c4dc817d03d6)) (q (ReplayFast.packedGroup 6 0x378630f8de09bf71a848e542918c460a426f6c15b1e6534ae34b8d2a91d715dc4754de78602487a447c3bd111d377e191934509651fd6122823081f703ec3fa425581f609526edc05123dd36f609d8053195d241e2cc86df095d073602e81cd26492236483888d085a109420f8f6a920f241c6de843908623dc26ded14f087e3da2483c90722a136d674b91309b4f153c37885909b2b04e409b864695970f942574a01940207940f68aca940328045254d9385be22920a3c143028d0e2632d83889ac715448fd414786ce0bec0a34cef84ba08c266ec2fb1be9328e1708c658d420d8c9a88bf59cb61e025f6c54f0a3d157e2ba81730abd2f8e09692d297c316949994bdb8a864c2231ac6350fad241e483915a97b318cc31b8d92970b36543188d9691ff23fc7a84b53a186416c0ae8f5e967b132c27e499b83620e64103485b9336216c7c84b25820e082a585ce7f07911cfe0a1873e86170be418549178af248d219bc335066e0b6444d44e98a9e46ea18bd1e7062d0f561b38bea813700f41ea84e90135222e445891695270f440968db493c722ac2f149db8a763b724e1c363089926fe9c081b693630f944c449ad8762063a4cdc09310b640cc1459042932f0f248d747af819a1eba05ac0fb0169264631992c2931f0d841b38cee869b0d340c0498181be36f24bdc1bb009606e2260c089098125ce06380d1041125963058ded069d258607d80b1809602c239fc13102d61cfc6f8495592aa17b42fa8b8292ab2e142fc8bc0929f011c03e494b8d26463a4a4c35b037125060148019027524de60684e1180524ae27784b69227402c4898fcf02ce3c42489c16102b63bfa488c67d0d160cd2483c88d086a3dca47cc62b09f11de6033877890d3243443448f78c5216fa477c67d2419236e137893091a715544d748cf8aaa147a464c51f08a2148a461c0ff015d22fe05483ef096922ee315933891571a2433d8332914b0d641d54779843e1de244ec4f902fe13f244dc22904c5012602491a0912f042c44b4129824e04a42ef48998aae488a2efc5d70bbe1a322edc5d50bb5225e16892fc80e303b40b48070912b041403f4891845a0a02447c3c70a4502ee07880ba824b048c09247798782369a1c1ca25275106360c68383038e1de2446c88d1eda10a48aa488d883a108c7bc488192563802439c94f19ba0d846514871929e0d941b18c6490db21b45ed8be306ce2fd2436cbd917c20d845f64869a17e3ca40b0902490c72d4c6b1485d82c2059c0b48fc890b7216c14482851f25216e7c78287206921267588f52821f043c941475389a205d237cc7530df11eae1b38ce68ea71d4c0f681e515251d4e5b781e315391be650c8a0f03d227e2373c127031119ce082939a8ccf0d9459e454b964a2c2c5b8452f8a0614ba240c1ed0dce1602006c10300190e563658ec284b315dc9674013802622aa112c6270729034e3a989368027089406985fb0be6152c240867307fa096437c83fd0ce61a3c010801302761eac3668667109204c4410887310b621c48eb904710c6214c42e4849911a227444d9047071a223c44b846b09c2499444846678ce61be433347ab912a21a43a4c1310ccd19ce045808d109219cc3d585750af21d243a94849811602344d583fd072a23e441f89730ae625ea41fc3e713da37da3d5c08b0042004c046813b0ce615d42bc89370e930ff44df854d12f519ce446889b208e223c2b983fd112912062a580d30bf617dc112886d1302278c33984810ccd19ce045808d025a04c40db889889030ff4339808b011a15d42b98899090226ac1f193908a97034c2f985fb0bee08943a488d30a6e0354063808b0042004c04683fd0a9604ec4d58def072a1b8447c93870b32150c27c83e71c3a26c23a4c0d30bf617dc010801307fa096409d854b10da150c4d6454b8a6e28f42a5885a8df318446ef839587da4e4212cc225011602340db8ef3025a24446ed8a6b05f222d2112c22501a617dc2fd88d3117e189c77b4225915608941fe81dd01a60344063825904060e54096899b06b6244441f85f70bf61d2437c8965071a25823a4c12d11ee0e3447746f985c21eaa339ce0901a5120606985f7132d0e561fe83951192230c23588da872b0ff446488c30d9a09642b988db0c2e034c0ee83951e9a22ea1cac0d30d1e19642408a6b0ada19ca12cc22504021be412c8013004204ec069838d0bf6216c098888c871b153451e42598026008411282010276022c0478023071a0e641ce8de7048609647fe8ff71f0a0a2c452438d80260084112820102760ff43a4838d072a379c4404749812240240478fff011a3f7c803834d1292250423589548df3089410083fd03ba034c2fb8ddf10da22644e18dfb02621d2437c894a844b0ff40ee80d30d1e23e448882250bee377c43689db132e1524967422581a2031c105884911560ff4488820506b223e4045808f0c520ac411980d31bbe0892424c83f07fa23e406980d1018e081410581dd1092244448388ce92231b343678948920f1a3c24287e9120e21a442e84e11c69241e1ac8013011a1524333812d1af5212647c868f1226212448889070a921b3496748f991f226442b8898e91f315cc2bb89be844b1a3c11288b48f570e247a687ab102a23e27a6c68f2479269635983489317153428f48818026) (q (ReplayFast.packedGroup 6 0x15d47d449e38d5e0b3c16889e2996b2f1c5d08a1b22e620448ba8cb4996f09749c14cb5a4ae2f0a614c13700591026347840884b3187412c4409881230a424246eb8d921baa659cec317411d6693b8758985b1abc2f19383081a1932614c65d0ca6497a1b9c37301c52b4e6168c2915a52b5e68d857b15ad32a669285771a3531d64918bf68e23197c32992488e0b0d9c38881730e0a20ca635c35b17f702b40dd42f582860bd25fcccb50aee32ca5fbc6f5040222924c7c83319a1199e3338c6b0cce263c6544667996e0d843338c7497cb417c7b2815d218d2f56508814316f908b6116827e8ac71c8c00841a18342158a0a4cbd517f62fdc5f28571029234fc5fc473f83ca14f439f4c5b91e6147a616c5750af63452614c57315a1201e1378806961b2c342bd85791a2d2c3656a857715a11f3606687cc8407033c06f820295f3013c6cc4acba3e6147c287806882fb05f456590a702c24082565c17d1e4501a603481bc94af4784474485f8d52217a4fac36103da390c66e49d19aea46dc06449b9985a15dc61448d186b62342404c1d51011269673f8996930f1a1c3458f849307083471781be802300447c945138022144a095c011025525fe0088dda92d700446ca46478022191a4b0c01124dd14ae008852a912f004444b495780222be249dc01118b5235e00888d6925300444e8484f8022213a2a2c0110a890b5e00882d6924700449ce491980223ec2486c011267523f6008934287e300441f84649802219221edc01107b5120e00884829007004440140e38022038a016c011005923ce008916a91bb00448b748ad83c604c445647df8022037c43a87de870b0e1413582df07d52356315908891a318ac05682b0917b1b2c3648d2e90970fcc7168522816f02dc70584db8096148a22fc659070905c61708b0c824b295c691410789b602ea034d355037d01964b081af0276047c8fc4063820e3bb200ec25d260d006e092814e8023018c03480650de61af4355867d003a3af400d80110a3a147c09d835920d2080441e8ec911de212c46a4069803a153c031d34111ba05c4034806308be0f9c2fb88d0916f0d140a948778c4e2b2a42fc14305ee48ca3a5cf272046058485845859d123eb40b0885a88271fac2a7874a86fb155c20940db8112021480e406f816606da033c6292315019603788bd003a0194033855311b903660f6858480cf0df406c806900ce179406d864c86fb23541be884b8bda23421bed34100d2018c4794313a202172c8a54065934a019206bcf8d20c103261ad80ad0c560aca032c0652682007442f854d10ee035c994884a80cb4d0449488b700ca018c064891913ea05c4489890d025a237c4ab40d7916e036406b830f06ca0df418940c9a682019403180c910d205c62a6801c81934d0406c80d70192019c032820b0a9a23f4187837d124605c482b492381b2035c47e830f06fa22dc2a1806500c626e4766836502c2414247ec0d701920194031934104161534489812d03ba22dc99488fd1276237c491431380ca0c4c8288529224924a69948928862701a40338065062524a67eb80d901ae0df445b806f12510c4e189905c925339b403480671252261c4bf8365266225ac4c14e6d9cda01bc2f689829faf230400e43a58a160e9260cc6890cfe1a1434585e725663c3a17dc2fb05f23062777c62707da3bba7e8c3e5244928c61f3855114621af27e7c67d0aa248327ccc5a724260f842df4b978b52087c2dd48c7972e2cba458c8c71162066c0ca8f9890d73f3c2fb886a9f9f21045c446ff8dfe000a7e6c449242917562ea894e9d3b021474e4fc9a1823efc0cb90949f5305cc97246978d361a5a7d1c54d0a493e4e8b585229f230ecc4174f8da29214a48a64847908e408c0758f8c908f03cc0748f92905f018426292aa8a27144c288802c82571a1c09545d5808e46840668dbf1f22087c41785d5108d20be7d1882f008e46840668dbf043e36ac1244fa3808e46840668dbf1f22087c2eb88469f3f196488b4f9b963a0b845bb4f91808e087c1f3824899a71edc0708bd898970134124430b98960c2c6694f8f8196037c27e4c598d9231627c4d2d516713ce679c8f8a9f0f0f5c9a64bd9821613f252bc53f1a4e14f452b4b8597b22e12691c53f14da348c2a38d56982719fc34485e29823304c60886191b1927ce4188411128227ca7c2c9970bd53dce287813a870f26bc343933283c305b40f041eb8c3a07aa18bc317070d1c163c986ed06a219d43824cb78cce32da3bdc59b0ef507860f083869ebf37c47a6cfdd0ef93c0678081611fa13be60af8ef8869b05cc973932281df03bc1a64f338396072482f4d8582623612095c12b0c8d3c460f4934e9e0b3c14857865921b53c163308657216936160f188de9a0b36146c391db1b112bd6055813a94f7186c3098a82940328046828af503c629ea77fc2331e093bde0ca934e99130d9c38846978d3a1a5c6444edda6061aa46534e6788fa399a146c6190519214e2b9885280eb03bc03a4ecb86b23ea2758c54d26313a5e0858b3c959f1bd45674e5ba4aa46d271ac08b1d9521ee073887a80e700c403944bf898e12fa188c4cf062134ae3598d2a9c131bc47cf4961835e2582339c4570ce5380633c86810a5a179c26886d1237e4bdc0014ac581fe2b12337c6930cdd) (ReplayFast.packedGroup 6 0x13543338ad9176d199e023869719c217dc3338d0f0ca635fc5fccd8f24be356a204c5f709aa30c42048b7a872b324c64c8395190510262fb8c311b96011c670869723223274649840919052f560968cca96f72cd46248c3d18a62c36319925e95eb18a441f4aef8af215d46b34ad98ae215e45778ab5157a2b5e5ba812d1d8d2b4e1f1862b23f2332c8fd850d0a1e2bd484d49f39062131c4f94abb8f7a34fa530c3e3096d28b61f480510a4921ce09d802d07b20042438c87110e526e66aa917314f1205e2bb8a5e8e2315242bb8a608e0f3e4c12146679d9e34f22e0c5c10af215ec63c45c1957215dc55d437fa5f22eda131caa10af62e5207ec69b0d3a321202ac0fd00a905261f685c081fb03f42fd86b30026052443585a50c524dec7c989b5271608cc486928b0e0e3e320a4c5fb197648fc1bf80fd197605242fd85a526f6004c72a88f3117a4a2c7c68b6723361c447ed4149808e17ec07e8cbb0c5216944da826304664a2c0a48f8c84c71acc7128345129e03920a4cf651d4103f65bd85fb008e03f440b866704c60bdc5ea8dd281fb05242fd804715a62dec359886b247e205c07e8537159d205e5168c2f1856051c60f41498bf61acc435923f17fa2fe45bd89b919521a74092855523ba35bc0a48813025a09bc3c991f31262205a131c5fb04c6150c5be4ad38bf61acc435923f17fa2b642fd86b310d648fc5fe8ad716f62b4c2858b0d0dea3ec429b8d1f23e61c4c4b79279210e0dba7d8c69d24b2477268fc5a52536149428e92f324264cd25fec5fb117a1a3c5fe882122ea2e2c92b8b86961b2dec34e85fb0d6621ac91f8b0d17fa22f47b28d4296f717ec7c64ad995b215ec68f437f952a15ec5bd40fd84020d647638ea1025a08cc0df929b1b92033406580fd06fe2fda7d6cb1717862a7c5c986cb1c353e360238b3e9da347543a7938497fb184c30f8bfc9cb71c543774d2b9cb6267a65dc6b310d52dfe2d2801327163ec42dc497587be4892445c04d00a206fa1dec5a51c9a0ef4928479187c23eb22f4c2330f8517562bc84088b83189c7778989026e3e321edc57725890cde37a91888643184c30e8d4c808f32d4023832100aa20fc1c683e70a9a37dc36f850d055a4d242cc84f30e850c8665a8047064218a436d83db071a0f9c6fb929b0d164bcc19b43db996a0c8431486270b4a1abc4bf92130b6e20043c885010a161a3c2fd8b8716fe461c5bd4321996a16943578013126a4e2c7c985b91d9a494447e83ed04ba39fc1908fac866f16943578e4d0bc610347ee42638bf62842023c0471fc6098c2a4929484c7011c13183370baa34ac2f44337808e32d402a83e704c61acc3e185bd0b8214dc34386df0dc6148c9a483371fae0d248e08ed084c7011c02a8cb504c614dc1f387c3055a00ac1ed47c38b7a1a1c28e4263808e32ec69582630bd317a465a804700aa0f9c5ba880f1dde08cc7eb835f0f8616e437186290a46200433e868b067607549b681b911163f623e1c047196a01541f387c28bd304b411980470bd21efe2f98b3284c732d4023805519760f9c13186271dde3e342f98fe112ea2ee42b88bae84c7087c1ed87bf04c53e1691283371ddd32ee65a804700aa0f9c35985bd0b821a1c344867b0dbe1b8c3148523066e0d2465d8fdf067604649b5814f26fe0eaa65dc5bd0b4e1a043438cbb064e11740708174866f19ec34486810d0e0cdc08c814f01ba07647c24fe38be628727f0cd2b0be62f345dc8ba30d9210223dfc0e1118a1efa7efc35f1fad3f663088fd89faf3f5c8bb86330be62f221edc0290032484c31483da9fb33b3c6a1869917993f5e2f98bcc997726c42de85a904c6231606680e109f501562fd88c4808f32d435785a500aa3f5c1f385bd008e118c29b8cb500aa3f5c49a86db0b4a0f9c2de86af08ba10342058cbb0bc63f7434583030f2132ee7eb8cb507ce015422e840b0b4a16f411989350dc61b6c3089047002609747058015009a014490780691fb2222e5578817111632ea7eec6af24ee4bdc00d8a449fb7184c5e84047808e46842ea87e10bc53f663378ecf16713f5e65a85a50d5e004c7eb862926f626d42dc938b07da49447d685d50da20c8620383209faf14fc3598555196a1694357801312fe253c90982c724a209749798fad0a4925fe2d286af002616ec94d86db07e60f849298e0a8f23004c2dc86db12fd0e2e1c587909f63494412e8fad8b4a0fcc7054c2d84be193202accb500aa18a449a85a50c5216e451ec3ed09e9015665a8fa90b4a015482384fb019a1f846168dab089611142de92f314793ea626484cb1b55015627a86271d76169491280550486007459ec7e116793e4e00a83f31e473c8c7c6d38b002616e434386810cf625fa1edc01307b6235c2dc4f858b52098c4554f6596fa14ec5c04f23802617042dd8eed87e6235a766c94f272a17024f6c3ed13da26ba764c2cd064d082606780df04113af61b1910292230f6448643339222226a005c6af06660cd412f814b001539fe368850b0d1939b605c8e5a9c87102c705c8f31275376e1f48463008a14926cac04b056534fe060845c8643000c19080e49a5f1a1c4b5851e92df25bc28f497f92fe148a692c4c9132d32d62fb8cb4831f046c0c74d238d1623f446cc3e911b1346e16885e4869b140c2ba834c9a2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c32949078c521bdc8c548fb8f7a116a477c233025a39e2467c3ed195d20fe6ba80638192018c468483187da3a9240cc3e70aa9205e15890810565204e03f8e2f0e664af2408c139026e235a401ce79266604e409b822511ad1f7e09688ce8fb33a9448c88ba8f5f1ebc401406fa5b636748ff80cb03a201ba2a4d1b30a911f0e06e87de8f7f054496d81231efd1d765868ada8abf157c8888a491a051c4616689e28e0f1a4c9d2469b8d363b72297c6a10a5d0fc636783f08da71bd48ea401d8b5a0072367c5a712e91ace28692f48ba31b242e844c180c21302347c6271bb10636079818c8cdf15cc3ec465d811624a2329c69312a117ce3678dd08bd3186c3098c988b4721d496d455f959227fc0f68af28a9327ec5594053803202ac029909a88e320c420880df0743335c416437f8a321a3202bc0a900ad0c1e1b38cdc823b08049c2811b11d103f6462920080ab1534567401f803e03f402a8cb50be60e8402383e70a9a20fc65787c31642282c3138b43168a08cc5a085430ae619ba07eccb5003e17cc023811d029208441838c9518fa327c07e85771a1d0c1e1088cb5023a052402a83e70be60e8400f8047253608cc5908b47168215dc3374211996a01541f385f30742007c0238537145e1f0c6578233168a2d1c2b885e8803f338423883070be617dc02a854906fe08441f1855f14f228cc2b88ec7003e29c22afc0550bee17cc18384710a9208441f1869d06fe477440887cf0d66157c2b885a30ca604b47638d108ca7050c34e85230a0214c22d1cc3d15ae354a108c37f0422205c53c42118d3a4774408868f0abe15dc6998d47186626544c982108abf1a748ee88110d1e31244eb89d91afe3554108c2f71d423b1c01f812f0421152618385f7023a11c434e854923ba350c68788190cba372c6078c4f1afe181c2c3835b015a4a4c763454988e20c1c2fb8055145e157c5ea92fb0a9229ea2afc30708e217dc6e5868f090a204c4dc8ec314d111c602a854d060e17dc02384590d66286c1a28bdb174108463c481431bea0c6c10882c504a61d7423885a30a0a11ca190c5ab08160f5c288895a860f17cc02a83a10ca60c841f3929b04660c1c36586d30bd22cd2183c05506420f9c82385f30742194c2af8537145e32bc18392d90a924a1a2afc0550be60e84329832107ce4a6c11990471d4236cc9bc8b2e864301542f983a10ca6011c5dc83210f7e0f9c0a489ed0e22157a1d0c6131792411c1d04653823a1a7402a80470ca616948238ce10a9a0f9c1c688ef12721f0c657812d25e6178c567862f0e0e1d2417b83090efa45d472d8b9b0ae62ed23a4cb290ae62cb2383c68f090a0c1c409928c8ca717cc02a80470d6615341a28459143a2f6c5d145c18dbe1b84155455f9d8e3a8409682330a461a1c2de42f3853e0bca22cc15123fe143c28f4409a5b61d540e883a8872b140c2af411d872a1efc1ca8321081201543598d110b4a15341c6921111de376c08e43958642102402a86b30e0e0e5419080550a9a10246ed84590bee170457a44598a9a0f8c66591fb08c611648df9349120d0e5602a80470d6617cc1ca891517922d2c1f386cb0c260c1a1cac5f7064201542a684091bb6011c2e08a1b0ca62e843a4854307291d2655e8a3717fa1d22383c91511f620fa329cdcb15a6303a2e0c54d071a169490888ef02390e56670919086430c8459a86130d960154204839515762abc5978ec316550e5668083218be6102402a80470b820e5455d8263064227ca2e0c39500aa0f9c2d285bd0466411c49c8c010b8217a602a83e7008e17a45a38707177517a6337853b0a9228521cac04700aa17dc55a8afb0ca62ad41ca8ae90bd1194e2fb86130ca635fa1cac39516f62f5429b91fb25812dee3a483951b3e2a0a329c5f70c2619743298bf895f7011c02a85f7156a372c5e18bb70d9632ca55dc3e7208e189c8e28abb096d17061f38047208e4a6c2e082331d4214dc6578aee956b2ad461849f387ce27b65a58bc90e0f1b2c18346678c4e27b22f4cafb1b3e2af2204c66700aa17a41f292250b5226c431384090e0d17a62f489f315df2b645778a96961b15c456e4aef8ae62a6a56cc57b0aea2e3a2f4c4091802199c4f9880f00aa0f9c347882122ea475c2f48307166a495c61b8c4110a6311a2f4c04716862d145a0885316990c1e347848b23220bdc33b85370bd20c1a333c40909aa01540238c0f19c217dc33384ef161a2ad656c8ab50af2312256ccb7b07c62b6466591fb025a3b1c5778ae895b32dec29b8ad91d8e29e40988af296f7324c2bc8abc961b2c345bd8bd5a32214dc5ea929c961b32746498c99161a320a333c5f70cce2bd654f857b1725199e20485f719c2303c023868f104245d43338b351836491c62946678cce015434784090bee303c670882122ea13540238c1f253a04b457a8fa2983f327492b8c988ccf10242fb8ce1181e011c3334af587a23eb2333c68f104245d44f98af52322199c6bf92471b052bd664e8c9318f632649358c8c8813015460f8af50811307e204805509de1a3c2fb8bc3153e2e4c5e38e730c6620cc7544bfd9906150c51b4697823636f2204c0550812011c34b89390f7e011c2f98b4b17722a846ff8a1c881317dc1bf84088ccf14ec6ad8d331aa649ac6af4409808e102402a83e30bee) (ReplayFast.packedGroup 6 0x2d1c0a18b9e9dbb38ec81e4ed99fe23cc40ac902c92870cbc1b680cf12853b466e9836c98171b847de81bd039e1f0202bc13900ad2fc65f892b918153b3e330914093cb19f44f24bf98a5a2fe2764c2e1162d3b1e50382e1141d3b161ff80971f813b0e2d48e551bed3abe040918a95bb15448f84729970a1ca256ad37b005a09041f8440f95ba2b521e7c40f079d16a631485a9047e16fa72ac6871caa23ca754c6d111a93a861f688f6922f14f448b4e9da64e3992426c6ad10993a461f689889cf70a248854e739dda2042737c1e315cd1c0e4df85228497092c38192029ccf1a4c5984e5b94422ef45528cb5174d395e2278fd317d1391608d802c9c7f45ec9c04e25977a15e45524d6f87c63a949cf84d51add2136378884c9c331a2c180830312de147c2a2813a987b30f427a4e03966a08dc58d4dff8bf22842199c6ad06660cc26f5cf8b1e720a2c7fe4ddf867206fa6ecc6c91c19278e4f18a069ba725044474dd1867220226decaab026228aa6dac9410d6536ce6068a2b03ca2aaa6d6d1090f01230e09c88c29b4318cc6cfc6a1185d2796343868b13c936763198c2e8f73140c3dc4d8fa62a24341f781390a49360e36487409aff1a9431b8c2e9adf11949b149f38646377c25a475d93e61d7202bc3ef00ad2ff66c485771aa115d64fc8575142d278e11b8a088ebb1d744f18bfc9acf18cc59a4d619c5e01ac6afc105096d356e20a84b09aab029c67445d984ba1762488c0d5235d151648885449a9347e47b98cca9a8f47f43c98aae92570f8c4954d438a3606fa073c0e7013534fe27892049a7b49141d44d37896206bc2914cc5a4ee225c66288ba9a6719e43724be380563f2a557d32317c64ea24ecc40b155d1836277860c8df727642bc86fa816302c440b4d2785ee1b2453548a78a3e25bc453851c8ebb27cc3ae4afb87da2bea4c3c5ad130d278e2b889e294633f3c5184ce787da3e122eac6a10ba9002e181800a96ff24d45bf4cbb8c3a49ea3dcc6cd0f71260e3508ef4834315d40d0445588aa260a4bfccbb12fd1e7637a8ed080cb012c03241c983923a723b9c6a119cd0dae3b9879d06d5347e764833a9a3b06fc08d936490af0bdc17c8b3a8cdf140c3374765819a1d941d540b59c8a02d442b4a5f94be2b7c65a8d329a1f0b741d54d01846e2c62677c6291d7527ee1ad89fa8163012c058478f81c21e3a676c50b16ea1f6c20148118d0e204429146e78a161b9c73f4ce9802a04e40344987860233ba04ec6af082e09f404e822d01c2261a66dd35f0005295e100811d14ad23de47b8811274132ee1f3929a9857184c30e8ae288e3250423846e78dce100a058cc2b016203341404cb58a7a481a659cd6515d6330c3828c8689e713cc3994ca981be1042108c21114422e9c29e8bbc994313845094c9f85a640fa1dcc3b9105d11d6354847485e701341794c9999324b62095c689025527b609689ec993b167c2d08bc088eb11d48e64aa99552321c3528ca095531a9c3548d6093db2aa44f64c998ae215dc5c744f3a69213cc8d04c038c3e1874601404f80d2013c2fe4c958cb20a32649cb010af2361a642c59f08e5320e3098ec498fb2aac2bc8c0c98f32bf42bc8d8095bb139426f8adc94a3395c73d48c387d22dd210bc2171fce3c9c0ac90228a7f14fc52840afa136012c46180af095e033c1e64c379e723fda47dc8fb095d013e0278c36983f07b40f18af6949b307c52681ed15ed29365268c1f1599280e501857914f9057e63c816902be3c4a63ccf2b02c2409a629c85b02b23a22627cd651512050c6534c49950e18cc5444c019802280a279c4f30b31311e0b38f50988336744164209841240f261ed161096930de03480b301964782619c0e1213130c666d8ce28b8f17242e390fe955f1a2c5574c2f8d9233a2615ce03055529768b48a5c983f07940f18d069837187430d8d48980329f40f48a4c97fb15e469b4bf9970a45125edcc07181a2f7c60a86a919cd11e61d188e8879f11e41e7489191220aa256bc6d10db6000c4cf8ad697ab08745ec4a7b97ee0a5455e92d6838b070c0e28269245209c221bca7b088610dc21e8f6a96f74cfc71f8ed8961b139426f8b9095672acc50f4ae9a0e236b478c423184fa08c253dcae9086610ec7bc4a5d9a3a13846934a55944229ec5a74a5194a2138452a453f89ca137c52e41258a7e049257dc51d044a23ca559ca191426285c9358a228a7f14fc5594af595ea17242e5913695eb43dc2e390fc95e73efc8768289221d2ba68aa84411ed92b5e25b84009593033406e8204957b0b7497147d382161f4a55dc0e111452ad61618299083a0ad23e2c7c5088210cc7a94a379b6a28dc7578f5895672acc2a3853914d92ace53e85411aad2abe34483ce94f7050c5d34a799b1207945814a698286325a524d2010b2528de748841d1ea528ce07092cc945f042427d49ffa36240f23e2cf59087644b2167c3af075233b416787c493f71b446fc49ed93da39e24f9c5770ae615ec57649ed844a0fb43138cc7213601340088dfd015e033c07f92232389278e2ba857315b9276654e85751755275e73388fc93733684323893a8597032446882cb112126567378ef72645264e3de84ae92eb0f4470c495ba50a4902047c08f011637aa4a8ce7907da37f412080109253023c04582b08ca7)) (q (ReplayFast.packedGroup 6 0x186c3488a891892367a328c01f0aa215345018a7d14da14dc3288a770d9a140c50486931976298c34e8613150d1a763668db10d3a1d02328c01f0aa2153450186510c0e28243498a870d963e02328c3e716ea142c00f85510a9a280c53e8537198a483c504813b0d26046c328836f14c611948238bcb104a2a1a662c3e7003e15442a6929b17962a1c5018a6d1412184c3498d7f1511013e1ac804e9983142c2018b75241e421a62ecd6711152fee1f3838d0a9a014408f431f863e05425f9c1571e292e5e34f86a51ac929662d385be93c72fac60a836317e525ee5908b07046e2d224b2cf89178d249e4f18a1a91a347fc95785228f7f47fc95787be90c709bc1a78dc6906311647ca458f837625ec07f858e8e731ce48a3842f1ec520761af8d928d3b135423291c48a87012c08d81ab02750c561ad80ad062a23421a0c81d10d6011c1a0804705d617dc5b88b491d921a7450d8ba10a864464829854d1e15207617582451f36247c1a490e48fb32cd43498ddd16c11db642b83090efa1e249688351167628346fa8b568eaf24ec71c46a790c642da334c6370c662f222c7c4ab11f23172038c05b24ea01c2276c05b087203b493a84ec824304849b645138aae464a276c03700e1133e52c8a64823f04ec08f851c899b007c510449d972e4a7a1f8c69119810f96056862b12550d8635383650c6e39821a7c6330daa0d3c4b286b50cd20d821efc28d124e1db21e5c6f30ead0d8641d8cd0862b06f4135881c85cb4c8c3be92d105f20d6c46880c904d60b7c1aa8fe902da07745fd427386c20782110c513267a00b207bc83303ba351a006d17524c500063408f4300c618a436789b50b720f9400092b7095238bc14a86610585000636e800100f6003406680f7055d000636886810cf2088423291bf093a488c00082c3099e109c2f08d29062908867368002838b0714139406380c635d41ad8bfb023602341f880631aea0d6c5fd811b011a1b3c11f40c789ca4d8a031c063018e00ac014801907be1f649cf858b07961472063c063015a0d6c314883109da163c982935880c7031c71d82210d9e018a110c8bb021235ba031cf0d00c6031c71d93212445018e063823f00c50476824920a818f031c08e8ea0818f024406380d5110635ba08ec6cf06b62b5408e8d7502362fea08ec62903ee02f408e83eb05ca0e6c1d1839d1246331433c8681062a493435f84cd0bc209b208ec1fd015a1b3c56a811d04824dec314822101c235bc9118513030e100a6b7c8bb273e0f9427e4c538dee3cda1c2c6930786252c24581dd05be19dc6ba8f17019107860f0812d26461df48fe92d10f520e143d241e1815a0d6c6ba81bd03ba078261bc727275208cc3c982ab0f5247da477d32311de11b2557c1dd155d30a61b180ad18521ea48fe8793264637349d44c29a69e4d440ee82df17f603240b68efe95af1a8c1b38e92956b0fb43138f2310023a424edcf3709e920d62b884871c1a18140ee92ee902b33ec8c2852e8fcf14f472b40d9976e2e8406c8a9f102a286c3f39206902b2edc55a8ba081b32e8406c87e78fce45d461440d9974203646148bc517422edc41a881513b503665db8ba101b22e4c3288ab58a7a286a06ccbb717422f1c55a8b830a722b5c3798b7109ca30a441c860701b2286a614d26317852b5e315835b10263aba55acd63175a286c29e8d6e9287007c43149198a8247d2445d0f31d591ece20d8943242a0db44a6802902a22ba22c3c8d9185113160f285790b0d11be6298deb186d0de600b87b285270a4c21784271e610a4e86984411e5d09b600f8b8481e303b4078902c84af235c91242439116090a05cc13911e501de9bf8fc6800f001c7008f7300322b5c014802b04ae02e403b89190002108414c425780322b5c7b68294800f3dcc00c8ad70da200a4015936108de36a41308293052a0de412b800301ba038416d921708ca46fc48c920b08020c540008ab5053209a42448061098a232c0e5800704d93dce00c8ad700561a0433c8f731c020c542f18d289ee711bc130829505b63db632c831495af38bc03d80cf020a486c56b4a938a9e32445498cae9ecb0d9c17a4f618b4a1aac92888a301c20b6c8d7901a86870d0c4e14f51826207948e845598c3209bc2ac93229d933b245b84acb8cfa1fac1038f510d7a1b845654f518cfa1fac71d850d0d161a1c341855124a2265c70f85e08ef3143433e868714624944287868b0d061af429286df0ef23aea4cac6c70cee1ad44ca423f848208fc0164d1f867e1ab41a449778cf61a2468f897687ab0f545ef4f4b86ce325a7a3c3670ee53ce636f84b69e172dc40f68bb69df7231c0f6854a914b1bcc452404fa3e6147c292850f009d2dee4b58522875b10dc1d68b7a9def3bdc210843b1e5d3be63138f829dcb08cc2f949a5934a46ba502c6931dc9126611b82f90b3e05b49c08a0509321e526f6c54d199528ae515826f1481091e026879b048d2f960a892db002a032c8d0485da6ba21745f28ded02ca3c2a5f2c85d1df23bea0afc15f17c9294e3b88a668e2b1c545294f2ba55e147a793d0011e8e05648224f1396220b845b54f01a15a412c0ae8f4a9def43342178f2c82ef03840bb47398882109c7b041679c761ce20add00f1e02059c0ad8f12964b2c9406e93469deb0b4c75182a89ddb) (ReplayFast.packedGroup 6 0x32d452146e78af21b24419883b0e261b1c7888cf08b7714e46c1428d907a15e40c98845051a33942728539132233ca146c75d0b4a1aac379895f14fa1d6c2dd85bd136a0a3436886e3105a496c4f580770dcd2116518883d8a7615e45318d4f0edb0794738453b8d9214ea3aec75d0eda346473287af9072181c65a83848edb1d742bc84e50bea14e44c88d4c8ebb2b842fa8ad08eb715f43ae880f0eb62ae41b38c89106630ac57184850c663bac55e8ec08eb71d6c2be875d02e61c143bf863318fd1d6e2be875d101e31dc65c8adb191220cc41c87130c0e1d6c3b6853b146234ea3b6cd15263a14e42bf475b95be34e46a58c7b0e0a32f23a4c53d1c91080e3d781a704051c4e348875a8dd3154c37886bd1a3e1b1236ac6510a89047e08f85248cdf0cf4072463f8d26252c2f9848b05be08cc35a910d055515d653e8cee89331694146426396a22d045a28b4b1b5e2d3431f866e84632d9c1188263172a2e6c24c8a310bda2e4a24ccb95171e0e140b88b8d0a063a7448c4263846215cc5da8749173a2ec431986a10ae61ba441991fd0fd6104c356812d1be22d12118c54f0de2142c11885af0932229c20c85ed04c512661188575105a0b241c2850b266e32447158e31034a377c378854f09e621a40b6812d0e260ff419f84990daa2c8c5b088570eda2a4c1af8c7516111b560a3836707062caa24cc16d0daa2c8459d8b4d0eda12641af8c75160d08c62ba8c91025a153c1c2882d0d2e08c45ae8ba1108a051c8f88b48846332442a78caf0a1620b40c28e310de238ac0d29353107a046c389896f07fa1b44518806707c2235c2db84f9121a1fac066867f0d561ab41338230908b2cc45d08b7126461a841b18ad50ef915d62a78c91173615ec553882d0de206942ca4385899a0e145aa8a1b0aea284c2bb85ed0bf2286450e92ff02e115d61c28b55143621142ba8b86908b21145aa8a1b1d622e1a422c4cd070a2d5450d8a190ae2285c6b18dfe870b281c29b8b5514360e1426685ed143a1aac5bf89f90d790e165aa8a1b141a2d54503853714360e1450986210d2221142f68a1d0d5634bc5598a0f1446287c50585f916fe28540b84ab396aa286c2f68a1d0d56281c29b8e8a942b386473f8ab2940f13345aa8a1b070a284c3108691144628545034a1f8d9212144198e32942b2d5450d86ab0bda2872503cb7f140e2862506c5f71441281e6508d8293f328644fc86f314290e1626683e5141e28245aa8a1b0d22288c3648385141a0d8c0f089f9132a384a1c2ca23070a28645048b551436281c493862318b20b24505438587ca0e144fc8a1594461b245078b5514361a4430d8d7706c628321c2cb551436186c51183e5141e2d5450686c914120d8c2f98385124d0f965aa8a1b07ca281c4938623170228221f2c01f14420f944fc8b5514361a447548a17143e1854506839514290f965048b551436287c30a83e5124e2e062f98a0c87cb2d5450d8b8114320f945c3c5f902e12e065aa8a1b143e1854348801f1442257c7548a0b1446285c56b8a0c96ff17e40a681708aeb19444fc857b0aea47ec5094b55899a2d5451881710bea28745b3c6ab0fd52d5650c8a230d922d542668a3102e2282434985f5143a16949158cbb14252d562668a3102e2286429c8a14967f2cc42f88b32964f07b41a147af839e1eba08ec6d102390f3e2d583ce9553394c77a4a8987ce3b0a249c35b1aa90c7e2b984928247048c18f4a498b5a32da34cc699172d2546112895094234a4455444758d9a11d22ead23f19cd14ee29d85d489e7011427942dd85ba29221cac6cd072920a63578b7e87b71b241ed44938c2e124a1c4c61f1051067e0988579033d05c6593817116ce2a245be8b5505f228445c58f6512be2cfa0b8ca1102e22e045aa8b7d03da0d0c5c5417197162d545be83890d4205c40ee820116ce0d8c5fa934e95ab45d43c0417187122a2456a86f102e22c9c5be86a116aa2e1c31986e910661af46a386ad06ce2cfa56ac54f151105c65aa838906b22d9c1ad8b7d02e2319254ac7bf20a12a1e1bb88bd8da2001c9be438987121a4c593438997122e0456a8b67152a07a45c58b7d0d4215e445e8a870916479461786c707112e265088b8b15aa2d9c54a8b89167e40ac5934b8985922a2256acad5164e2a54544854f14222e045be8131196a1fa48fe932316a92b5654491f1167e2c9c54a8a111be61df48ba8b8b248e2e1a544c01f17112a1e3098b8694fb3d8490986292715183e0f483428c170d6466c44c3825a104a247cacb037d0b2635687ea8523366c429428d8d560ef42de41cb86ce218a075c6930c3e121a020c2370b3e186417c826f08da08ac74387830efa0104107856d25a20a44146860b0c1e1e940758199091e0b2426181cb2569164e1f184ef0a9a183479c927d0b2529b61708b7894d3162c76e417182e22d9a367c6cf15a92906717807f272a357a34bcc910a9e1a5a3d7c1a70f5d28ae6618a41028631a2501c01f17952646319888a904b29a46ab4807a55247323fcc13115ed1a762b688068ca3007c2a8865114c6153429b8a0918ce29f4543861d0aee499a328c651003e154434e814915091a762a8865107c6007c5368a870b3e186c5448c490d42498c711883308ca1fe49cf8a2b1321194600f85510a9a29b45018651150a))) (q (q (ReplayFast.packedGroup 6 0xd640208def00660e1402786f323e2050c5a080bb048a03bc06680cb019e03c64ab805d159e2d1a077c0bb048a08cc8f8804f070a050c590835900821bcc3af82c723121e6c4d582a102da0eac1af8727167502ee567803323e2013c1c28143168204f40208eed00ba229405d810305ce25ec4be40bb808207340278385028647c40198b411dda04fc1c080bb1cba096205dc19325323df4024c0490e86149202ec35f0aee47c402784e10ee62d42020c2fd039a00cc1c2804f0de647c41c081dd07220e740e081fd0402010402e81431dda2d045a686cb04b1017614181931c52417c82782bb00ba40e405e8f190176036e4728f9481770a9c09a405d857638a40c983850e763e5406081af034e04d414e8f19203e03bc7934041838207740c98385048a010481c905f209e0aec39d8f95035e37242924041848a07340a18eed168225ec73a825880670d6417e8385009e1bcc8f883810f7e043c6318f3719b2091405d8391073a0804019805d02862c845a488af169a2cec583897b0b3e010487486590ab100ce1228193070a40e482f904f118e0aec39d8f95018206bc0d384ab095a129478c82bf203e2ba483880db00663ccc08340bb8de6043c6318f37039a09141ac8cd923e2013c3df838506aa0afc670824d04de1aa40a19039208a02ec5828b171636215c6f8859f0efa11cc2808671257d02ee109902f05fa0e141428289209e3e541c791c10956150c25684a502be3c64574901f20ca0b040788035017509be1228b4d16762c1c4bd826f21c50936126937311490d56096935b018206fa15fc2451faa3fec0a1897a821f0d64379825107960d52027c04f14622e8437984190bda2e8a027c10f06b21bcc0b8804f080a094434189ae809f05c4087835916561bcc15f85f917423a346fc8ba3009e2c445d286310b4204b42ac8b56821f1bcc7468ba3165647c45a18a99070a04c46f887850c0e0f945cf810f082b17d40b844058bf22e82087d2ff021d0f961f28b7d0832043e518810e87cb151c27284c487730db490a8e3c876f080470243b5910a485421b42bf86b20bf48f886d1000e22f41aa840710261efc1c882bf263e133a1aac813058d0d2e0a183ff0a821ecc83591ff20250bfe25384f481b303645e342fd8de61b1215ec5030e910a3629e877284eb374c8d741e79a3e1faa0efce83166907363488e6683930fb443541a3a32a14720cbc00726b105669918b5a812747943a081dd0a6e06fc292809312e9045e3ee88070ab611d208acf19207e11242e5906a822717dc5e5410f974617b45d040fd8df23c12062cb0f05c22da205dc1c3010a03148388f1920de12ec05d40c58386021402e815d02263de47bb83b525d502568148f2d02b23fb203ac46d16b501c631580ad262a426a004c5790d421b242be853b051a122430e84e101fa01d431b863b0c7a077c65d83950e1e377441084871306479429e853906d20d8c3e892d10c02079c406811509ea00240b6834b032e072413a88eb0a021414232847706de0314397896313962b7449740098af20a3430e84e10d42122403a863b0c7a1b240ef8cbb0e1e260c8f2853d06d2121c30081e7101a18dc29c856f1bba1f4429b80090936068c1e88f91025a043c29a85010a4100262bc828d0c3a13842be86a1091203f403a863b0c7a1b240ef8cbb0e1e260c8f2853d06d2208496884870c02079c40686370a7204546ee87d106c611fc0c98095012e1c6c0388009022e073413a8527057a1fb4790841521390af683684151e3509d629a83b908e507363648cbb0a7218f431b86a10cea0bf429a8f91098213fa08bc50705fe045a08ac193057a025c0cb909f0fda41cc004c1cd25061da4004811504ea0d5215ec48909363f1427687f11ef5077e14684890c3a138403a863d0c7618dc2be86a10af203f477184f50836077c72f8583145e1fa426484c70dda3b4c76d85ef076e18e420241df8afa13d420d81e503ce077c15e84c9098e3b4c76d83b7011220ba15ec4f5083613ec6dd810501fe3a9c6e18de900b621ec96e82bc80eb14ec2bc86a10afa3ab4617888b106e1a4429e85390e16198c7758ee3118a132c32784fb0b8604146e1807509ae1c5a07ec633185e3bac07e8ee2851b17a4146860f0a76320c373883324c636341f28d788bd30a3430785790d4217a4309863324c630bc41986910d261bb42f78c428bd30a3430785790e26186c6b881730bde1c14972877f0dda17a41b186550fd2343480a857e8e271b2459a87130d26245a389ca7515060f963488394851b0a342bc86a10d921d6c348861b0e261c3c61787e906c618cc65a83e514951d6e307853b0eb6363493188390c0e32d4542475b8c1e0a342bc8d631706139429c89910afe1dcc3f483631a1a3aa460787d88dcf14ec2bc86c90dda1c4c2f78d728c1f183c518828d0c1e411c29d8bcb1cca20e43038cb510661bb42f78a770ca2233a307c28d0af2183c2728539132215fc3f491fd03262cd44f693228c1f183c1b183670a761b9c419926319d631cc4af8d2c8dcf0a348fe88ef0af20e140f28e71166906569d481952645183e3d7844c851b1b9c307828c8dcf20f42bc81930d921b9c3ad8c89106620e4389860714bd1d6e2bc86c90eb614f40f28e8f12be31ea3adc95f14691b9e2bc86c90dce270c67887130fd2) (ReplayFast.packedGroup 6 0x3c2a08171083200cc51881cd000a00bc17b8031009204c46f8877d00ba2f045d78bc90d9a140c642405d809e0e14007854102e228c437984190bda2eb45e18c9d0081012657782f7153e2a8454b8a9b1546167423587b880831b34329403585ee2a745d58bb9176e04c46f886cd0a0616743b0403180de47ca017c04f070a003c29e800523e22d1c0178697105900be8f8804f070a003c379854102e210645188262801f00141c2804f0de647c40178357006204b48ff8941006a01bc00785010d0637e420381cd0082217c5a28b41017e2d32020cb2103be4a22007c0310de600144a08379009e47c48ff838500821064132800f16422ccc0a18099207d003e018804114621bcc20c800f005e0d5c01a806f15b2013c8f8812d1b96203c94e8262808300c401786f306ae00d4037812d001e0e1402791f1008201245a38b21168a2d0434986cd19750126024873f1be22eac3be87cf1bf62efa024c143165a2cbc0f291cd0c6a05aa020c0310e660b1c379802f06ae00d40028f25114d00d68be8683058e19c43994031a3e23cac8f9802f06ae003c0028385009e1bcc8f88031028600d47ea8e29026245f4596804103323e5407d85248083050c80f87dd039e2cbc1d28bec80631bcc018841923e22d2c379804f070a003c590813100820122018d1f105fa1bcc0278385001e2c840988041169200bc1ab8e0722fa2d047ea814123e62d14141838102e20f4c808939510ba3c1c0ee8391073a01b48e8815b200a0aec1b582e2805f003c1c2804f0de647c40178f2b00622c8409882bf00833a345188b4b02e20ee47ce4031a3e20bf40278005001e00bc79583850de6050c0188fd5026200d41ce8399209e01047ca87bb23a50106714809705162ca43b39038806b3f54817885d033603044184031870a050c5828131008100be0078005070a013c37991f1025a47fc1bc89410e42017401a8143207200bc0b88e8d006100be1bc872123fe0e140a190391282017420c80a1005e2cca050d1ff070a050c1bc841904ca40fc4a080998b961724835875320ed00d68f886f3009e0e1400791ff000a0de44a0872100ba2d2404c8419006902668f880050de6013c1c2800f23fe0de44a0872100ba2d240b885f11d1a2d2a02ec12d1d1a28c41c3817106da197402e8b41160e3b145a5405d82860d2c42a8f94801f00141c2804f0de647c45478143001e04b48ff837900ba1c8481c85891d1a28c4550834b02e10176002804f070a47c45478143001e47fc714812d151a1bcc1ab917d00de017454d406f800a11c202ec50310bd003e0028a8d0d2647c454782f7009e0e148f98a9b00ba04cc097800f08262a72007c1430d5221fc43e91cd022e201c3eb83bb0e1a37d418d82c50432003c91b85c504a501761c28a8f0286010622c8fd4800b1bcc778804f070a00142a081710de61064518853d008213cc5db805b8bda2ee2020c12d008247c402783590f7e0e14002854102e21bcc20c853d04e24624308805b16662d2c5dc82f7076e0804118805d14d5016e027812d070a00142a08171146214f402d85ed176d017670781691b49016e1ac805b0de601048f8804f0f7e09c48c48611070a00142a0817114620edc11885ed1662349c5e3405b809e0e14002854102e228c48f880498bda2d22020c04f070a00142a081710de6106451891f1028600ee5a480358bda2d2a002c359070a013c37991f1000a3a3451887bf102605c401a81430bea2d2a01acf190f6610bc83540338d4a1aa45a54005806600145c986f30bda1af43558b9480630d2c59f802f9a022f02002d1f108b2017405d804106b2064c17e8385009e47c41c0902f006a0d7c1c7904f01e600ec00290390092030478c80e9053a41140c0823b19ba351c3c54005870247c417e803301760e3c020902f209e03cc0028283032648643af903f1e3203a415c82a701b50016141904f032603340508f95009240e4451903f05721cc4171802f000a00f40188777049241949748787022a094a024cf95209e08cc39e8c9f055100ee05d804909aa091481c803506be0e14027803b118e15dc1468964807702ec71480330c5a0cda01ac0bb00820d6445280350092042c01d80c10e8606fa01dc0bb0082229401a937f06b237bc024889720ee00cc3e9821d1b764bfc085824520720e1442e80e9007649a2024c24520721b4c83884e1118d00ee2418e21208a06ac1448f94806b010445280bb205e38a40c9828305ce00d403790390076012478c80e901da0a8c14b8f95208a026410982148077010445282e7009202ec0208e29114a01bc81c82e7006a0a0c817905f038e389c0e6819307023c6402d80ed01d20a8c14b8f95208a020c04c82c100761c7438c871f25ba1b5c269807308ce07cc1e984fe81d302ec714860a80df1bcc1509188806b00bc8d08f19006a00c481c829f1f29017605d804100660d648f88b21169201bc22c8e2900ba2294074823920720a8466c405d817647c422c80331682010402e8b4705ba2d345a8863320ed03a605d804123e20d6422c902f1c5200cc037828301de2d240c988a519b20a8c7ca81bf01d202643a1871d1e324b742fc807280df09144bd903902a2005403740ef817647c406592db01de09144bd903881df033c06580cd006647c45a08359008237bc37980f08177)) (q (ReplayFast.packedGroup 6 0xb5e34991a9239e0a5a106c26f0dea27ec0338bf705e6083216ac6a306ce351c4c742d186b630a2020c7cf0f120bdc02081430636173c29940f381e6020a166cb0d02e10b1e3fc8b2e858b155427a8a5d024a44f2160c3591a3a23a203ac8c700ea2cba15fc2d11a1d0aee1f184b0851f0e14147817085471ce40b840d781ae2e8c2e3831285433dd4836815d21a90a7629c877282e707940b987e683cf079c27442978d9a1ec2149c3e114b10a3e08382930882109c5f98f02851711bc5828b0715162c4439f8b148437143410d42898bc609c693b801a84df00047924265929e4e542df42638c4e4dda041c083249d094e0419226849b39f4510423d94da2c7a11dc6af270630b42f04239803e0262118c3ef11e508ae3c680df029d0866484874a842b0b641668152842718cc375420d8c52000466d41f997de4ac460441f3a2fa13d20efc31523da27420e3d2a71625050630f81e90281067e143828b21c101ae1ab86f3125a24cc002895f0cf614dc0cf83af07520b9c1af81c700d6230406189b5070a03642f681de80d701ac4da8954838f0d5c379895f0812067c1d4835f075e001429b8933038e077c1c241c79d4643ec2e483850a5a2d4a0cfc0050a6e24b433d867912be24cc3798357038e0e9c1af819f070a077c2f685f501b205c431485b90a5a11440d041df96962f345d1814305ea19d44d141c7925a19e40e382a10735071e499892d0cf600144da81c18aa225520d0c1a11d9e44720d0c6571f3d067e00285531e4a25520cec5cb2269066e3518ed683332c043198b0283231bd43e18a5682bf32542ac415b825a0c520a0ccad258d03de07b8d08827f19446654135986a2adc04b8bd6823b39dc5e540c78722081a044c7fb0c11021e0339212810b1b8c2568d428107007c043811d1142031c4b8813513a6021404480831376140c0d081e310f104d6043895d023a021c4508087027e04d44ef8c91025a056a09ac087026a202c3a392d1130a021c4904135818e25c2043c15f0112021c4ea87ff0d6a0474042813515fe05044444135818e04d20a0c089010e27543ff86b50c8a02140418aff12020e140f1814082bf031c042808712a6259c57f83630d6a26cc41d844c828304c40ce41338a9a151208ec11d12b204740a08132823b031c08e815e83030b841b0415f9172021404388b311c62bfc1b187930f5223348f4884282b7056c4904135927a2614481411d810a0224043813506b604748348181053a0644847854f02bd06461ad811d20d20a743788f37010a021c8c081912462100495284070332037c2c88029034e053c2a9908d21164064042808711964244717841d1e3e21640b0854f2125064608e835b20d206640fc81911921066637885950b2e154c46541818106021c7d9854f03020224041835b023a41a414b8fbb0de216542c881f905ae19647e1418183021bc408e8f371b4e4a948cb85110805060637881810ace2fb43ed886e8303412483f91e0823b022404180870da21cdc0c08dd5023a378a0c0c73709b21b44056818105aa0a0400180e1080106060438e98826b1bc40448083010e04d439b930d1baa3a54985923b0b2d04d6063813482bf1bc40d38594826b057c0c08135146218b209ac15f0aa61bc42ca90690de20214041813503523e820c0ce0902bf0214041808702be240c473890107121dac9688aff1241057e2a7818102be24fc37885f51d1a207a0c0c085011223c4476898502b61e6409686051922159447a415f8106021c4c28797041e0e2445c40c7818e04fc0acc54f0009047683f811c82831e5c2b6808713ee02244ea89ee8267261448d40c78266050406389f70266050406389cd010a02242b089ef0112366a063c08502b2031c0af8861089e1f8c35a898510a1057e0638571051e02240428561010a1f8c32286b5033e26140af416b8aa200120afc00502d615440af8b7c82d7106c4a2815f8112201c49286f311120d648c488130cdd031e00285370112154448580c71209056e512898482b3219c48780050de60214043855112f2251c4c2822b0f2a1e5c3cc8233239e15ac2b6856f2646067c096889302b239e44e38be7138105660448083131a3ae426e823d051e0f445609188828304cc4de89a9010a02245978b5b130a1e643028564826704fc4598133115202140448087130a08ac3ca87970466473c2b5856d26462034096814113aa2f9c4d08e7913cd050611989991d5239e470189e0826702240438b2f13be04cc4ee413f8112021c4fb891b13de2564099c98513d21e5a08bc1ed17d104561b88372821f056459740f9924603ea03dc20d00f603e40df410794a23b62081d3710191014e315805281f74dbc159402386ee1a9a010c023004202ea078cc9b1b0235cc6c88ad719a903be023809881db482412440e997c6205a06dcd2112e502fe3e28170817700b4690813a81432cbc504854903ca2ab204cca4d180101be53582f916c501b6641939700c648e202ecdbd17ad013e981869b1ac9012610f8c4a806b231c49381e50b1100ce2928045023d00be0669374801f03049a49273270206ea002c04f0de647c41c28005001e14f42a08171146210640e68033005e47ec3068b2f006a2d1a017c04f070a003c01786f30a8205c420c8031966628c42f68b30805f47c402786f3070a) (q (ReplayFast.packedGroup 6 0x1b445ba850b1ac63e1c23d89d71bce00b408c8e9b013e0d24107800a813f0d5c08a917d066a0cec1cf93610b8101161f180450da20ff45ba850b1ac60dcc04f90470642379c2c380a999c2142c5ba804707621194607812d123e02a45b1830d00de1e0c63e8c930d3a31e2054cb3518a2315490e8a38813f027c1f180450a162dd405486270526098c43b854308f63aaa054c0451ac6245204fcab5048901161db8045062a05141f1809f208e189c13188772446038406f814f015236fc05785230d062794152838b069102be911821d061e49f402387288153189c11283e31df239e440880ae813f01141f183a707720f8c15d808b076e12bc36f86db0ffa011418a8145003a118c22e82470ca2103404f8523009649f418b91bd008e0afa04fc537003a1abc0458c0f06e6050c366868711e6178c054809f0682421412f86fb022a0bb41d5847f090e07748e786070b0201d21dcc31512290ede1db86271f310ede02283e3076e0e9c25743b7876e143418a83e30db6129448a8019005200944ec89b8876f01141f184b1074f46fc22e4045862a0dcc1f180c114c2098c25886110dc6119402283e3018212c41e691bf04c608ec48a40458182050c06791a1008a148c842850119d21bec6d8431587c63a04338850d062a011406091a1223e12c218ac55107c6118a10cc24505d6249c76390ea82fb0914175817d043225944638efb1e2615c429e8dd8828b0f8c0a286710aa21ab4341868b257612bc36f8e8d0a590afe122891f06290a268238340828b05141f1828908ba46fc43b8340851303041318340828b0a240a280450fc246820a2c28907c6118c22e8517237e13440a284af05761ff470086df0116012c93e85d3057e192c3238de71c850a261f185230d6619f434186870d164aec15d80c108ba1d4c20685dd25ee0a2415243898d16136c47e4387987e04c4575407387c6112c4c9403d87c642e4244841b14c23e9422b844b007a3ca485d8e47097a01ca107c50b02d60e820afc59f26461e0c107823702bd0d4e6c88d8d1aba3c746d0431780ae25ac705414f8672053c287852285eb298425a845722f10bce0e881b68593132413a42af93e6132493f429da4121d8a127c36102e1060635686be82d7075c201414383022db417983590592093c0b582f50f7e0abc2448171053a305c5978c390286137418b429d853a0bd45d5429d973a0abc1c48bb502d605c426e8577053a0d7c34984890de60b2417988bd231218442dd431789ea41ca127c389000a0abc17a8a6f0aee122429b824f17690bd60ac838885cb28dc0b842af85ca0bcc0a48bb5055e0b246648c8d14e2051c6a942e7835e426a172c2c918ee32e452d8d31028e2ed2164c38912be06045b642af82d62e1a127ca6f14ca296c270899114e905ae1c4816b049e2ed40c08cf718da291c0a38caa849f06045b68add071107e61f083f311f9071e0dd8353055d060659682c905ca071c0c0857d03f22ed4349824f070e0e9c91f82e10c3e0d8c4ad89fc849f0b240e38385030207b45da838905ee1a8c1b282e7062e0bd4119824f1aa628c424c43a785920b9463042c983f206041c28bb503da08dc9c78b58838f071c2f68bae838f0e140c081ed176a071c17b83651c220bd43d391751b6e2e8a0e3c2e507120e1c6478a31082906061c481c705ca06041c38c8b14621bc42a781711d1a0b220c0c1f9176a0e241d381811e9a130c6f84181830235a21d3cbb503f20e9c17091c71ad50e9e5b38388859317d464741c7975607e411b85af05060e041648245038e0bac19f90e4870f0b9464642e785ee0d9438441f983f22eac1c281ed176a2e741a18b5883f307e41c3817105ce17e41724387871207e41c382e785ce0e241c0833f11810b9e5c38bb5070a35c464682e71aa507e61c0838905e616bc17281f90de20e9c03380630dd22a1a1d3c3850b5e0b945da8bdd05ee2f741b282f518090e961b1863e85cb0b94164c2c907110b961728bad03f307e45d582f300c62ed41db8171263a2e3c30e85770d921a4c8dc85bb14c907e61c483a518122ed4364869307020bcc51381f90a8e09640a48bfe85cb0b945d683a702e20ede5188388874f187c5da82f3074e1a4c5d584e50b762e721d3c14919310b961c4838103cd04ce46c813283bf077c172438f89be05c2179c385003e0bca1c3c6ad02990bce1798c45176a0e1c67f8af10262078c46f8cce85e70e1c0f38bb5074e0bcc1c38cab158e002467b42f3874e0bcc558838f18410bce1d38a9b07722ed40f483b70c22184c666834305f20d8c17988ad0e1208cc6a98ebb14e50ede34986c903d215e41db43b983d215e4349861b176a203c1dbc33716b10e9e597838716b633f45768bb506c622b453743a5946205c21c3c387074a011c5d943a592be0e1a1c7cc3900122ed21c3c3870713007c5d94387800a153c5ce8b2d17560e1c1c2813115350e1e1c28a9b0e7e32d43f491fd264631821b9c5931bd90dae3be91fd22ea1ea422f86ee86c317d42fd8bca86ab10c40b841138bda044a1a5cce30c66337a19bc36307850c6e31580ad08fa0f5c25a41df825a077a18acf412152057481d431385f2174207bc6370d3e03da17ec2e127250bce9968995107503de1b180f726590b9e0a1904d0dfa28ea171cdfd1caa234a16ec693143d) (ReplayFast.packedGroup 6 0x148c2878001004a0d6403480ad0a4a14dc09f801f210a050c60880f100662d6c17d8825192e29fc6c440338d9a20d414b8c3f19862714603402180020524012800100420d14019862b048a43b401bc01f123d00ce00083e311a20d1482c912f070200ac09c8193001e106c69f91a11eba00dc0f782e7218100961bb806480430f8c007804700424e446c78a610d1e04e429b813709aa00b40968001004a0d6c0744025a10a007c607803301522d6c17d8d87192e072c606402182720004371862b009200940aa80208093011c007862b04fe189c8ec90850c2204e4096800107c623440a18d8f0daa14dc00f804f006601240298e930f02478c087405383ba250c1ea8053073a2bca029c3d510b620942b88dd8809304b431586270002003c37186df0c2204dc41589ab00924d9403b8942808f04b400083e311a2003c05681ab035e06d402386110dbe189c024835f1286076c0294049a10a050c00f804f00663a4c5ad8b2f1b0e0b5464b4047827204dc045802d0daa363c05c8001060a012402383770b5647241c9801f17f1012600780ad036a14dc0d781ab011600041f188d100921b64039868d1c6e20442d584af210a303c296801f09aa2e14054882520f101ce0d781ab0146022c00083e311a21ac40ed840b079e038c0008065068a054c10a8d1a80cb0d1c4a1912680931b940ed8053068e3ad2023c08b026e02b405c81b5035e00041828377008e0d1416740478002003c1f186d90e9a1a343589047210a092c607801f225e43b42d88352808b1b3423f84850e021fa4419803d240e2afc5758dfb160500f66c485cd1b0d008e6288c9b1b02357439f8afc801f003c8238023181e01148fd854d0ca214dc00f92a1007a1a440238e2523d61fa472d40479b6631f46068dd9182900f66c68d811aba2bf463c876d1b21008e00f83e323f615340228ced0002008c2858b75074205ac62086510da20d5c8be803d116e29e493b839f24e623fc5a98199069607947a5403d80020d141f18b7523f600f42a1882c807b18ac01e4023803e0d1c04c8207004501168fd854d0da20f8c0228ea5013e314a022c01f008900ce0198ce2808b0f8c5ba882d07fa230c0078321026e00b44b59047000201149878abd100a0b642f1867f0fe9011602391fb105a06141f18b750a8606b40d28193001e411c096865100023104244841b00a61b7c79c82f50092112c1508065008a211c7cb90670766026a022ca2b189e0d9c0224065a0c243240ae8f6680a70d1469e40478512003a022cbdf194a326c0af8c1c8067315c6c88c1502be365a007c3e3122a26c40a48cc08017007c5d340018002003c022800b1ac60d02005c0450002002c00784f107c6011c1a08db51d02154491680331d1a1b7c84d403387c6011c022800f00020d042a880331b6a0ab2023c00f008e28c41a485d4808f050c36680010016003c17584ef09e213541a082451d0219c42a88137027214348d08219008e077403281b126d6082c05d81d3054a089c607858500a62594463854b161215c41b18ec123c9014e1228f4121e2058481d40478002002c277800f09e20d047408551043204e48d08245008e42a47a0816921e1011e17588c71df64374859853d1e25003e000800b09de0f8c56e804500a6147466591fb00e60d640078245008e288448f8f4121e205840b4903b26d642a2039c12d008e1bec0a186cd048a3044510891f140a43c4597853d187d014e56e80450002002c27784d50a6e014c0398047182101ce84280730153050c2b886cd0e8101ce0238bbc80a7002c3e48001008a091456e84ef07c61b441fe8b750a16014c6f380a906420c5a029cadd008a2452026c31d1c9d01161f189b1008a483c026868e808b089400083e31002095a000c00b09de000402287c90aa20d240728c530692014a038c7110f6d014e10380ef218101161f18ccb23f601c4022400187c618ac9c8835700021474341917d00a602b46c780fb073e38fc23c405380022b4a022c0531a910006328800b0f9200040228073013f02b41ab862b07c64e442758b750636230c4168137030a03e40164073815a0d5c3158493010245f4081804981020e7c1cd847903aa07c2022c00b0896194400083e315ba13bc022804906f2145c04f818f00e5027e1ab862b09de0ec425f881680e70f8c00584ef15ba00043e4865108960d5c315939109e213ac08a8db526b245f402284890836050c37d80730fca0acc232839f073602bc7df8fc91eba44bc28480e680e701241bc83e3001613bc56e80010ca2112c315939109e213ac08a8db526b20114055838910e6046448a86af013d01261f1800b09de2b740008651089618ac9c88b750a46050c37d85010a1e02bc23284b5015621cc5248914808b1cb45ba85230a0219f434380470df6050c31580af08ca12d402485e70a5a0472000c00b09de2b7431583e3272213c4275811509aa24e42d489510002018c72a812d23f214dc72886cf1fa214b41198119023625dc670882d008e2e146b6814522423bac32f874080170f8c022862b14c2030400588fb00e611720a2cd0523c60c2a052cc3f15d63d44661400b801601143158a6107c602940bc40af8d9a15748eb804707e22bf46288d811ea23352052c0c1074d002e3579047008a18ac53080a501560f8c9c881791d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x564214842b0efa37c2215c15922ea2f1c7738b708853342c7af8d8a8847104c09681590bda108a01dc42507ce24540a686ad0075109612781590fd6104c34a86ad025a1094213c4151695109620a842396662dcc5e684231be1079e0ac81e688470d941b5442189d2004c2c5851b232a133473e80e5082a280c44f841f10d60fb43c885a2883f009c524815087c746541f18f5b07fa227c89943e3a32a0eec1f1889f1ea9058689c8f5702d2058485e936b20a90df6263837c883b15c42b9820e87f3028c02f417187f205c21fdc3fb02e1106e20e81708833109c0b8440d89ce05c2204c42502e1101e2118170880b10a40b84403885a05c2200c43502e10ffe220817087fb10bc0b843f1887205c21f2c43d02e10f8e215817087af10cc0b843d5884205c21e9c43b02e10f3e2728170879b107c0b843cb887e05c21ddc44302e10ee62a08170876f0ffc0b843b58a7205c21d9c55708010ec62ab8406875b155c8f041438806050a1b7c36f02850e9e368814287431b8c2c7439f80921e7210dc3e104350e6e3ab889a80ef075c03b439383d207aa148c46b05210a3614684cc8717018c00f42fd85fa0d8c332866d10c50e262708246870f15546c743618aee06c2143c285041a15ec0814285800205c41b08840833f0a1c0cf8faf050a3ee20cfc19f1cf50d860008171247e0d821c0c001170d0406060807f0e660404065870286e73bdc0b84369953e2cc450d8bb71ea22d721a1cb2f16b6231c2f942f7876a05c216fc245070a1d3c28d828a855b088c076413f85f20bdc09f409f855a027a143d0e11f560a1c87342dd965e0e0c5ad42d7848e08dc58742cb81c6039c16e81988443038c0cc81151306002a0e3c5bb02e1061e0c38142822f00040b880ad0172071c0b78b5b04d214e416f87e910663ab416b86af022e050c368850b1cb220b46f382cb212e30ec0c3852b0441045e08b84cc85bf00040b880ad0c2a1b2c242857102861b442858e59105a425c47e8187137217c450141c7815a0d6c1b4811f04ae0d8c632834313860b7c0ee88330f26071a1b4c00106b6185461482f903be057c11985f31d0e15c41e89313028509fe8fe8793001d076e2bb89828107167c30a86cb04fe05e410a81db04a60954350857707b608bc17c85f30e1e190c320812d007e460c11a83690126141c28284e301050dc600081710bf2052400fc01f17890d7e00f8824807b007c01e434b803e0d2a1a9c01f19650c8600f8386858b007c1624135803e04d202ec01f00b9093600f824c809f007c027406f803e01ba18dc01f14550c5e00f89e2862b007c1ea430b803e2ff217dc01f14b90bd600f8c1e85db007c60142e7803e306a16cc01f17b50b5e00f8c3085ab007c52a42cf803e3e6a163c01f126d0b0600f89ce857f007c4f842bb803e4a8215cc01f24710a9600f8c82853f007c4ce4295803e2472144c01f136d09fe00f896884f3007c4b6426f803e321a134c01f1985098e00f8d5684af007c61f4255803e32c2129c01f1a0d092e00f8c80848f007c61a4219803e34d210ac01f19e9083e00f8d40841b007c55241f1803e2b920f7c01f15ed079600f8aaa83b7007c61341d3803e308a0e5c01f1839071600f8c708363007c5de4199803e2f4a0c8c01f1819063e00f8c14830b007c64b4179803e344a0b9c01f1aa105be00f8ce282d7007c6b2415f803e36220adc01f194d055600f8cbe828b007c5f5413f803e31a208fc01f18ad047600f8acc8233007c5614115803e2d8a088c01f1605040e00f8b9881f7007c60340f9803e2f5a078c01f163903be00f8ab681d3007c59b40e7803e2dda071c01f169d032600f8aea8187007c05e826f190502f600f93968173007c5e740af8d260502036c01f00d902a600f8d6718ad029699081428147142c0a1409f875a05c204dc7b50a450266096898a81172dd40a1407396f61a32034c4b5096e131c8bc877517b1019634189e480bf0ec40a14053905a050a00bc0530db60d6400b82b30182014c36d8359002e0aac9b082b3014e03241418381052a039413c805f057201940e292c925ae05bc12940658da20e041c88255000609a420092171dbe12e412940178db6014c76583590222205c032801722e1019636d881709b206ea029c08101861b4436c8359017a0eac06082c080931bd444180491e4a018c4fd8065032208347178069053e0a5453d92d706e2014a034c0491e4a1a044da40658092220c5444053a402125a025d2010bc10126567854d02b221aa023c6c91b6211a46174045804e158a020c693104100ce5b885ed16e5008e446845b02e100863158a40801f11b4991823302b500060078551000a000419f800f0aa219c433e86c2801f007c011800f0c4e00841f1851d1996047c3438e2c801f008c8238bcb000228440078143004200cc51080470a6e011457b8c971aae37cc28180410ef9011629b8023001e050c01080331442011c6b68001014a0114232887709aa26c42bf8eef046616cc3f44045900e37040f28abe8047003c0a180210066288402390851b6a35b400083e31906008c315909b008a02ac29b8d48808f2cbc55b8c2302e630fa011cc831442008c02382c700ba04c416b8abe808f320c366929d169d00ce01986df0c1900ce6f6892b009615346a480219d62052400783e30042) (ReplayFast.packedGroup 6 0x93c48a804917f5049e11f89b48217042c26686f50b2e16543e483451a7a0d6409387ed255e050a093ce7d19ae014a085d37f03f60d140a981d700a503ae000886a816b09bc07d816b11b609a2059c04b0c3e07940a2834d01f5025609f830880bb0e3c123404b816a042c0258159099a04b404a815706420ee414380b30d921a84074812701ca09340bf813d03aa017402980eb0a06180c298412780961bd408588950b2d02d637a810b0b2e04b4025809502ae056426683210f9a21d40b080b3024e02d40b19195020a258489d4163825a093402a814e82c3091c09881f082af05649c2820106b238bc0dc81d50499025608586f50b2e0564266804b112a058402a86f50b2e012c09685230cfa1a0c3458d250542025478d81571e690256096840702c602520b0c6f50b2e012c44a8159068a048c9708329064a02040ea80530d9a1bd42cb804b02b213342ca853700aa053c06580df113a4dfc5fb8287064202cc02e89a70c3e0104074413b8276434c1fe8f30827710641ff8f2e809704b437a8fa30a9a0e341cf810b00961662086c6330171042e0858159099a0804059810d0171049e0ac80b905220e9c792886a821b133434986330c260c843508287185d042e0ac80e88167047c098811080bf0f9c90a802b272a0bdc28a807700be1a3203bc2b508320b0a02fc3e700564e5420a9215002607e402f837710e20a8a02fc3e700564e5417b86850a2a146c90a83ed07e61bcc1ac918900ce35ec2db822d024e01dc1d680b324f2017a059c415019e087405980d382c22c62066c3e70d5603349ca810b0779033600980cd07c20fcc1f380390d560ef406991af157633ba085c013019a0fb41f0895f03f2206c1d380e524c20ec400140d38b4a004c8d7832324960ef4070821d0dfe0e6a066c5190a2a1de201cc6ab1c9a406c2d28c19093a1b6c36f925b0d1900ae01d80550d561fac212803b00aa00ac4af804b01a61aac3f58013027600e444f8a49005a243412481370aa220fc02240398076034c085802b0026015435587eb0276219447e895f009646543a7824505d609dc346822d12d634bc4648a69113e05840db818303aa085c5c38ec880570154085803b0d56227c01580e109963fbc2f286811c7100ae02a804b01a6042c01d86ab232a1fac009802b0d0216b4323896b1192011424484a902fa40f427e8bd9037e03341ac8d7504f64b6c464810d0fd60dd459e829d02c221b401c8b870cb22fc48654183970e28a20bec64703060bcc095402b80aa042c01d86ab232a17842f382db005609820b0ce8907fa067a09dc3d907ba13d2015c02b0452089c10f922f1b461232085c03b00aa1aac343889f0bc2179c2658e1e8097015401d86ab0fd6042c0008445118a04ec343804a8277042c01d805508a2111474686d9000a1aac3f58001118a2604562919507a223240968339255a058406784c70996017c2f28dcb0fe60bc4448813a82c300ec02a86ab02161fac000898108a23a3446483391b7628bc09686e10dbe0014562919507a21cb44328dcb0566017c09dc13b2152249c0e6817c827700d42af80a10ad22802085c89f00aa00ec35591950fd60204085813b094e081c499839919b104ee08484f70409042e085805501a600ec35582090276257c1fa8c19078104ee085813b158a015401d86ab0fd6082400288d502c2145428d829d006a22c2104c05500761aac3f580fe82c301544af8385151e2a645488147154d04ee02a80d300761aac8ca87eb00263afc09d81d5000a24cc4af85151832192439184a711aa0e5c11682de82174654085413b913e015401d86ab0fd608248ca80ff02173cd41fe90d481ff2e1c2af40399e023edc85680392005034e02a803b0d561fac1f483ef09e9015602a83e907e621aa02ac05507ce465407f80d3068a0f8a07fc3ed07ce00ec7d484f9021603fc69588290b6e25fa02ac865003e1a4406984d507a22e1c000813b0206066407886c91c360154106413b803e2e1c222803b01a60f6422882a5002604ec48680491492013c0748b870002040c0cc80e70596038c1b2836b0ae6104c6f8413b8076007c5c3844508a2114c00984cd0276316c524841f085904ee00f8b870002146409d811b06de02e408181990522002a02ac0550681034e212886b08a211140b0800109f6293c5178981063e028c2878519137e062c106821101a50c7e21283d1063e219402f431f803e000417384d50172000420e81030d9a1a4439a4161884a00ec26a83d1098e132426581610d5e178443586870172000402f8103063e11ac3e391d7036233ec0054161884a007c5c384c70842146402f851b099a46540008103017211ac1a28160885b0d1448944218076132426585e501c2109443582610b5a178433e88c8862b0c540c743e388420f8a215c3b5111500ee01d8a03082a00ec1f3891488534c4461984fc884b0f9c51e403b807610a400284250d222e1c2f6861b00022dcc5e68b9517720e14364857703da0cdc5af4425885200ec212800107ce10ac0008bb71b962e4c5e381cd0c6e0f6c5d0442b800a13546a28d7d1b16342c30e85770d922a0462681ed0d264792212c03b084910a601d8551084b13d4211c3ed12a9104e096814d8146147a01dc42507ce00ec0a68b310bda2cca0a6c915029a1a542118413025a)) (q (ReplayFast.packedGroup 6 0x7140108a02807f0d8c01f406992860ddc004834706362a52010c0ab008e0034056862b06b6205c000800900420d241248be301ca01a445f40ab8d5e0024013830106921762054c34b1d59022600480e680c311b43be917506c61134005403f98ca1a8403083fb02e21e04419883b23fa1e4c363846d26461e949d4934f046a00fc09782b7038603ca023c2bb01d60a1c00f869105ce20848ba804701d2012408a801f0d220aec24589950331012e24586b508fe473c0ca83c28093032408881190d420d8c179404780120b9c14382bb023a0954074803785f200dc535403d83c64b2a01bc1310999005e1e782ae801b0d04004c0e90172005c00680a3074e00240258089006e0a1c1ac82011106042c6f3813304860b2a01bc61305e1005e004804b01d20124061828705e10036004800b001a03a402480c30d2602e41438da10331003600b80090016063c07c804b028a4c8c3be800d0171005e01e8089002e02e4074804704662f8401b40478012080400586f500960c343be917525a2011c931816e808f0be416f83de802f005c081403d80120a1c366804b01d201bc0598008802f15cc31286cd0012012c03780e880130024054803d0156005c12b826302d609bc1a986930ae22b5c0cf861f0c360e2c07d4017807a02a4004801702be056c2b883cf057a133200bc0ab007a02a415d8009009e02c43498047016a06141b38c891a2e20cc0f78793002e087c3928931090a05b4135841d18d60fac1d18f36816b0ed42b883cf132202e2058cb2f039608741da85710f55011e004803d015206c409f86930a06013c1da85710162011c05c40b1862a064416c40ab807a02a45ad826902de0f3c2b8834b085500f600080a90012022405c80bd015603a449c801f0b3e04fc34980b9083a0aec242813d106611ac01e866b02ad02ae05c841d057603a4349848b104204f435a91d708d633e405a40a98012028c0548001099a02ac17680b901d204fc058812d0a460f441f3801f1d0e038c11b814501f6051c0c740b1827e0aec058419b834a014a055c0a90002022449c82e704da02aa058ca6b027e0c2c07883090c661df40cd9175016102a60ed82870151076e0048371041d066e0cd81c982da014a078cb5b0aee0552054c0a31876072400482fb01521a4c0ed811e8153002405482ed01460aec09e848b01e219dc3ef809483b71a4c12b8b2f03a6072c1b3828c815302a4004828703b6083e1a282c483b7018c43540a980120224055819f054a2f846fe80a8833f0bec107819f0c3a08640b9824b076a3d1a055c0e90d26002411040a9800209042aa8afa80d318ac00083ef015612dc03484c7056622640519208813b0bb41438d9c81272cbc08f8257017202a44c8829103b614dc051920c8013084430882bb0012189c05c826d01d21a4c24288330016498c0cc400984221b6c3088089001200043158013048a027410d8987070e0a1a004c24f042209b484286e30c220aec08180e9033206c408a822f001204b4049424f81d6093a136c3610205083628080a305fa040a004c20d0012002a127c10309c206c2108c24f04da421415d81030362084465d42fda30e02e2160c08b01460e9c35782c1042d09b604489350b4a09941278089126a0bec27a82c31051093e044800101d62f841f6829d1ac20fb40008555024a457c8ac84071ef900260d880090229086e01b82fc83b7095c08f842b165d04f60b982190496260c0aa40f184ae047c59781d303b6072a058d26304dd022619080b101e204f41278001118a1fbc501869904da022418f919707f1022619080b1122a03c412780010c52086c14984c707660222190c91501e218a49c580f1027a093c136852d0f7a00045018699063e0fe2058c52d122a03c409e824f07ce16a4000862906ae280c1368321074e022c6fc80891e7e23dc0584089922a03c412783e70146022c00080bd04da02e42d48233048202240a1808d1c8902260968a030b422454074821b08ca0222190c0bd01721a648b3831f043611948d1815382a605ca18fc0bd063d03c648a824f07ce03c437a854d071a209c28684f3013d03c650180f1122a093c1f3826d0a5a004c00082ed0d320c842de86871022169c291831f042d0ca6286851c8643280c05c85a10576484c119824f00020bb448a83e70d320c7c045812d01d2040c50285590aee2d6a18fc0b9076210748b18eeb185e11ac0b942fd81d217cc08a42178146085a179ccd101710bc6117811485bf20749b442db86c61b2424583370cee1ad4557427381ce0664078863305f908165b5826f04e60322036c06d0576081210bc21702850b2e4bf886a8583348c03942af876a1eb2107c61d041d0a8e8d88274854344bc2008f5c853b0c8c12684ae84f7009c6f3815084ef44fc7ae84052269093615784f4847f0ff420c8f5881fb081c07e40d9970e0362113c6890cfe178c2688e4e843f184c05c40478c32011a0c8c3cf032108761e78b2e842f046c4d68ca919ad0826160829e840b1a4c117848b028a2d6c12a86c7252d07ee1ac881283730f3c3d6419f8c3a05520c1c389165d05fe12b8b6b01f60b844a5417d8762050a048c09106dd058e8528f3b02ba40da0b0c6230d2208dc16b932b04ad055e0b5804f0f71054e270815e827b2454314824f06ae04f44948a88827b) (q (ReplayFast.packedGroup 6 0x84a012c0090332002c012822504f20a541448209053e22d434980b90c2e3af2012c0250012002c00f890706923ad2012c0250012002c00f81991272280c1a48239040e18dc29690c2804b009400f800b0012155409286f709ea0bec77080670472081c86b4025803e002c00082e28043028c266800b003e0e9c0338a8906b618a400487750b1a02941fc80531ce60c8c0ea884b004a23dc4a78020804b146c03d8106803f007c004825504e602e200fc00b003e028c01f8827007a0e3c01282870082002c01f82ed00861b2400f80a3104e00f402e804703e100f602186c900820bb40128287009e00f41238047806e055201ec04f00861b2402082ed004a0a1c01e8097008e04d2027c0430d92009414381e501de1a4c0868de0807b010c364804105da0094143803d01f2011e01b8144807b0b8402186c90082002c01f82ed003e028c4138025016e0a1c004803d1bca375c3e682e8808701041768025050e047c0c781110d260aec01e403f804a0a1c020801f0146002c176803f03060b1c0a982fb0d261b241f3848b0a3a1b1c32882f503e900fe0058025050e010401f8093048d00fe02082bb007e02e4012869300861a8404e403f804a00fc07d4043804a063c0af81410221009600f80470016028c0258009009e061c73980250dc606b40d485bf07ce13340ea806900c1009600f804f02da010407482ed0012010c0378055025a1334012806c80ab022c0df91df00a901be00f800b0086013c0d2814d1032022a02ac00b24f20fe2021c04f003e0e9c02186e500aa16340d2814c80ab007c05180410096002c02781871ce6209c0218047052601a42df8055037e37241fc80cf082101a6132800a80ab011c005801f0146012c02781871ce616fc28d81d5099a00241a488688087007c051804f0dbe010c28e814d0fb601542cc4043809e007c0ea84cd008200240b6800b01d2011c02181dd03fe06940d383f90116331c208845501c209f4177846f031e31bc0a240438082002402780e905760bb402181bf025a146c03482cf05d6040c037911309223ed2034c0090691010e0ea84cd0082002402181ab00c30d2473e404f803e014a012c02501e1012e0468090808f08cc0cc811500c203a2020c00b0292007c1d3800b07da028c51f800906ba09440208e170a86014a020c0090ded007e15c801e807b00f4266403f84ae098c05780c8803f066401f8041003e09a40e986a10d260d2c617401f8d9a00241b1817f1d7a1a4c00f4041807e03ec0a280f90d263af201fc00900160a1c2b9803f01f62c3c0a2831701f21a84401878105f208cc74f403f850e15cc005803f0292055201fc573050e002c00f80610466200c6518218803f328c12b400b803e03ac0448199001600fc020857305ae055403082468083066402082a50112007c3488ebd0229010601f82a5001602240cc80eb003e086402380fb04d2095c2b981610be500fe0748041054a002c01f801f0d22010415281990d920224143882123ae002c023804b10a602e2020c35b01d2002c0cc80eb003e1a4405c859f008215cc10c804b02aa1a84281831280830a9404481990d92007c348804105b645d4006c0a904d1002e07582e7001a0024051819910d603ac0058083050e082446c835b00d2025404c81330a8a02e4319804f015602c43ac8349226d02c60cc80b90c6602241b184cd001600248a587e124ee082c86281ed036102ae20584470581013e0cc808906c60024266804f06ee0d1c3df8d0920a207b41af4099833202241b1800901460e9c6f3827b06ee0d1c16a9050812b280c0cc808901060a1c1ad806901ee03a2034c0a310d60a1c0758209074e007c078813300d2379c0894069801201a2041c0a310d6020c0558b5b01320252055c083036202240cc801f0d2202ac1ad82db01d102ae43580a31bee0f644c580eb042d02560418199003e1a44364848b0cee028c43580eb116a2d6c4c58df707b217b4501821710d6028c6fb83d90a9a25bc1d38d2f01d224ec04a4083833203ac00f869101060554134834b07b5020e04481990d920d8c2668089003e1a44976404b811203ac0b9836302a9012619183f8808f05ac1b18268807f0aec143801f0d22121401f88330092012c0b7910304d100fe00f869100122dac08e839504a900861a482e4801700240238d11001a04540058021000209fc3f48083007e094c39583cf0afd00fe0238d11001a04540058021007e18ac1ad80091a42007c34881168107011c688800d022a002c010803f0c560d6c0048d21003e1a4408b800904a615c41d38c52807f09fc41980090326250c10281e1089a05e2010c00b003e3444023869100420024006835b0172020c1738115033209b416d4025845e0e0c1b1830a8043007c10c86210012002c08a8047001a0d6c688801f0d222dac0b5821904c615dc16d400b8332007c26680210016044a010c0090049002e04480ab00420454023800d06b6344400f869101620e9c6f382e705b60824099803f001502c608a83630042344417c8047001a0d6c15d801f0d2202c436d80b905ce0e942cf857304321a8428185d0816302ac0108115008e00341ad8d11003e1a446f382e705b608242b98133007e0862055c021003e1a441064021822a011c0068d110012000413f82d10f1613345b58307076e) (ReplayFast.packedGroup 6 0xe9c1568dc50562150c0a1400f800a2de401b8bbf1672003c6708017025a2d941c281ed047a3fa200bc005001e2c7c5bc8b390d2600dc5df8017029a022c29b838503da011c5cd838107da2f1a023c5770c4a4b3a00bc385000a2ea401b8bbf0ae2003c5bc853d047a1202007c00519c22f445d48b7916721a4c01b8bbf0c26003c553857903d2011c00b80011735003e002800916ca33845d48b7916721a4c01b8bbf001e0e9c051838503da14f44fa825916a22e6c35681df00c60ab2007cb6517a2184c6708ba916721a4c01b8bbf0ae20a5c281848b230e473c35a800f1735011e2bb8392807f153c0044031a72a1ccc0454007807e00c40038b67001100fe5958031165e0ed42bc83cf18b900de0f38008806300242a880370062002201bc009000a4bfc5978a09040e028401b8b2a80733dd420c8f7a806b1b6c0728eb31c5e46540828c3c804f26ac25584f4800f105459940058012001c002803f067a011c2a8857500a1001e01c802b0012011c002803f0d720cf401c8551000e054496d802701ba037c130878d1cd1001e0048047007200142a8803f0d720cf428a800702b200d406391b115920a8c0cb8e391cd100d60048047007200142a893950a36001c0ac8385020e0ffc03382451e8200d479a4067819a0022023c03900560024002804706ae1bcc2a88039272a485403b8df900a3056406c4047808e4dfc00480050aa200e428a803f0d72011c0689395242a0374028807700d6001c065849511c210540694051801200142a881591f1d011e004803f067a001496d8551007248549ca86b90a36145400381590632011c05b806700ee01440358385051e0a2c56488e080d72004111884e80a3002401f833d000a00e42a89395242a4b6c0238067000e146c0ac8e41051d011e004800500721544211403f807200ac0048005007215449ca8009007200142a88933047e485401f40398012001c002855102b214dc01c8e2f0e6601f403f8e4b129e022c00a80cb0316148c34385bd01b21b340e68c0f00a200d402388c680a322c45c38a9e807300240028551000e00e433e867b0d561ae4035852306f21c842de8954807300240ac80050aa2001c4af892d00720d5c1cc88d100be0b2427a806d24562624777868700a2026a036c373048a00d4027c04f070901a694084f480cf0024002855102b213d201cc00902b200142a8800712be020437980392362019c51983ab03e62f52033c009000a154402f4039801200142a8805f0012257c01c404f82c60f4c1ea8f3c8073002400380050aa2056437984fd13fe2f643b24007801200142a8815906b200e44af87bf009e1ae4409800701be07dc7c78055134a01a403383d307aa3dc2034c3ff07ae10647b440078012001c002855106b2204c01c805e80cf3dac83190cf02ba0e1202ac29907ae0b0a003c009000a15441ac881312be00e402a800705321e84030c3d50569015600486f3231200142a8815909ea01541ac849f09560fe44748e1507590156004804f12be0c640fe80050aa20d6440986b90072056402a806100be3064033852300e606bc36d8c3c80cf002434388dd0bce3fbc12d920080c300240278391000a15441ac88130d72257c01c83230006017c58587a080bf017c1ff83d71edd0156004815900aa00142a8895f084e10545d1838517720f3c2b882bc80ab00e40cd808a809f00244af803906b200142a886f30d7e24cc33e8055009e07ec0308d3d1a6e1ef41724061801200e4002855103f6015449980df065e0b92027c00900721bcc35f867d0a4604e41ac8d33009e07dc1d483af03ae36640dd404f80121bcc1ac895f1a7a002402a80390de61afc33e8523000a154403c804e80bf455c1e98f7a80ab002400280390de61afc33e85230ce6154489783d31eb9013e0048551017d011e2b881b88087010c7b78f7b08363dd2021c043080210148a94043a2ae101c8ae403980120d6401c8cd9000a15444af8813005601dc19187f71466000a01cc009000a146c28a83590aa21bcc36d895f008e1ae402780430c52169412883bd007217f4346822902520c12021c009008600142a88359008e204c35c895f0f7e1b6c28d85150de60ab402a8f37095a08b402ec38508de2e1c58b4055801200142a8815901b218b2027c009000a011c35c804f0012070400240438012011c002851b06b20e74021404f8b6a017a01fc03f1ea9011e00480050aa224cc90a835902b2204c02382ff007f08fc01f40479eaa00ac11f4043837e021457c40418a522e8a01fc3ff226100f6859865921bd00de29e90dc804b002451884f480431ccc17b401fa2ba45942018f7a801b2d6c5978ae71b0a3562005c7eb00130a140cc80e900121b2405e800d04aa002c14380370239002e0cc800b004a00240068b6b01720854148801f007a2a241c78020801b02e400f819901d2002c314800d050e0d6c01f836305f20d3c020826b043230dc2b981c880830664350836301723344419879306a205b40298291020500fe00f80b90016009401e8a89033209a40aa838f0522008605180210a3e14744b7813707c2235c093400d817a066407486930d921214419800d0332007c05e80e90d261b242428833001618a41b18ee51d7636b201ec19901d21a4c004800b044a09e41448209116a0afc05c86a106c6)))) (q (q (ReplayFast.packedGroup 6 0x470c81170d1a376c0a188f2805f02bc05b80b50dc21b6406d80931a5e002401a80011c32045c017868d269201ba01ac009015e02dc01a80b5012638bc03c8104806b02c405b80b50126038c06880351b1e4c540a64035816202dc05a80d10126038c69781150dc21b64017805f00670014058837f0f1a0132017c5250a3e17f40d3811c80370e8403440158e820d0a004c06d000b0014083803301560024002801501ca02c401a802f0d0e006c06f8f8f012900d6032802f806a00bc0498005002a039405880330a6e003c03581cd055a1b2479490a307fe036407388c70b12303c7354035806a1694004801501ca01c40424009805e005403d8157070a001400486df012600cc73e851b00d60a741b9407181be00bc00a8f8f04ea09da017c02f000a005401a809b00f601c40418f8f00121b8407c4083800a02c489f808301be052c04a88ab0bd608ac1504095800a0394058832d132e09da041c0e5010602142eb8276810b0014058801a8107001405880a880e300d403d8015005e026c0388033024e0252038c0050066020c5a98e7d0a3621241e983d70cb244fc0388f488107001405883350662097c0048f0f0dbe0c8c1268083096622ec8e280f50109026e019809b01562cf204dc005005e02c404d88ab066200540728270813700d400a809b006502a6455801a813717740558276805f00cc055802e812b044c0d0402f805e001400a80e5006a00cc00482770dc2025404d80a922da089c02040a983b203e204dc32b0bbd0256002801504ee0394058868b026a265a032c065000900be0178f8f0135005600a807b01290266028810301a639ba01ac0330156001401a809900121b8405f88130029026690a803504ee1e8c01940358076001426a8035005e3e3c0a7809b01ed01661ff803880831fdc02f4005800a4b6c019807b008200fc7c74041800a054401492db01be01ec8d7827717ca001601980ab00b200140ab923f00b201045c38bb6812b018c019404180b201ec1e7913f008200cc1c287c9022a07b479480330f920e1402c81151cfa0f4c75b407b815600ca031c7a30201010601980ab000a01640ab923f170e02a2002c033015601640ab8059000a10545dc400580b20f3c89f8005005e099c02c80fb008210544aa842700c601ec44340418066016404980ab002a0e1473e89410a362124035837300823ca200ac033012602ac717873300fe1e8c03e87c90062032c0678015003244fc0c5888102a622642584085848a249c08f90e4810700cc05584f50a7e44fa02cc03f006501063d08401227d00ce061803307ee016487d8085017a01040ce807b2235016604a9143006614a404180b1017a208c82c403382ba021402c80bd006613240a04095810a02f4020800f026614b4334911c810b0104046407b96320b840424033817a00cc0aa80b500f619f428e8033227e4e540854033818644fc0ad8067008202340078245006607346078001012a4394731897a812b04cc09780c50cb60f6a02cc00102b101060ad80590082035c8ff8385228640340868c4680b31d54020c099008202f42964041817a01040a0804101ae02e406780df0222016404a8ee880b313240754041817202f487d804115ea03a2020d05100b2448c020912481af020c33e81a3017a057c7e6815d017245fc5f2817b01ad057e98b808282bb030c0aa410b89aa0bda05cc0bd02ba056c08582d31ca602e2085c10b022238d20aec15b017a2aa20adc0b10105056688a8159227e02f446287ef0cb244da0acc661222905568a1815509ea0f9489f415582aa38bc8a1939502ba056c0ac415d8646356a0adc3cd225d05660aa9395228644ac1aa8895227d055605e82f72286253401d815482af0b3427a913e8173170405c415582aa3d541f8912a82ab0f342018f5281af026406b8e7701d1054e1e7840e829b46bc524401f803e05347ba84091ef905361e5840522bd051e28d805e810f021c0764145863a177a0a1c64d003905060ba876f065104fe09f8926800b001421440ff800a03fa07ec00501f900ce002803280130604004413f800a3bea038c00500e104f60028166826b00143c74133800a3c4a098c0051f4d02ee00280ba81b7001406d412f800a4a8a050c0050141031600280c4824f00145344125800a080a08fc0051d8d0476004800515950466002879e822f00149564115800a3b72089c005164903d600280f4822300140bb410d800a1c52085c00526ad041e4268008820b00146054103800a294a07dc00519a503e60028dd081ef0ccc004408f800a023a079c005265d03c6002880881df001450040eb9b4e0022074c00510e1039e002854a81c700147a240e1800a1d1206ec0050f81034e002877081a3001471d40cd800a3482064d25b0011031e7f78008818746ec00440bda34a002205cc6c5001102de35e8008816b1bc400440b38d6e0022058c6ad001102be35580088157154400440a9800a2dc2052c00516d102760028cf0813700141bd4099800a0dda04bc0051a050256002820a812700141034091800a3092046c00505d502260028b6e810b00145b940838d86002203dc6c1001101de35d800880df1464231406d800a0cfa035c0050df1019e518800880a300145b54007800e2a32023c00500121aac15382ad0a2e123a00bc6df0146) (ReplayFast.packedGroup 6 0x10ac0e389c90bfe03ba001c02b004200249ca8515003e008c00a80190afa0c3c01c8ed104ea035406f84b9026a13443ea8003003a00143c880ed001e0da4035800721b242a485590c92106103411a87ca803315f429b8465064600649ca851302760264070805910290066191801b008e01f403f8019019e226200dc32308ca14dc2be84d5112a0dcc9b18098802b008c010801f0afa002403180150036144c1918373004e00bc25081b70a2e00a2017c4c7076500a626383230a2602c40a484a118d606ec122813f0dba00a471b8eaa8053017402740278a2600a401385228053075403183230a260dcc000850d06fa00cc8c68245027e013a00dc0150afa008c00d80270056148c7c79380804f04dc017401b800215f400f80150042018c040802706b61b8c00d8029036e1d3c1b985230d0e16e4122813f1e820f4c8774029800215f400f80150042018c04080270a3606d40144027804e1b92014c01f0afa00544d584b509e9006e00a857d0046007c44f84c90f4200a400d802f9f1e0eb200ac02100c6051c01d802f00120084031857d004615c43668537003e03cc447836d235e492c00e80df026a000c01e894900be1e4460781cd079e005201ec1d5075a04a41818a44807700840318038805f0084031801f0646011c28d802f006b0754147403382920ec2017c3bf0a2a146c0db84a302f9008e010801f0062008c02983f903aa0c8c023851b051d008e029857d005a046c0118f8f031100b61fc8c5f0115008e1fc8053074e15f400081ad263613d2010c009000202c405b401f802215f4068832f1c96045401c40178126004409880b10146012c02980570242069419d808b03f22552009c001007e1662000c009016a1b7c02680130002290400b8011022a0bda00bc02d0026000436f8a41009a199c05a801f0a3a0a7400b8373048a04fc011401f805a02d400986df0002373c02693150db201541f7851911fa1a34010896b003e02d436f878d2496093408880fc803f004c00086df14820134015801e804301340098001005a00ec010402d816a004c36f80011b9e013498a8a410a4a147c1188687005e01549294023809a43c41dd8f40802f02d400986df0002373c02693151482199c37080550d0e143c28c809f053a49442f08a4900461fcc74b8d950059004e033800f070a02d4026806d077214f400981111b76376c8e18461172246045dd829107f1004e030806500ce003c1c2806d0a7a016c05a83b90d42186c34886d900aa013400982ad145a0924051801d0c5e00cc617401380c20194033800f070a01b429e806f00d202d401a86a10c361a4437086df05660aac06080711722004c01e8659062230bc2b983f880270304141853d002602d41dc86e100aa013403581e302d205940c680a71e124cac00b854480e342cc0b48f4e80df02d4597808d048a04bc91090ea80b702d4033838500da14f402d806480db019c01a8069001e0e14032861b0d221b6405a8055009a43740098b8700d617b40f68e1917222ee4697868d014615cc75e8b5a806b02d4068803480d3003c364838500ce019434880b5014a022429e8cba80cf003c1c280b5173e014436480650d2207b45c6857703d5019603080651741018636c80b50dbe01340338ecd27160094030924b05ee29240118e850f2101961c280b500ca14f45db4065801e02d43648065012e024404e86931975019659880b5176e1a4c36481ed164e096465e40618db202d436f804d00ce3b349c5802505ee00746d58e1d12221e4201ac6e1016a01340088a2f0126050401a8461003d00160a2800480bb048c0024057864e001202ac0b30009013603b8004805f00ac17b4011805e00442c580ab022901060308298806f3cdc056899f053227cc0304011805e010400880ab00710046002804100aa031c343802f006e004404980af001201344cd80f30dba1e8c0394055800a00dc09880d1001200440208efd009a024c0d9899b0dba04742ed4041801200dc017811902620344057804100aa0cec3268c1280ab03440e880ab0ea101060028037012600444cd81b30dba002408e814480230014004802f006e04c4068807700221b9434092431daa4d641e2823a8023001401b8093006a002405786db0022010418e83c90782011e22e8042808316ac017803701a202bc2f3840b0fee0f1c0328522802300bc01b8093006a03340578011008202ac4b59250808300dc0498035002200bc00480370126034408c80ab01e246bc9d1403581824d2406e81cf03790046002800904ba00bc01b8093019a01540168041082e011c1928035048a04c46dc80ab00220114256805c80ab010401a8245006e024c02b862c808f097401b8093026e04e405d4041800a00bc01b809306b60344098803500ee02ac03180db00da015437281130c9a011c00e8281055206bc09280a701e204ac020823a80cb01e402f405988320ff47bd4039807201641fe915c806b00bc0558005005e01b401b80d1026200d42d28077024e392c02a823b0c9a1fdc8d7801d0b7a14340434055800a0154921899e806b00dc04940338ae62e42017c00500da02bc05b80b501a2024c0178035015e02dc37086df011e34bc36c80650a3e00cc28e4065815e1a2c4cb823a806b00bc05780b70dc21b7c04780b5012634bc06881310db2)) (q (ReplayFast.packedGroup 4 0x44009877d0f9e000405880b70a6e002c5df8b2f16b6003c00685030d421c1c297859b07ee005c9158024802702c4005810f00ea04b4009400d80a2003453340139dde0092008c00f001202c400580050022004c00a80191dde0b2400b401980120014058800b09e9005e058800b112a00ac07f8372802b3bcc1ad8d75129206fc01284f7014e01141d64013801202c40058005112a000400a4011801202c40058001016e001444a851b0026004400ac10901a2024c08c813d11f200da009c003001202c4005812d021e1df43e78001016e14dc5df800f07ee14bc0034011912a0dcc02080010162002c4ed806a801f002400280030162002c5df808900a605b4058800b16b60d8c16e812d005900160048005001e012400080b1016e00c4021851b006a014a007c005074e0024058800b0232005a002c009016200140088e4b001603441978038800f000c5cf4005800e002400180130162000405b80c9272a2cbc3498b5b05f22efc0408039173e14dc28186a10d9a02c41fb87f7242a001429784d10bc61dec3e84007800e455c02f83d505364572003c3d700be106414d91528007007c010853700460054001800f00320f3c0034019a1b20f5c868400f8a6e15f426a8895000e0dcc3d08db509e9001e2b8857d0132028407085030d26) (q (ReplayFast.packedGroup 1 0x24c00640038012000c002801100261df43e78001016202dc29b800f00162efc44a80070a5e005412288c707fa3d0200ac149004900360048003000a) (ReplayFast.packedGroup 0 0x80090162000c05580b680070024058800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33201 : (runProg 6 (evenMask 217) (s33201,get4 s33201 0) p33201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h76 h84 h90 h93 h106 h107 h110 h111 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7114,(R u1 Z4 1)⟩,⟨Z800,(R (R Z4747 u76 76) u117 117),Z800,Z800⟩,⟨Z1779,(R Z5264 u117 117),Z1779,Z1779⟩,⟨Z2723,Z6144,Z2723,Z2723⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4052 u20 20) u84 84),Z7303,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4889 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1920 u117 117),Z5462,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),Z6424,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4259 u90 90) u93 93),Z7604,(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5052 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5631 u127 127),Z2083,Z2083⟩,⟨Z3322,Z6739,Z3322,Z3322⟩⟩,⟨⟨Z625,Z4492,Z625,Z625⟩,⟨Z1606,(R (R Z5131 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R Z2477 u47 47) u64 64),Z5841,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3566,Z6884,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,Z7188,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1821 52),(R (R Z5332 u90 90) u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u62 Z2789 62),Z6208,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z287,(R Z4119 u127 127),(R (R Z7392 u47 47) u111 111),Z287⟩,⟨Z1115,(R (R Z4916 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6508,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4311 u90 90) u127 127),(R (R Z7731 u47 47) u111 111),(R u65 Z424 65)⟩,⟨Z1372,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5673 u107 107),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3378,(R (R Z6776 u47 47) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R Z676 u30 30),(R Z4551 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1651,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z5956,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R (R Z6929 u47 47) u111 111),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7224 u47 47) u111 111),(R u1 Z44 1)⟩,⟨Z909,(R (R Z4824 u76 76) u93 93),Z909,Z909⟩,⟨(R u52 Z1837 52),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2839,Z6272,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4147 u20 20) u84 84),(R (R (R Z7450 u28 28) u47 47) u111 111),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z4966 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R Z5551 u93 93) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u122 122),(R (R Z6589 u47 47) u111 111),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z500,(R Z4380 u93 93),(R Z7762 u28 28),Z500⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5091 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2251,Z5736,Z2251,Z2251⟩,⟨Z3439,(R (R Z6803 u47 47) u111 111),Z3439,Z3439⟩⟩,⟨⟨Z705,Z4627,Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6016,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3651,Z7018,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4015 u76 76) u107 107),(R (R Z7262 u47 47) u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R Z4854 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u116 116),(R Z5423 u93 93),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u56 (R u52 Z2897 52) 56),(R (R Z6340 u47 47) u111 111),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7505,(R u71 Z332 71)⟩,⟨(R u56 Z1197 56),Z5007,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2044 56),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3203 126),Z6676,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z555,Z4424,(R (R Z7831 u47 47) u111 111),Z555⟩,⟨Z1554,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1554,Z1554⟩,⟨(R Z2319 u47 47),(R Z5809 u107 107),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩,⟨⟨Z765,(R Z4679 u117 117),Z765,Z765⟩,⟨(R u106 Z1746 106),(R Z5221 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2660 u116 116),Z6076,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,Z7064,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R Z7131 u28 28),(R u1 Z15 1)⟩,⟨Z808,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z808,Z808⟩,⟨Z1790,Z5285,Z1790,Z1790⟩,⟨Z2740,(R (R Z6160 u47 47) u111 111),Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4067 u93 93),(R Z7333 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z4903 u76 76) u127 127),Z1082,Z1082⟩,⟨Z1924,(R (R Z5480 u107 107) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6448,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4278 u90 90) u107 107),(R (R Z7631 u47 47) u111 111),(R u71 Z369 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),(R Z5637 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R (R Z6745 u47 47) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R Z646 u93 93),(R Z4518 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5136 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2497,(R Z5852 u127 127),Z2497,Z2497⟩,⟨Z3572,Z6897,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7194,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4778 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z5352 u90 90),Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z6220,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7408 u47 47) u111 111),Z291⟩,⟨Z1123,Z4926,Z1123,Z1123⟩,⟨Z1963,(R Z5509 u93 93),Z1963,Z1963⟩,⟨(R u57 Z3034 57),(R (R Z6524 u47 47) u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R Z7740 u28 28),(R u65 Z431 65)⟩,⟨Z1377,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1377,Z1377⟩,⟨Z2198,(R Z5698 u117 117),Z2198,Z2198⟩,⟨Z3385,(R Z6783 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z681,(R Z4595 u107 107),Z681,Z681⟩,⟨Z1655,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1655,Z1655⟩,⟨(R u121 Z2542 121),Z5968,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z6942,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3988 u76 76) u90 90),(R Z7238 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4832 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,(R Z5397 u90 90),Z1848,Z1848⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6284 u47 47) u111 111),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4160 u20 20) u84 84),(R (R Z7458 u47 47) u111 111),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z5560 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6612,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z515,(R Z4392 u93 93),(R (R Z7779 u47 47) u111 111),Z515⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5096 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2261,Z5741,Z2261,Z2261⟩,⟨Z3454,(R Z6829 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),(R Z4636 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2620 52),Z6032,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3675,Z7038,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4020 u76 76),Z7273,(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R (R Z4870 u76 76) u107 107),Z969,Z969⟩,⟨Z1876,(R Z5429 u93 93),Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z6360,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4196,Z7518,(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R Z5023 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2052,Z5591,Z2052,Z2052⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6692 u47 47) u111 111),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z564,Z4461,Z564,Z564⟩,⟨Z1569,(R (R Z5116 u20 20) u84 84),Z1569,Z1569⟩,⟨(R (R Z2342 u110 110) u111 111),Z5818,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3524,Z6856,Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z4695 u117 117),Z774,Z774⟩,⟨(R u106 Z1753 106),(R (R Z5231 u93 93) u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2664 u116 116),(R (R Z6089 u47 47) u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3759,(R Z7072 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z7148,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z5301,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2772,Z6176,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4088 u107 107),Z7338,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1942,(R Z5487 u127 127),Z1942,Z1942⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6464,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4284 u90 90),(R Z7688 u28 28),(R u1 Z392 1)⟩,⟨Z1353,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1353,Z1353⟩,⟨(R u121 Z2126 121),(R (R Z5649 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z6754 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z651 u93 93),Z4528,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1638,(R (R Z5141 u20 20) u84 84),Z1638,Z1638⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5862 u127 127),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3589,Z6905,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R (R Z7199 u47 47) u111 111),(R u1 Z36 1)⟩,⟨Z859,(R (R Z4792 u76 76) u90 90),Z859,Z859⟩,⟨Z1829,(R Z5366 u90 90),Z1829,Z1829⟩,⟨(R u56 Z2826 56),Z6240,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z295,(R (R Z4132 u20 20) u84 84),Z7440,Z295⟩,⟨Z1127,(R Z4944 u90 90),Z1127,Z1127⟩,⟨(R Z1972 u110 110),(R Z5519 u93 93),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6548 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z452,Z4338,(R Z7749 u28 28),Z452⟩,⟨Z1388,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1388,Z1388⟩,⟨(R Z2212 u47 47),(R Z5717 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3405,Z6788,Z3405,Z3405⟩⟩,⟨⟨Z690,(R Z4604 u107 107),Z690,Z690⟩,⟨Z1659,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1659,Z1659⟩,⟨(R u52 Z2576 52),Z5984,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3620,Z6978,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3995 u76 76) u93 93),(R Z7248 u28 28),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z4838 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1855,(R Z5406 u90 90),Z1855,Z1855⟩,⟨(R (R Z2877 u117 117) u127 127),Z6308,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4166 u20 20) u84 84),(R (R Z7465 u47 47) u111 111),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z4991,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6636,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4405 u93 93) u117 117),Z7799,(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1470 u30 30),(R (R (R Z5101 u20 20) u84 84) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2282 106),(R Z5752 u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3470,(R Z6839 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),(R Z4646 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1712,Z1712⟩,⟨Z2632,Z6048,Z2632,Z2632⟩,⟨Z3718,Z7044,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z163,(R Z4032 u76 76),Z7283,Z163⟩,⟨Z1038,(R Z4877 u76 76),Z1038,Z1038⟩,⟨Z1893,Z5441,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4219 u107 107),(R (R Z7561 u47 47) u111 111),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5034,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,Z5602,Z2069,Z2069⟩,⟨(R u126 Z3302 126),Z6716,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z606,(R Z4467 u127 127),Z606,Z606⟩,⟨Z1584,(R (R Z5121 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u62 Z2351 62),(R Z5824 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3534,Z6864,Z3534,Z3534⟩⟩,⟨⟨Z780,(R Z4716 u117 117),Z780,Z780⟩,⟨Z1757,Z5241,Z1757,Z1757⟩,⟨(R u52 Z2669 52),Z6108,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3778,Z7077,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7176,(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),(R Z5320 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2781 62),Z6192,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z268,Z4100,Z7377,Z268⟩,⟨Z1108,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1108,Z1108⟩,⟨Z1949,(R Z5495 u117 117),Z1949,Z1949⟩,⟨(R u57 Z3020 57),(R (R Z6484 u47 47) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u90 90),(R Z7693 u28 28),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R (R Z5068 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2171 106),Z5658,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3372,Z6760,Z3372,Z3372⟩⟩,⟨⟨Z657,(R Z4539 u117 117),Z657,Z657⟩,⟨Z1644,(R (R Z5146 u20 20) u84 84),Z1644,Z1644⟩,⟨(R Z2506 u110 110),Z5878,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3595,Z6918,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7211,(R u1 Z40 1)⟩,⟨Z884,(R (R Z4815 u76 76) u93 93),Z884,Z884⟩,⟨Z1833,(R (R Z5382 u90 90) u107 107),Z1833,Z1833⟩,⟨(R u56 Z2831 56),(R Z6256 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4139 u20 20) u84 84),(R Z7445 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4955,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5534 u93 93),Z1977,Z1977⟩,⟨Z3107,Z6572,Z3107,Z3107⟩⟩,⟨⟨(R u106 Z484 106),(R Z4356 u117 117),(R Z7755 u28 28),(R u106 Z484 106)⟩,⟨Z1392,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1392,Z1392⟩,⟨Z2247,Z5726,Z2247,Z2247⟩,⟨Z3425,Z6795,Z3425,Z3425⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4618 u107 107) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1675 1),(R (R Z5173 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6000,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3644,Z6985,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4003 u76 76),(R (R (R Z7254 u28 28) u47 47) u111 111),Z88⟩,⟨Z943,(R (R Z4850 u76 76) u107 107),Z943,Z943⟩,⟨(R Z1865 u116 116),(R Z5418 u93 93),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6328,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7480 u47 47) u111 111),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5001 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2036 56),(R (R Z5577 u93 93) u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3195 126),Z6656,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z548,(R Z4415 u93 93),(R (R Z7812 u47 47) u111 111),Z548⟩,⟨(R u126 Z1542 126),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2304,(R (R Z5801 u107 107) u127 127),Z2304,Z2304⟩,⟨Z3491,(R Z6843 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),Z4651,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1740 106),(R Z5208 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2656,Z6060,Z2656,Z2656⟩,⟨Z3733,Z7053,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4047 u76 76) u127 127),(R (R Z7291 u47 47) u111 111),(R Z189 u76 76)⟩,⟨Z1049,(R Z4883 u76 76),Z1049,Z1049⟩,⟨Z1898,Z5457,Z1898,Z1898⟩,⟨(R u121 Z2954 121),Z6400,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4240 u117 117),(R Z7593 u28 28),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5041 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z5618 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3317,Z6731,Z3317,Z3317⟩⟩,⟨⟨Z618,Z4483,Z618,Z618⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5126 u20 20) u84 84) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z5833 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3548,Z6874,Z3548,Z3548⟩⟩,⟨⟨Z788,(R (R (R Z4733 u20 20) u76 76) u84 84),Z788,Z788⟩,⟨Z1767,Z5250,Z1767,Z1767⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6128,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,⟨Z3803,Z7084,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7119,(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R Z4749 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1787,Z5266,Z1787,Z1787⟩,⟨Z2731,Z6148,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4060 u90 90),(R (R Z7304 u47 47) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z4890 u76 76) u117 117),Z1076,Z1076⟩,⟨(R Z1921 u117 117),(R Z5475 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),Z6428,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4263 u90 90),Z7613,(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5056 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z5632,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6741,Z3325,Z3325⟩⟩,⟨⟨Z626,Z4494,Z626,Z626⟩,⟨Z1614,(R (R Z5132 u20 20) u84 84),Z1614,Z1614⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5842 u127 127),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3568,Z6887,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7191,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5338 u90 90) u93 93),Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z6212,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z288,(R (R Z4123 u20 20) u84 84),(R Z7401 u28 28),Z288⟩,⟨Z1118,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨Z1957,(R Z5502 u127 127),Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6512,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4314 u93 93),(R Z7734 u28 28),(R u65 Z427 65)⟩,⟨Z1373,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1373,Z1373⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5678 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3380,Z6779,Z3380,Z3380⟩⟩,⟨⟨(R Z677 u30 30),(R Z4590 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1652,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1652,Z1652⟩,⟨(R u57 Z2524 57),Z5960,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3611,Z6932,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7227,(R u65 Z62 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4827 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1838 52),(R Z5391 u90 90),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2840,Z6276,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4148 u20 20) u84 84),(R Z7452 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z4977 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R (R Z5557 u93 93) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6592 u47 47) u111 111),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z503,(R (R Z4386 u93 93) u107 107),(R (R (R Z7763 u28 28) u47 47) u111 111),Z503⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2252,(R Z5737 u127 127),Z2252,Z2252⟩,⟨Z3443,Z6813,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),Z4628,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z6017 u47 47) u111 111),Z2613,Z2613⟩,⟨Z3663,Z7026,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4016 u76 76) u107 107),Z7267,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R Z4857 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u116 116),(R Z5424 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6348,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7508,(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R Z5008 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2045,(R (R Z5586 u93 93) u127 127),Z2045,Z2045⟩,⟨(R u126 Z3208 126),(R (R Z6677 u47 47) u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z557,Z4437,(R (R Z7841 u47 47) u111 111),Z557⟩,⟨Z1557,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1557,Z1557⟩,⟨Z2320,(R (R Z5810 u107 107) u127 127),Z2320,Z2320⟩,⟨Z3505,Z6851,Z3505,Z3505⟩⟩,⟨⟨Z770,(R Z4680 u117 117),Z770,Z770⟩,⟨(R u106 Z1749 106),(R Z5222 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2661 u116 116),Z6080,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3741,Z7068,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R Z7133 u28 28),(R u1 Z16 1)⟩,⟨(R Z809 u76 76),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1794,Z5292,Z1794,Z1794⟩,⟨Z2741,Z6168,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4068 u93 93),Z7335,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z4904 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1925,Z5481,Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z6452,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4279 u90 90) u107 107),Z7636,(R u71 Z370 71)⟩,⟨(R Z1312 u28 28),(R (R Z5060 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5638,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3335,Z6749,Z3335,Z3335⟩⟩,⟨⟨Z647,(R Z4520 u107 107),Z647,Z647⟩,⟨Z1633,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1633,Z1633⟩,⟨Z2498,(R Z5856 u127 127),Z2498,Z2498⟩,⟨Z3574,(R (R Z6898 u47 47) u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,Z7195,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4782 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1826 52),(R (R Z5354 u90 90) u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2818 126),(R (R Z6224 u47 47) u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R Z7420 u47 47) u111 111),Z292⟩,⟨Z1124,Z4935,Z1124,Z1124⟩,⟨Z1966,(R Z5513 u93 93),Z1966,Z1966⟩,⟨(R u121 Z3046 121),Z6532,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4334 u107 107),(R Z7741 u28 28),Z436⟩,⟨Z1378,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1378,Z1378⟩,⟨Z2204,(R Z5701 u127 127),Z2204,Z2204⟩,⟨Z3386,Z6784,Z3386,Z3386⟩⟩,⟨⟨Z683,(R Z4598 u107 107),Z683,Z683⟩,⟨Z1656,(R (R Z5165 u20 20) u84 84),Z1656,Z1656⟩,⟨(R u121 Z2547 121),Z5972,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z6952,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u76 76),Z7239,(R u65 Z66 65)⟩,⟨(R Z915 u90 90),(R (R Z4834 u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1849,(R Z5401 u90 90),Z1849,Z1849⟩,⟨(R (R Z2874 u117 117) u120 120),Z6292,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4162 u20 20) u84 84),Z7460,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4987 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5561 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6620 u47 47) u111 111),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z531,(R Z4400 u93 93),Z7781,Z531⟩,⟨Z1459,(R (R Z5097 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2262,(R Z5742 u127 127),Z2262,Z2262⟩,⟨Z3456,Z6830,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),Z4641,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5185 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2623 52),Z6036,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3677,Z7041,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z4022 u76 76),Z7274,Z141⟩,⟨Z1023,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1023,Z1023⟩,⟨Z1879,Z5431,Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R Z6364 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4197 u93 93),(R (R Z7519 u47 47) u111 111),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5027 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2057,(R Z5594 u117 117),Z2057,Z2057⟩,⟨(R Z3233 u64 64),(R (R Z6705 u47 47) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4462,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1574,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1574,Z1574⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5819 u117 117),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3527,Z6858,Z3527,Z3527⟩⟩,⟨⟨Z776,(R Z4706 u127 127),Z776,Z776⟩,⟨Z1754,(R Z5233 u93 93),Z1754,Z1754⟩,⟨Z2665,(R (R Z6092 u47 47) u111 111),Z2665,Z2665⟩,⟨Z3760,Z7073,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7154,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5308 u117 117),Z1814,Z1814⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6180,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z247,Z4091,Z7339,Z247⟩,⟨Z1103,(R (R Z4908 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1945,Z5488,Z1945,Z1945⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6468,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4288 u90 90),(R Z7689 u28 28),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5065 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u121 Z2128 121),(R Z5652 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6755,Z3352,Z3352⟩⟩,⟨⟨Z652,Z4529,Z652,Z652⟩,⟨Z1639,(R (R Z5142 u20 20) u84 84),Z1639,Z1639⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5864 u117 117),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3591,Z6906,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z7203,(R u1 Z37 1)⟩,⟨Z864,(R (R Z4793 u76 76) u90 90),Z864,Z864⟩,⟨(R u52 Z1830 52),(R Z5367 u90 90),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 Z2827 56),Z6244,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z296,(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R Z7441 u47 47) u111 111),Z296⟩,⟨Z1128,(R Z4945 u90 90),Z1128,Z1128⟩,⟨(R Z1974 u110 110),(R Z5521 u93 93),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,(R Z6552 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z454,Z4340,(R Z7750 u28 28),Z454⟩,⟨Z1389,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1389,Z1389⟩,⟨Z2213,(R Z5719 u107 107),Z2213,Z2213⟩,⟨Z3413,Z6789,Z3413,Z3413⟩⟩,⟨⟨Z692,(R (R Z4607 u107 107) u117 117),Z692,Z692⟩,⟨(R u1 Z1663 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z5988,Z2585,Z2585⟩,⟨Z3633,(R (R Z6979 u47 47) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3996 u76 76) u93 93),(R Z7249 u28 28),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R (R Z4840 u76 76) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,(R (R Z5407 u90 90) u127 127),Z1857,Z1857⟩,⟨(R u56 (R u52 Z2879 52) 56),(R Z6312 u28 28),(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4168 u20 20) u84 84),Z7469,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z4994,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2024 u111 111),(R Z5570 u93 93),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u62 Z3182 62),(R (R Z6641 u47 47) u111 111),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4407 u93 93) u117 117),(R (R Z7800 u47 47) u111 111),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2285,(R Z5790 u107 107),Z2285,Z2285⟩,⟨Z3471,(R Z6840 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),(R Z4647 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1724,Z1724⟩,⟨Z2651,Z6052,Z2651,Z2651⟩,⟨Z3719,Z7048,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4036 u76 76) u117 117),(R (R Z7284 u47 47) u111 111),(R Z164 u20 20)⟩,⟨Z1044,(R Z4878 u76 76),Z1044,Z1044⟩,⟨Z1894,(R Z5450 u117 117),Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6384,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4220 u107 107),(R Z7578 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5036,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2074,(R Z5604 u117 117),Z2074,Z2074⟩,⟨(R u126 Z3303 126),Z6717,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z609,Z4472,Z609,Z609⟩,⟨Z1585,(R (R Z5122 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u62 Z2356 62),Z5826,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3545,Z6865,Z3545,Z3545⟩⟩,⟨⟨Z782,(R (R Z4719 u117 117) u127 127),Z782,Z782⟩,⟨(R u106 Z1758 106),Z5245,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6112,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,⟨Z3780,Z7078,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,Z7181,(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,(R Z5321 u90 90),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6196 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z269,Z4104,Z7378,Z269⟩,⟨Z1110,(R (R Z4913 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1950,Z5497,Z1950,Z1950⟩,⟨(R u57 Z3021 57),Z6492,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4307 u90 90),(R (R (R Z7694 u28 28) u47 47) u111 111),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2177 106),(R Z5659 u117 117),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3373,(R (R Z6761 u47 47) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4540 u117 117),Z663,Z663⟩,⟨Z1646,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1646,Z1646⟩,⟨Z2507,Z5898,Z2507,Z2507⟩,⟨Z3596,(R Z6922 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R (R Z7212 u47 47) u111 111),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R Z4818 u76 76) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u52 Z1834 52),(R (R Z5383 u90 90) u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 Z2833 56),Z6260,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4140 u20 20) u84 84),(R Z7446 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z4959,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z5535 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3116,Z6576,Z3116,Z3116⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4366 u127 127),(R (R (R Z7756 u28 28) u47 47) u111 111),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1393,Z1393⟩,⟨Z2248,Z5730,Z2248,Z2248⟩,⟨Z3427,Z6798,Z3427,Z3427⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4619 u107 107) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1678 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6004,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3645,Z6986,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4004 u76 76),(R Z7256 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z4851 u76 76),Z956,Z956⟩,⟨Z1866,(R Z5419 u93 93),Z1866,Z1866⟩,⟨(R u56 Z2888 56),Z6332,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7482,(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5004,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2038 56),(R Z5579 u93 93),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3197 126),(R (R Z6661 u47 47) u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z550,(R (R Z4418 u93 93) u127 127),Z7823,Z550⟩,⟨(R u126 Z1546 126),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2313,(R (R Z5803 u107 107) u117 117),Z2313,Z2313⟩,⟨Z3498,(R Z6844 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z754 u111 111),Z4652,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1741,Z5209,Z1741,Z1741⟩,⟨Z2657,(R Z6064 u28 28),Z2657,Z2657⟩,⟨Z3735,Z7054,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4048 u76 76) u127 127),Z7293,(R Z190 u84 84)⟩,⟨(R Z1072 u117 117),(R (R Z4885 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1899,Z5458,Z1899,Z1899⟩,⟨(R u121 Z2955 121),Z6404,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4251 u127 127),(R (R (R Z7594 u28 28) u47 47) u111 111),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5043 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z5623 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3318,Z6733,Z3318,Z3318⟩⟩,⟨⟨Z620,Z4484,Z620,Z620⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5127 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),(R (R Z5834 u117 117) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3550,(R (R Z6875 u47 47) u111 111),Z3550,Z3550⟩⟩,⟨⟨Z794,(R (R Z4735 u76 76) u90 90),Z794,Z794⟩,⟨Z1770,Z5251,Z1770,Z1770⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6132 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,⟨Z3805,Z7091,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7124,(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R (R Z4750 u76 76) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1788,(R Z5277 u107 107),Z1788,Z1788⟩,⟨Z2732,Z6152,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,Z7313,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z4892 u76 76),Z1077,Z1077⟩,⟨(R Z1922 u117 117),(R Z5476 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),Z6432,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4267 u90 90),(R (R Z7615 u47 47) u111 111),(R u71 Z367 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2097 57),(R Z5634 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,Z6743,Z3326,Z3326⟩⟩,⟨⟨Z629,(R Z4499 u117 117),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5133 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5845,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3569,Z6889,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7192 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R Z4770 u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5346 u90 90),Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z6216,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,(R (R Z4124 u20 20) u84 84),Z7403,Z289⟩,⟨Z1119,(R (R Z4919 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1960,(R Z5504 u117 117),Z1960,Z1960⟩,⟨(R u57 Z3032 57),Z6516,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4315 u93 93),(R Z7737 u28 28),(R u65 Z428 65)⟩,⟨Z1375,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1375,Z1375⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5689 u117 117),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3382,Z6780,Z3382,Z3382⟩⟩,⟨⟨Z679,(R Z4592 u107 107),Z679,Z679⟩,⟨Z1653,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1653,Z1653⟩,⟨(R u121 Z2535 121),Z5963,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z6936 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7234,(R u65 Z63 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4829 u76 76) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,(R Z5395 u90 90),Z1845,Z1845⟩,⟨Z2842,Z6280,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7454,(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z4982 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6600,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z509,(R (R Z4387 u93 93) u107 107),(R (R (R Z7767 u28 28) u47 47) u111 111),Z509⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5094 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z5738,Z2259,Z2259⟩,⟨Z3447,Z6818,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z4630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2617 52),(R (R Z6020 u47 47) u111 111),(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3670,(R (R Z7028 u47 47) u111 111),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4018 u76 76),Z7268,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z4868 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5426 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2933 57),Z6352,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z334,(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7512 u28 28),Z334⟩,⟨Z1210,Z5010,Z1210,Z1210⟩,⟨(R u56 Z2047 56),Z5587,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6680 u47 47) u111 111),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z559,Z4448,(R (R Z7843 u47 47) u111 111),Z559⟩,⟨Z1560,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z1560,Z1560⟩,⟨(R Z2321 u47 47),(R (R Z5816 u107 107) u127 127),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3519,Z6852,Z3519,Z3519⟩⟩,⟨⟨Z771,(R Z4690 u127 127),Z771,Z771⟩,⟨Z1750,(R Z5223 u93 93),Z1750,Z1750⟩,⟨(R Z2662 u116 116),Z6081,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3756,Z7070,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R (R (R Z7134 u28 28) u47 47) u111 111),(R u1 Z17 1)⟩,⟨(R Z810 u76 76),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1797,Z5296,Z1797,Z1797⟩,⟨Z2743,Z6172,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4076,Z7336,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5482,Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6456 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z387,(R Z4282 u90 90),Z7639,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5061 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5639 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3339,Z6750,Z3339,Z3339⟩⟩,⟨⟨(R Z649 u93 93),Z4523,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1635,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1635,Z1635⟩,⟨Z2499,(R Z5858 u117 117),Z2499,Z2499⟩,⟨Z3575,Z6902,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,Z7197,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R Z4787 u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5356 u90 90),Z1827,Z1827⟩,⟨(R (R Z2821 u117 117) u120 120),Z6232,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z293,(R (R Z4130 u20 20) u84 84),Z7435,Z293⟩,⟨Z1125,(R Z4939 u90 90),Z1125,Z1125⟩,⟨Z1969,(R Z5516 u93 93),Z1969,Z1969⟩,⟨(R u121 Z3048 121),(R Z6536 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,(R Z4336 u107 107),(R Z7743 u28 28),Z440⟩,⟨Z1381,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1381,Z1381⟩,⟨Z2209,(R Z5703 u117 117),Z2209,Z2209⟩,⟨Z3388,Z6785,Z3388,Z3388⟩⟩,⟨⟨Z684,(R Z4600 u107 107),Z684,Z684⟩,⟨Z1657,(R (R Z5166 u20 20) u84 84),Z1657,Z1657⟩,⟨(R u121 Z2548 121),Z5976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,Z6955,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u76 76),Z7241,(R u65 Z67 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4836 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1851,(R Z5403 u90 90),Z1851,Z1851⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6296,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4163 u20 20) u84 84),Z7461,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z4989,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6628,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4402 u93 93),(R (R Z7791 u47 47) u111 111),(R Z540 u76 76)⟩,⟨Z1461,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1461,Z1461⟩,⟨(R u106 Z2279 106),(R Z5743 u117 117),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),Z4643,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,Z6040,Z2625,Z2625⟩,⟨Z3689,Z7042,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z159,(R Z4028 u76 76),(R (R Z7275 u47 47) u111 111),Z159⟩,⟨Z1027,(R (R Z4874 u76 76) u107 107),Z1027,Z1027⟩,⟨Z1885,Z5435,Z1885,Z1885⟩,⟨(R u57 Z2941 57),Z6368,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4199 u93 93),(R (R (R Z7528 u28 28) u47 47) u111 111),(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5029,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2058,Z5596,Z2058,Z2058⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6708 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨Z1577,(R (R Z5119 u20 20) u84 84),Z1577,Z1577⟩,⟨(R (R Z2345 u110 110) u111 111),Z5821,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3530,Z6859,Z3530,Z3530⟩⟩,⟨⟨Z777,(R Z4707 u127 127),Z777,Z777⟩,⟨(R u106 Z1755 106),(R (R Z5234 u93 93) u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6100,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3762,Z7074,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R (R Z7155 u47 47) u111 111),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),(R Z5312 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2777 62),Z6184,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z265,Z4092,(R (R (R Z7359 u28 28) u47 47) u111 111),Z265⟩,⟨Z1105,(R (R Z4909 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1946,Z5489,Z1946,Z1946⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),(R Z4294 u90 90),(R Z7690 u28 28),(R u1 Z401 1)⟩,⟨Z1360,(R (R Z5066 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u106 Z2164 106),Z5655,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3353,Z6757,Z3353,Z3353⟩⟩,⟨⟨Z653,Z4531,Z653,Z653⟩,⟨Z1640,(R (R Z5143 u20 20) u84 84),Z1640,Z1640⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z5868 u127 127),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3593,Z6913,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z7204,(R u1 Z38 1)⟩,⟨Z873,(R Z4802 u76 76),Z873,Z873⟩,⟨Z1831,(R Z5371 u90 90),Z1831,Z1831⟩,⟨(R u56 Z2828 56),Z6248,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z297,(R (R (R Z4136 u20 20) u84 84) u93 93),Z7443,Z297⟩,⟨Z1129,(R Z4946 u90 90),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z5525 u93 93),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z6560 u28 28) u47 47) u111 111),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4344,(R (R (R Z7751 u28 28) u47 47) u111 111),(R Z462 u42 42)⟩,⟨Z1390,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1390,Z1390⟩,⟨(R Z2215 u47 47),(R Z5723 u107 107),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3415,(R (R Z6790 u47 47) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z695,(R Z4614 u107 107),Z695,Z695⟩,⟨(R u1 Z1666 1),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,(R Z5992 u28 28),Z2592,Z2592⟩,⟨Z3641,(R Z6982 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u76 76),(R Z7251 u28 28),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z4842 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1859,(R (R Z5413 u90 90) u117 117),Z1859,Z1859⟩,⟨(R u56 Z2881 56),Z6316,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4170 u20 20) u84 84),(R (R Z7471 u47 47) u111 111),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z4995,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z5575 u93 93),Z2030,Z2030⟩,⟨(R u62 Z3191 62),(R (R Z6644 u47 47) u111 111),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4408 u93 93) u117 117),Z7808,(R Z545 u107 107)⟩,⟨(R Z1472 u30 30),(R (R (R Z5103 u20 20) u84 84) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5796 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3472,(R Z6841 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R Z4648 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u42 42),(R Z5196 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2652,Z6056,Z2652,Z2652⟩,⟨Z3722,Z7049,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4042 u76 76),(R (R Z7287 u47 47) u111 111),(R Z166 u20 20)⟩,⟨Z1046,(R (R Z4879 u76 76) u117 117),Z1046,Z1046⟩,⟨Z1895,(R Z5453 u127 127),Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6387,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4223,(R Z7588 u28 28),(R u7 Z343 7)⟩,⟨Z1235,(R Z5038 u117 117),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z5606,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3306 126),Z6719,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z612,(R Z4478 u107 107),Z612,Z612⟩,⟨(R Z1600 u93 93),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2358 62),(R Z5828 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3546,(R (R Z6866 u47 47) u111 111),Z3546,Z3546⟩⟩,⟨⟨Z783,(R Z4730 u127 127),Z783,Z783⟩,⟨Z1761,(R Z5246 u127 127),Z1761,Z1761⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6120,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,⟨Z3799,(R (R Z7079 u47 47) u111 111),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7182,(R u65 Z26 65)⟩,⟨(R u1 Z830 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,(R Z5325 u90 90),Z1819,Z1819⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6200,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z270,(R Z4108 u117 117),(R (R Z7380 u47 47) u111 111),Z270⟩,⟨Z1112,(R (R Z4914 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1951,(R Z5498 u127 127),Z1951,Z1951⟩,⟨(R u57 Z3022 57),(R Z6496 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4308 u90 90),(R Z7696 u28 28),(R u65 Z421 65)⟩,⟨Z1369,(R (R Z5071 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5661,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3375,Z6764,Z3375,Z3375⟩⟩,⟨⟨(R Z673 u30 30),Z4548,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1649,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z5930,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z6925,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u107 107),Z7220,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z4819 u76 76) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1835 52),(R (R Z5384 u90 90) u107 107),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 Z2834 56),Z6264,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4142 u20 20) u84 84),(R Z7447 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R Z5536 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6580,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z493,(R Z4371 u93 93),(R Z7759 u28 28),Z493⟩,⟨Z1427,(R (R Z5089 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2249,(R Z5731 u127 127),Z2249,Z2249⟩,⟨Z3428,Z6799,Z3428,Z3428⟩⟩,⟨⟨(R Z703 u110 110),Z4623,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6008,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3647,Z6988,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4008 u76 76),Z7258,(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4852 u76 76),Z958,Z958⟩,⟨(R Z1867 u116 116),(R Z5420 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6335,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4182 u20 20) u84 84),(R (R Z7483 u47 47) u111 111),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5005,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R (R Z5580 u93 93) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3199 126),(R (R Z6664 u47 47) u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z551,(R (R Z4419 u93 93) u127 127),(R (R Z7824 u47 47) u111 111),Z551⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2316 u47 47),(R Z5805 u107 107),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3500,(R (R (R Z6845 u28 28) u47 47) u111 111),Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4659 u117 117),Z758,Z758⟩,⟨(R u106 Z1743 106),Z5214,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,Z6068,Z2658,Z2658⟩,⟨Z3737,Z7055,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4049 u20 20) u84 84),(R Z7297 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4887 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1902,Z5459,Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6408,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4254 u90 90),(R Z7596 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),Z5045,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u120 120),Z5625,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3319,Z6737,Z3319,Z3319⟩⟩,⟨⟨Z621,Z4486,Z621,Z621⟩,⟨(R Z1604 u127 127),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,Z5838,Z2454,Z2454⟩,⟨Z3563,(R (R Z6878 u47 47) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z798,(R (R Z4742 u76 76) u107 107),Z798,Z798⟩,⟨Z1771,(R Z5254 u117 117),Z1771,Z1771⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6136,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,⟨Z3806,Z7107,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R Z7128 u28 28),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1789,(R Z5283 u107 107),Z1789,Z1789⟩,⟨Z2735,Z6156,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,Z7325,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z4899 u76 76) u117 117),Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R Z5479 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6440 u47 47) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4272 u90 90),(R (R Z7627 u47 47) u111 111),(R u71 Z368 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5058 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2099 57),Z5636,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z6744,Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4510 u127 127),Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z5848 u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3570,(R Z6891 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,Z7193,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4776 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1824 52),(R Z5350 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2815 126),Z6219,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R (R (R Z4126 u20 20) u84 84) u90 90),Z7407,Z290⟩,⟨Z1121,(R (R (R Z4920 u20 20) u84 84) u127 127),Z1121,Z1121⟩,⟨Z1962,(R Z5508 u127 127),Z1962,Z1962⟩,⟨(R u57 Z3033 57),(R (R Z6521 u47 47) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u93 93),(R (R (R Z7738 u28 28) u47 47) u111 111),(R u65 Z430 65)⟩,⟨Z1376,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1376,Z1376⟩,⟨Z2191,Z5691,Z2191,Z2191⟩,⟨Z3384,Z6782,Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z4594 u107 107),Z680,Z680⟩,⟨Z1654,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1654,Z1654⟩,⟨(R u121 Z2541 121),Z5964,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z6939,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3986 u76 76) u90 90),(R (R Z7235 u47 47) u111 111),(R u65 Z64 65)⟩,⟨(R Z913 u84 84),(R Z4830 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R (R Z5396 u90 90) u127 127),Z1846,Z1846⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6281 u47 47) u111 111),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7457,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z4983,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5559 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3124,Z6604,Z3124,Z3124⟩⟩,⟨⟨Z514,(R Z4391 u93 93),Z7777,Z514⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5095 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2260,(R Z5739 u117 117),Z2260,Z2260⟩,⟨Z3451,Z6825,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),(R Z4635 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2619 52),Z6028,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3671,Z7037,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4019 u76 76),(R (R Z7269 u47 47) u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z4869 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1874,(R (R Z5427 u93 93) u117 117),Z1874,Z1874⟩,⟨(R u57 Z2938 57),Z6356,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4191 u90 90),Z7515,(R u7 Z335 7)⟩,⟨Z1222,(R Z5022 u107 107),Z1222,Z1222⟩,⟨Z2048,(R Z5589 u107 107),Z2048,Z2048⟩,⟨Z3229,Z6688,Z3229,Z3229⟩⟩,⟨⟨Z561,(R Z4455 u117 117),(R (R Z7847 u47 47) u111 111),Z561⟩,⟨Z1566,(R (R Z5115 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2339,Z5817,Z2339,Z2339⟩,⟨Z3521,(R (R Z6853 u47 47) u111 111),Z3521,Z3521⟩⟩,⟨⟨Z773,(R Z4691 u127 127),Z773,Z773⟩,⟨(R u106 Z1752 106),(R Z5227 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2663 u116 116),Z6084,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3758,Z7071,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7141,(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z4755 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1803,(R Z5299 u117 117),Z1803,Z1803⟩,⟨Z2744,Z6175,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4080,Z7337,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4906 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,Z5483,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6460,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4283 u90 90),(R (R (R Z7649 u28 28) u47 47) u111 111),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5062 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5646 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3341,Z6753,Z3341,Z3341⟩⟩,⟨⟨(R Z650 u93 93),Z4524,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1637,(R (R Z5140 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2500,(R (R Z5859 u117 117) u127 127),Z2500,Z2500⟩,⟨Z3579,Z6903,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z7198,Z35⟩,⟨(R u65 Z856 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1828 52),(R (R Z5362 u90 90) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2825,Z6236,Z2825,Z2825⟩⟩,⟨⟨Z294,(R (R Z4131 u20 20) u84 84),Z7439,Z294⟩,⟨Z1126,(R Z4941 u90 90),Z1126,Z1126⟩,⟨(R Z1971 u110 110),(R (R Z5517 u93 93) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),(R Z6544 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z443,Z4337,(R (R (R Z7745 u28 28) u47 47) u111 111),Z443⟩,⟨Z1384,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1384,Z1384⟩,⟨(R Z2210 u47 47),(R (R Z5704 u117 117) u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3390,Z6786,Z3390,Z3390⟩⟩,⟨⟨Z689,(R Z4602 u107 107),Z689,Z689⟩,⟨Z1658,(R (R Z5167 u20 20) u84 84),Z1658,Z1658⟩,⟨Z2560,Z5980,Z2560,Z2560⟩,⟨Z3619,Z6975,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u76 76) u93 93),Z7244,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4837 u76 76) u127 127),Z917,Z917⟩,⟨Z1853,(R (R Z5404 u90 90) u117 117),Z1853,Z1853⟩,⟨(R (R Z2876 u120 120) u127 127),Z6304,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4164 u20 20) u84 84),Z7463,(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z4990 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z5564 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6632,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4403 u93 93),Z7798,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5100 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2280 106),(R Z5748 u117 117),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3469,(R (R Z6836 u47 47) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),Z4644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1706,Z1706⟩,⟨Z2629,Z6044,Z2629,Z2629⟩,⟨Z3716,(R Z7043 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4030 u76 76),Z7279,(R Z162 u20 20)⟩,⟨Z1032,(R Z4876 u76 76),Z1032,Z1032⟩,⟨Z1888,Z5438,Z1888,Z1888⟩,⟨(R u57 Z2944 57),Z6376,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4208,(R (R Z7543 u47 47) u111 111),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),Z5030,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2067,(R Z5597 u127 127),Z2067,Z2067⟩,⟨(R Z3237 u47 47),Z6715,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z605,(R Z4466 u127 127),Z605,Z605⟩,⟨Z1579,(R (R Z5120 u20 20) u84 84),Z1579,Z1579⟩,⟨(R Z2347 u111 111),(R Z5822 u127 127),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3531,(R (R Z6860 u47 47) u111 111),Z3531,Z3531⟩⟩,⟨⟨Z779,(R Z4715 u117 117),Z779,Z779⟩,⟨(R u106 Z1756 106),Z5239,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u52 Z2668 52),Z6104,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3763,Z7075,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R (R Z7167 u47 47) u111 111),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1816 u107 107),(R Z5319 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2780 62),Z6188,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z267,Z4096,Z7370,Z267⟩,⟨Z1106,(R (R Z4910 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1948,Z5492,Z1948,Z1948⟩,⟨(R u57 Z3019 57),Z6476,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z410,(R Z4295 u90 90),(R Z7692 u28 28),Z410⟩,⟨(R Z1363 u28 28),(R (R Z5067 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2166 106),Z5656,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3357,Z6759,Z3357,Z3357⟩⟩,⟨⟨Z654,Z4532,Z654,Z654⟩,⟨Z1643,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1643,Z1643⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z5871 u117 117) u127 127),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3594,(R (R Z6914 u47 47) u111 111),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,Z7207,(R u1 Z39 1)⟩,⟨Z882,(R Z4807 u76 76),Z882,Z882⟩,⟨(R u52 Z1832 52),(R (R Z5372 u90 90) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u56 Z2830 56),Z6252,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z298,(R (R Z4138 u20 20) u84 84),(R Z7444 u28 28),Z298⟩,⟨(R u7 Z1132 7),(R Z4950 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u110 110),(R (R Z5531 u93 93) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3104,(R Z6568 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u106 Z473 106),(R Z4354 u117 117),(R Z7753 u28 28),(R u106 Z473 106)⟩,⟨Z1391,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1391,Z1391⟩,⟨Z2242,Z5725,Z2242,Z2242⟩,⟨Z3422,Z6794,Z3422,Z3422⟩⟩,⟨⟨(R Z700 u110 110),(R Z4616 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5172 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,Z5996,Z2605,Z2605⟩,⟨Z3642,Z6983,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,(R Z4002 u76 76),(R Z7253 u28 28),Z87⟩,⟨(R Z942 u20 20),(R Z4847 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1862,(R (R Z5417 u90 90) u127 127),Z1862,Z1862⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6324,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4171 u20 20) u84 84),Z7479,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4998 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,(R (R Z5576 u93 93) u127 127),Z2035,Z2035⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6652,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z547,(R Z4414 u93 93),(R (R Z7809 u47 47) u111 111),Z547⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z5800 u107 107),Z2295,Z2295⟩,⟨Z3489,(R Z6842 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z4649,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5206 u90 90),Z1739,Z1739⟩,⟨Z2655,Z6057,Z2655,Z2655⟩,⟨Z3724,(R (R Z7050 u47 47) u111 111),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4046 u76 76) u127 127),Z7289,(R (R Z188 u76 76) u84 84)⟩,⟨Z1047,(R Z4881 u76 76),Z1047,Z1047⟩,⟨Z1897,Z5456,Z1897,Z1897⟩,⟨(R u57 Z2948 57),(R (R Z6392 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4232,(R Z7590 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5040,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,(R Z5617 u107 107),Z2078,Z2078⟩,⟨(R (R Z3315 u120 120) u127 127),Z6720,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z615,(R Z4480 u107 107),Z615,Z615⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5125 u20 20) u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2362 62),(R Z5831 u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3547,Z6870,Z3547,Z3547⟩⟩,⟨⟨Z787,(R Z4731 u127 127),Z787,Z787⟩,⟨Z1765,(R Z5249 u107 107),Z1765,Z1765⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6124,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,⟨Z3801,Z7083,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7184,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5328 u90 90) u93 93),Z1820,Z1820⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6204,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z286,Z4114,(R (R Z7389 u47 47) u111 111),Z286⟩,⟨Z1114,(R (R Z4915 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1953,(R Z5499 u117 117),Z1953,Z1953⟩,⟨(R u57 Z3029 57),Z6500,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4310 u90 90) u127 127),Z7713,(R u65 Z422 65)⟩,⟨Z1370,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1370,Z1370⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5662 u127 127),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3376,Z6767,Z3376,Z3376⟩⟩,⟨⟨(R Z675 u30 30),(R Z4550 u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1650,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1650,Z1650⟩,⟨(R u57 Z2512 57),(R (R Z5942 u47 47) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z6928,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u76 76),Z7223,(R u1 Z43 1)⟩,⟨Z897,(R (R (R Z4822 u76 76) u93 93) u117 117),Z897,Z897⟩,⟨Z1836,(R (R Z5388 u90 90) u107 107),Z1836,Z1836⟩,⟨Z2836,Z6268,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4144 u20 20) u84 84),(R Z7449 u28 28),(R u7 Z311 7)⟩,⟨(R u7 Z1141 7),Z4964,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z5540 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6584,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z497,(R Z4375 u93 93),(R (R (R Z7760 u28 28) u47 47) u111 111),Z497⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5090 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2250,Z5732,Z2250,Z2250⟩,⟨Z3433,Z6802,Z3433,Z3433⟩⟩,⟨⟨(R Z704 u110 110),Z4624,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),Z6012,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3649,(R (R (R Z6998 u28 28) u47 47) u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u76 76) u107 107),Z7261,(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R Z4853 u76 76),Z961,Z961⟩,⟨(R Z1868 u116 116),(R (R Z5422 u93 93) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u56 (R u52 Z2891 52) 56),(R (R Z6337 u47 47) u111 111),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4184 u20 20) u84 84),(R (R Z7487 u47 47) u111 111),(R u71 Z331 71)⟩,⟨Z1182,Z5006,Z1182,Z1182⟩,⟨(R u56 Z2042 56),(R (R Z5582 u93 93) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3201 126),Z6672,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z553,Z4422,(R (R Z7827 u47 47) u111 111),Z553⟩,⟨Z1553,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1553,Z1553⟩,⟨(R Z2318 u47 47),(R (R Z5806 u107 107) u127 127),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3501,(R Z6847 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z762,(R Z4671 u127 127),Z762,Z762⟩,⟨Z1744,Z5220,Z1744,Z1744⟩,⟨Z2659,Z6072,Z2659,Z2659⟩,⟨Z3738,(R Z7058 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4051 u20 20) u84 84),Z7300,(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4888 u76 76) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1919,(R Z5460 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4256 u90 90),Z7598,(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),(R Z5047 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u120 120),Z5630,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3320,(R Z6738 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z623,Z4490,Z623,Z623⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5130 u20 20) u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5839 u117 117),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3564,(R (R Z6882 u47 47) u111 111),Z3564,Z3564⟩⟩,⟨⟨Z799,(R Z4745 u76 76),Z799,Z799⟩,⟨Z1773,Z5260,Z1773,Z1773⟩,⟨Z2722,Z6140,Z2722,Z2722⟩,⟨Z3809,(R Z7108 u28 28),Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33201 ok33201)
