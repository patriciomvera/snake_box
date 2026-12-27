import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38718 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136350985551916) (lf 155653) (lf 155653)) (node (lf 103915460059301) (lf 1103500665357533196) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200348022960848916) (lf 6272631650169745866760) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25502253148) (lf 1071975465952804952) (lf 25502253148) (lf 25502253148))) (node (node (lf 1302673) (lf 7822320301741961707564) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 1130493676758532122) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 7969759128750899150860) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293463)) (node (node (lf 14564139159) (lf 9371927879724791709760) (lf 14564139159) (lf 14564139159)) (node (lf 106115624272048) (lf 134701181108260) (lf 106115624272048) (lf 106115624272048)) (node (lf 59930430971973) (lf 855768598575562778) (lf 59930430971973) (lf 59930430971973)) (lf 3359063)) (node (node (lf 10625756950164884652048) (lf 9371981937213971415130) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564270279) (lf 134705074077790) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 101166479114282) (lf 17114718439) (lf 17114718439)) (lf 119857237147676))) (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1103478675661520916) (lf 1433647) (lf 1433647)) (node (lf 6376022087) (lf 7969876220142187741192) (lf 6376022087) (lf 6376022087)) (lf 1720444884563640382)) (node (node (lf 1187981) (lf 7379562420672666271798) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 1130522264061280282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 7231817312605183361044) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326247)) (node (node (lf 87421711769747) (lf 9150539933640156676168) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 1103500667102363686) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780391) (lf 828759099465662500) (lf 65428391780391) (lf 65428391780391)) (lf 3457381)) (node (node (lf 15235113123) (lf 1103472077786349576) (lf 15235113123) (lf 15235113123)) (node (lf 119860593516738) (lf 1130534361105285182) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007267) (lf 104465953521726) (lf 2007267) (lf 2007267)) (lf 9371765730346996776988))) (node (node (node (lf 13221666949) (lf 1884262) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 1130488178931875862) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 828743704692031500) (lf 53332287332425) (lf 53332287332425)) (lf 3285391)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 134702925594656) (lf 4362592303) (lf 4362592303)) (node (lf 1008928926708908190) (lf 792716001010778134) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522871)) (node (node (lf 103914386186389) (lf 123159932829786) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 1130512369530224682) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 972867686445547556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859)) (node (node (lf 1324114368627269666) (lf 1103492968507588616) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 16040714439) (lf 1103500669518282826) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 122058139566174) (lf 2007253) (lf 2007253)) (lf 9371846795140289593372))) (node (node (node (lf 1206988890464952324) (lf 136354475212896) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11879686289) (lf 1130511268676403222) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189259) (lf 7305604284502109274124) (lf 52233044189259) (lf 52233044189259)) (lf 3244301)) (node (node (lf 14295408773) (lf 109964048269376) (lf 14295408773) (lf 14295408773)) (node (lf 1144019871287656622) (lf 1103475378200330276) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1859683) (lf 972859989864153110) (lf 1859683) (lf 1859683)) (lf 3342661)) (node (node (lf 4228112411) (lf 8412697198885266473044) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1130514568956166192) (lf 1646665) (lf 1646665)) (node (lf 1630363545496207434) (lf 855775195645329446) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 3416479)) (node (node (lf 96218878664867) (lf 137998104789004) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698586323) (lf 138004682096744) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 1071961172301643838) (lf 17114783927) (lf 17114783927)) (lf 9371927859933582409756)))) (node (node (node (node (lf 548899) (lf 116560447045686) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 1130534357749841932) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 828753600028393480) (lf 117112149942421) (lf 117112149942421)) (lf 2007277)) (node (node (lf 1695903) (lf 123156845821996) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1130496975293464602) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 7969786150348663422988) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 14564139145) (lf 9371972915721065496640) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 1130496976098770982) (lf 5033730115) (lf 5033730115)) (node (lf 13134568224772871192612) (lf 999895880608120864) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3440987)) (node (node (lf 2617548835) (lf 9372063005305799114848) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 134706147819630) (lf 13490495625) (lf 13490495625)) (node (lf 17114718383) (lf 855785096081817648) (lf 17114718383) (lf 17114718383)) (lf 136349911810076))) (node (node (node (lf 4630618117) (lf 1638472) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 1103489670777962516) (lf 7449485359) (lf 7449485359)) (node (lf 6375923735) (lf 8191246156226359771144) (lf 6375923735) (lf 6375923735)) (lf 140203773386943)) (node (node (lf 1204243) (lf 8265006136212335362102) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 137999044902938) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 101165002129428) (lf 6510338127) (lf 6510338127)) (lf 3244337)) (node (node (lf 86871888846994) (lf 9371927884122838220872) (lf 86871888846994) (lf 86871888846994)) (node (lf 11953868501719538221060) (lf 134701315325990) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526599) (lf 855785095276511268) (lf 131407143526599) (lf 131407143526599)) (lf 3309929)) (node (node (lf 3020201989) (lf 1103475376321282056) (lf 3020201989) (lf 3020201989)) (node (lf 7449731147) (lf 1103500669115629636) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 107764488405060) (lf 2023651) (lf 2023651)) (lf 8043645193033766928412))) (node (node (node (lf 145136608681988) (lf 123159530176596) (lf 145136608681988) (lf 145136608681988)) (node (lf 16040583343) (lf 1130493676490096662) (lf 16040583343) (lf 16040583343)) (node (lf 123709622493385) (lf 7453151215494289850380) (lf 123709622493385) (lf 123709622493385)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 8486457137089800208438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 138001997414432) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144036915530023070) (lf 828753600967917590) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473723)) (node (node (lf 121506572181645) (lf 139652607492186) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1130525563669954602) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 828759099599880230) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 127005875298467) (lf 1103503963624030216) (lf 127005875298467) (lf 127005875298467)) (node (lf 1843407) (lf 138002266128458) (lf 1843407) (lf 1843407)) (node (lf 991351) (lf 7969876249829001691198) (lf 991351) (lf 991351)) (lf 125354795368476))) (node (node (node (lf 774704907479523460) (lf 139653278580836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 1130514567211335702) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 855760899175350284) (lf 50033349713947) (lf 50033349713947)) (lf 3211535)) (node (node (lf 3691175955) (lf 9150485886046581620800) (lf 3691175955) (lf 3691175955)) (node (lf 1144019320927797406) (lf 134702523777060) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 843875) (lf 101165404782618) (lf 843875) (lf 843875)) (lf 3293511)) (node (node (lf 6375858207) (lf 9371954912317672259668) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 1130525564072607792) (lf 57730333745223) (lf 57730333745223)) (node (lf 893029) (lf 8191246172719034187814) (lf 893029) (lf 893029)) (lf 3539325)) (node (node (lf 11544125602) (lf 1130494775330652172) (lf 11544125602) (lf 11544125602)) (node (lf 14698569875) (lf 6051162634893771505672) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484952) (lf 8191327254005001420868) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 9371972895929856196636)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 134700106776596) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 972878683709308936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1941693)) (node (node (lf 1140957193) (lf 139649520484396) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 1103486372645683226) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 7305793435686459179020) (lf 6241820701) (lf 6241820701)) (lf 3277089)) (node (node (lf 972878684649324680) (lf 119860189937736) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13356277955) (lf 138001058676774) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 108858631045152) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375457)) (node (node (lf 11208532131) (lf 1103463281693196296) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1103490773108179006) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 7453376415266868084784) (lf 1958065) (lf 1958065)) (lf 9150359765465805717532))) (node (node (node (lf 9463472261) (lf 125357748158536) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1103500665894404116) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419557378146326) (lf 999873891047030792) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 1148555359906676926)) (node (node (lf 1812127763) (lf 9371810780636921724982) (lf 1812127763) (lf 1812127763)) (node (lf 21072691226) (lf 134701314785312) (lf 21072691226) (lf 21072691226)) (node (lf 123710025195727) (lf 972858889278324756) (lf 123710025195727) (lf 123710025195727)) (lf 3391797)) (node (node (lf 119857371898002) (lf 9371972920119112007752) (lf 119857371898002) (lf 119857371898002)) (node (lf 125907571876035) (lf 1103478677137915946) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 101166076461092) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)) (node (node (lf 125905692565637) (lf 134702523547656) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695947) (lf 1130514570432561222) (lf 1695947) (lf 1695947)) (node (lf 2056403) (lf 108864000032838) (lf 2056403) (lf 2056403)) (lf 9150449837458353291292))) (node (node (node (lf 145140366835721) (lf 139652204838996) (lf 145140366835721) (lf 145140366835721)) (node (lf 11215908654132681342992) (lf 1130496975025029142) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368585) (lf 8781316788803793485836) (lf 14564368585) (lf 14564368585)) (lf 3178761)) (node (node (lf 5704491029) (lf 8412724203990356328502) (lf 5704491029) (lf 5704491029)) (node (lf 106115691372719) (lf 138003205521440) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332555800609) (lf 6494019608349008805910) (lf 53332555800609) (lf 53332555800609)) (lf 3408193)) (node (node (lf 990895282651873420) (lf 139653010145376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 127007083520195) (lf 1130534359763107882) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621361843598295112) (lf 891813892429758502) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3449251)) (node (node (lf 126456052375714) (lf 1103512759717183496) (lf 126456052375714) (lf 126456052375714)) (node (lf 1843345) (lf 1130525566756962392) (lf 1843345) (lf 1843345)) (node (lf 8523800631) (lf 891817186803892286) (lf 8523800631) (lf 8523800631)) (lf 8265096193911231774748))) (node (node (node (lf 94568470126724) (lf 100067101294636) (lf 94568470126724) (lf 94568470126724)) (node (lf 20669825044) (lf 1130525562327777302) (lf 20669825044) (lf 20669825044)) (node (lf 122610379350219) (lf 828752500785184780) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 12282224791) (lf 123158187999296) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028256) (lf 1103489671851704356) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 972862187813208090) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 12819095703) (lf 9150621005030519259220) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 138001461477438) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941677) (lf 999890383721447462) (lf 1941677) (lf 1941677)) (lf 3441023)) (node (node (lf 26941055131661) (lf 1130500272888872972) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995624981) (lf 5682263782215928414216) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905708437720) (lf 8781650085962545086532) (lf 136905708437720) (lf 136905708437720)) (lf 105564659515436)))) (node (node (node (node (lf 106663500726404) (lf 1572928) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 1103473178103300116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 7969849198544423469064) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69826975227967)) (node (node (lf 3288473609) (lf 9150566939844758159404) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1103490770692259866) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 972854492306014220) (lf 14832853149) (lf 14832853149)) (lf 3162407)) (node (node (lf 1946378259) (lf 139651399532616) (lf 1946378259) (lf 1946378259)) (node (lf 13624729795) (lf 1103490771497566246) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7231889378995314442276) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 11476983971) (lf 1103466580228128776) (lf 11476983971) (lf 11476983971)) (node (lf 119860593516738) (lf 1130522266477199422) (lf 119860593516738) (lf 119860593516738)) (node (lf 974931) (lf 891817192172601406) (lf 974931) (lf 974931)) (lf 7822239228152575868956))) (node (node (node (lf 10000375941) (lf 1736788) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 137998642249748) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 6051198665889813790732) (lf 8120901717) (lf 8120901717)) (lf 3219847)) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 134701985955872) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862815) (lf 855765300040679444) (lf 140202833862815) (lf 140202833862815)) (lf 3522869)) (node (node (lf 51129505521691) (lf 125358553464916) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571875973) (lf 1130507971483648042) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 882795693897973796) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309935)) (node (node (lf 125355399856260) (lf 1103489669972656136) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 134703462809670) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 111063023288394) (lf 1728691) (lf 1728691)) (lf 8043681221830785957916))) (node (node (node (lf 109960827576452) (lf 136354072559706) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702701) (lf 138001058545686) (lf 11879702701) (lf 11879702701)) (node (lf 16711950553) (lf 6125012663782550487052) (lf 16711950553) (lf 16711950553)) (lf 3293449)) (node (node (lf 14295408787) (lf 9371972910223507357750) (lf 14295408787) (lf 14295408787)) (node (lf 140200686117023) (lf 134706147213344) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321437) (lf 7969849206241004863510) (lf 15101321437) (lf 15101321437)) (lf 3547567)) (node (node (lf 2214846487) (lf 136354877866086) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177416278210) (lf 1130507971886301232) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7315480619) (lf 101166210678822) (lf 7315480619) (lf 7315480619)) (lf 3187075)) (node (node (lf 3154485291) (lf 1130485979237498892) (lf 3154485291) (lf 3154485291)) (node (lf 6107603027) (lf 134705073422430) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 8191327250706466537534) (lf 17114800375) (lf 17114800375)) (lf 8265123215508996046876))) (node (node (node (lf 385055) (lf 8043645201829859950636) (lf 385055) (lf 385055)) (node (lf 1396180759832092694) (lf 1130534358420930582) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 12416376981) (lf 8265096213702441074752) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171377) (lf 1130514568150859812) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430972003) (lf 8191147086930162090010) (lf 59930430972003) (lf 59930430972003)) (lf 3375445)) (node (node (lf 35736342749213) (lf 8486511200076538052698) (lf 35736342749213) (lf 35736342749213)) (node (lf 12101532535098123534344) (lf 134703731900490) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927759) (lf 792726999885283370) (lf 7449927759) (lf 7449927759)) (lf 100066027552796)) (node (node (lf 11068532859376786292772) (lf 1130507969470382092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972254741) (lf 7305604282303086018568) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 8781650087062056714310) (lf 136905573990584) (lf 136905573990584)) (lf 119858310889516))))) (node (node (node (node (node (lf 286725) (lf 139649520484396) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 1130525561656688652) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429617172) (lf 6493992579054663139336) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056429) (lf 1071978764487688286) (lf 2056429) (lf 2056429))) (node (node (lf 1433745) (lf 8486403088396713525292) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 1103473178505953306) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 765688909446594572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162395)) (node (node (lf 12416360585) (lf 8412724209487914467392) (lf 12416360585) (lf 12416360585)) (node (lf 106115490054320) (lf 1103512761596231716) (lf 106115490054320) (lf 106115490054320)) (node (lf 57731139018789) (lf 101166210138144) (lf 57731139018789) (lf 57731139018789)) (lf 3490135)) (node (node (lf 87046201075363972919820304) (lf 9372063002007264231514) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490512009) (lf 138003608961118) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 7969849217236121141290) (lf 16040911055) (lf 16040911055)) (lf 123155772080156))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 134702523645972) (lf 3288719403) (lf 3288719403)) (node (lf 6376022039) (lf 882780300735184904) (lf 6376022039) (lf 6376022039)) (lf 1720444884563509310)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 1103503964831989786) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 120407194837147) (lf 9371900862525073948744) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 1130522264866586662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 7305703376888051138596) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 8338730055520019054755) (lf 1130493675550572552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 1103490773510832196) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1071961177267748926) (lf 2007251) (lf 2007251)) (lf 7379562406379015110684))) (node (node (node (lf 13221798021) (lf 2031736) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 134700240994326) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 7010429357724455305228) (lf 66526963769429) (lf 66526963769429)) (lf 3293443)) (node (node (lf 14161207443) (lf 139650191573046) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 138001460477984) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621479582) (lf 891795194289324054) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3359035)) (node (node (lf 103914386186381) (lf 125358956118106) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670170696942895236) (lf 1130514568553513002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 999889284209819684) (lf 66527500755045) (lf 66527500755045)) (lf 3424627)) (node (node (lf 1324114369164140578) (lf 1130514566271811592) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 16040845519) (lf 1130522267282505802) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1071978769453793374) (lf 2023543) (lf 2023543)) (lf 116558702215196))) (node (node (node (lf 1206988891270283277) (lf 139653010145376) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12953460881) (lf 1103490770423824406) (lf 12953460881) (lf 12953460881)) (node (lf 51133398212635) (lf 7969687071156861091852) (lf 51133398212635) (lf 51133398212635)) (lf 3260685)) (node (node (lf 117108525670533) (lf 7822320312737077985344) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287656606) (lf 1130496975964553252) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913040483) (lf 8781623039076013375510) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 6375596059) (lf 9150566961834990714964) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1103500667773452336) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545496207402) (lf 8781505954281794551846) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 3441021)) (node (node (lf 95669055742114) (lf 1103472078054785036) (lf 95669055742114) (lf 95669055742114)) (node (lf 14295916739) (lf 5460866824533992112136) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7969885260326791331908) (lf 16577781943) (lf 16577781943)) (lf 8412724189696705167388)))) (node (node (node (node (lf 1161964990027153412) (lf 119858981978166) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130304007577765) (lf 1130485979774369812) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 6494019600652427411464) (lf 121510599237829) (lf 121510599237829)) (lf 2007261)) (node (node (lf 1695919) (lf 125355869110316) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 1130500273828397082) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869853) (lf 792710507210866700) (lf 6241869853) (lf 6241869853)) (lf 3178785)) (node (node (lf 101165137297544) (lf 9371981922920320254016) (lf 101165137297544) (lf 101165137297544)) (node (lf 5570601027) (lf 1103478676869480486) (lf 5570601027) (lf 5570601027)) (node (lf 125909316706469) (lf 96764002959392) (lf 125909316706469) (lf 125909316706469)) (lf 3178845)) (node (node (lf 2885984291) (lf 9372063008604333998182) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 138004682702958) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452463) (lf 972878686393663536) (lf 140203773452463) (lf 140203773452463)) (lf 139648446742556))) (node (node (node (lf 2483200005) (lf 116561655005256) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 1103490770289606676) (lf 3154468903) (lf 3154468903)) (node (lf 7986733079) (lf 891787499989942280) (lf 7986733079) (lf 7986733079)) (lf 1148555360443678942)) (node (node (lf 1543675923) (lf 8412580088802280210486) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1130534358689366042) (lf 136352328261814) (lf 136352328261814)) (node (lf 8523620447) (lf 855765297221861396) (lf 8523620447) (lf 8523620447)) (lf 3260721)) (node (node (lf 981871590655615122) (lf 9150593976835685220424) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11953940559313576148996) (lf 137999850209318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526567) (lf 882806693040783396) (lf 131407143526567) (lf 131407143526567)) (lf 3342697)) (node (node (lf 6778363941) (lf 1130496974085505032) (lf 6778363941) (lf 6778363941)) (node (lf 6375989319) (lf 1103503967650562116) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1071964475802632260) (lf 2023635) (lf 2023635)) (lf 8265006121918684200988))) (node (node (node (lf 1188989885118226436) (lf 125358553464916) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8781505959783715651750) (lf 1103473178237517846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930389) (lf 7969660049559096819724) (lf 136904298930389) (lf 136904298930389)) (lf 3514795)) (node (node (lf 1220629) (lf 9371900852629469298742) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 134703730999328) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 7010510428015306260502) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 846763051944411276) (lf 125359358771296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5302198343) (lf 134701583761450) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004680) (lf 7305703377987562766374) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375481)) (node (node (lf 127005875364007) (lf 1130525561388253192) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843401) (lf 1103512764146368586) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 882809987549134910) (lf 8121147447) (lf 8121147447)) (lf 126454307012636))) (node (node (node (lf 85771571798148) (lf 136354877866086) (lf 85771571798148) (lf 85771571798148)) (node (lf 100067571941522) (lf 1103500666028621846) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765570287955625001034) (lf 882782497342226444) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244303)) (node (node (lf 1252030385236402194) (lf 9371846814931498893376) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1581121) (lf 138001058660388) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 855768595756744730) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 10671579287) (lf 8486529211176512684116) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 138000521297968) (lf 48933166964745) (lf 48933166964745)) (node (lf 892973) (lf 891803992664358950) (lf 892973) (lf 892973)) (lf 3359103)) (node (node (lf 11678343330) (lf 1103475376589717516) (lf 11678343330) (lf 11678343330)) (node (lf 981901281160872082) (lf 6272523563778688778248) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161192) (lf 972885278631592004) (lf 206716307161192) (lf 206716307161192)) (lf 9371981903129110954012)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 137998641659924) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 999900281473581064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1810621)) (node (node (lf 2214731789) (lf 8265096202707324796972) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 1130507970409906202) (lf 135802505322647) (lf 135802505322647)) (node (lf 12839366271999406669852) (lf 882782499758440460) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3178789)) (node (node (lf 118759605059720) (lf 123158724870216) (lf 118759605059720) (lf 118759605059720)) (node (lf 13624713411) (lf 1103486373450989606) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 118754235842592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408225)) (node (node (lf 11476967587) (lf 1130484879457419272) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 1130512370872401982) (lf 6107553867) (lf 6107553867)) (node (lf 1941681) (lf 8191246178216592326704) (lf 1941681) (lf 1941681)) (lf 7084369465202851627036))) (node (node (node (lf 10000343173) (lf 126457259802696) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 1103503964429336596) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 5534689831825006821388) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 5570224147) (lf 8265042165009354391606) (lf 5570224147) (lf 5570224147)) (node (lf 21072527386) (lf 137999849668640) (lf 21072527386) (lf 21072527386)) (node (lf 140202833862875) (lf 828753600833699860) (lf 140202833862875) (lf 140202833862875)) (lf 3424565)) (node (node (lf 1286173) (lf 9372062992111659581512) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 1130500274902138922) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 7453340379872779288612) (lf 131407143297191) (lf 131407143297191)) (lf 3244399)) (node (node (lf 94569074278532) (lf 138001058430984) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695943) (lf 1103500669249847366) (lf 1695943) (lf 1695943)) (node (lf 2056371) (lf 1071965575314260038) (lf 2056371) (lf 2056371)) (lf 9371810766343270563868))) (node (node (node (lf 9731907717) (lf 123159932829786) (lf 9731907717) (lf 9731907717)) (node (lf 1369121227842879504) (lf 1103478675795738646) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711885013) (lf 6051207673089068548108) (lf 16711885013) (lf 16711885013)) (lf 3211529)) (node (node (lf 5704425477) (lf 8486511180285328752694) (lf 5704425477) (lf 5704425477)) (node (lf 106115691372703) (lf 134705073340448) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348696) (lf 972878684648833046) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440961)) (node (node (lf 990895282651824268) (lf 126459138850916) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 127007486189767) (lf 134702523875376) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449976907) (lf 909828290939273254) (lf 7449976907) (lf 7449976907)) (lf 3473785)) (node (node (lf 126456052433063) (lf 1130534357481406472) (lf 126456052433063) (lf 126456052433063)) (node (lf 123159128375440) (lf 134704670769240) (lf 123159128375440) (lf 123159128375440)) (node (lf 974951) (lf 8781541996272953114686) (lf 974951) (lf 974951)) (lf 8412670146501176623132))) (node (node (node (lf 253969) (lf 9150404810258172526636) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 134700241584150) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 7305649320498383061004) (lf 122610379350171) (lf 122610379350171)) (lf 3195157)) (node (node (lf 100615985488019) (lf 125357211287616) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691421881) (lf 1103490771363348516) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 7010501423015074758682) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 14966579351) (lf 9371981933915436531796) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 134703329247300) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 8781650069469870669862) (lf 15906676909) (lf 15906676909)) (lf 3506559)) (node (node (lf 24741897609229) (lf 134702523580428) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 666607513789169672) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 972886378143219782) (lf 136905708437688) (lf 136905708437688)) (lf 109962706092076)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 1130494775867523092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376071239) (lf 855758702970912776) (lf 6376071239) (lf 6376071239)) (lf 69826975096895)) (node (node (lf 3288604689) (lf 9150593961442522431532) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1130512368456482842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 6125012668180596998164) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 6107144219) (lf 8265096218100487585864) (lf 6107144219) (lf 6107144219)) (node (lf 14161600707) (lf 1130512369261789222) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7305676355290286866468) (lf 61029942616103) (lf 61029942616103)) (lf 3375461)) (node (node (lf 12013854883) (lf 1130488177992351752) (lf 12013854883) (lf 12013854883)) (node (lf 13826089154) (lf 1103503967247908926) (lf 13826089154) (lf 13826089154)) (node (lf 203417570787410) (lf 909831590682116158) (lf 203417570787410) (lf 203417570787410)) (lf 8043600157037493141532))) (node (node (node (lf 11074117765) (lf 1785946) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 1103512760522489876) (lf 12819243183) (lf 12819243183)) (node (lf 6510288969) (lf 6124985642184786214924) (lf 6510288969) (lf 6510288969)) (lf 3227907)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 105565801250972) (lf 138000520839200) (lf 105565801250972) (lf 105565801250972)) (node (lf 140202699612367) (lf 891794097059708948) (lf 140202699612367) (lf 140202699612367)) (lf 3359031)) (node (node (lf 15944730714125) (lf 126458065109076) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 1103489672254357546) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 8191246171619522560036) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342703)) (node (node (lf 125355869642884) (lf 1130511267736879112) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 138001997692998) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 999917876880851032) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8265042150715703230492))) (node (node (node (lf 1155085) (lf 139652607492186) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 1103486372377247766) (lf 12953460911) (lf 12953460911)) (node (lf 16711885001) (lf 828747003226963980) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 117108525670547) (lf 9150620988537844842550) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200551833775) (lf 138004682096672) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321433) (lf 8191210135125922136086) (lf 15101321433) (lf 15101321433)) (lf 3178821)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (node (lf 126457260597442) (lf 1103489672657010736) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449894987) (lf 1071957877524906022) (lf 7449894987) (lf 7449894987)) (lf 3219847)) (node (node (lf 368683) (lf 1103466580496564236) (lf 368683) (lf 368683)) (node (lf 745555) (lf 138003608305758) (lf 745555) (lf 745555)) (node (lf 16712130791) (lf 972881980096708670) (lf 16712130791) (lf 16712130791)) (lf 8412697168098940895260))) (node (node (node (lf 647199) (lf 8486367059599694495788) (lf 647199) (lf 647199)) (node (lf 105015777091763) (lf 134700509429786) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029675210) (lf 7231871351402665394188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543)) (node (node (lf 14563860629) (lf 8412670166292385923136) (lf 14563860629) (lf 14563860629)) (node (lf 869299194305118384) (lf 1103500666968145956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139264581) (lf 792718203792261146) (lf 57731139264581) (lf 57731139264581)) (lf 3391829)) (node (node (lf 53330676293661) (lf 9150593986731289870426) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490512069) (lf 138002266783818) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 855785095679164458) (lf 7449927727) (lf 7449927727)) (lf 109961632350236)) (node (node (lf 11068532857727317475340) (lf 1103489670241091596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995510293) (lf 882780298318970888) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089211) (lf 1071965570348154950) (lf 2089211) (lf 2089211)) (lf 123156845821996))))) (node (node (node (node (node (lf 548869) (lf 105565330604086) (lf 548869) (lf 548869)) (node (lf 103915460059277) (lf 134699570495500) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 828752500516749320) (lf 119311307530437) (lf 119311307530437)) (lf 2056413)) (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 1130494776270176282) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 828759097855049740) (lf 1810525) (lf 1810525)) (lf 3195163)) (node (node (lf 14563844233) (lf 9150593972437638709312) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 1130534359360454692) (lf 1597507) (lf 1597507)) (node (lf 13134568226422340206660) (lf 891803990382395424) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3359067)) (node (node (lf 10625756967207516225552) (lf 9371972933313251541088) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502125705) (lf 16443179112) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 891806191687614506) (lf 16040911023) (lf 16040911023)) (lf 125354795368476))) (node (node (node (lf 1409392645) (lf 136352327729216) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 1103486372243030036) (lf 3288719399) (lf 3288719399)) (node (lf 5570617367) (lf 7453376393276635529224) (lf 5570617367) (lf 5570617367)) (lf 1720444884026638398)) (node (node (lf 1187977) (lf 7822284278442500816950) (lf 1187977) (lf 1187977)) (node (lf 136902151184567) (lf 1130525562596212762) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338139) (lf 7969687075554907602964) (lf 6510338139) (lf 6510338139)) (lf 3457325)) (node (node (lf 120407060603027) (lf 8265123239698251857992) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1103503965637296166) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 7969786163542802956324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)) (node (node (lf 1351717) (lf 1103473177297993736) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1103492972534120516) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 972885284000301124) (lf 2007219) (lf 2007219)) (lf 105563585773596))) (node (node (node (lf 7231862348606289805445) (lf 2080894) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226791) (lf 137998775877654) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 7231790286609372577804) (lf 66526426865737) (lf 66526426865737)) (lf 3318163)) (node (node (lf 12013756563) (lf 8265096208204882935862) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211759) (lf 134703328296992) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161129118) (lf 6272631657866327261206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391803)) (node (node (lf 121506572230797) (lf 126458467762266) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 1103500667370799146) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498697) (lf 828755801064947750) (lf 57731273498697) (lf 57731273498697)) (lf 3506547)) (node (node (lf 1324114369164197927) (lf 1103500665089097736) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15101190345) (lf 1130525565817438282) (lf 15101190345) (lf 15101190345)) (node (lf 8523817079) (lf 130854232637544) (lf 8523817079) (lf 8523817079)) (lf 119857237147676))) (node (node (node (lf 95118293082253) (lf 126459138850916) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1130512368188047382) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 747674506507845644) (lf 52232909905995) (lf 52232909905995)) (lf 3293453)) (node (node (lf 954848892909928580) (lf 8265042170506912530496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019871287591070) (lf 1103478676735262756) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 827491) (lf 999881587628425238) (lf 827491) (lf 827491)) (lf 3227975)) (node (node (lf 4228112407) (lf 8412724220483030745172) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 1130522265537675312) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630362445313294378) (lf 7305793449980110340134) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 3473789)) (node (node (lf 95669055742114) (lf 1130493675819008012) (lf 95669055742114) (lf 95669055742114)) (node (lf 14295916691) (lf 5682227753418909384712) (lf 14295916691) (lf 14295916691)) (node (lf 1144050661371723958) (lf 8191246189211708604484) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 9150593952646429409308)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 1103466581033435156) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 7305703361494888349704) (lf 119311307415701) (lf 119311307415701)) (lf 2007229)) (node (node (lf 113261375897744) (lf 126455380754476) (lf 113261375897744) (lf 113261375897744)) (node (lf 105015642841239) (lf 134702523695130) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321749) (lf 855785093665898508) (lf 6510321749) (lf 6510321749)) (lf 3211553)) (node (node (lf 118757323341960) (lf 9372062987713613070400) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033746499) (lf 1130500274633703462) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 891820483057057824) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277151)) (node (node (lf 2886000675) (lf 1103458883646619656) (lf 2886000675) (lf 2886000675)) (node (lf 14564270217) (lf 1103489673596534846) (lf 14564270217) (lf 14564270217)) (node (lf 1144045712428351662) (lf 7969849220534656024624) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 119860189937736) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 1103492969312894996) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856315781190) (lf 8781541966586139164680) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 1148555360443678910)) (node (node (lf 1812111379) (lf 8486367065097252634678) (lf 1812111379) (lf 1812111379)) (node (lf 4228210715) (lf 134701180551200) (lf 4228210715) (lf 4228210715)) (node (lf 8523604059) (lf 882786895388737556) (lf 8523604059) (lf 8523604059)) (lf 3309873)) (node (node (lf 119857371906203) (lf 9371954905720602493000) (lf 119857371906203) (lf 119857371906203)) (node (lf 97926681115941660810297348) (lf 1103512761730449446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127008828350631) (lf 891813892295540772) (lf 127008828350631) (lf 127008828350631)) (lf 3391851)) (node (node (lf 10773348923200854310916) (lf 1103478674856214536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731143) (lf 134703328591940) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 972886383511928902) (lf 2023603) (lf 2023603)) (lf 8412580074508629049372))) (node (node (node (lf 1188989885118226436) (lf 126458065109076) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1450033) (lf 1130494776001740822) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 8191020978444014092300) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 1946329107) (lf 8486484158687564480566) (lf 1946329107) (lf 1946329107)) (node (lf 8523341879) (lf 138002265882656) (lf 8523341879) (lf 8523341879)) (node (lf 53332690051105) (lf 7969741119849947774998) (lf 53332690051105) (lf 53332690051105)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 126458870415456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6912811079) (lf 138000118644778) (lf 6912811079) (lf 6912811079)) (node (lf 1621353597059760200) (lf 855785095410728998) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408249)) (node (node (lf 100067236438178) (lf 134699302060040) (lf 100067236438178) (lf 100067236438178)) (node (lf 15101141137) (lf 1130534361910591562) (lf 15101141137) (lf 15101141137)) (node (lf 8523800679) (lf 7969885257028256448574) (lf 8523800679) (lf 8523800679)) (lf 136349911810076))) (node (node (node (lf 94567664820356) (lf 139653412798566) (lf 94567664820356) (lf 94567664820356)) (node (lf 2523172) (lf 1130522263792844822) (lf 2523172) (lf 2523172)) (node (lf 12765570287955625000986) (lf 891789696731185164) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3260687)) (node (node (lf 10671546515) (lf 116561118134336) (lf 10671546515) (lf 10671546515)) (node (lf 35738356162593) (lf 1103486373316771876) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 882790193923620890) (lf 15369789635) (lf 15369789635)) (lf 3457353)) (node (node (lf 12819095707) (lf 9150611997831264501844) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 1130534360165761072) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 8191327237512327004198) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 1417261) (lf 1130496974353940492) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 8781623064364780814404) (lf 206716307161176) (lf 206716307161176)) (lf 9372062967922403770396)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1103472078591655956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 7231979435594699227144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1126034063100707004)) (node (node (lf 3288473613) (lf 9150539918246993887276) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 1103489671180615706) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 8781532961585907662860) (lf 15101305051) (lf 15101305051)) (lf 3195173)) (node (node (lf 118759605043336) (lf 125357748158536) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161584323) (lf 1130507971215212582) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 828753601907441700) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440993)) (node (node (lf 12013838499) (lf 1103464381204840456) (lf 12013838499) (lf 12013838499)) (node (lf 1486237360290619458) (lf 1130514569895690302) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 15973843120) (lf 972874283515314224) (lf 15973843120) (lf 15973843120)) (lf 7379517370382741323804))) (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1130525562193559572) (lf 7449600047) (lf 7449600047)) (node (lf 6510288981) (lf 5682263784414951669772) (lf 6510288981) (lf 6510288981)) (lf 3187075)) (node (node (lf 5570256915) (lf 9371846809433940754486) (lf 5570256915) (lf 5570256915)) (node (lf 12953559213) (lf 134701583253536) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 972878684514615316) (lf 123710025195679) (lf 123710025195679)) (lf 3473717)) (node (node (lf 18143888236565) (lf 119860995244116) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 134702523826218) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 8191210142822503530532) (lf 135805189808295) (lf 135805189808295)) (lf 3260783)) (node (node (lf 125355869642914) (lf 1103486371437723656) (lf 125355869642914) (lf 125355869642914)) (node (lf 1827023) (lf 1103503967784779846) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 972888582535184458) (lf 1859795) (lf 1859795)) (lf 109961632350236))) (node (node (node (lf 13490004101) (lf 125358956118106) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 1130500273559961622) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930377) (lf 6272568601973985820684) (lf 136904298930377) (lf 136904298930377)) (lf 3227913)) (node (node (lf 10182981046450943836164) (lf 9371954895824997842998) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200686117047) (lf 138003608223776) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517664) (lf 101165136936982) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506497)) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 138001058758704) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449976875) (lf 972878685722574886) (lf 7449976875) (lf 7449976875)) (lf 3506553)) (node (node (lf 1035927981531652258) (lf 1103463281961631756) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 1103512765085892696) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7969903271426765963326) (lf 7986798647) (lf 7986798647)) (lf 8486457122796149047324))) (node (node (node (lf 385041) (lf 9371765739143089799212) (lf 385041) (lf 385041)) (node (lf 34638307581975) (lf 137998776467478) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 7969732107153134878732) (lf 122610245066955) (lf 122610245066955)) (lf 3227925)) (node (node (lf 100066162565266) (lf 126456722931776) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691421873) (lf 1130512369127571492) (lf 106115691421873) (lf 106115691421873)) (node (lf 1035953273856082082) (lf 828753601236353050) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244363)) (node (node (lf 14966841503) (lf 9372062998708729348180) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 134703463465030) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 828759099868315690) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 26941055082509) (lf 138001058463756) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076869) (lf 7305586267904576503816) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121531563521802424) (lf 8781623065464292442182) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1409068)))) (node (node (node (node (lf 872488965) (lf 119859653066816) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1103475377126588436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376071191) (lf 8781505937789120135176) (lf 6376071191) (lf 6376071191)) (lf 69826438225983)) (node (node (lf 9731940489) (lf 9150611975841031946284) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1130514567479771162) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 828747003763834900) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 6107127827) (lf 8412670170690432434248) (lf 6107127827) (lf 6107127827)) (node (lf 15235342531) (lf 1103492970520854566) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 7969759141945038684196) (lf 57731273252903) (lf 57731273252903)) (lf 3391845)) (node (node (lf 15235080355) (lf 134699301470216) (lf 15235080355) (lf 15235080355)) (node (lf 14631420107) (lf 1130525565012131902) (lf 14631420107) (lf 14631420107)) (node (lf 2023669) (lf 972881985465417790) (lf 2023669) (lf 2023669)) (lf 8264961085922410414108))) (node (node (node (lf 13221601413) (lf 1835104) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 1130534358286712852) (lf 16040468655) (lf 16040468655)) (node (lf 8120967257) (lf 6272559594774731063308) (lf 8120967257) (lf 8120967257)) (lf 3252619)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 16443179040) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 1071938082557460500) (lf 140202699612319) (lf 140202699612319)) (lf 3408183)) (node (node (lf 18143888187405) (lf 136353669906516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404162) (lf 1130511270018580522) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108012517094375590) (lf 891802893152731172) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3482023)) (node (node (lf 1368103) (lf 1103490769484300296) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1103512763877933126) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 118759604682840) (lf 2040053) (lf 2040053)) (lf 8486403079600620503068))) (node (node (node (lf 9887652997286160605188) (lf 125359358771296) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751766673) (lf 1130507970141470742) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454554312) (lf 7010456379322219577356) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178765)) (node (node (lf 10537312389) (lf 9371981917422762115126) (lf 10537312389) (lf 10537312389)) (node (lf 140200551833759) (lf 1103473179177041956) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305049) (lf 855766399552307222) (lf 15101305049) (lf 15101305049)) (lf 3195205)) (node (node (lf 6375612447) (lf 139654620758136) (lf 6375612447) (lf 6375612447)) (node (lf 126457663258823) (lf 1103490772168654896) (lf 126457663258823) (lf 126457663258823)) (node (lf 7449698347) (lf 7305766428382346068006) (lf 7449698347) (lf 7449698347)) (lf 3375485)) (node (node (lf 385067) (lf 1130488178260787212) (lf 385067) (lf 385067)) (node (lf 680003) (lf 1130534363252768862) (lf 680003) (lf 680003)) (node (lf 16712130743) (lf 8781623061066245931070) (lf 16712130743) (lf 16712130743)) (lf 8486484144393913319452))) (node (node (node (lf 647215) (lf 9371810775139363586092) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 137999044313114) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 7305658327697637818380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227927)) (node (node (lf 12416376969) (lf 9371900858127027437632) (lf 12416376969) (lf 12416376969)) (node (lf 106115624304824) (lf 1103503965503078436) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731139264549) (lf 972878684917268506) (lf 57731139264549) (lf 57731139264549)) (lf 3490133)) (node (node (lf 53330676293649) (lf 9371972930014716657754) (lf 53330676293649) (lf 53330676293649)) (node (lf 119310502125765) (lf 134704671424600) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523735119) (lf 972878685991010346) (lf 8523735119) (lf 8523735119)) (lf 1277980)) (node (node (lf 97318390292645) (lf 1130512367516958732) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429731908) (lf 891787497707929608) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056411) (lf 972888577166475338) (lf 2056411) (lf 2056411)) (lf 125355869110316))))) (node (node (node (node (node (lf 286739) (lf 1490998) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 1103512759985618956) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330785989) (lf 8191093033839028895752) (lf 121510330785989) (lf 121510330785989)) (lf 2056381)) (node (node (lf 1433759) (lf 119858310889516) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1103475377529241626) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 7305703363693911605260) (lf 6510321755) (lf 6510321755)) (lf 3244315)) (node (node (lf 14564139157) (lf 9371954901322555981888) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 1103475378334548006) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206628) (lf 891809487940616224) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3391835)) (node (node (lf 1335331) (lf 9371981940512506298464) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 16845832296) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 972870984980430890) (lf 17114718415) (lf 17114718415)) (lf 126454307012636))) (node (node (node (lf 2483134469) (lf 139650862661696) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 1130507970007253012) (lf 4228259887) (lf 4228259887)) (node (lf 7986733127) (lf 7969885227341442498568) (lf 7986733127) (lf 7986733127)) (lf 140204310388959)) (node (node (lf 1450129) (lf 8043645207327418089526) (lf 1450129) (lf 1450129)) (node (lf 16711622839) (lf 134700510019610) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 747678904554356756) (lf 69825498701915) (lf 69825498701915)) (lf 3178801)) (node (node (lf 120407194820755) (lf 9150566955237920948296) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 1130525563401519142) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 792723701350400036) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)) (node (node (lf 6778298403) (lf 1130494775062216712) (lf 6778298403) (lf 6778298403)) (node (lf 6375989323) (lf 1130514570298343492) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 999906881764573252) (lf 2056439) (lf 2056439)) (lf 7822284264148849655836))) (node (node (node (lf 1122313) (lf 119860995244116) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 1103472078725873686) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 7305577262904345001996) (lf 66526963769417) (lf 66526963769417)) (lf 3326211)) (node (node (lf 14161240211) (lf 8412670160794827784246) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 134703462531104) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 6493992586751244533782) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3440955)) (node (node (lf 103914386137229) (lf 136354072559706) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276696404100) (lf 1130522265135022122) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500755017) (lf 7305676356389798494246) (lf 66527500755017) (lf 66527500755017)) (lf 3539315)) (node (node (lf 10847144912193109418018) (lf 1130522262853320712) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1695945) (lf 134703731245130) (lf 1695945) (lf 1695945)) (node (lf 8121147495) (lf 7305793463174249873470) (lf 8121147495) (lf 8121147495)) (lf 123155772080156))) (node (node (node (lf 95118293049477) (lf 136354743648356) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 1103492969447112726) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 101164465258508) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 1237015) (lf 8486403099391829803072) (lf 1237015) (lf 1237015)) (node (lf 9371810785588483047582) (lf 1130500274499485732) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778806339) (lf 747682203089240090) (lf 6778806339) (lf 6778806339)) (lf 3260743)) (node (node (lf 6375596055) (lf 9150593983432754987092) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1103503966308384816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8191237165519779430438) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 11678351531) (lf 1103473177566429196) (lf 11678351531) (lf 11678351531)) (node (lf 14698569923) (lf 630578716770140168) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 891820485338775620) (lf 2039929) (lf 2039929)) (lf 8486529180390187106332)))) (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 1130488178797658132) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 855785093397463048) (lf 121510330671253) (lf 121510330671253)) (lf 1941725)) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 138001058578458) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 972878683977744396) (lf 6510321693) (lf 6510321693)) (lf 3244321)) (node (node (lf 118759605059732) (lf 116561655005256) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570650179) (lf 134702523793446) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260004) (lf 107759119400992) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3318163)) (node (node (lf 6644097059) (lf 1130480481410842632) (lf 6644097059) (lf 6644097059)) (node (lf 972888033719779464) (lf 1130511271360757822) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958125) (lf 7305793455477668479024) (lf 1958125) (lf 1958125)) (lf 8043555121041219354652))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 1130514567077117972) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315781142) (lf 972852293282758664) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 1148555360443547838)) (node (node (lf 5570207763) (lf 9150449851752004452406) (lf 5570207763) (lf 5570207763)) (node (lf 21072691242) (lf 137999715434528) (lf 21072691242) (lf 21072691242)) (node (lf 105785658228184424664121374) (lf 891794094777696276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375413)) (node (node (lf 119857237680274) (lf 9150611991234194735176) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111478853827) (lf 1130534359494672422) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941383) (lf 972878685588357156) (lf 135805726941383) (lf 135805726941383)) (lf 3457387)) (node (node (lf 125905692565667) (lf 1130500272620437512) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 1103512763743715396) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 999907981276201030) (lf 2056419) (lf 2056419)) (lf 8486367050803601473564))) (node (node (node (lf 145140366778372) (lf 136353669906516) (lf 145140366778372) (lf 145140366778372)) (node (lf 35737416605713) (lf 1103475377260806166) (lf 35737416605713) (lf 35737416605713)) (node (lf 136903762026697) (lf 666609717644263436) (lf 136903762026697) (lf 136903762026697)) (lf 3383707)) (node (node (lf 5704425491) (lf 9371927874227233570870) (lf 5704425491) (lf 5704425491)) (node (lf 96114251527134608588390430) (lf 134704670638112) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018337) (lf 8191102048734865047574) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 990895282651873428) (lf 136354475212896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736546106405347394) (lf 1103512761998884906) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1621361843598311496) (lf 882806693175001126) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3424633)) (node (node (lf 126455515504802) (lf 137997836943368) (lf 126455515504802) (lf 126455515504802)) (node (lf 1646737) (lf 1103503968992739416) (lf 1646737) (lf 1646737)) (node (lf 1040503) (lf 8191246185913173721150) (lf 1040503) (lf 1040503)) (lf 139648446742556))) (node (node (node (lf 94568470151309) (lf 139654620758136) (lf 94568470151309) (lf 94568470151309)) (node (lf 2523156) (lf 1103503964563554326) (lf 2523156) (lf 2523156)) (node (lf 122610379350227) (lf 972854491231813644) (lf 122610379350227) (lf 122610379350227)) (lf 3293455)) (node (node (lf 12282159251) (lf 119859653066816) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028272) (lf 1130507971080994852) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 891797393312579610) (lf 15369789603) (lf 15369789603)) (lf 3490121)) (node (node (lf 14966579355) (lf 9371972926716181774420) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745221) (lf 134702926594110) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941733) (lf 972868785957175334) (lf 1941733) (lf 1941733)) (lf 3408255)) (node (node (lf 26941055131685) (lf 1103478675124649996) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 7305541231908302716936) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307046488) (lf 999906876395864132) (lf 206716307046488) (lf 206716307046488)) (lf 100067101294636)))) (node (node (node (node (lf 1597603) (lf 109964048269376) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 1130493676355878932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 7305766411889671651336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 2214731785) (lf 8486484153190006341676) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 1130511268944838682) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 8781541968785162420236) (lf 14832853205) (lf 14832853205)) (lf 3260709)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1130511269750145062) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 828755800930730020) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 15235063971) (lf 1130485978969063432) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 1103500668712976446) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 882809992917844030) (lf 974947) (lf 974947)) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 134700107366420) (lf 11879702699) (lf 11879702699)) (node (lf 5973385289) (lf 666609712812425228) (lf 5973385289) (lf 5973385289)) (lf 3195139)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 138000118136864) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862863) (lf 7305766418486741418004) (lf 140202833862863) (lf 140202833862863)) (lf 3506485)) (node (node (lf 18143888236557) (lf 123159530176596) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 138001058709546) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846534) (lf 855774096133701668) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3285391)) (node (node (lf 1026915284114751620) (lf 1130507969201946632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1958095) (lf 1130525565549002822) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 999910180299456586) (lf 1859763) (lf 1859763)) (lf 7822320292945868685340))) (node (node (node (lf 13490069641) (lf 126458467762266) (lf 13490069641) (lf 13490069641)) (node (lf 1369129474381430800) (lf 134702523662358) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101272265) (lf 6493929530858903093260) (lf 15101272265) (lf 15101272265)) (lf 3260681)) (node (node (lf 10537312403) (lf 8486529194683838267446) (lf 10537312403) (lf 10537312403)) (node (lf 140200686117039) (lf 16442523680) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401323098144) (lf 7305766419586253045782) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522881)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (node (lf 113263121064130) (lf 1103486374122078256) (lf 113263121064130) (lf 113263121064130)) (node (lf 7315677227) (lf 999900283486847014) (lf 7315677227) (lf 7315677227)) (lf 3539321)) (node (node (lf 1400875) (lf 1130484879725854732) (lf 1400875) (lf 1400875)) (node (lf 696403) (lf 1130534362850115672) (lf 696403) (lf 696403)) (node (lf 974903) (lf 909831585313407038) (lf 974903) (lf 974903)) (lf 9150539909450900865052))) (node (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (node (lf 1396180759832092710) (lf 1103512760656707606) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 122610245066907) (lf 738667311682322444) (lf 122610245066907) (lf 122610245066907)) (lf 3277077)) (node (node (lf 10134659209) (lf 136352327729216) (lf 10134659209) (lf 10134659209)) (node (lf 106115691389105) (lf 1103492970386636836) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 7305703371390492999706) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 999903581552459926) (lf 8412724223781565628506) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101532535098123534404) (lf 138001998348358) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8523735143) (lf 7969786166841337839658) (lf 8523735143) (lf 8523735143)) (lf 94568469331996)) (node (node (lf 59926672416805) (lf 1103486371706159116) (lf 59926672416805) (lf 59926672416805)) (node (lf 51133264076821) (lf 693629111553441800) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521802424) (lf 999907975907491910) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116559775957036)))) (node (node (node (node (lf 1409359877) (lf 123158187999296) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1130496974890811412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973270551) (lf 7305793433487435923464) (lf 5973270551) (lf 5973270551)) (lf 1720444884563640414)) (node (node (lf 11879456909) (lf 9372062976718496792620) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1103500666297057306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7010456383720266088468) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 10404368998033204142098) (lf 8486457146985404858440) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14161633475) (lf 1130514568285077542) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 765702103586127908) (lf 61029808365607) (lf 61029808365607)) (lf 3424613)) (node (node (lf 12013887651) (lf 137997836353544) (lf 12013887651) (lf 12013887651)) (node (lf 14631395522) (lf 138001460822078) (lf 14631395522) (lf 14631395522)) (node (lf 2056437) (lf 999903583229689918) (lf 2056437) (lf 2056437)) (lf 8486322014807327686684))) (node (node (node (lf 11074183301) (lf 1867876) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 1103466581167652886) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 6493920523659648335884) (lf 8120901705) (lf 8120901705)) (lf 3260675)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (node (lf 4362592311) (lf 16845832224) (lf 4362592311) (lf 4362592311)) (node (lf 1144037465621479630) (lf 6493947550754970746902) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3424567)) (node (node (lf 86322065875085) (lf 139652204838996) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 1103490771766001706) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365720617126) (lf 8191327236412815376420) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359091)) (node (node (lf 1324087980348203042) (lf 1130512367248523272) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14966972615) (lf 1130534361642156102) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 1071975470918910040) (lf 2007269) (lf 2007269)) (lf 9150485866255372320796))) (node (node (node (lf 1206980094371930116) (lf 126458870415456) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12953460909) (lf 1103489670912180246) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 7231817308207136849932) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 14295474325) (lf 9372062982216054931510) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 1130494776941264932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 891795196571336726) (lf 123709958095064) (lf 123709958095064)) (lf 3227973)) (node (node (lf 2080595991) (lf 8265123246295321624660) (lf 2080595991) (lf 2080595991)) (node (lf 126457663250626) (lf 1130512369932877872) (lf 126457663250626) (lf 126457663250626)) (node (lf 6644391979) (lf 7969849215037097885734) (lf 6644391979) (lf 6644391979)) (lf 3391869)) (node (node (lf 352291) (lf 134699569905676) (lf 352291) (lf 352291)) (node (lf 679955) (lf 134706147213416) (lf 679955) (lf 679955)) (node (lf 17114783975) (lf 999903577860980798) (lf 17114783975) (lf 17114783975)) (lf 9150566931048665137180))) (node (node (node (lf 1216014783430770704) (lf 109962706092076) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 101717107957911) (lf 1103472078994309146) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 828755799320117260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277079)) (node (node (lf 14563860617) (lf 8412697187890150195264) (lf 14563860617) (lf 14563860617)) (node (lf 106115624304816) (lf 1130525563267301412) (lf 106115624304816) (lf 106115624304816)) (node (lf 55531981545509) (lf 101165405372442) (lf 55531981545509) (lf 55531981545509)) (lf 3539285)) (node (node (lf 10625612834976808796176) (lf 9150621008329054142554) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 138003206307928) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538181550126) (lf 999900283755282474) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 116558702215196)) (node (node (lf 97318390292621) (lf 1130514566540247052) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200349672429731860) (lf 74773770272776) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 893021) (lf 999917871512141912) (lf 893021) (lf 893021)) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p38718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8e56d81dd03be08245b685fd0bf63ba404d8f2701160b8c4e98efd04e62e2c141810914f22f5c39680eb0cf218d434581810996133c7724efd9e4e022c0ee81df04122db404d8ee904062d4411185fd0bf60b84175817f0d1618d4333807f1da63b8a171c1dd03be080c5a88f27048a2cbc1048b6d044617ec1718eff05c10b8e0ee81df04122db41018b51031a088c1398efd05c53cae1288e55037d3ca63ac86989e4f07740ef82090c0e17ec17482e51e430a8c18141dd94122b6c0498f2116a23c9c0ba817102da2f7453c8aab026e3b4c7748f0703ba01fa793c1df1e3e08ec2fd8ead05c93c963ad86849e4328240ef8f1f15b6024c774823b03da17f42fd81fd03d62c140098017004e3c04555813700ba197431a86831e420b94044817502e20e845ee8a79179a3c8e0588467023d3c860ef8ead1e3f181c301821b043e090478c4f1d83be181c30185fb0102020c172825d0142086c78dc21f1e33064c0f54f1787761322371c7590dc5077e0ef8b8a9e2b1a2c0c04f0781623c1a789c5fb05ca023417583a31e2305fc03f8edb0d153bee2fe812c83bf17ec77d81df16da0bdc1728f0f81020992786c6351e07194402441df9dd62d440ef81ef160a07c4504803b04463bec2fe8adb1dd23c0c099806901023b2c096827305060a045558a79165e02c4785c18d1df13c0e04d8ee904463c0c0ba817102da2f7453c8aab1da63c26058807f1e0f199c33486350c721a2c3428f058302129408f4f03844617ec1728eff85d63bfa780c16d1d5d3bee0ef8eeb16a217ec041822104762db40f781f1160a282401d806902663bec17082eb15b63bfe04d8ee902fe1a4432086ab04ad3bee7758b5103be08ec5b681ef160a07c45048245165e0634110808704e60a0c77d8a789dfb06fc34c86350ca202647748ef90002012277dc03b0366004c7578aab02be02c477cc0eb1def06fc33f87370d393bd607580491de719e4778c7590ca13ad6346875b0ce53ab617b8b8a8e5b02a40588eb48ac3191434f41df8bfa17ec40187f903be05d42568bdc83bf3bac5a881dd03be3ab4445856909ca17f43fc85fb100606ec15e8ef105c20b94139824504762cbc5b681bf0d3618f4335856100fe189604d8ada8ac33b4c1c986250ac21dbc3b0872c9de32e2c1758eeb16a207742fe87f903760bdc56d8b6d01363b7c1d18393073a2f32777c69f00fe19143374eed8bfa3b82775c24103cd06ee7748ada836b06d400781ba9dd305542fe815702b22aac7708a789dcf06340df4ee5898a2f72771c4c917b90b8e1718a789dc302fc0984edf84a23b7603f86a71db71d643334ed982a23b5e0a7803900d93b5601c80689da717f41d583a7177e397c5e64ead8c063ab411d85949d5b3ab42fd82e902ea3b3c5ee4ed19d8a2c12767c5fd0bf63b3640184ad0ff13b2e2fd8ec98102020c1744ec7848a3b160c881cc9d87181c2fd80590212020404180a31d830c0c1724ebf8b8a188470b85e89d5b3ab430185af0b3e143c2868ebf070e21fa75fc0431d7e2f842d785a706da2efc7188ea90a713afe71789d29d7b0c441ad4ebb80223ae600b81b29d6f00dc7174eb59d5e2aaa759c5cd1d631884327c76b0c9e1d763ae86009d5b0b8c7564eaf8bfa04c2756cbd714f217f42fd841d083e2f745df81751d570efc2644e1b8b8a386a754c28117150b8e1418b8a85c30b8c04382e09d4f17ec124858d1d4b022417246c18b0218b2326c64d0d813a0e74186c28337066c0ce85ba9d47114c750c5bd055217d274fc5bd089e17c2325c64b0ea93a762e086149d37032c0864e998b8a188a73ece7d0d853a5e3a686b18ec21ac274ac5d3069a10b2749c17505ca022c26346d58e2e192c36a82f09d23391c00c4e8f8c9e1b3a746c5d10c453a2e17882790d9e1aee3b686ba9d13116c73c4e8782f60bc2359c0df029d192635982f10c921b4a742c76b1d071db43574e8184de39263008e490d6537d621d834d1be91d0e3a1859a9cff17ec2ec862c8e0b1db43824e7d8eda1d2a73dc61105fd39e62de85f09cef10b437c87018eda1c0227ac4f50b7539d63a886b29ce7098c12d808c89eb004c00a84f49ce3090c0f24e6f856e18520f1c24103c539b62f48e6b89a61c563a787510e2939a62df850d0c1e1042733c5d1058e09da732c4371cc70f5c1fe4e61801a005419f4e5f87720c641d04e5d8006396e1128e598382395e1298e558d321d643534e53810202142604e51877e05cc2604e4f8bf6393615a86148dcf1b9c725c7370cfd1c7e300871f1c931d443b14e47832a065c2dd4e4587720d5a721c5f10bb60d7a720c3c3011938fe05e83ea8bef176c2fb4e3d802a03922fcc5bd0bf138ee2de85d90be938e605180589c6f136430a4e359386119c4e54e3386260e62718c3b309870dec1888358897f130c04484be9c5f02941c480589c5b0ecc1c1835887330ec41cc4e2b87660e0c1ab4e298eda1d72713c24303cd38960cc81e29c4717ac2838e218e9a1c763b0871c9c3f14cc7044e1d878a0f340464e1b8bd638663108e178e9638563b6876a9c2716d42d5853d0a6e384612381cc9c1f172c2f64e0d87c60f9400c4e0b857e0aba704c199047e0752703c487094a0f6c23548e5887a10fc47248b3887a10fc4594e05887a207a482c905087623a21bbc34d06ed) (ReplayFast.packedGroup 6 0xe9c7ca4ea98bf605c414182e89caf02e47804bd1849a395c7cc82490c0e18147dc8fb502da05d4754814f01be041c26f87f710023b3c3fd844317a13aa63bb80811d523b547b28fab026e3b3c56a4fab9d9e2a927b2cecf14053b560408ed49d5301bc507cea9141e275c09a89dc941f04f409b8a0e9d53284c53e813b13c1395e30386050b3e16c47d582491f6e3aa4084810308263ed4040816d029e3d943bb8e57012a026c4f04fb58bf63ed272bceeb0fee395c0688a1e9f7317ec15482a705c13aa67d58fb7049217ec7da8f8702ea3bac72b8ecf1691395e12482250bf6063475483a30b1a145c72b8f509f6f3eac12485fb02aa3ed617482a305c93ece566815914d13e167c28a4102ae29127d8c155156e055c0ac8a891dda29427d7c5411cbe3db27d6c0eb016202ac5074fab849a3e0a7cdc175099118f62fe8b431cbe2d0231ac22900fe19ac31e869b0cce18d43538f9a9f5309040f381eb03da061c7544f9b8bf63e6c7734fa7831a148c0e34fa58e921a6a7d1c0eb14a10b8e29c82e29f431a3c7cfc7490ca93e762fe89c31cbe26fa7ccc1df04521e3c2fd8f971f3a3e640b88eed05062a141708ab305d6055c07c8a1b026a3c427cec09b15653e663c78a4d1f16077c7cb82290bf62acc04d815900fe199c31a86a71f323e6e13982e105d6095a7ccc1590c823e5e2fe83a9075a3e5658f8e5f16353e2e05480b11f153e4e2fe85fb085213245934f9184da3a0c1584f8f8eda1b0a7c6c51b0a462eea7c5cf0115093e2604482e89f0f026c04c899e9f0b05640af8a7c9f07180c2ca4f81803e01227bfcb1f0a462ec27bec75b0cbd3b7676e82529ef709cc7734f798bfa2a1454e85231cbe2a6a714c59b0c0238a439f4f778c9e188a7bac64f1d313dce01d80689ee33dcc0b88f6f169217ec0b18f7100fe3b7c33582eb0c7a0b8434d827303893dce04d8ab69ee305c47b78b4908ce058c77681ed0c7201fc0478099012a26ac4f68f631ec918e6334866b0c7218f4379869b038200241ca4f3b9e761a6a7b7c3bf1e913db658f89c31ea2026472b4f6b82ae04dc7b4c07f00be3d9e33387590cb93d9601880689ec7181c3028f6181ee053a7afc3b11e9d3d761d483ad1761191634c869f0c6a191432886e900093d6e335807e9eb301fc333866b0c6a18f432886e5000b00140264f578e921b927aac69f0e1e1ba27a9c18703d53d460c681c09e9f17f41ce4f4d8c0e17ec2d985a7053a0c0c1704f4b88522d7a7a4c5fd0bf613227a3c01303d53d1612081ea9e7f17f41d483ad1e672d8472f8b5e96ab397c5db4a178cfa03aa3c7c1df142e1e3c12286070bf62d5418182e105ca09cc148815502ea05b47994f399536397c54e4f2d809200040754b5583be285c3c78b549e3b0ec4046478f9e3e3bac12286070c0a17f42fd828105d20734044815502ea05b400b819102a20e8478e8f2d15762a2c4f88ae716662da45b0813708ce07cc3c74f2d9e5a15741148acd13fe2a745e2809b026e0ebc7844f2d8c0e18140a885fd13da2b8c5448ab716862d240fa813708ce1e3a78ec1711dd63c745284a17848a285c0c88f2d03be181c2fd8f3902aa05d40b8816d06060b841398f3e9e873cf403f46418c8201fa7a0c7490cf93cfe5aa8f338452296455f8a8f0162026c0758f331e7b19f479dc7490cd51906320866c9e73091430385fb1d813cc632286ac9e4f3c9c552816714813c9e0af816314e10016002834e942f091430385fb142e0b94174828106053be6544815f14a129263ac8678942f3be43038603048a3bc410b81df010205540ba817102da3c9c1178f3115ce29245408aaf15fe026c1d78f09026604d40348039142d3cc60ef82451de23be4793822f02ea055404086070c06085c7988abb16d20ebc79b89af006201b279bc021012e3cd60248edb80fe3b6c3284f3183be09147788ef91e4e05d40aa808903de3cb479885fd013615741ce8acc9e6308bc79886a70c6a199c799cb83075e01fa798c22f04a53cbe1228f2d85020732793c245039a0a0459b46898e6e1a2278ec0170bfa02240b883a11dff15745344ef98c0e180c1228ef1042e3be277ec6070bf602047604ef9801e2e2e050806c85c717ec40185770ffd077e303860303be0b8c0dd82451716085c778c19903d52e2e0dd8b8b1d5b17ec17b81dd85020b820ddc1bb03b9189613982eb1e5507761718b05165e06240ee8f1d03be17ec3128b6d047607fc5a8822b1de23ab41748273037e1a6c3a4866b011a0e8c03f4ead83be07740ff8b51045617ec0ba8bdd1da601fc335863d0d363b9c1398eac9de32cbc0ef81dd0c4a2db40ff8b5104560b8c2d785b303462b6c58281891e3a17ec04b89d300623bc40b8816d14f22aac0588ef91d5b3ab41704ef984e63be2320c6410cfe03aa778c23b0bf616cc2d885af0b4e0ba4172808d05ee0ec41d98e2f053a0c8c07780188c4b0b8c5828b2f0312077c0f686070c06093410b8ef10c4a3aa2778c2411e3a0e8c769808d02ea2f72754c2250bf601fc76f866b05d618f4170869b04e606fa171c1dd03be07b42fd820304122d445b6822305c605540ba8bdd15b63b4c04d807f0cd618f434d8ea9165e3b7c7738ee985d609cc17042e383ba0b8c099803b1e3a01aa772cef10d313aa612281911d520732396c15f01d5)) (q (ReplayFast.packedGroup 6 0x2bd47af8bc481d3414c405816f02da055404485fd04e60b145938b9d15aa3fcc04b8b49045a416457f802103163cdc02486510eb218cc57a8bc507420c14074800a95eb022404385fb074a0ea45db8bdd0cbf14cc2c642c5901605b40aa80870bfa2bd48128b1515663b3c831906716123efc0f581ed002604bc09982c50eb6197c02e89e920522c3417682271dbd0b16334868d00fe0b140bf50679016418c767816d162a40940aa822d1e693c367868666a0cb16445865063803a007c4f48bd1143541861b9804a9d9f17f47674af58112021c2fe85fb15ea417e1d383af07563b4c2c68533073a2ec282ec0970091416e11a8b50a09b157482650579fe6180c2ca853316822d7c5648b93045a0264768c2ed04ad2bd61399053010e3b4482b8ec50bfa2be472f842915e9415e7688ff304e605b40aa8089010e17f40e6801707422b345ca905716853b467f9827302da0554768855d16722adc11a905915c73cdc5715059810e3b12768c27320a6021c82c905b08523b442998ec515e93b4613980871da1416e04480870bf607542c68191160941667f9905302da055404480870bf641642c68ff3085214cc5c98ac920ae2d0282ccba115b62d4482bc22d1e6d41561b3834ea0a73bb40b78a71207e05b452e880b149a3fcc528822d148a025c0aa807f0cde1c3c39c866b0e921b9433387590ca2022404385fd000a29e42ae8a690742005c81d8a758a2e073a002c089010e17ec2c685330a2e299453a836d000940ee30e857e901705bc0b68eed02aa40ec4058a4514ba29c404b8231207e01fc33587490d36410e0438ee7037e3d4c528480b808e202c8219051812e3e1c55d5043a07605548218f2d8462284a77ac0871dce06fc7a98ab694273c2c387869f037e001c0018ef4901740ec0b78155010e410c1188a1310163c2c387869f1dce06fc7a98b489e1719643408f2c9427410c118903b02aa021c04b809113c22f448148a13156e02ac785480ba08608c481d81550112021c2fd880b0e6e19b434e81c50a2e01fc2c6904f875e3b4a405d04320763bb40b685b30b4e06f415085fb1016411c82788149e773cec0e2504f8c3a41362c88ada901740ec776816d0b66169c0de82a10bfa202a821d03b1dda05b42d985a7037a0a840b781550bfa17ec7668ac3173a025c02486510caa195c3ac87490e6e19e4347904701d6233c05484ab2085412e2fe85fb0586233a824cacd1cbe2b22823c6910cfe05542fe80eb01521294821c12f02660602557cab7203e2aba81ec1550bfa03ac0bf80a9207940ee81d816d1dda291452e80970462410c81c8eed148a05b452e82ed02de29c481f8155208b01fc33387590d4e095a821ceed2086276400e816f14e240fc0b68a5d0462291404b8155010e01fc33387590d16197404085fd208a04bc099817f00ba0bac0f68264a08b3bb452280b9141604f402f50439dda05bc538903f02da29741188a45012e055403f86670eb219445e88f811415410681489d8a07f17f41d383ab14d2397c532503b82da021c2fe82751d9a2b0c04b80490ca2194c3ac875b0cce197c81d822504562d6459c8fbf205207ac0f689f90026017481ec133025d40ee0b68ac3012e05bc5ce81550bfa10a45c98e5f172a0e9c03f503996b209d452a5037845606342fd866d0d3a01fc0e385170af216347698bdc9f8317ec11d8fc095cf2b9c78c8b32a06b0a0c7ec5033a0622aaa80fc193203d40c61568b50a05f0e845b046df8e921b7a816c193043540ae11b8b088dd71b34375502983fe079a7b3cf6700fd409e334807ea04b025c5595023815a02ac5428eed14993eb62fe8fad01d602a40975021855a2d620eec5fb03b927d609981371ee627d280fc1fd03d140761238594a03704cc0bf50199f4205fa797c1911e5d405e048805d009640567cf8660a02702c40755011890e0f6c252846ca01f12944c2500d8bf6402e0b6823b05c93f967f2807ea00b160c2d785a72009402630386050bfa08e41328081013e04b4803ceaf0172054a802c3b30a6d400e16182eea00308dc0f54fff8b5e167c301850e9ffb3bb42d985a70216395c14d46c58ec21b127a0c09702b205fc0758f410d1d0f162fe85fb097e0f142644ffb87663fe618883569fef027c10482649ee7027c1048f729feb1d3c3694ff3833208fc0f54ff1899612fa7f7c20900d93fb611c81cc9fd717ac7f4c6010e9a1d843af4fe7801a00c40a9812e9fcb1cdc3364fe38c0e040c17e4fe18b220bfa7efc59114f13f7615482fc8c97192c37e4fdb84723b1238ac71509a93f662fd82f705c13f5e2e285ea9fab1dbc383c7610e0d3f4e2ba85948e9f1d443a74fd18cde01fa7e7ca931dda29727e6c2a305f93f2e7768a8e8df71d8437d4fc987422e527e3c1eb16713a3e17b8a8e8d870bbc74786c29f8b173c25586229f872e541d48ba09f8305b41744fbf83d2079c00980871d5d3ef61b9802300993eee7d68a409ddb05ac7764bd18bfa2f42766c5fd003a007c4fc8a2717a302e409f812e8ed71db43b58e988ce719cc3ad865285c709342d785a717a2077c3c782e29d832a242ae8a9c97a32f4412686070bf609247668ec09c6b38d44cd4ecd97a217f42fd81751d9a2e0a7dbc3b701193eae111822516113e565a4842916813d964d58b4d16820db40284ecf8756) (q (ReplayFast.packedGroup 6 0x3d360f681e69e0f022404385fb0b1a145c72a81c49deb08cc04c90449dab089404480870bf6163428b81c11cab395412b4a1b84be3baa453c1eb156d0b1616280e9114e2c8c50d8a7c964705d45614a1b858a286c56a4b1786b20d8402647418ec21d042cd4a1b858a17f450d8acd08ce20ea50dc5fd1cbe10a456448a7914e0b140748a1b14f928d62fd82c31029286e13a823102aa404c33f87370d3a3bd2453c2c515650d2e15f904a859717f42fd88a7059a2402162c2c505960d2c50d8a3504e63f645884a3594360b14165834b02ea2c9c7678f8b01d22a1404b8155010e404c7a0867f026e1cdc4f4866d205201fc584822f0b222cba50dc2cb02ea0b141a58b27012e039c0aa8089010e16bc2d385fb161a3d347cc858d165614f44f8805100923ef41b083750036007c58b8b23143627d6188840d067d27c632a87490d1e27c40c2434b82ea0d2c4fa8a350d1e1a443a487370caa1a6c35580970112021c02883611daa2b9c5b4822b1ea210a428b835d16bd3b5604b822504ad28d60aa809702fe04cc0c289f502ea03a40408a35026e27c45018aff15d700ec0354a3593e22a924fac34b012e03a40aa8087206e19543a4868f0d5206140bf89f51516089412881ed03de079c54449f5826605d409a813713e22da45018a35044a09440f68ed493e317f42fd84a50956216a1a5c9f104e605d404b80e901123f645478b8301620d2c5758021031240dc32887590c66002c1828429083a2ddc5bf838106ad0d2e0748a8f012e0554044901f13ea2cdc783822b00fe0e9c7a78b7a85970b1404b80e902aa0b2c1a5904720e62a4c5ac80b120263d0433c8133026e1d6483389f90ca2012c7b9802115dd41ce0aa82cb0696025c796505384be0bfa1a5c2cb01d20b1404b8087150a2c5405890531e8241cc4f442cb81d20b1404b808706962a1458a905313d20b2c839c133026a286c76a907320eb0ab4584507383da40a41018b0d15be089c838c02104a241be024906d9f3e1aa2165d05313d203a454282c5012e0554043817f0d220b2c156873716121aac0f3902903da0944586505381d22a14162809702aa021c09b817f0d220ab439b8b090cc6079c0f69023803a01721a5c0e9012e055404480870c0e181413a8a931f8e02c48118133029e0544829817f00720bfc347869120521d2439b8b390c761954336822b00fe41b4025800b06c20d2c1828357172541b604080211fde2bba811c27520d90b162fd82eb058a09cc170902304ea414c836d06701d2039c0bb85fd0bf641bc25f84cb20d941be040801b003a01ac4fc506d81d22a4c04b8155009619543a4868f20da06027e3c087030e06347e3506781ce03a40bb85fd0bf60d848338b8f06e22e6426d84bea0cf03a4073906702ed41b60408135026e289c50b89f8a0cf02242fe85fb097e136c5cc841f1ff22e4a829c0e90bf609cc170827501ce05dc04b8155011217f4099906703021a3c3a4865520a60d8425f84db1732107c1b88b931ff22e3a833c0e90bf609cc17080e702ee17f47f85053812e0142828cff10301408e17585fb058a09cc17082bf1629285e01c806a858b025c07380e902aa0b144f88a85202619e433f87590e6e19443368a1700fe408c81ecadf206f00840245023812e0204024801b003a27a47b98069161a080c7d54f97803a40da50bc089010e17f42d985af0b4e17ec7cb8ecf165e2c9c2c6817505422c548258393163e397c29e49f1812e03a40aa904713e22a2c50b8a81203e2a241158a12942f025c07481550112021c2fd818914263c2c119870f15561a7c81e49f182aa411c50b8097202619e43ac8651204627c4826c01d0091411e04b82251425408e0aa90130cfe1cdc34e86790eb2194404b8089010e17ec8118a13009208cc0018021204a40f60e185170b1940de09b805ca04b2d4480f8b04a0470554809867f0e6e1a7433680970112021c2fd818d045601fc0e385170b1a40dc2bc82ad02ea2e827a1c58d16d90b1616286070c0a03a40a88a1782aa285c80986790eb2194433f87370d3a025c0aa8089010e17ec5098049044a08ac119800300422b9c0e190290a2e16345a84a17812e03a40aa8087142608941158a8b20522a22405c0891e9d0b160748133012e055404485fd150a02c4809867f0cfa1cdc3a4866d0d0e047c162839d163d0b160aa8467164e05d458a82c1072601fa074c155010e17f42d985a71dda05b40b7880b20a603a416282a1204a2c545938ab320c6419c5848fbf03d607b4009812f0266285c176904b161a411c814873713d2198c02e4a17a0c640940bf8f410d22408c39b8a1b0cc62f4402e89e8858b022404385fd0bf60b1482f8a169d9b3d7c5a14a179fe603a4829816d02aa3b3459c8ab7012e40f403f866b1e861d240008a16a07b3fcc11a822716a216445994f439fe62adc04b8f0c9d9b40f4074905302da055482680011d9a03ac1168f42a07b011c04b8f87207a2aea826c047209a41440b6904d20d241ae0aa8f34a0d308b41118b58a09b05b40aa903d1e1a01fc116822f0b222e8281ec0971ebe413456642c59fe603a4829816f02da055404080870bfa2e7456a8b49012e08b4162807f0cce19ac3ac87490cba1a2c33e903d01d60bac17680a9000202ac5b4812f146a09940998bd103da017450142c582de) (ReplayFast.packedGroup 6 0x19544f88bbb0cca0e947af8bc88cab279411182c50112021c2fd858d02aa194432a87590e92199c354807f20ae3b441d28f5f172927c6040805100920db400d806d13f927961628089010e17ec2c68533000a3fcc0238b4902ea229c59c8ed120da3d92356c2c50112021c2fd858d0a6600147f981551ebe1ab45a48b41168605d41d288a71db91ab61628f5f0112021c2fd858d0a6600140748155044627c40ba86ad13ca0bb454d8a9d074a3b7a4f8c2c50112021c2fd858d0a6605545db8bc5074a3b724f2c223055a1ab61628089010e17ec2c68533173e2e4c1b682530d5a01443878658800b0b1404480870bfa17ec82f86030b2a128c07482c51fe605540028177114e01fc0ee86670eb21a9c7688b71050a4162453d069044e2ce20eec07f1dba199c3ac86a71da22ce40f78aee800b0b1404480870bf616342998155000a077417588a704464112453c2c503ba0bac7f98155008e27c47b24005858a17ec0b88ff30c0e0c0c1708273000a088c59b400581d20b140aa807f0cce19ac3ac87490ca21b9433e800520262a3a332cff3169a088c03f86670eb21a9c7688257173e0bac0ee8b86858b055433282c502e22c144538ab3162a2c9c767809700fe199c3ac86a713ca3b4458649e58b222792453c08713ca199476988a715aa025c2c88b6905da3b540c3818d03d62d227ccca891e7306347774ef58bfa0e9c1d58f38914f2c1404480870bf627942c6851702aa17f477a88a71f2e3bbc1d383ab20913e5e04c85911575229e0438187031a229a77aced3160a022404385fb13ca163428b81550bfa16bc2d380970a7a0d2472f8ef5030e000c0c681eb0c7a0e9c79a4ef59dde07041d386990eb216443538ed116c13b4e5828089010e17ec4f2858d0a2e0b140b8866502aa2b0c7e38b9d012e3bbc5aac5fd074e0eac5ca8b179cbe2e4a582c9e5058a05c45828231044a16445ac4b0593ca0b140b88b15044e41924f2c2c502e22794557caaf046608d458a4aaf965e08c45d049e59f320b140b8866502aa021c4f28ba117ba3b4c03f86670eb219445578b5103d6064c81b8b04955f03a41568aaa93cb3e6416281710cca03a44f28b27173a2a9455782ad16912b9e5aa8bc4955f055404480870bfa07ac00b818703260e8457f8bc500420ea4777807f0a2e148c3338bb70eb22aba4f2cf99058a05c40aa86070bfa17ec1d789e505fe3e5c58b807f0cd61d24372904115ce2acc58a8b1f161a187481f4ae79dea181c0b882ff010e17f42fd818703123f1c0f58ae70c3a2adc5a1903f85da119c4804ef5875e055403f866b0e921a6c303817105fe3bbc0df852304e6419c30e903f1dea2b34233834aa0cf145c044808717262ce40f59055802e0d7a81fc61d1dea0bb481f834a9deb0ebc2fe85fb12023bd481fc46716c12c5e1628171075e03a40aa8b169f2f0b140b889e5075e03a40aa903f162f2a145498a7d15160bb477a49e5875e3e640748155011217f44f28a85162e2a24760807f0aba397c1d0866b1ef22a6c18283130e922a5c3729054962f03a40aa8089010e07ac8148017030e277400e807f1dde199c28b85230eb22a6c557c651162d27961d78f9902aa01fc33387590ca240fc4f29037155d27961d78f9902aa01fc33587490dca40fc820866d0e6e1c3433387590ca219741628171010e419c83b861d13ca119c5a181e7205207b47cb89fea0ef021c59c81e7205207b47cb89f893cb3e640aa80890b5e169c25784cf13ca2d045a3838120e714e41ae49e581d2021c30386050bfa17ec814901f02a21f8409b903713c9419e1d78f9902aa01fc33587490dca40fc820866d0e6e1c3416281710bfa16bc2d385fb069215048338b15163e187423384af130213a42a98427084213347145067875e055403f866b0e921a6c0438523208607ac0c381c0a08717f42fd8b39168618742338980a083022404385fd07220e8400b8305062607ac59e8b09208218f281fc2c502e202242fe839d207d41062919054a07f0ab47efc55d17293e66162817101d2021c04b8099012229f45618f9915750b1633282c502aa021c5268a711fbe40fc8218a5103d6005c8338a79046641cc77780990122410452a50738112145c291835f14c9419e162866514e202240438a4d207e3f7c0aa85fb0b1a145c8398eef044a419a777ceef0381410e162866514e240fc5268fdf02aa022404385fb0456410c53c858d0a2e070434f870f0cde01fc839c09920cf164452a5043858a202c77f4665858a05cc526817514ba29142d985a7054219941a58fdf0462025c0aa808920861a7c387866f00fe0e4c7a78a68a08708c415f81be8ccb0b140b98a4d1fbe03a4520817514ba08c4522809702aa022404385fd0bf619940e0851720ce163452a8a790a46299472f8a69075201fc33387590cba410a833cfdf148a025c0aa8ed514f215e477a4fdf810e061c0c681eb14a11996162817302ea29740748a41149a291404b8fdf04621a643ac86a70cca095c81c466582e60b140748a4102ea297434f870f0cca410e821904b855a2942821c0e902e629045228097010e079c81481ed1f2e27627efc23102aa022404385fd20861a7c34c870f0eb219bc353807f055a29440f581e7002e07b41d0825114d229541d48fde9f3327848148f8b855a2ada796c2751e59)))) (q (q (ReplayFast.packedGroup 6 0x1fa4f2c6070c06079c0f5808d03262f6a08ec11b023a3b344f28b0504923ab45ce4b0594e200142fd8ead173a0ba4172827305d63d0456a49e58bfa27945824ee983de0b8a582cb0508ce3b3408e811b000a17ec7698b9504920ba4172827305d63d045664ecd9d9a3ab45ce82491d522e0a756c0050c0e180c1568b490486079c0f58193076e3ab2766c467160a17f44f28b9504923aa45bd4b0588ce00143038603055a2c1408c824303ce07ac0c98b2317620ecc756c08d0b222f6e050821e9647090c0f580170bfa0ef41d04b05855a119c2fe8349076e29d41ce8b4294eb0edc2d785a70bf63fcc1218a618a7a16324f2c3bd07391a163358f9f00990b165ee842914f102d65a484671d99001600280971ebe2b341628ff3156e02d4074c55d15b502d600280971f2d001616280e90112021c2fe80b5000a2a6c72f865f207d00164f280b5058a055404480870bfa00140ba81731dd22f6c5308b051cbe29d459186850eb619a47e4807e9647047c05882ad14b929d60438089058a02d40ba8ee91fe605545718b2300fd29860998a6117b602d400281750bfa4112530cbdb010e022416280b5000a05d47748ff315c629d2002c2c51fe629845ed8087011202d477481df045e00147568b3694c32f6c1628005016a29844f28ff302aa01fc8288ead03be416c82c85fd1cbe15745bd505b816a2dda82cc2c51fe62cda828c155011202042fe9041208b0ab45c98ba11cbe3f7a820c66d0e6e1c3459c8b41156e2d245a8861d095e132c2678b471ecb0e041e946718ce201fa769ca7108ce29a24f2c0b5058a022404385fd13ca05d47748ed31eca2c1472f865f1f930ab47e14f7394f20ea45344b0582ea02d41628ff316093d967f98b410cbe2b8a774cee9045a08bc5c9865f17413ba67f98b391682197c7ae4ed382aa01fc4f2811b1646199c3ac868b02ea05542fe85fb055a41445614b238cd61d2433e86670eb21a2c0ba82c51fe62ce47b28ab6960b2d041568b928c771d2431d4ae38c7a0ea45a84ac99eba411253ac2c51fe6055403f866b0e9219f433387590d1602d40028b390c7a2adc5a88fc91ee62b8a4f2c0b5000a03a41628ff302aa17ec08c8a6113ca05dc58281df045e01fc333866b0eb21d24345867d02362b245388a7515a92b2608d82c51fe602d408c80e913ca05dc58281df045e001453081550bfa119c5648e5f159a3c245344ac9816a05545648f0914c92c1600282c501d205dc75680b50112021c32f8b7693cb0b1405a8ff3023205c415689e494c317f42c8904f176e2bd44f849e58bfa2e4c5ce8e5f08ce2e5208cc63d08ce2d2205ac0e9058a3fcc0aa8bdb1da602d45558a89208208bc03f40b58232279405a8ed317b603a41628ff302aa2984582807f20b22c8a582c9e5016a001416281550cd21d6c342811f01622c1452e4a618232279405a8ed317b60b147f9815514c201fc774905982ea411659c822f17413ba61628ff301d22c8e0bb905903bd298605a81550bfa17ec33387590d1629848288b2294c319ac3a4867d0cce1d6434589e5000a0b1407481550bf605dc7568abf14c229d60bf8ee9202529864f28ed3058a022404385fd14e2119c53483a114ea0c4c53049e5816a2f6c1628ff302e22ce45d08fdf058a3fcc7698155016a2f6c5d08b39045e01fc04480870bfa0e8453a8313171d046608c89e502ea411282cc22f20af2944824c429169141164f28171000a0b147568a5908522e0a4f2c133016a3b4c5ed8005058a3fcc0aa8b3917422b0c117813700fe27e43348f730eb62bbc31b89e4a0833b4c5ed82c501d2022404385fd207e0e8453a8313152d202e55b8135143d109e04480810bfa0e7403589ff08ce280a05ac2c51fe63b4c0aa8bdb1eba01fc33687370e1a19ac3a4867d0cd21d6c34286670eb21a2c405903f20822d445a18ab71f9241147b28b490c3a119c257811f0ab6154c26680b5084e38a2822c2c51fe602040998135142e287a820cbdb10160ab481fc2c51fe603a4817cec115553d9607482c51fe62a240aa8f649f930b147f98ab701d22a240aa86070c0a27b40a881370fc22d247b2c17314a2404c15f817e8fc317f42fd861d08ce1f827aec22d20b529d633587490dca0c1400b836714ea0d3a7a1c27303993b4e5ed82c51fe603a41d68aab16a2077c1568ba097b716440024bbb96462b525c3cead17052c167568a58800b0b140448087000a2c145ac817102ea1e3c52a8b690cbe3d2a582c2c5000a022404385fd160a3cfc5b6865f16be0e941ce8b60960b0b147f980051666022404385fd160a2d7c72f8b610cbe2dae2ae8b6c8cbf17ec32f4b05858a3fcc0028b33045a055403f866b0e921b9404485fd16d60db4582834f060a0c348174b058112021c2fd85170a323d0a4fec36d1eb100164fe8b05058a022404385fb0b1a14cc0028b2315862b2456a8171085229124fec2c51fe6001407489fc960b03a416280050f1e3fcc56189fd956e0ab453e49f19cbe2f124f2c2c51fe62ce404485fd0042062c00583050aba3f22002c603000a1652356cf5d177e0e945e64655973a05cc52e4005800a0b140aa8089010e17ec2c685330d5a07b44f2822303e219540ba8bdb13e23d7c3288bc50eb22bd4332c66700fd195635689e503e207b41628089010e17ec2c6853302aa) (q (ReplayFast.packedGroup 6 0x22c81e4a75a0e612bc53a908f20d201fc33387590ca20ab45c98b15031a420c7188b8f1f7a2e7a847c3b7095e001484790291671423e83983b716be12bc113807f0cce1d64353908f1da22ada839c16102ae2b0a53aca75095e41a45af811d00fe41cc1568b14a0e719ac3a4869b0cce1d643538ee71ea209cc28e825706962e7a53ac34916be0edc53a909116720584839836d16992d7e257811d000a425c8528b6d21562d7c79983b3215a157459950ad84822792855c78f161a2db42fe85af0b4e0d24291854110ad429684b909f857a12bc2ba9088a12f12bc7c184af076e2d640029029055a2cca799c5fd1e6542560f38b38a11f001481450878c3a148c4c0507380fe19ac3a4869b0cce1d64353865116122ce40268003037e0afc12b502b96d210a452a4fab826601aa7a9caaf210e06ea795c08b03d6079c0c381ed1e5519be7d5822b161912be00284af047219bc1d18f9496ef3dbc7a9466f895e08e40029073095e08e47f980050bf619bc84782e904e60a445bb86f3159208bc03f866b0e9219f41d9902aa11f19bc25782391fe6001477fcf950de60ab41d98b9295930edc1d98bbe8de70ecc5a0466f895e3fcc00285fd0bf61bcc77f859103be2b2421484c90cdd3bfe37984af1fe60edc0ef8ac908520ed43374ac98de612bc00285fb04720ba41488ff314a2411477f46f3895e08e47f980050b222b243798b39174241147ef46f380fe0ab4334875b0de612bc11c8ff3023a00148228f3b168541ce0b0908ea057404c532466f8cde2d2279dc30d07292c5e0b08163173912be00284af162e164411d81df209e0ea482286ad1ede2f1258bcb17095e08ec5bbc0051f292c5e5bb83b5162d2dde257823b000a17ec17282f71e760ecc5bb45218a422d22812c0050bf608ec17282f7157d3cee1db84af03be08ec00285fb05ca0bdc58880050bf612bc11d82e904e608cc2918ead9e7601fa58bc1631d5927c61158ee6895f047400285fd095e029c4f883a30b223f0c8128b1693e312bc00285fd0bf627c48338b9c93e312bc053811d000a17f40b189f10b222e848128b931cbe2e540468237212d40965d08b150bfa16bc2d383490a4615040468237167209640ed889693e312bc58a83b107660edc5ca8b93155e2e84186852300fe19ac3a486e5069e0db45cf44af800a17f42fd84af074613244f84f538bfa0e8c1ce86ac93e30e8c2fe8591209e2f741d683a913e2427a257d079095d1c3612f81e6895f00147a984af014e0234156902a895f05847a98591155e01fc33687370e1a409485282ad000a42540b08591023a00142d785a70c3a12bc053808d046e42ac1b09072a15704742fe85a70bf624a41c08b471cf210f44c150a9826e1f82812c11d000a17f42d785a70bf6150484f90250a46260415690a78c3a425684d8b489ea70edc5578f53076642527a9c11d0bfa16bc2d385fb069215047a98b27165e187482c89809ea7058403f866b0e921a6c045811d0bfa17ec852852313020ab4166861d16923d4c0e350a582c201fc812c2ad2049428e3ad86f2a14308dc046509f855a2d0484dc2372135427603f86670eb2194402680031ddd426e0f3909984c2023284bc55d1671425608e85fd0bf62edc5df861d10b527a658481f713d127e64fc81f71671424e00a839ea1132e847dac5fb0492001417286071f6a0c0a08ec11d0bfa17ec0029089099142462d785a70bf60884530508f822e17ec0ab8f8515860a44174508d84764112845c5fd074142261da811ca10f08a41198b0ca10b08e404649e1956e07dc4f050818b5e169c2fd90808cbf091c32f50838a2e3bba840c23d14c141fe2fe907d87760e7283dc0051e9140f633387590ca207ac0c9903ca0f3001483bc5fd0bf6419e1da84c8a04b199c3ac8651206e4092509c2751425419682f8a751681417e1a483a514ea2d0a82dc22704622c32814c24313c92e1e2fe85fb000a2bfe1e184c8823b3d7c08e466f97ba19bc11783ad031a27fe2918eee823b27fc08e809715a907de11b9028823b04744ff8bdd178a0ea40fb8b9d0a42147a337cb27170e1e3a290c0050bf63fcc1208b2703d60ba4119818704e606fc34f870f0cde3ab403f41f7823a27fc5ee81f71fe6147a0fbc11d13fe2f740fb851f8aba2d220fbc9ff164e04745ee83a902c208d403f846308d2416c5b482351dba07b40f4818703263bbc57f85210a3e07dc714505b8cce1d6432e89ff046e40a40f38a0303da3e5a82cc519165541461d8839c93ff3d7c4ff504587623e56053808c9743077c5d04ea99f2a29447548b369f9313dc0db4f97803a01824ffc467023a413c0b18bcd13fe3e5c5a19045172a091411d8af91f914116233903f1f2f0474827816313fe0884233823716c202647f98b1f179a09045ca861d1f2e146c5e44f9780fe19bc5edc70f0e7215fa4ffc11d08ce2f348278163000a17ec4ff8b43045e40fc5ca82e904e62be403f866b0e9219f434d8bdb1f2d40fe1568b4295f3025c56649ff88ce2be404c809116c240a44ff4fc9963e18d45b04f97845e00142fd8b1f055a2e547bdcf7b05d12be608e8467179a413c0b18ff303d62c7c0c9823315f23c3603f80211e193d3e1de8f4e9d9b02641d289fc9d5b055c56a4e559caa3b9a5edc29120263b4a582c099075614744fe46858d0a) (ReplayFast.packedGroup 6 0x229c34f8521023a00142fe85fb155e2dac776863902ca0d2c7558a648c73148434f88a7155e2dac55d8eed20421a7c5578521114e2dac7768abb0bfa001409880130152278431c8ecf170e0ea41c9881c9d9f3efc2fe8005026202a455d8eed00fe19ac3a4867d1d9e29547b88b0c8c733f7c83d863896d704740028aab13fe2a2c54e8a9b07522dac7b7834a96d7026403f86670eb21944353809916d6004c0f481ed04a52dae08e903700922a0400d8023032600641888a96914f1a7c4538ff320f22daa773c2ed02fd2dae4ff8eed204a2b9c824855d05892b9e7d78a7894172d845b58b32914f0474453834b076a3b9a453c5210d3e2abc45385fd000a04c405480131dda2aec2fd89e109921a7c5578521114e3bb455d85fd000a04c400980a913c22b9c34f8521155e229c77685b30b4e0a8455d83490d5a282c8158fbf1d9f07b476e4a0b914e3bb455d85fd000a04c400980a913c20d243568a0b1e5618e40c68f7f1ddd278604581eb1e79229e1a485a70b5e150408e8aab150a148c08e85fb20f22a9430e886c8d3f047400285fd076e229c34f82470cbe2a6c77d8131011a02e481e469f876e3b9c1db80050bfa17ec2648521076e278455d905b0d3e418c5938ecf1e691a7e29083b7114e278477680051df62aec2fe8131017241a4121801520b640a4822835f1f26063428b90831ea20e9c34f8a710e1e09d47855069800a417e81e808ca08b284c532503d8c0e181481e5029942629424f0d05b000a17f42fd84c9023a00148148a89151602641a58aa51dea076c76e446588ca118471448a7876e001430386050bfa229c77d813101722784123808d207b02840a949e1876e229c7768ee70a422aec82d89e10486282c810cb1f1f27284c5344ee7823a00142fe85fb09920d2a55dc09701322aea505c30d074a416c0028eed00fe199c334866b0eb21d6c3a486510c6e1a6c5308a0b15cf3e4c5264a0b8bfa001409880b901523bb40c6800b003e282c13a8ee694c317f4002813101723e0450f49e1869216bc2d385fb14c1229e1db8521023a17ec5458a9d044e229c123858d0a2e2aa4766815b14f9229e290811d151600142fe85fb09920474542822706962a945828aa890eb41a44538b328a43047400285fd0b2221d45498ba102620054290855d07330e645ca452190ea148411b8b3890eb164400285fd13c221d47f9823915920e744ff487593c2047400285fd204221d472f83a115362b8e00a813090eb40842c88aaf13c200142fe85b30b4e17ec5718eed15920a8426482371dda04742fd834b0c723f7c31e8ae7163e29a430e827503b6096443a4fdf8bfa001409880a91dda0ea42ae8b0914a209d4075867f0e6e19b403f8097156d18e608e834b0bfa001409880a91dda2f747ef904f0cfe1cdc336863900fd40864f080050bfa17ec2648f5f0b4e16444f080050b662b8c7768ac9054208dc79590210aba40965e2842914d1408677682c495c7001484d89fe9593181c30285fd15c527fe08e902e93c3001404589e11fe627fc8108ac893ff022c2c88ff313fe17f400281310026073c2d785a7069214da760ca511e822ada4ffc11d000a2aac8228ec093c304741da808b000a17f44f08ac913fe04c400981eb20431bcc2ae904507662ec24ffc3b3153527860458005208a04741a58591155e022c00285fd0b66169c4ff8eed02620a8400980a903d63cf404b8f2b13c22b6a795c5a70b5e0d242a08b491e7e3caa4ffc3a3011604745558a851d8207dc0f589dd030e02444ff4f3d87463cf403f866b0e9219f47ef855d163e3dc45344fdf94f23dc45974f3d87462c24528827500fe3cf47d14fb582ca29e45348faf8aba29427b8c27501d53cfe5a8852316113cae2fd8b511612294477cc61d04ea23725bbc23116112d5628e8aa895c73bec09880b9011a027c0a94a758dc61942290c11d000a17f45498b391e8e04c21a5c16502d229c47768aa4823b047404b809915760d2c08e809720490d2e290834b14ea2e847af8fde94eb0ab429049e18aba2b3231cc09715b5148608e8099012e2aec08e8091012e2782257c5fd0b5e169c2fd83490a46150485389808697047404c8005076e16448108a74823b047400284af0a420e8c03e834b16aa077c3c78b87075a42b431c8ae296ab427c1a5c521074600142fe85fb06962d545afc4c917390d2e1568b5e85970d2c1654b5f8a4212bc08e800516be413c5c3881d075a0ea45bb8ae69d530bb41654ae78bfa2b9a40ec6070bfa2e8417f8adb05da20725c3cf3f16d92d7e29084af000a2d345af863d074e2e1c5a44b5f8756417c83f8b48969b0e8c8144a75a0522cca290c4af023a2d7c53a8b4d03be1e3c7a985210c73011c2fe85af0b4e17ec42d857703b615747d788568a4312bc53a8b4d0f1e3d4c0ef8b5f023a045c00285fd0b5e169c2fd8521215a2c2442d857710ae15041a4863d1ee23be431c807e8a4329d42578b4d0f1e3d4c0ef83b51d5201fc0b185209d5300142fd8a7501160ba413982e505d62d7c1d983b5095e2d343c78f531d523cac81e4e5584920ba413982e505d639525a6c4af1f6a29d6847907316be12bc53a8ff3114e17ec1238b4d055a0edc2c6865f0a2e2e4c4fe8b9e969b091c7f985fb076e163432f8517168227f45a64a7594ea423e2578f82a07b))) (q (ReplayFast.packedGroup 6 0xb1458f8a69179a3dfc77c8bc4858b16442d388a70b660a842fe85fb058a0e641668948858b169c2d785410bfa0b145978b1b164e2cac233851911990b162fe863d119a3e341628bbe8c7b17ec233846908c62f747c6863d11b9186630c8e28914f046411b88a713c3029c467c3b50119229e2c88119046e07ac3c7881d8b4e16bc2a080050bfa17ec4d389d3137e38d484389ca8c7718ec330478f802616cc2d380fd053203d21a5cf6700c1046608c834b205e058431acb95095e2ce21a5c78f152618d41a5478f962e18d67b786348c4b09d4597439988ce3b4c13a8b26823304642c885790b22189408cc591205e16cc2d38399054217f42fd8b3916862c245288b5104ea1a7c1a48eab02311bce0188058823317f42fd8b4902321874467469f96a217f42d785a70bf62d042a08f3f119a2374337c46908c618f630c861b8ab6154c71444658c3611921ccc3990b2215e4312c2ad205d15e62578b948a4303f45bd44af8aba2e821cccb430b222d441d480051356028c54483990c0e181455b8521095e01fc04989ed00623d8403544af8bfa17ec2648b51075200144d580a316122ce45a48467095e4102290cb510b5e169c37983b507663cfc5a4854120850e661cc822d04562c521cccb77167104762338b82800b17ec00283990af2047412282e505d20bac13982910c4a18f47c2852107762b2231ec625023a1e3c1cc46258732047400285fb048a0ba414082e50c0e0c0c3128399023a00142fd824505d20a4413982e505d63fcc564863d0a420f0c0ef4625873219bc08ecf5f073200142fe811d0262004c7a2811d1dda0e64312863d03bd19de39b86768c7b15e47d8855d1f6518961cc80050bfa17ec12482e505d20bac1398aff0a4317f4002813101523bec0998eed0af214847a0816715a91486522815d14e10476290857900e601e41cc811d000a17ec5428a8b0c7a3bac12081eb03da0b9417481870c4918f608e857900e601e41cc80050bf627fc72a8a888c6b0f0c8404579873215e434f86350c7a1e3e7a7878e8c7b0e642bc869f0c6a00142fd824505d20a4413982e505d63fcc2fe863d1df604c44f08ac9026602a41de8ec1045e077a31ec0050af20e6434f863d0c691a7e1cc8005211a2aea31ac579000a17f42908635026200541d0808b07460ef47a9881c8c6b15e429085fd1cbe0e6408e8a8515362a2c112869f03be0eb42918fa91f3115e61cc80050bfa17ec2bc8ff3048a0b9417482eb04e60a444538af90c6a3bec0988abb026602a42c88ec10aba077a453c3990af200142fd824505d20a047f988a714c200141cc85fb05d2011c7fe4a61823a27fc54482230b222a2a453c3990af200142fd824505d20a041728607114e0c0c4f0c5fd000a04c405480131df604cc1cc85fb048a0ba41488ac9010a0e8c789807f13c22912453c3990af219be002863d8bf609141748281023a2a3a2bcc3990b66169c2bc86351dda2aec31cd00d1f820bdc14e4635812e047453e4579873200142fe85b30b4e17ec2bc822105ca0ba417582730c6a3bb477d8131053a04cc00980a905ee07ac3378ec08c6b0e6400285fb04420b9408e8a85044a3a3c5454579873200142fe86390262004c7a286350a420e6402388a703be282c1d683a90af218f40ed8f6c914f18d41d18639000a3bec1cc8e570492417a31ac521073218e440e82410492282c0ef807f0cce1d643288a610aba18d458f481d8bfa001409880a91df604cc77683990bf60b9417482eb04e601fc333866b0eb21d24345867d02fe03ac52246398a420e6415e811d15162a7454286390752422231cc11d073200142fd807f1f5219ac4ff8a890e92092434d8f7a8a430e6408e80050b66169c2fd823b05ca0ba417b8fcb05390e6608e80050bfa18e45498131002a0e6408e86391f9e2a4c2fe8005026202a400985211576207458a8ff3167221d42ae8ba1048e289c4538a3d93c201fa513c3a3074a197c5c949e18cd61d2433e8f4301d5207608e86391f9e2074453c15915852076290863916b2047454985fd000a04c405c8a2715763e0432887590cce08942fd807f07460e9c5af46398a42047400285fd0bf618e440e8ff310ea3d3c4f085fd1cbe04740028a3d114e2a6a51ec5fd000a28f4453811d000a17f42fd8a41076210a42648aa4947b04747768a8b155602641d6807f0cce1d6432883b121160c4c54b802306ce012a40ec5fd0c72047400285fb103a278678b834a903b148482d85fd0c72397c1c8811d103a3ccc54d8b1b01323bb4822481d8a4218e42fe8005103a229e8498130903b416c34f8391023a2aac5458a851ef20eb404c83b121160c4c54b836721391a7e2fe8e5f023a00141de8b23211600541898eaf152e2a2c54d8a851512008c1b38099009a19443ac869916aa3d4231cc69f0c723fcc4ff8eed1f6a1a7c31c8ff313fe17f40028131017202a400a80130a422aec7768f5d114e17ec40e8bb114d228bc00f89e100fe0e8c82784c917892786333866b0eb21d24328867d009603ac1b0827313c1207634f86391fe627fc2fe8005026202e405480150026148455d8eed1eba229c2fd881d00fe0e8c1d383a91dc520767f986670cd61d643a486510cfa20742ae8b41143e3e8c00f827300960d844f0c1cd01160d5a40ec6670eb219447c08a3c8c73) (q (ReplayFast.packedGroup 6 0x2d454e81191526416c545860705fe29f40ad809b08d215e455583a9023915e604d8a9305da2a142bc83a507262a6c75482731e0e3dba2bcc09b02b60472234c119016a2a4c82d8a8b14fa026c0ad8aa51dea047603f86670eb21a9c76840b5816a04645ca8f8316e22d64561809b162a089400289b70bf604741e180a508d2077457781891e92021c2c6851703821a643ac86a704a607b40f790948ab7090c2c64553810e1322234c5fd0bf6118e1e584be83bb00d402c411d9586055c00289b7173a0e9c1db811d0486279407e8176823b00144db80a516b2026c112807f0cd61d2434d8b39173e3d440ee851d006a1e6c5c940b5816a046482d81610c0e16cc2d385fb05fe1864043811d163e2d845e68acd05da026c30d8bc502e60a84534827511620ab42be8b431e9a3b7a08ec619010e181c08c82ff016a16cc2d3811d02e60a842a981e708d22acc56d8a4504ea118a234c1ed0b66169c15082cb20b6058423482ed01360e4c76f44698b66169c1508b0d16da40e4231ca350596118c23485fb0af1154e2d985a70542181c17f8a0b1f160b2c23184690bf60bb457390310aba156c2a98b0904ea22c42e78e28823b181c08c82ff000a047431d89ae8c33181c08c82ff016a416c2fe85fb0c322d8456682ed0136186c8338bc48c372b345e681610bfa17ec827861d00fe2404333811b0eb21a2c0bf461982321e7c83b811c8af3156c2a9861911611486265809d00623eac0c1411d8c0e046417f80b5023a19bc29085790de62c9a290c60705fe16cc2d3852115a915e604e80310c0e0bfc2d985a70f5215e430382ff0de60bb43cd846308d216bc2d385fb0a822edc291890b0b9e186a3d4c5b30b4e2f7423385788cdf00142fe85fb13a6267c71a89cb05da18f630e8900823b181c17f860502a218f433786070c0a054431e8adb15aa119c3f0811d0206283a337c5fd0bf60bb43ee86f3140604dc3d4866f0f651f762fe8bdd1412119c09b87a88c7b00144e9899f0c7a272a3cfc60705fe00142fe85fb135e1bcc8338b688e1b181c3018f1b03cd1bce2d985a70a4102d608c80b5048607ac0c3800f0b5e169c2fd86f3010202242c6870d0f3e00144d3899f1f0e0bb476a470d802e00142d785a7135e38ac29e46f38c06181c12181e703d6064c10f81ed169a416c0b0870d0de600144cf8f8705da3b7a386c005135e1bce04e8fb6816b1bcc08c80b5055a1c323cfc53d0f370e0c02c470d82e6416c5998b09156e2944176809b04ea3c1a379c3b70bfa17ec26480b48d3f05842fe8b3313da2adc09b809505da060c3d4869107263f9205ac119058a0ab405a463b8b66169c5b4852188ce047429082ca816b181c17f85b30b4e2ccc55b80b50af33aa408e852181fa0a8208ec6070b66169c14c82fb0595046608c808702aa04745498a9d150a08c42c8902f1556407c0fb81e707522a044ee81ed004e0d2c0498a7c823b046404380050b5e169c08e8521136e16442bc8b3903d6005c38645798a4216442bc45218232021c2d985a70d3e2c7c29082a114d209d4156863a8a431a7c002852113851a7e2c88aaf023a046404385af0b4e1a7c80f81f703d6005c386800513a6267c4d1898f0752009c0498f6a8d3f046434f8591023a020416283830de616cc2d382a10c0e18140a882ad0bfa17ec5a88b0913da294455b8275026e1e6c33787a08e1b14e4716469f8b22047408c808702e619541c18f630d3e003c01881eb0cd11a7e04080588cd30ab45a889ed156e42a45a44655800a181c30289d31396267c15689ab03ee054431ed0a9131d18ee5a181e704be0e6651a8804823b04640aa808921021ab4557811d172a2c545d08b931f8e0c341cc8a5d0162157459c89f9203e2bbc013800b0c6e1d6c334807f0852024c5dd4399962a02248408ba11726148c2d385af0a82181c30285fd01ce195456184670aba2ce44fc81f7026e05443ee411d8b4e046404490810b5e150404385b30bf6047458f8bcd1efe1a7c0449081179a3dfc2d385af0a82181c30285fd0bf605cc5e2861d13020ab408d8b430fd607dc0a8411d823202248408aaf0b4e16bc2a086ad02aa021c30386050b660474150870d0732075c80f81f703ce07ac0a881ed030e18f43cf8b1b149a2acc4f48adf061a02c409b80270126002c31d805c8f3f09d45328a4513b2148c0498eee8c7b18f43cf905916351e7e7c6863d8bfa233408d879e87330e6431e90748e1b169c2d785410c0e18142fe8b2f14f22efc13a8be10a3a2334819811b03ee05443cf411d8b4e046404490810c0e16cc0b9881d01fa0a6417e811d05951a7e1508a6904ea237415682c316861c34456463d84ea412a1ccc2ad0d3d0b1600282ad1355046600285fb023208dc0f5800f0b220b14549899b150a2aac051808d07323dbc4ff8aa51552187428d895a87330b142c88aab150a2a4c2d985af0b4e150454d85230c7a0a841cc8a408c7b0b14002899b01fa2a3a162c119046e229c08c81d7058a27e480f8aef004e16447e18b95155e08dc0f5818717260c3431e8a5d0162057c00586370eb619a403f8093158518f6002863d136d0b1608c8237114e0b124ffc0a306a60162453c0a70f1f0ecc046463d823208dc3c781ea858b046411b89e105890e6613a88be858b16cc2d388a7054216442d785410bf6) (ReplayFast.packedGroup 6 0x1432a40b580fe40d405a807f206a08ec2fd82f705ca05d45208ed3148a181c30285fd03ee05444ec81370f8902d62c88ae680ff0f145bd80b501d20f142d985a71dda0a6c30382fb16e218f403f8ff310e901fe05a80e9078a0e642f885b30b4e3bb414d860705f618142fe860305960e4c31e8ff308c63abc0978087010205bc0e680590322085c0368153020a046403f8abe88c717c477685af0b4e004c05c81cd03a2043c041824708c60162232c09503ea009c02e43c5816a045c00283c51f9e26dc0818109173219bc05a81171f9e00144db85f10c0e18142cf8efa878b02d4776800508ca270c534810302122f0c1e2816f083a2f121e2cbc31dda29a400289c30be2181c3028efb02a6027402c841d078a2f12232c0e9095e3fcc43a860705fe02d423285f10206042408c855f010e02040b780590cbe01fc568841d15a901fe0b28ff308ca18ec04d82ed00fd197e1d38af480ff17f403f812f02663c4231dcb65083a2da203fc0130152073413980eb0cfe1cdc336807f01360e0c7a58b688abf02d4074860705fe3fcc43a8465023217c43028efb02a6027402c863b0abe2b4420e83c515a918ee1d1808d048e0e0c356455f816a3bec09980e90c0e0bfc7f9887508ca04640b2855f01360bb4788455f816a181c3028efb02a602740748ff31416091c7db411981d23fcc43a80b51dda197c1d28f7302322992232ceed000a26bc7c38997133e05941768465132602ac2af816f13960e9c03f86670cd61d643a4868b0cfa06140758273094a0b2a2afc0050bfa17ec77d813302fe1a4439b866d00fe0e8c1d384c91395119600289ab135e181c2fe85fb0c062f4405c898f04363abc0f8887902de21f42ac855f08ca272a257c0b5022e00142578fcf136e17c40818109173218ec77d866f82de10745ce463b8c0a2e6400289b70c0e167e0a9809d00b20e0c20f8b92895f02d477685b30b4e0a8430380e905fe0014302859f0b6212bc4e18b1f16c22b3453485f1020609d41768a2f0212104c5e188a507f238bc5d344af816a03a477685b30b4e0a8430382ff095e04242cf863a8cbf3bb45228a5502b6026c176807f0cce1d64345818502fe29b4267813314e205bc77d44af85960e4c82d8eed000a17f44d389af1f0e265c4cf827502ca0bb403f86670cd61d643a4868b0cfa04744c980b9203604ba08ec0ab01d503a608e80e9172a3fcc25740e9823a3fcc05a8eed0c0e16cc2d3860301d20bf414d90091fb63fb410e865f001e2f4404f80590a3f0e3408740e9823a08e42d785a701d23fb40e980170cbe38ac2c8853681d3047411c8ff3016a3bb4139865f014617c402c810301d23ecc5a18a69145e08b405580eb0cfe1cdc39a85910c4a0e0c5e68bc50d5a2ec45e48519207503a608e82390cbe028c05a85f10206042402c8ff31dda1644717862507962b9c28f866f01d22ada337c66f0aba10745eb466f8b3e18142d884130bf62d4450f8b47167a187426783f912d119a600a83448cbf04747f98005138619564d585910aba274a312c16f13c1148600a800d07120d0a1ccc0051365047605a811d172a00144db86070c0a17f425781f7046e07ac009812f02a6040c5b8411d816a3bb42d985a70542047430386050bfa0e640fb82370ca90e6605a8eed0b66169c15085910c0e148417e83988be300cc31243999dda0e645bd4521823a028c2cf85a70206042431285f10556097c29046258c0e18142fe8fe68a433bb42fe85fb00b20e0c1e584bf0cbe189458f8a6904ea1482312c65f15ce157431285208cbf3cac5a0439995ce0e6413a8b090aba2cba32ac1eb002604bc0a98fe3020618f652c839904ea2c4231dc5f1055514860ed87ee823b00144d389c3133e08c40ad859113a60ea42ae89ab1f7e407c0fb81ed1346263c0498027069502d605a8ff3023a2a74817811915360e9418685211fe62a4c53e815b02322a6c544822d1516026c03f866b0e9219f437286670eb21a2c176860705fe091c002899b0b66169c31e81910c7607340e7829b0a2e061407f834f08762a8231eca8b1fe62a2430386031502085c0f787f08c77091c002899b0322073408180fd04e63eea290c11d016a3fcc2c8902e88c70e1429b42c5802e0d1208ec0b508c604745ca8f8316b22b0c04d8157000a26dc7f988750bf6091c08c8a2717260c3403f866b0e921b941db858d0a2e2e7c1a783651d6e2e3a08ec0b51fe640fc05a8463058a047415685208c6b06440dc457d81de0322290c60705fe3fcc43a8b511fe62ccc55b82ed0afa2d2404d83a902c217f42fd807f0cce1d6434586350a4212fa31acb33156e0bb42be8b490c0e18142fe85fb02a23fc434f457d8bfa17ec233863c88d3020404284c8823b02d423181611fe621d408c82ad16662adc832809b02390b167f982c488c702d47f985910c6a02d47f9903f0b2211a405a82390bfa16bc2d385fb0afa028c30d8537039e003c23180588c37028c1c1861980b20044715457d9fe615e600289d30aba26aa234c0b51fe611a45ca84af967216442574469816a3fcc81f80b51fe6164432a84690a3e3fcc2bc82ad166d147e28f8bdc8af3119c165828502ee0ab411c8ff320ae3bfa234cff30c0e181417e846902a219a2234c0a3047216bc2d3803100b20a8c1c1853703a504661e0865e816b))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3e1d38664970f08c40b48f5a970705b40944b7b87820d725bbc1ed1f911dae3b5874a96db38842f54b6b89ca14225b4cfe91c1d2d967ea846c96c3119c1ca4b5f84760b7a5acc23b04c91f7601687dc96ab09040464b51848a0732339c37107f2012c33980d4969b15c40364b49808600625a3c4f11687178c2dd4b41875a14641a74b3d811602140e7800f00b12ce60b580bf01e92cde0b6824105bd2cce1668e0f1c2e188a597c9b706052cae70a861e8e370f5c21a83fe8e171c2c38d47738e2e1dca593c49d09bd2c8e24d8410963f17742f94b1b817204a258bc5b50a192c561f08410961b15bc30a4b098b7a0d1e15c85710c290cf619e8011068d2c1601e8af986260cfa57ace790b52143a577c6ff0d7209b2360c6fd0d812b9e24384d495bf125c1f0841295b712143564ad587c2105a568c33508312b361638278959316d4287850d00860c5419f4ac38d8e39d41374abf88722aa41ff4abb8df62ade2558ab38e26134a557c32508212aae19a8e6895531bf43aa85ec954b17142f64aa18e9a17b254ec4ef09da006254dc3e108f52a5e2d5847a9527096484c4a8f8b12161c5344a8b8b120232544cff505e12a1606f8412950310e453a4a7d9fd217a253cc19303c929d67f485ec8e1340443848a718e9e17b2536c3b514d30f440464a659eae3d6a530c3a90cc9297600681b294b30c441be835694ab00f40354a51807e06e2526c30d06da287a522c0250126017408e8a490cb9017609e805c948316fc0dc4a35804602648304a2f893a054a513c02306ce287e1a78a750095286e0b580bf0251269e02e89a70301283e0b28f70941704a409680c708f5282601e806c8a5f0ed426345298a5214bc2dd4a03893e18524ffc5e10c5527e618e831b0b7506ee13a8ef7037527d63a4833e841f083c036446b8e321c2423549ed8b0e18aa4f4c189206e3b940df49e582e202324eec2f704c90be617c861493b30bdc16f49d3847a09924e7c9010095272e2c98614938f09944e1c08b07a526fe0ba82de9377027c01d8fee936f08ec0ba89e0933705d44cd49b3816e03d24d7c043067d0e4e0b883929357060402f89a79efa1a324d1c293051a16ea4cfc3bf06bd266e1248e40932f0efc1ae49939f4206024c7c311120b0efc1ab49018ca63df402f48cd9d060aba458c04113e921f61d9835690f31b44177487587660f4a109c1470c29084610982110c292076050814900d5202e188833e8fd716f430a47e18cca3c523eec3f901a91da63b482de8fb303543d4c6770c7d1e7e79882568edb191c3574769849218aa3b3c3b306bd1d96018806a84330f0404642158432184410a47638c52092417347038e061a6a3b0c03b0ebf0284035475b80ba19847cf80488eb30c441a147518dae0bc23a4c317062a16ea3a3c0490e8b3bcc34c469d8d821c5c269429f93e21a747258698852f0a5c2d6829e8e873d541a7473f875e40ea39ec1631e111cee0208e3c8e730894582473782b23cda39ac2271da11cc62de8e428e5f2394482411d82b20472396c159208d1cae0028e348e5300fc0d9472781063bf238cc7510e851afe3a886be8d5b1d8435646758e9219d2332c7590cc918ce3ac86328de31d6439846d98eb21bc236bc6d90dad1ae636c86b88e2f1c6438b47038e321c0a37ec7190df91bbe38c86ee8e4b1cf439747218e7a1c9a376c73d0dd91c3e39e87208c8f1db4323470b8eda1c92366c6cd0e751bce366872a8dc31b3437046e58e1e1ce236ec70f0e511a4639b86908c6f1d6c31b46cb8eb61b7234ac75b0d2918063b486008d831d9c30046ad8ebe1802352c7650c011a7e3b186008b371d1c2cd469b8e8a166a323c73f0b35124e38584928017191c00546438c86002a31fc63f001518de31b800a8c6718cc00542cb812e0b2a34cc0b10e591a0e2fd86c08bef16f42fb450f8b7e143a318c5fb0c6118b62fd862c8c5717ec315462f8bf618ba209c5c1082511f62fe847c88ff17f423f44818bfa120223dc5fd08f514362df850c8a2b16fc28a45118b7e1442289c5bf0a2510662e08418882b170420a44118b82104220bc5c1082d17ce2de85f28beb16f42fa44838bfa120a031c39100c519fe0028f9c8cfb176c73c467986323912337c0351c7119b600289ca8cd700144e34667800a270a32fc005137d195600289ba8c7b00144d7463b800a26aa31cc005134d17c600289a28b3f00144cf455f800a265a257c005131d118e002899a884f00144db43c5800a273a1c9c2491f6d0b2e80c804884ab1cf4352414d856a085a0a5c14d0c26052a0fbc227013603a20ddc16104ea404a074c2ed04a902d6785870f0d95018e03f85b30b4e018c776863880c701fc2fd806305c2286c031807f1fb202d2031c07f047616cc2d385fb00c60a740b882e5143601fc03180b583762cda031c273016a01fc11d85fb05ee0b940ba90351f0a0af4303860501d2407c0fb8eeb200205440f6800f0596040c7d68a0f0cf219f43ac87490cba1a1c0318a7d1e462eea031c1ed0726018c4ee43938162047c21380638126018a165c0051336267c71a89a3131e02c401381370126017408f865d02331d6434140e980fe08ec2fd82f705ca03a40ba8119037715742c881ba8233181c30285fd15122adc5a484670212040c26f8b47029e202c26787d881d3) (q (ReplayFast.packedGroup 6 0x24846fa8970a12b010c0dc4abf87ae2afa849c5691205424600881b8a11f167430a508d9366044a844c25d043d3a0e1598e8304d91dae3b585eca10f0d3429250838326144a840c0d10e351c4e21a80d102f61c4c38d4abf81a2172455f4a899512383a83fc1b10a2541ee3a78fd6a0f31ab43a68fd6a0ef0b0c7c850758d5a1d3477e4e238b8a388a1c5c10f0716042a839c0d1080641b66558270a0d3090c2ca5065870214ea831c5d90c5d37d62bb8df4a0c30af417f505f8b8a29d27f4cfe90bdd416e1558b7c9f2710f453a4993812e264a599c5d11665269e04989a69357024c4d54c9f8c12327a218c097030106ee11881ba80c317242184027804e01826f3cf931bcd3c462b48f10969b02845a6405d804a017239ac09b0e693e9e1178fa6a02f007480b4449893611227fec16f1ff93f260128fc896d715a45b54e8d858e3a323b1c1750ec51c6e246871a972b02845ca420f8142083a7cbc0911f2d1c9e04f8726a0b317f40978015025a02241d0816d00fd031e0b780c69e6700c4799481d8072207282bc5230c89413e1e182430119412e1df8a58a0930f8406f841683f706ac0fd504785aa3d2a822c2bd1e95410e11c81d2a083004c00681b8a07f06440e8503d8b6e14f281dc0990c893bce779804a936726cc08a4a1f814201ba0fbc1ef03ed191650f8644898b0f0c0ba86290989071e0c681c699e300fc0724c638912318a218c43907ae10c2631c4910f892f366318bcd19e140e624d84129317174c2e485cf13153d062f184eb0a6d324e19388289847324c611875b803a1d6a063c0c71e811d9604e8764a06b064c0db503387c211f2818c16f163540be2dd8749205713cc00c475b81221d6a4ffc2e513fe0b7a814c77703561e121a3c49d068d0a5629d8537052a03d2812c19103a9408615b82fca03708e40e7501980220d5a7aac5231ea940561128f34a02712241ec83fc8e271bec38984d6a01b12241ec8fe4a013187c70b85ec935700944d54f6383123d8a800c56103813ff623c812a9feb137430a4ff18366144a7f7c5c10b7a11727f3cf4505fd3f1e2bf82f71f8d3f9637d83fc98c704f409a8c629fc716ac73c4fdf8b5616e41504fd98cd618526dbc3990c2935fe6e18db70aba35fa7e1cfc31c65378e19384371bc53f560b28f2c9f9f0dcc5d14fcb85863e327e4c13d0126017a7e3c61705cd3f0e56f833e9f8319d434349ab827a26aa7dfc5b5082d3eee2c8853a9f6b08941158c0a9f6709d4396499393260122030c1f500c13ec62b78efa9f5f1b5c177434b84660d2a7d6c1db1c153eae35c82709f5317242f64fa386d20dbc60f4f9d8946137a6f3cf9d1bc60dd46f34f9d86e20dcc6f94f999f262ecc1b88ba29f270d9c1b6836b1bd53d461158f509f1b1dac7eb4f8b98560d8c6114bdd97ba09ba609c10718253ba6774863a80c7018c3334e459c8a09ba7c2c74d0df6100a7c0c4e50ad2141a677c4eb0a1d1bbe377875498c32984328453f8d6209c229dc53f0b5214ea5fbcbf719de04ec6364bf7827a04d46304b0d8b7e2c325f9c5c50c3d2fc61618e9897cf0f8424b8107082d2f965f28bf317c604dc5f84be597ca2f9c09d8bf697cb04f409a8be4943f00240018a1e9eff15bc2864f7b8046012c195c32b0d96194a7bcc2b504be0c0a152c5dd054a17ca7b9c5730c29289e1838a269c071db41364df99c8609b26b9d06d04a535c615e82a09adb176473c4ccf9ada107c6674b2b965635c46b485191ae52cae5958df70a3637e2595c51d0a46380a388c4d30aea2cac3884f7185de3dbe36b87749edb185424f833e9ed7126430a4f6789d614f2381c5d30e063a5264fc60d193d3d8e1128eee8c8b19140e04e8b82be05847454f618b6a16e40d14f5d83123d5611981c09ea7127c2084f4f8022005c70684149e9b0c4c1d04f4b8bc218b27a4c229012a3d6a7a0c47702613cfe0cd81cc9e7b11e472f41c78456071a79bc0c301e93cce04e80589e572a242f74f23877a0c841cd4f1b8b023c5e2ef862a9e2b1d9c1c74f1387c60d02788c3271e1313942824f078b3233aa77fc5e105aa18ba77ec5c50bd13b66308860f1db13bee275850c95f3143c286804315f13be61988339003119a600686689def0b1c1784ef5889a2b7a776c03d00e13b8e6048d4f06ce354276acd451aa615746ad4ed388a617d2768c5d509d238a2341c5df0d0531fe0fa8c7e9d9f08ac3324ec18bb217ca759c5db0be53abe22c85f49d5710cc0874ea98d363a3e37e83fc995313043184c9d9952327409b8c409cd31d3472ac6b104dd391635c87570bd9112622484109c871c3c35a4e419cea09b271ece4904d938e63a68e358d6209b2717c4e50a0d33ae1ff8cb584de32ae35c86fe993f290410e4c6f8ad6076c15985630d931c943644c698d4a1c3c2824bd78e4a158a526c3a514992f465e88bd698bb172c62e4bd197a232ac09d8c6897af2f5c6754bdd8d722f7262ec2790bda19343ab4be1803a012c80a8f968d831b041fe4bdd8eae17aa5ebcc9f027a31725e8c135026e310a5e6c13b18dd2f2665a8cfd0276323a5e2c23f0332073a5e1c3731777140c4184bb79f7a3bcc0754bb184722e625d3c56b0aee3aca5d0c56b03b61d747c782ae973f067c0d085ba973b088c7e84b998322073a5cacb8b057201aa5c9c1890c65) (ReplayFast.packedGroup 6 0x47ce12381cea3e3470c2ca8ea79d4e01fa8f7c3d3076e165270cc5c51c3147b625f84990902048c29751eb898e021c2c650098b8a4022457c2cd115d257e255895ea3d304840a751e7807a479619f84ed0a1d3db601e8f6ca3c7123449f51e18246053a7b6c2b90ade16fc28785af09da3db28ecc12101ae052a8acc14b021a05ac077813090b721bc8af8aef2026216a7c2c5ed1f0a457a220c44123b245628efc0f102194776608875b191d476e2dc8298888324cc4ba84411311476622284431259475e161862092bf12b44af51d584d61d22452c2cd114913162628173052d1dc635f8770a3a702ec05e85baa3a3127c0a951cf8262052a8e6c49908f5233613682c31199472e74290b6a3930fa423e51c78bd63f5c88d51c58196052a8e1c49d0c2941ee83d8bf2a383019410d51bf82e246f622e810ca3770ae4032825d0435442e885893ea3730f9c1cd45098b961422440c439087e2202471c43f11c546de59c810ca36b06ac89e51b38b562a128d8c48911710b9e11d82e6a35f0b1c17751ad88b219f28d5c771216d11b6236875ca3533dbc31044558bb61152750c4591d41469e4a38489127946961938916a34711646b65147951e18aa815c48d1271380e73983029bf337e42834aaf89e240aa3b5c325228d1c3e2e2876a8a1306ac2b68e0307aa06ac2e5826d0d6a1ae438787570a122abc2f64b6b9bf22daa8cec1ab233938862b48e208e1310f438450f7a1ee38f238cc5d10e3146862c08f1b1c8726dc2ca465d8db21972717c54310bd2a862e58aa087f70fec1fa83f71c8538862f48e211c5d467e380874a880332ac200469b8bae1a6a5b2c5cf07b612b45b28622a33b175c7015191a0c64644260519b8356200a3a8c7511f8946667468e859d0a09b28cbc0df08a6104a43dc57710f546560d58df91c5d464e1218e7e97af1a942728bd6a32339fc1e19062a31f0eec260518d88a635b28c5c9f906bd46261238f3ea30f143402181b2a30b116c6b64e199c3217b2384c5c90e11460e04483d29ccb022c1218ca88e0b1ab455b446d8e0a11b255dc441157639928c0c45b226d45fe77c850ca2fb143c2868eb980863ae419f517b854e17ca8bcc013002e0faa8bbc1910a7945d604284c6a2e70eec1cd517189d614428b7c5c9150145b6251862ea21315bc6774e8fa2123a3a8b5c32522d315bc28a51678ad621c2735ce6b0bd945962b58884a2c7003c00b833ea01b40348b14b438b7e13ac5a151638ad6221a8b0c56b1111457e42685471055456e27781b2a2b325a4223892292e3172c13b496788ba259c4b889749237246c21a843d22b1246e48d843922b5246e4b3843f123545761ab853aa2b710dc4955159887624828abc5c50b96171c46e515587760ef48795153890e22e28a8c08b09813ad606a8eb50301381e189839a912315ac4484ab3894a2acc703514f8ad6223a8a6c49f01be114420c514187aa45028a5c56f0fd545262d584051cf1451e1ea8410a28b12b45f951438a7a14e41e083569ee342dc1638f70a28342e420b513f9c8e06ca89ece391fad44ee06f8418a273114c89bc2a90bf144b62b6912ca26b0164089513383561fea898c2390b2944be4a38487129d44b60d58e3ca257178c27985ba8a8316d42d58540a25325442438948a24f23c424388eea24b152440b512383561fe23c0c4870f0115060e48540a24338842f4511f892e0f842088adf062601041a050f18ade43c288ec5c52237171c4ad4e439c862daa88cc7cd091e253a88bc4510825445604d8f62a227252c24787c8a22323c424787a4a05f178c8174ff18ade3fc2747ce8f1269443e2b48938a107420c0f24b6d8ad22db47844e8f890e24da391c3271e223a3c39147f183561fc20a2c1450439443624489428e3f1c7c784508389de420a27dc4fb1c51442e244894895431d045505109891212344a0510783ae0872882c59d0b4214da881c429189932d665a8402a2031b7437450ff801e3fb230fc4ab0c3d1e76246879c8bab1754323508789d215dc8434e439c8609c287ec4ab1eed43ee0d2850ea1f332d438d4ceb87ae33aa58fc2a7163d43de27285d104da1ad4357870f0c8e0fbc5b550f59c72383a1fdc5ed0e9a1c743588b6b07f609c2879c5d90c5543c67f890ce88ab115473c50ef835609b27d5cfab0c0143b62b4888a9fe3005c0088ff0a1d7165411c90e9814e0992873c3bd0119222e2b5888aa1cb16ac23e506983ca08dc8344ff186420c4c7f850e38886034486a50e1a1ba1f0c86fc48f126d437624684910f8d436e1268594a1b3093410b50d78ad223ca86acf071c89434e2b4894aa1a315a43e450cf87620e6a866c5e10c5d432e221894aa1930c641dc839aa18f10f44b247518ea21dd2862c5690d59430e38f8506a183151c432453f8a7e17b285fc77309a529c636385c514e12abe2198aae95130afc5444f938b923e4a85ec16d05c92ace3838ab2a177029402c50b9819609ba85bc5d1058e188285ac4e90b8e1d0484f50b385863f5c858ce7d055d3a5e1378e971fad42be19083130a1906860d081930a1d41162ba9044a0f741ec3b850ad8eda09ba855ce850c4142a6192850ca14f05ac05f812aa14b38e42f7509f8e9a17aa84dc74d0bdd42662759096a0db41b41ff50978bb614da29fc53f0e9937d62ec89ec92e3))) (q (ReplayFast.packedGroup 6 0x3ec40928eb920921acc25784eb1f6215bc6778eb90666010c0d9819104061c9c09291430bc6170c8789229034a0f248ae85750b22118443788899c7217b2230c2ab05c222248a7888f11ee369c44c91d70586136c3b78d9b1b3e11843564889a012128c3f9c44d09bd12be42286b30406210c552874d0d8a12bc40c8aa50eae1b5c3a686c50d622222257c7f31aea21da171c63d05c612ba6bace971aea3ba2824c0df1de932260b7814a824b322487d8fb1024a47dc2b78cef034a412444891291c7943ee0928c890e4e15bc88d895d112243ec1f084170a1a1454071915aa2370494644895d112243ec8fb9048a1f744a488d8a749567121c55948cd86660f8c20b41258d6615bc0928cef034a2332824d1ed2411233643d88f7119a223a43dce391549049664486b30e4e049487d880111ee412443d50fb824a15bc552874d0d6237a628a8897834a09b2092c125108521ee8978de8824b322419d83330d661c9c2b791f710f60f842408125003213bc552874d0d6243ec136487b954a1d5c36b874d0d8a1ac48e2887b11130b0c177826d03de0aba43dc7f310f60b0c70c8897094e22228e2d12710ee15ac82f4de985862e826d5c93d091a253a6bac1172389345e6f48dc898ff35d463f8d169b4f35f46c581f1191d35de6cb8da70c3a36aa692d1e312a13476303807f1e020542644d22d190348dc2b7923098eb31d46bb8c8903e6349263acc7503de07d46404c7598ea07c468e4ee985860ac22f8c63d00fe3ba42f84ded873613b457c4de99bd218746f652378d66271a91ac54710d9472609291c8a00f18548038150a4673fc41cd4e578116395a916c56f1f623ae467751838102460a393d22d093a127c2b787271d723ec4918d1ef23f21652393d22d040615bc677849d093e1c9c917d1f923dd3c3e0438f0ea45b1acc24e89c7814e271a915d1f913a5485e2b7850e9caf021413246b3840615bc2df82b70d6612748e1815102a6485c72b90528d670adc101856f0b7e1acc24f8615245615bc24f9216a4433fc41d042e39dd60b8c0f8863aa42f16fc15b86150b5e486c90b85128d670adc101856f0b7e1acc9108615242e48ae12f8f1f05fd48a60c981e8a42f0adc0a88153242e1ca28c3c5b7032a461a910c20324420adc2b7825f04360bfc1208f7905460ba404091eea44f052c086816b0261270e04189c2a44b05b409852218d6615bc91080dd0366005c277833f0a19488e0ed8e82a4431264359820302962974098808103ba05ac8de4a5d8026297290fc5c5154a1d2c70a8fd30c414876021850c8d670adc101856f0b7e1acc30a85af0a26486e0a88153242e02e472b804100fe480e1898018a3cf128c7c651bf873e13b418985128d67080c8df856f19de47e424c850f0a2a47bc2768e6104b60cfc359858ca37f080c393c4990ade143c28a859509da398405383d3067e1ace0448041239d118e12f821e8407080c15b8f330ade16fc231849f0c2a16bc2fe91bf0a2600f4828807f0e4e17c424f82b705ee18f47748fe7242e1aca393cf790e4e01b28dfc2030b7e15bc15b8463093e18548f391bf24361c9c901521b840616fc2b782b7093e18542d785a70b620bdc79780df0ade105c1999143243316541e48d94a40700ec7bc806ca3cf080c2df856f056e118c24f86151e660e648df82f70d6600ec2b79217036601948f751bf8b7e15bc15b849f0c2a17f4828807e88c715bc23191e722d13f9e12f8fe7042d3ba67758ee888c7080c15b8f330ade16fc8df849d2386118c2d7850c88c7118c7e551bf84060adc799856f0b7e46fc0a486150732041c48d866aa37f080c15b8f332406019412f82ff13863de415191bf05d1485e00b80130bfa04c47808089242b422c03f520380762e2a8fec5b50a2525ee25684ab12f5226646688988c931924136510b81ae47f27b6d10b0d5a1d348e348978aee225a753c29902020a822cfc245039d080e101859f0ade485401d81b309de14326cac2490b19344e06b80c88e5b344c6178d9519c21cb46b7489f83b6227a566c5d11599237e15f88de8af30b0c17842038b3e3ec4799856f0b7e0ae49018f6d093a470c2d785fd0a260e7c1018ea70af2199a7b6c0650b3e15bc7b68514984f0d9461352158b3e45a2907c49907d204949079213a2e61202907c49908fa049400c496387b60f5c4b152038ade13b42cf850ca3d3048c23e47f3a4061fca7b6c20923dd1cf60a481148b3f00f4799856f0b7e3db4677920f093a3f2c15c8065035e082410884630b2a401419985850032023406d91e888c72c1401e856f026616fc03282030412084419f8e610b2a199c03f863b1e0218f418883931336118c7c382230cbe157c336859f074a1cf2466c1db1199483e7e58f6d0ade33bc03281af241e160c1e952118bc647d42dd520f87a6022c1d9853b1e820732457c2c3115d3afe1618ebea41b205415f8826a4170b341618804a4130f848e64ba785862e9a903cd8b1a5e07bc6be5203a4062002902c45d02293db67b68fcaa407151c3ff520189562cca43dc87b201147d613391f49d4f3a9c30a4fcb807a2e2a43dcfcb10f547fe0b98112a3fb0aac8fdc0ef021947e604180850b193db67b691f78762381a8f6c4bf07c247b28fac269003147c61da83d29edb3db41048065057215bc2df91f123dd) (q (ReplayFast.packedGroup 6 0x66a949d293081a102454252a1856e054294fcb9f03c905fe0ac817ea53b447c240529b8a3a191294cc37b1ff54a5e18683a5069d4a5600e804aa5273adc948c49b089a045426f810d08260a8c79bc1731e6d4a3e0949289801a4a22946c16f02514a2e7988734a51300541a051d5802e00548ea52878446095a942c035037206cc941c5730a194a060cc823f03990ee61dc831906bd49fe053879aa4fb146c7ae86a10de61532532ca65069e0024777527b862645ca0a6c571029949e624a84b308f949de12381d2a4eb032c74b4df9a4e6165c6fc52739c7217aa938c0d109224352937c0991ae60132573c4a515cd49b61239024a4d7160429b52698086450c933c1c9036540e60659038a4cb16d423e8481064245ca921c5fd2485498e1698300835306a41365053856a414a930c0432405497e21c925da3c62a9292dc46719e94966291851b1b6140ee112903aa4af0c24017863ea4ab007c0568135012e047c6db804aa4a70294928c175119d493e11f808ca49b0dec4c7524b815a055c08f524986e2273a923c4cf02ba10c2922c0bf1ff919ce00f86729a130e340528cf989b647c267bc0a1076201ac00883a0997f33dc65f842919f133066848d0708523302819c4972065490e24c87ea995732ac38d4e4f8ae2393a8b6c2bd22d93bce04b811d003e3bca920cdbd1b5a14746aa523f81560f7c217523d875a06248d94a85893e2a1291dc39b090548e608d9010a46f43b453a5117893e037c88b523187ae10b20bfc09702fe3e84025522788a2355290dc49f1cdd482619a8f7e8ee342dc3b88e66a3db10a46ab51e78d62191c3568485228147962b8825f0b29478e3a686fb1cc547762f189670b6e0a827dfcfbf0a25475e2b791d1866a3bea8e4cb9f03d5471e29991f2a32f127c8cb51c58bf62c3286fc49121bd3c262b48f08804f0254013405d81260172757c499239124362b9890c962b125c58a4bbf8bba0a9c75741df8bfa2efc0ef8e5f00fd1cfe11a873e9d17055c74551b38a461d0c7aa51a1806a3a428adc4d30ee6188a8acc4f106ad162e2ef858b0c5944ee0eb8214a25f4684341512981a209ba88dc041067d442e22690389517161c54550fb896e27b2844c2d905ae023226ac17b091e1352613c065211130866f38c21184e30ba55dc48d157542ae15f82eea13716ac2d680c8a0930274036502f89da0ccc286500d926610dc4ba4fd9a40612027c2d1e50a293ae62bb88e68eb707cc3ad4e998b6e16a414d4db79e4a194a6d5c5310b75369e15b8a2e9a3b1d348069164990305d417249678bc614f24aec3e107ca04c2220c2bf0c91080e1cf807e824b110409282b90406037c8e8490d89de06bc28746cf9fe61acc29c41a1834207aa359c58503d5110622084eb0ade2be47d8812519de06c419f8311159239840d782b90d66080c2df890d1f0a35d410d866f1b6e3474367490d888213ac2b78fb1024a33bc0d8833f06222b2473081af05721acc10185bf0c0a12746d3866f0d9e3eec7ed902f051e23de22e81128d9f0aac2f1902f04fa14f2220c1250572080c2b785bf0882086c10f81930d9e3e1475c489984d204c2367c2030ade049415c8441043e086c0c9849d1b4d110609282b9040615bc2df8899088232047c2866f024a0ae42b78e988883093422086b3093212744ae88f712f60b0c17786cf1c2a3f6244cc441024a0ae42b785bf11322ec433781af1cc206c49018063238636ac19f8311064a25744a789170b222aec4b348998ade049410182b91131237e46f890c9fb3188c2e689589d3316fc22e891b1fb1110609282b9040615bc2df84411d323e168e18a2f02a2401c2fe80d7244a02247b6c39d00fd3a6610181250572110474c81af0ade16fc22e891b1d72086c3378fd89d73407c6d34441824a0ae40f682030ade04cc24e844108ba246c74c81af1b4e19bc8ee4e998ade226610e821f1132143a42dc4ef242d11062b7844110b6049410182b9088232040d781b10d6612742b7845d1b4e19bc88580189b4f086c6bac9c303d532062b7821d043e144c44cc25909de07aa42dc4ed0a191c9e06b857c8883127424c81250572080c2b783250e4e110464080171102069471a885b21351c9e19286b30556127424c8485024a0ae4101856f0b8a226400b8881246219bc22e84bf12362a943a686fb22b2032c7c284030e4d226609282b904062262640c2b9113315bc19f800f0362220610e821f04b207aa393c95f1bfd154e06f844d09be052c0638412824b154c7d88881066615bc677804309d6049439381b3032210cc8d99142910348b42a94775858642ac13645539086320409284330e4e080c2b785bf0aa6369c878877507c22b7c0a084808eeb04942a982030e4e10cc640913b08663adc06f903907ca489a2a9c5530b7e15bc64081250e4e080c87887750bfa470c4408d75238e1d3435886c503b6226413681a50a2616d474c8480913322640a58e99822e0aca44cc04102820cfc18a84808eeb22447b6915f088a24622a9cc81113241242b786b30e4e04942198c8110320f2426f82c309463a643ba86d705de09342ca85530b1907e60ed81f89b4f470c90d85b116452266640812508661c9c35988e3113235d621c915e91c710e447148998586479c26f44af81be2b7a230c059021904962b784af19de) (ReplayFast.packedGroup 6 0x13a039c27300f201cc0b289e9172e0a04590505b8b7a416a986c4330686011c130825925c20234076810ca5c316f42e083c70792246a967c5bd21964b8421c8860a19716f42e08435087a213a863cb7d14ae148620f8b74868709841a1825f04b214825dec41f083629ba5d1c103019118fe53192cf1765152e1e0835e8a43003402c85bf002616842ce85c10b220e0c29083c7071a14dc04681cf02aa03b42a58a5f1746107c5d4454b8b7e4104054854b148e2bec20f8af28a9716842ce8537005e152c9728a7317722ca413980eb060e0624725863e8a97140c2a58b2d965a146c28e8bbc965b2cb428c8b188a9716fc432434384be00342df90410152005400985c104b2268492b827301de26542c886cd139a27444ce815901d61a042b086dd06860f2c1a289b90a06152c0e789a50a363d722a5c9cd0b7e16842ce85c10a2e14dc2a58381138a2eee86590c68687003436689cd0b7e41044d080150b820d0c5dd89b8a4af16f415589b09ff716742d280f10541300e96a882a8d9b097c92b86cd18060d842d0859d0b4a18342b885910a6e3fec5d68ba306d20db45d489b902123ccc07f8f9705393fee1b0891e9f2f2f145d8821c980716f415592e516ea2dcc1b68eb713611b3692b83610b4216742de825904be164436682ab16e64b74718800f18051b3692b83610b221b340ff931516762ebc33c855d17491b3698d925706c21b347fd89b88d9b09cc92b83611ff619e44fd8ba50d9a096445383b324ae0d8413089e502da4c7c7cb93210d322a52366d31d06ea09642c8925706c209843668ffb175d1b362ce862d0122229c0aa85bf0b820ea499186710d9a0cf443a8ba9171a136c5d5873f0c3a4c32991c2351ff62e3298ed25706c216fc2e0833d1759495e12f81ed2646011c1b8836706e62f4c5dc92e504e64cac0808107263a28dc56b80ab023a29147258a0503fe08245a58b012192062c92b8bc6a6574c8c994c37317094c9e1d78736a64b03c4453532386c216842ce85a50c1a097c2b89323139a4b942c892e31e664c6c29b821d17722f141b18bd3021203fc14e53238b7a097c1b2932305562dd498d89b0a6470dbc1b283610b4216742d2860d0ae24c8c4de8bb30b2204249718f3301fe14dc14e8bc504394c8e1b08259263616441d9932306ae005c0f58c9ea64727440ff89a9219215744e052e58b7a4b9264fc0170022327a990c0891ff14c7e2df85c1067a297a7cbce4b0cae0d840f68f97263e082498a8af10042012404b8ac49f2f19ec7be8f96a63f16fc2e0833d13f54c764ca837314e54c6e1b082610c314c66008887ca62f04245c25315807a4b7248fc5bf0b820cf23dec91f01a21ef2989c16f08e604b2988d18703694c3e05091f0a61b21a42a28836a6171234247877ea613031409453078a062472465c8cb057e23f2982c7f110414c0e1da9183098d4c0605192ab806e0162935c491127539f61bd850c994b16d42d5926a87ff0f5c21c83fe979b383c73e8e0a962f2f346524449866a2c5c2244ced893a4bd2651c5c51d6131966768e8c9807073429c4bf78b5a16dc29b4551803a154495586f30cb52f860488be097db04ec6324beb97ee328a5f4cbeb18062fa40f78bec980707c40f98c02a5ff0ae410d52fd8ade165281ec5ad20794bee61c85031889302e24a8480980304dc0c04beb97d630040fa8c0aa5f3005c00a826a8f4f23e424787a6a243448478452f7891e12343e952f58bf6185283fc573067641fa979c21d013e01aa8d4c2c3235215e2978c0cd04dd4bbe0688778a5db421429c52eb831209b20e1c18903854ba62de85c112354b9e2e59272a5cb0aac5c25133a2662172971c5bf006a06e40c981b50c1a1824799866f04354b862e08848a58b15b49624fc99efa3f22728c60b0b46394459c83b909011c7e2b4871ea5bf15745654759806e1d6296ec5bf0b821d6296dc08d02de4ac296cc5bd0b82232446d84430796234a96bc0d10f054b56068877aa5a70e0c79952d18b0a1652851d0a307294b3e20f841d17694b362f182a08567076c15952cb8ade4ae42ca52c9a4ee410c2ca50d9857e382c17781d721b14b1e032821e9407139471444758b820ae4501431f863e11d41d052c5835637e27c8c11b1f214b0e12282811e7d4b062b9850ea57f15bc89745f18c0e180c10b85f094a3064452852bd85aa0c0295dc5c10bfa125c30a52b9a1e626dc73f4e6d8b92129473652b7889a106275ac0ab02b23ad295ac60f0c26086a824c0312091485690a831300fd4abe02084109cef0f5c73b4ce9859a0aba62dd2af19d2316a959c49f082d4ac6306860b029d4abe09e8c5a98b304f409a8c58a55b366428e8d4ca3b708c40e2490b8b56476a456c90b059a22b282bc3ad20ad0cae011830906564aae048804ca553090c0f54f6f87660d72361ce0b057e1b0a77bd0890c5d33b67b78ef6997b12443564c6b8a3a148c65e49db98d629ec09e89da98d704ec09a89de98bf317c09d813518d5317e62f813d19d9328e6518c469937326c61d4cb180220162652cc4b194a04dc6584ca7994204dc6564ca3995e04dc6514c9b993604dc6534c67988a30ec62383ad03120c1c1b191b298b7319c09a8c5a99d304ec67452a790ce06ac40052a5806a44fa355c0210095060e0c186910d554a8e0e981cf050e)))) (q (q (ReplayFast.packedGroup 6 0x3ca434a842b13d2070c1198517031227c40d68b4b0a3a140c5a78b3f16760f04261442b8b82292c08e869914322a0c09f874480f30b2c12f85bd055602cc14082730c4a07fc1628021156a2ac44f88f290ca201e2059c25f0b7a0b2c1558273058a00843de8101020e02cc5608a111486059405593148167264c16587bd020202cc52d822d02b6025c162818b0c4a00840f686cd14e61aac32986850d2a0e8c15681ad152628fc281816f14be29bc1a183a714cd02ce04b82c51326062c12f85bd05960aac3de810704e600840f6815913b6289434b822d141a1b3451b86ab0ca2194c39b8a490d2a0e8c07581ad152602cc13784fd02de1abc519842b0c8d276e04b82c504be16f416582ab04e6008498e811c9327097c2de82cb05561ef4080810704e618940ff82c50042293c50e8ab5263e04723dec25f0b7a0b2c15582730c4a07fc1628021008e01cc2e089db13be04343a2813f0f7a189402385bd04be0b2c16281ff0556276c4ef810d0b8201cc3a2813f13ee025c4c949f795820ab453d49938c4a011c2de825f05960b140ff82ab13b6277c08685c100e61d1409f82730042264c52d87471521264e3128047021a17040398745027e264c1568a9e9327056c3128047021a1704039874502660b1401090cb1325277e13980f9050a284450e8a251432025c11689e893b7097c2de82cb055609cc31281ff058a011c065810d23be0a1454992e1159e2d145908097045627a234bc2730d321a042b082ad144a0a044f88a188cef19dc34b42cb957a025c162862503fe2cd40c5802104c209340f680490ca61a540d689df0266276c065813f151a0ab40ab82cb05de395436849db808e04544ed85bf0b820e1c19e49df94aa276e5b9850317091ef65438a4f156a025c3a346258d9a0b1403985c104b2097c0f687bd0c4a03940208be10b7e16f42e089fb140a140c5e1884b10ce1e141e5849121c62172312c0210c1618340998151202e277c2c880970096195c348862513ee056c0c089f30996041c9678a008c4b05b431289fe8f7b1b3403981ed0f7a27542c88091202e4a5451d8651142204cc09b8a0d170628940ad82350cca29841d78a2d1ffa28ca3dec6cd0c1a011c30585bd04be07b450382ab02a61ef407891df0e86182c30681530f7a09cc2c886cd058a00840d280470b4216741308571070e0e040228b790a6e012c7cb86511ff629240b689db154e2cb43c347bd8b221b342b8860d058a069410e85a10b3a098412c88a70a6e3e5c3de83c721411ef62d0859d0a6e17041a587bd17be2ee42918b28940f27cc80b813d15791d1601c80e48e8717046014343807a16fc2e08342858b096412f82c5012e02445568ff713bd19a602183448c670104072434386260d12195c51d15b90b1612c825f0b220b145568ad91fee07f464f8ab5219e4b7a162c2c50d9a16442d0859d04b2097c2b881ed065614e429b83b315260d0c1c0863315e23fdc0c88a4113f600fc80b813d145118ce0aa80230c6607fc1048ae1160608bc8648af718c2012a319c0470c6606447ed8a41007e477a319c60d03da2bec10e89e32502405c09b8a7f01e21894523841d15f90d0e1d985bf06ae005c00881b903d62c0c57090c906850cae12c832b1762073c5e2801715c2164458190cf0687157457b432b858a1b342c8825904be0d0c7fb81fd193e0cac1ad834b175a4b945ef8b2916962ee41398307075a3e9c291874286972cb4419432b8b221b34162834303fa097c12c8ff7193e07b41e3839b152605541958bad17be28145e38b2900460ea41a5432b8b7a18cc5d78a0717960cac4208543108518ce420851b13ce2c1c58e9295045e31821a1cb0116062b7428d8840858b1b342c885bf0b4216742e08259067a0dec29b82c5039e42545818af315ba08cc82b42c58b7e170400782c4837708cc84e40738b7e16f4130825f001a41041a18073016e02e40dd82ab01ae09cc3198a4714fe2ab434c80971c96195c366929500d6278a319c5bf0b8219a41a1802104be16f40dd82ab04e601cc06b80b9016e00341308b790e8a18ca5bcc097012201ac4ef474584be16f40dd82ab04e601cc05c80b706861d145bc8f0587964b3a5bcc5bf17862de23a2c25f0b7a06ec155827300e6041c05c80b706862a7c3668a6b0e8a1aaa5bcc3710d5619445248aa794e61a645534a779056110c4174633952a1d1c52f41bb80e602dc1a181bb1526011c9868112837701cc05b8a5701722a342df904115d20d0c009860b0b4609640dd8175170211f455e809714ee2dcc98d86330ca206245248b0f0d3209cc7f64a778b7e17043344633868601cc05b85bf20822ba455e809714ae0084054931b0ca218cc214830916ea397c5bc468982be1a243488f048377295c2ce85a505362dbc0e68b0f031206ea039c343008e16fc82080a90b7a097c039815501da042c155827314ee28545238aad003e03ac98fc097263b392c32b86cd009529de12c801300e616942d180ed019205b42ce825f0b7a0d0c023810b05560a840e7851704e605bc05480210b221b3453b8651009d29de0aa8a490de203ac53b8a5b0e7e29ba039c073261a2a4a98dc6cd0d554c362de85c1078e0f2422e4073a61a0d0c02385bf208202a412f8afb0042416c13980ef022229ac039931581d6392c32b80798d9a) (q (ReplayFast.packedGroup 6 0x1f24f3c3b70c52136c263407d93ae275403e8c43051a0a4c40f8c47075a279c1248c50903f27e47154817822a0a0c621807d986e03c4625807d0106029c0528c3f022a0bb415182a7104a10f421f881f1c3a205a03ec0f104e601dc1d18c4b13ae275433d8be3022a0a14144827f187601f4623918b13f2145c43e837b188a313c7de86511e52476a03ec07700fa0e8c1b583ad18a202341218c3d031a06fc772805094270c647154a1198820a1461d4a0d8e922d22503cc41050a30ca502c51d189d280607a8c3293f706640c88215001e49fa0cec19118720674007879a93ef30f461c8c3f042a07bc3fe419d833a066461e81a5010a028c61f821503de27dc1bf8c4f0a224bec3fe49f7802e0d5a4f9c38506ae021402c49e99336440a4f3c3ab24a631324e0c9c1069d277e0ad8c3693b70a1462049d18a32311497d836516822706880854c933343fc02c48df85023102457c679188d22ae34c8c3480130294004836103b9002646e8c4f04660eb429180090e6615fc35480a5049a299412b81550592310c45788ab189a46cc1da830d16aa237c62440098a460eb47ab8fa5069e00247aa4993989626360848c4091bf30fc61e822b031a148c0e08fa50d52313c46f893198861cd461b48df875a237c6268c371153026c0ae88a891bf0ec446f8c3702ae30d423c839c921302944cd48df8a3a0eb43de88dd813630da457c3af115222b60ae8c369157061c0c68f45187922a628d87bd844a3bbc76e8187031a07b40f18c3c8377146c0dd474382d20584626847918691b360288be28d57284c619469798821a5607e810117c60dac625467b81fa310231fcac30561060e176815b030518d615c806502a518962098a851635186e0468521876a27b227ecc5b193910ae1618850869722b415f88dc8687236415f890885970b0c16688aa843b0b0c45641c38a6649da0bec8af11bd02ce16688a880f301e40f981ef18ad01e662981f1198d01ce24c91e880bb01e402e899d00ba16f412f807305562af2039c05d0b3a1694059810901fa2b3c52184fd083e10741508ac715a605d403940b380ba2af2039c3bf1525017603c826104be01cc139925700ba00cc07b8059020a416c2de82ab14ae0e0c290405d84be01e4039827324ae16f4155860b0c1a07b451180b302a627cc02e86611eae164475b86cd25ca2e245b9874307062dd408ec307168102ce12f807304e601e492b8f3307964b3c1c6905a80e701cc05980790b42167412c825f0b2204740be853703a603fc14289b082fb186c9929256823b1b342c88073016601e42df859d0b4a098412c825f03da04741d9838102fa18b410e81c324fe4b7492b89cd13a226844da89b90536140c0838931132218743a192db139108760ee8ff7069626544c6803f148a26420bec07904be05f40e1c381263105f693f9257050226c208ec59100e602cc03c85a10b3a1694306826104b215c429b8bb11f2e073c0e9800f030e047414d89b702fa0f2c02c8995137a10a44e4411d8212041c4ca89bd1342264401580ab023a19ec31b8307061a26e41a189c082fb0a047f7838d136101ce05985a10b3a169412c81c3043a1644039810f006649fc29b81d3053626dc52b8b7508522e02039c5910b42167412c817d00e64ba41e38383152614dc07881d280e7164403985a104b2097c82d80f11526229c1e38295167908761658112838702cc03c80730b7e16f412f82ab050a0a040e1810d136a294410e85c103fe1d144d4813f055a266210ec60d0ae23fcc10e41c3816616842ce860d0ae2070c2c8842b1f2e186c29b442b820610ac51841c3820616f412f80b305560a140f684fd14d6070c055811d03fe082433d8b4515f6062c0158637060a16448678bd50aba2f0227ec5a10b3a18342b885910c3614dc7cb842b9e0a3cca162c3c105890d2e2df8634858b471c2999054816701e40f680b3134a0b145908b0f020603f450c8a4b148a107c4f392d316310b160848b0e816701e405982c5059604044d842cb84be01e492b80f115264b844e242c5816603fc0be80fd053f4b3c5be417d8c16137c1e48173152502ce0f680b3053e05f4162810914ae2914082810914450b1608489f282fb0a7c059825f03da05f42ce85a520b6070c081829c82fb1b3414f85910b3a05f42d2825904be0b141509253177a18fa162c59d0b4214f4972834b165a4b6214fc17d016601e42ce85a504be07b492b8995137a263414e8a451322041c20f89c482fb02cc03c859d0b4a16f412f81ed02fa0aac150829f132a26345228991020e27144db841d13910a7e2ce85a104c216441d983830a7201640088358838728045358a45146105f603c859d0b4a098412f81ed053a495c4f98a57148a288c019879a816701e42ce85a504be02cc0be829d25a6495a0bec5a503fe01e42ce85bd04b2097c15582a1114e05b4969899513520a7c4cc40b38b22168436685a5041207fc0d1807904be02cc79981c3071a431a059c0b30b3a168429e85bd134226544e889bd139a06240ac83ad0a460d2c93e882310d63bbc1e5817d1c5d070e039860b0b4218342d1826100623ccc0818eb700320f1c1918a9300d647841ce40b3845608cc5a7407980f2025c165825f0b7a0aac0598283050209cc31281ff058a008403981ed0d9a1aac32886531492) (ReplayFast.packedGroup 6 0x313429181631e71215e29a80bf018628b41da83b1090630d41d88c49076a313423383b318a214ec61d83b3188e148c42b4a2d80ee023c7db49fd8a36313a4eec3ad075228fa4edc0bf186a004c0f58993855a30f229ac9db132514b629685350b75264e00981cc859f264c1108013039a264c4ee8c51046a0b3a4eec3b713b927a62148c3293bb264c110801300ee02340f58c3d045a310c0e78a67147527462958daa932730ec1158c3d04423d1a299c2330a663142484c159186d15061338541225502d630b8c3702b209cc61f807718820a046218ab501691e6e1e08077047a288a3a3c23d1f6d1bce04b804a8d43264c05283b50a62311c61b8077189e0da404686a1187e026c3798909048e090c6218c3b187a0bb428e8f511f4a1aa494346f3989e02946238c511d6e07744e846a1876a029403b808d188e421411e8c3b18d614ec4194531920a029465841f780ee08841148a23187d01de2988c3f00ee2f8c0fb8c3b01021a843798c4b13ba30cc3cd841f188e0e0c51687468f37313c03b8be303ee30ec040851d13d2311c008879a93bb01dc33d8be28de701dc58146a180ee2f8c4c986a113ba313c03b8be303ee30ec0408eb700b21bcc00889e88de701dc5f18531187e277433786f3189e311497d836f0a99277603b8be3071a0e0c6258c4708362772298cc4f00ee2f8c61b81f718760554112809b0a620d841c683831896311c28e8a6507562776626817313b927a628b851d1c5a311a298cc4f00ee2f8c0408eb700b2077462292fb002245a441883651c56311a03bcc4f00ee0c7e04b8c3680ef01dc0fb8c3b02aa14c4623851d06da2994118831f188514c64f48c4903ee30ec2988c4d00ee05540448b3b18a227f46258b3d1f7a29646224b3d83ee30ec0aa86510a662e3a4fec1f7187614c4626837500a23e7c5c38c4302e2107461949e983ee30ec03b81550cf20d841bd8c45004606ec628906b0a67089459e4077811201dc2988c4d07560e9c6238c4906320e6a298c1f7187605540b9817518663cb4621431f82e205d48818c32850f08a412b41f7850e07dc5f189db0a6107de18f8287186e025c0b98c4d02e2310c0aa8087009219647cf8f310a6607349408191187a30e40fb8817187e0ebc3a3c59118a114ce4ed8286863f0a1c04389d713aa00840118c39188a06440e781cd0bc60a3c0798a0c859f237c6214287859e263414342cf986e30cc086853318a20b3c4f4831e8a672f8c04b8155115614cc3a380010042190461c8229045e30fc80f8c3c8e8f055404b85330e8e3cd461a823502da310a1c2c08901020e1480c8058850f14c44eb89d5021e09f4143881f189630cc20f8c468a63021c0e69281033a311c4fe8c331882042429849fd987a05c40b58c4313e70ab461a42cfa38e311c4f98c4f010e07340788c33085231340ba8c37131a0b3a4f9c087238e311c0e68c4b01e2277620f8c3291570eb41d48c4718921cfe1c086788a6709cc0408087039a4a040e98191187a30e4117853313e627745f1453384e6021c0e68c41063e06740848c470a63107c625431f989e0b3e39f82cf18a22f8c04b8c4302aa022404389d713aa22ac1398fdb1872008493b81cd2502012428b85310a6630f47cf819b188e205c52683ab18920c7c62648ab859e31445f18097115630e40108747186a05bc6268429083a311c625853307022dea455c2cf18a22f8c04b8b45188e0db42148051189a19440b7879f949222aa39fcbe3012e310c0aa8087187e089c176873704e61e7c785473797c6310c1768227012e3b1461c907103da07bc7128c3c859f2f8c04b8c4302aa021c59f89fd186a05bc626861d059e30fc05a873504e61aa47628f9f206e30e2167cbe3012e27f461a816f167e31341d7873704e63f6c1674737988631341d7809702aa3c2c372873f0a2e2ec4167c737187102d604b82ed016a0b3a5a2c0870a662e6259ec591187d27f659f815517c62cf46238519075a27f259ec0e7022e05dc59f808917c6275c4ea8b3d002e064461c835f0a6a1cdc0cd83a9063e312259ec0b1167e021c5f18b450752312459e831902aa02240438be31d8a09cc5db8c4506f60d5a5a2c0b102aa021c51e4b3f810e2f8c03a822f046a08a461e8c43187e06640b8816d186630d480f8b3d987200847a18746967708cc28d8b359dde2c7633280031e0527ee5aa8c3d0aba432462449f382ea30dc9938c4c93bb06640c8824509e6005c0078059163a311c4f9835306fe313c4f2851125f6043c4fd89dd13ed2c760e4824516392ca61e39084963b004c5618c33163a10a40ba8c4c963b30cc58cc429160f233c6264b03931a2f8a4f4c199187a064461c8b030a66299c4f48c469607005c2a58afd988e10a420f8c4d1896279e0ba89e695b3088c0538c3e958705c407a4ab5844e08d461f8c51014e0edc8424aa7a50230f2546c28f0b761d240618e0d07d52746622830713a12a1e1c18cb11c592a0e61c92fb24f90d661b0837306b20c446224a7b82b2056c61982911885299e53380a517c5299e2998c47189e023c010836d009a19640538f31187e294611181ef04a529162658184947f31241dc8c46940310a45004a3b98823cbc61c4a2d9eba077461c4a238146023250ec15b044e199240bc22d1eb501f603e881714330404620407d81fe))) (q (ReplayFast.packedGroup 6 0x30dc1218249187a310c0e28f5083ef00246288077048e02947db418d814a0024628879b187e0f0461b8077011a08841238243049230ec61e8c43031a067428b81c1038b3e9435487348013313c00485170a32311c0cec0a5150d00260ce8eb7131a312c117800918ce30e2004c19d188e0eb46278eb7188a0d94183834f0dd215840fb822f187608cc0e280a500ee002461f867b186609d4621823b078e0232117c29503ee067462383ad189e3adc6228365060e0d3c37580a5186e01dc5e28c3d045e0c6453d867111ba2ca461f4319978a30f4821903f187e085461c81ef0ffd0a560ce8c47075a313c75b8c4506ca0c1c1a78f570aea30dc05480770a760c6401a8191003213c429b82950bc630cc7ed92811d8e056461f8c3d1886237440b43198aea067429d81f71d6e029403b917106320f1c927453184523d6a18ccc4f1d6e4bec0fb80a500ee2ca44fb41f7833a311c4c68c4b0d42106c626419d876601dc18c8c3b033a30fc0519084833b0c6461d819d03ee14c462641f783ee30dc2a689d9188515361d7861d0e6a15fc37886a6863307dc61b8531189a05742a68c430d0230fc46e83190e691a0603b80a3214230f42ae8a13189115361d78c4f186e01dc4548c3f0476288a298c3830a610c6605486a90d4e3e9453081c11eba31240c38c39063200d400c43a180ee0b3e0539084846f23747cf805082cb30cc0b286aa838f0db45a0415f82ba2e3a061c0a70e8d02d603b80b5047a278205acc3717c630fc061807702be30ec0e38237016a29b41d18077098d08de5f180c30e6d071e61b8be3074601dc0618629098e01dc536415f818601dc7d98c4314da18a41d184c68187091c1248c3b1f66310a054c015038e311c0af8c3501520e8c1d583a507423132054c857189a071c62380c3186601dc20f8c4b015223742a68c3f0116136c11e8237098231444678c3c8153030c6198909018630cc3b382730152310c0e38c47083e312c1678f5b1f3e24c43408c3b02be30d416780131e723bbc61e818903c62cdc61c901f03da0bac76f8c3e92630d340288b028153030c619868118760b3c05482750c811d9e061876718650e861d08c488d03215c6268681047e30f41238c51059e08e461f88dd018630cc1228c4302ca233c332868b011601dc61b82ed02ca291426048cf82be30d423c87bd8aba3122372c3bb074311e41d0468190ae31342a680c318660b3c0548013186e056451e454d80ee023c467415f8a9a057c6288077047a3e540af83b718a115360618c330d0230ec3728275188609cc2a6815f18a201dc3de8c4d10af071c62380c313d11ef631482e88dcb30fc3728c4302be31440618c33038e2bf2372c54d11ba1a0461d87bd018630cc03b83a3011a02945f18fb3186d15360af8c510492090c498415f8d0230ec0618c3302be071c62382cf0a460eb4372854d187e237442b82751326310a2a6c54d0dc924c661e82ad18851b964ee81c7188e0eb43408c3b018630cc0af82cf1fa215843728c3f12623d5458e8be28dcb030c61986811876215c62082751886071c62383ad02be0b3c7e886e513e2148c03b8fc690af071c42b8c4693e3071c62383ad018630cc0af82cf015209cc32089dd838e311c0618c3300ee023c58c49db876a136c260468180261a044ecc24511be073242bc3ad0f7b030c619815f0ecf02a416786408d03310c1568ff31879071e0618c331212215c61d80c31866071c13a8c43059e1a0428b8767132609cc03b8c410f7a276461f47bd91ba1d9c3408517018630cc0e382750f7a310a4c9c23b048230fc61e88dd1e71215e3b381c704e6030c61980131fda4a040e68c3f187a091446e8c4302ca2e7415f8f31250d1d9e3b38be3002a38aa3b3c0150746030c1ab804707020432340c0150ecd071e1d9801506ae0d843408e4b0cae0e0c5f181c7187e2374028469586f6313c7de8c448d03030c6198909018630cc05480ea838f030c61980a90a5208f411c823b046e314461d8c43187a313c28d81c70ac21a04507452980ee229a061c529018631441218c3d0492310c05f89f2863f0c7c5f140c3817e30d429480c3187e153611d8c43046e264a061c5290116030c060801513ae27542a68c3b0d2a311c296835e8d2b153461d88dd0cf62f8c1d68c4110ae0b3c009828503a2145c34a8f588a9b215c29482cf0a9a31341d789fd186e23747e88f311e7230f41208735188524c646e85231ec6002461c41bb8376313a2a6c8dd059e0054006801312620eb41d489dd188e312428b887d249a284c1b08c4517c6313c51a8a830cb23cc436e825316ee1532498c8dd10ae14a41678fd11e621584498808b0106090461e818d1eaa14d46234857817e28ec61a453580ee27ea294c529188e01dc42b808d002a0f3c43e45298a52314403b8857011a023c29a8c3b017e30d41678523075a28b2294c9f110ae276c62180c3018200544eb89d51b2a145c2948c47147e0e6c6244a3f80ee215c046808f0a6a30ec05f8c35059e0e94516ca2d1477055c61b4a2d8d2e29924f8c07710ae023404789db188614d461d80bf186a0b3c00a80130c5231340b1839b18920e9c5c78fd10d4e15840f58c3d13e209cc16f82eb1ce6095c61f485790ae3d1c61e83a3010a276c6218535187602fc61a82cf07660e4c1da8c4718a2) (q (ReplayFast.packedGroup 6 0x39323f9c49b0fe5060e04d818283ef0ad40fb48a98b72099c0948fd890af3adc086481791fa03443d947bd941611fa3cfc4f303d51e6e060826a80f34aa410a405b80b601e462a478f94ba33c23b4d2f913f11d9e14d829d048a066a3afc2e11b391d1e6a282ad1a991d0e12281d48e73172c7f547378d5a3dd482f86d1099e0bc2399c1ab1c691bc6161905f154a1c3c3ab84cd0dae15e2375c0ef05411ba603d85388d9b05cc26346c985863f12355c95d02951aa673980488d4306d40dc85712059060e0c187348d2f05640c046958b6e09a41338ef91efd1a06094812f02de11ea320c641107d016e02d8079198a07d4668467b80b607c463f467393f20d5a338c245137d19160fa81f11a31190664988388aff124483945618ed218ba2a6c171048a0b7a29ac2bf059a23aa299c371248e3e843794531815a19ca294c3a716c10f060a88039029d0e8e2b186c9055d030e15a80c2874302e4095435980721d7a1a7c9f906b50c864bd8988863f12d40394319888629f2164c5711db10a560ba8682850f0c841cf42538ad22f5a11fc45b0bba17d211bc2b9029d08ce12390e6804300846458c7703de320a117c61105f508ae2558978843305bc8c741f784be0bea0f1d0fb14d1071e1158f38838b12440688cb483830cd420a85b51efd06fe6b7827519c106ee24f8413070e4aca0c6c2b9018715c495d40b59672052a054c175098d01ee2db85a9053101de04d853080930adc17f4021804235e40f98d26804307d40f88d1e801305b40a54003971600448674001800609cc0108c3b0002012456c8aa68007008461d807b186600245f180010092023c0548077018630fc1118227000630f46218c47189e06641b68051016a1e7c32840b59706078c09884990c6900862998000800700041138c43044630f41148c51044a30ec46f8e1e800300040018c4900420712001c07b186600241d483a70005008603d8c3300120eb41d58003816a3142000c07b186624240018c3b00f630cc024808f00122f8c79a80010042190461c82730319000e03d8c3312120124047808500122f8c3328f5b1e6a19447d2800300a207041b0834d0a2e0d74623418d8322012404181cc82cb09d40df407d8322283203dc0a900ee03d4508807b188e28140618c3f044a00245f1807b188e02a403b80f500fa012404786970c89030e053804880f72864054807701ea01f41398049011e021400489d713aa029c61b8115187e0a14141828904fe30ec621918b044a056c28b8eac8093012403d8c470186063461d822500122f8c46e807707660594627808d048630f40dd8f5b1e723e7c28b8a351c6231120ddc16500f6311c1d98077011a09240e3416582ca3124628807b188e0ecc03b81bb038e2d542ae8c3c837707dc03d8c470376145c7b741f78092030c0c68c3b044a00245f188dd1669071e4ef8c428377314403d8c4707660124061818d187608940048be311ba01dc1b082370376313c35487330a3627ec143857f0592310a0b2c18d00f6311c0618c5102ca310c0248c3b00122f8c46e81c706c206ec3a18e5e838f01ec457416580f6311c1d98534809301ec62380c3031a30ec112800917c6237403b83a3038e05946218b55187a07dc10c8c511c62311401180490ca2313c794851b1ea1086603b807b188e07dc62883a918920e8c061818d1876089446e800917c6071c0b28c4316aa30f428b8f510cf23ca4328869483ef07dc62680c3031a30ec11288dd00122f8c0e381651336310a0fbc0c3031a30ec11288dd00122f8c0e38165188601dc1d783a718a231241248f1c838f02a403b821880f702a403b81f700f6071c10cc07d01e907de0c68c3b140a00245f180c3044a23740fb8c4e838f030c0c68c3b044a00245f188dd038e314429183ad1669071e61980c3031a30ec0048be3189e14741b6903b0e7202d605a8c4c838b4324623418d831a08fc61e824718a2030c46e800917c6313c0e28c3914a215743548c491f3e47dc51a8c44838b030c0c68c4f00122f8c11f8c3d044223740548191038a49846228a350cb23cc40ed8252838b063411f8c3d048e1ef4628418d80ee3c7462481c5031a311a0e2c0770f1d063603b8b07189e030c0048be300ee02341db8c510a3208a44568ecc818730fc62780a900ee030c0c68c3b07420ecc623851918a20f0c14a418d818601dc28d851d18a2311c11e82188187030c628800917c601dc0e2818d187614ec11790a1011a30f418f823b1ea2310c7d28f290ca201440048be306e60dd46228c4b209622ac5c38c4c831b07140618c5100122f8c03b90850466311c1b683b1076a3124626830d038e1bac32d818d1fb630e4010804e831b00245f1830d038e1bac32d836d0bc606340274233847214a20e2c077046630ec1d08239176230e40e28319114e311a0cdc19b039d0c660048be3004202a403b8a4d18920eec14acc4d0852281c5004233818631440048be300ee08cc11790a1187a0c7c7a88f290ca20a5462383ad03ed0a560048be306b20024366422f846600245f183a3038a07dc1d98c4683ef0db432241c580120c7a061c077018506360048be30152275c4ea80230042311461c8fdb0322283414789e8801302940fb800918a201dc0c680c3187d063661d800918a201dc7db8c4f031a311c28e800918a2) (ReplayFast.packedGroup 6 0x3c7e078808c92d712ac21e90088fcf1f9c4b547e3a5ee12443f147e794461f9a766cecd0f692a5e54b890e9e2f06948834d4787c24a72599c49b09bd247621c891c964f183c2ca49238872248a1e0c3c117152496256892491d7129c6324277859a17146198e0f15121d343a587571666057436286bb0dae0ebc67482772006026c0e348b591d62c9a450cd471f1914d645a8535114122d615f82c311690e8e15f83a29e1712f4831816d20653c0e26085609ddf0b548294ee58b82486a770c5e11dfe0a8c25d84bd1ce64af276ec3d5207120b6417848710591c2608d87088a1313942844ed3893635ca766c48b1221244e3da848f12253b1e954821a9d5b0c3491e4e91a44a04c4745c4b90c5d39ee09892a09cdb0c9464e4e65864a39768a08aa09cab121c7364e4ba23e298271fd2f90ce5154e24f855311be037c2268c9d09be00f40638cda9c5b17247f54e25813e01ba573c17b15cd387e2b8912e98bb12cc93c91b908fd164e23f83e7219d124e15b849909264bd42c983d10792422473d4a9789221ed227dca971ae913e62f0862f05ba451a249c4b30b46167418f91468747076c1d1413989f613e42808ea882332cbc15f8c5d1d160bc40588139023e046424945998d82166453a4e1785aa264a6ecc1eb255209043164dcf85523b026dbc543106536ae2f08f4b136e18aa497c921234a24ba6bcc4531cf135d6259862a9ae712cc26f46d58daa135a6b7c2812501358e0658bdc9a970adc1814d4789462c9a693c0d121f1347e1eb8ea89a330d1c0364ad5892e2b52685c45f023d33ee1d2903a99c737846b1851d1ba5336e0a78b950295336615c821698ab315466d4715887a1c5227dc4fb0d81335e0ae818099a311345914cc78852338a662cc5519b1219e41a88670a8a21aa65ac5c70b962042658c5b70b5a16cc2dc853d23122fda64fc24115f9327624f8418955716a42d5844f1555322e2e091d30812284a641c4ef0322143a63ec6b104da1d040d284e1242d224e21e8439112531de0ba8f1705c131c6019805898db39ec2ca4c6b83de31c2633c62b05d131861478c511519316e6858c8b026e33ea626c191189a47cc01a81b9203606cc2b9859498af383420b4c5598aa10a420e8dcc98ab373c20f8dd898a72ad420a432d87f200b41964c518bfa16ec627c3e907ce0062626ceb7032200d40dc84eb25092cd62da8b3498971f0c3e68c6322dd02f605e8b43037131262048e3e988f33c43198512988b0a9c2ee8ed2988700ec0dc4c41869a2faa61fca671b6e2f7a61ec3bd073530ee0b693089873089404c8e5d24dd30de04c8d73146926162568984986b38e42f44c339c1e385c85b4c27894a0f6c808842f022e039c0bb4c038f12150c3c34c0198fa352c0f88d4697c7052c0a9849924492f7e00f905c97af088c7ad4bd5901a204c22188089797025c0488c6c8f6715cc3d9890d1df12f1e06390312626104a5e1c41b083a335a5dec5ad0b6e14e25dbc5690ad622725cec2b90f992e3e2598f1a971313a4754470388760f6c2528702970f09a42be4b79862210425bbc62f0e2e128c26a4b618556043a5a7c63b00f12d2e5a2810c9693073c5e2823904291ece3d9850c968b005400880e4967f449441047b3953a06c428a424ba07e092a3d0c90d22fd1e4e3d087930f652cf673086328f270b343c94b3b8122413259ac0c9155d2cbe15f82b08f430b0c15f87a0963b184458e47ab8b6e1d9a27ad30909ea04a23d3c7a7092212343d54b298b6e09a48bf4b1d9526165258cc9510f9e288c49f4b078c261844932851294e323b493887a48ee729c477442318ee63a32116c231045a3512581cf2308f515e609a857886870b0c38742cb85960d0a57ec5ad0b4a16cc2dc91c895b3030456146cf8b6e16b42d985b9173e1b3a568c6810901260e2e483db094a17a48cf842c92f725ec4c14ab581b2038400c4a1182ae284246ec49711b92a9e0ab92548a67008c29941658462059230fc5cf0c3d07e62b581f8953702640284a3d802628f2543c2b7184d28b60438a2c95070e9479d497988a225e21a7c5a1069d08fe153823e8a9b0a442a649998146266253dc4d9261d0b8e78f82e294f3024494a414d84be0532533c13524952996151926288c715c42314a61892e2a6a33fc16b1dc118ee0508a5483bf16bc2d38537070614e41a4867f03be3fcc2ae863a94a315c47f34a4d832635d2522c571110128fe2488712947b00349074553893a154a51dc56b232907ee2b681fa945b0b5c7324463856a118a511c49121c528662a490c092530c4418d8416924b24a42558924843311e410c4a13807e3a42508c0931801282e0f89022940f05b45aa4a05848629e208ec36502390d3e2d485b70b5e0d3a500c0e301b62aba4fec24503a519c678d86710d0527ee350821e93ef114456849f38956456a4f8c4531fc6465a23ac57108e92636255898c8ee71dcc26a49e9839e2ec4277850e93bf16547ed89dda53214ea4ecc581208d1c5638a8fa8897712ec4f649d78ae2097c350846285f70b5417d49d58bb642647b38cef048e3b124c9c2b71f9926360bd8c6492f30384498c33708291c4638891e492132efc07a48eb856e2cbc81048df889a2a12236c48b023611b246ecb1523ee2a6a467c5bf1ee522be15e90cc915b3f8431848ab8ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14041ff84ab21a6417a280ce1912d6417c1619092885f048c0bb442d9e3605542e485ed0e9a1d2c383870101d6218c613894881d717242f6874b0e021d3437d8e8f085a03ac25684ab10a510b62e485ed0e963854073914512d60f5c09c897687ff17b43a587010e9a1bec87080eb90720ffc1eb8e63247e10b421780eb0dce0472120c50112ad01be21e884880c33c6c1478353079617241e78061057a25a42ba85850b1e164404690bd00de1a7c4b385b509e63c8c12084831d1e386491b8c4305722c6234fc5c907060e048ef80cb0bda38643a6874f1a4a1bec1ff910f0d3d01be14780611e3625a42c290bd0aea0af41e585c908721cdc037910f0c421dbc56d926508fe43244b349699e36178c1478353079e018415e83cb0b92419429c853b0b6a0e0c864864f1d1e01bc2f687570dae25a4126823b04ca2a4c8ef80cb16662cfe177882696671c3c86a895e92d348dc3cfc5710b290906120879e80df10e439b910f00dd193e23d848320162c9a037ce8f12be3dd2030c28f079e0d4c2f180610a7640f42c28f1f0541018614783cf1e360d4c1e585c9219201842dc85a504d2099c5de86cf0aea16142c78591011a03c4037864f00e611ec8708613188648da327ce8f246e310c15c812f02ed01be21c910f0e6e193c03990e100dd193e747864f01cd1cde21c842b887a25a2073c95f17e501be40d885108561cdc4244061851e178c864837b07060d241e783530796172414c82a101ce03bc07880f9011a161429c85b5155e24a40308a93036a43b4022806f239a3a3c53a40618b9217b43a58701164e11ec7478061221e29d2494c4391071244e054817505b60232366c5e30d061b34150482d9a4a48da2a4c6110b2914b687686ad059f444c2a48912851f14b414782cf0aea16042c18fa7125216e41348267105a128c25f84c72012125c0b784331f2a3f64208482d859e16047d38575167e20b421982c31c3124a616785811f4e15d4147852d0b82178c49484a3097e40242fe83e1092e10cc1a085ba92530b3c2c08fa70aea0a3c29685c10bc620b421990091c32249415e85fd07c22744753482d859e16042ba828f0a5a3e9c725892517e640243b7843f1f2e20b4356434189e62cca167c28f0a5a17041a085b9177a2fdc145827d0cf21a0c3678929077e12fc1678b79898e05bc240492994c20d0e4928d7e86830a3c2968343076a0d021aac91316fd0d062f18cd30392072c2e082cf06aa14dc2da84f1156a105c494868305ba0a04148839b09820234944834115a2014c7e24929897e131c0b7926486ab19e433985fb1d2601fa1a1c28f0a5a3c6c1aa843312523e9c59f834307622982494cb3f051e3c6c1aa8b79086614b42f182cf125214dc2788fa7073629841a1c925068524a62e0867906ae19cc53080111252001403f8ec3124a304a5bcc5e31f990d5678d85e30a5a3f340e5828f03922de404482e51f4e2cfc725892506aa0a141618d9e86ab02141aa85370b6a13c46298ab519034aac086435586aa38ac5e3cab502192de61678b330a6e0d5c1f18b78966716d42788ab508250b3e5939183059d0a3e296844d0a5a35dc76c828f0b023e9a147c52d1aee3a9476c85850b062ccc24d8617178e16e413e828f1f2a29b40409134978f32040e4849b0b82154c5e38d4720fa132403f817313a20f8c55a885708313a962f191431d4a259a76cc5e30a6e21f4752c3e306222c8a6bbc49b0b6a13c47ca8341164524967d389250a9231c6255885c8a5b14b42ba8f730b023e9c7f08e1896ff3e5c53a452d9ee6178c2f3852d08ba2dfc6698c7105020cf43208da498e32dfc2518f7318e1345e2a4883e99a714ec29c83bf22b12dfe2f3852d08ba3dcc2f18f1b1f4e345c15e870f1f9a072c145829105022dfc6698b7d1aee10a46d64d779d4a19ca68bcf1b1f4e14b468b4c43842e310c10d4d178bce117468b452d8bc614b47e681cb1aee05d45364d779ee614b42518c718d063e9c7f0870e905710e4415452d8bc63f340e58f1b1ff63b64278853706360d547db8d7705160a04172852d18e20e141cc4d778bc613c429b8fcd06aa3edc33c8f1b1f4e01fc4fc827d1aed3b662f18fcd03963fec78d8fa7167e21f429b85b50b5e16847f382bd050231c421984dd154a3d643ab86d71db20bbc12685950ae23e9276cc3471f8e0f441e48ff51db205b40464c7187a2043c63881129fcf178c7e681cb10fa2fdc7fd8fe705353fee07883d1079202327f3c5e31f9a072c78d8fa7050a345c21983d1079202340bb81170ee62cfa7f0c2c3167d345e19e8f730c82345a7b9cf7310513f3629d853909e221f27e3c611057243aa7d3cfa7106d3f1606e810a9f6f18242ca82cf1f6701747874fa9801a019c5f14fa78a9221a27d2d0ed1f4935de19e86411aed3e963a6883918c61ab27cbc56912293e56957841294ef3dcc53b4f8da1da1ab27b9c549088a212a253c5c5090e129c7354f5d9426105a7acd0bd08f90d4e2c183530a753d5e1d986729eab05d40464f51817204ba70eceff0786411a6b9c4951ae512d624a84df096a3872258c2d1039612c41804f47a17a0b940ba811308fa01546274f4389222afa3edc49109121f6a258c5e3047608f43744397896211ec1cb90ce9e770b547e64c5781b6315a79cc2d301193cb61eb80d120d9) (ReplayFast.packedGroup 6 0xf544af857506f63d02335d21120b22e8c3354a1981de0a74626866b23a60442500c061039244242b78efb0672178c0d989d999060dec7b349d7a2c2110c8b247d188721f424d7caa520be1d347f2916493270724030856f070e3bea4afce8f064a2c6455290090e9a3f944af49858ade25e67bf89af0a1d20be21e882e92ef2bac10d49138ade16dc489496b857a0bdc90f4969a05e14342da84ef18a523762db88dc839307244b3c8291263151c42049258a2a143c19d8a9c906f16dc41b41398532073c8f9825b0271244e27782a123e62ec42ca48dd8b520a6a41bd1870a1d10be252898685370a74217829a906313bc55a473b84724a8a2cfd235106d10be641859e8393179c03081250ade3ec4884804309d6178c39d902f228647d40e4842f0032383455a90590af91cee02184eb0bc616fc8b1833f1592117448d83111ece31343358b430e76318413e8110905b178416e8e8a903f288c49c474f89aa45b474346f1954a1d3436282c30de20abc2aa8e188d3f313c2414583892a18522a0cc71095638ba29bc443109514b62a18e2f088621320dbc017002206da28fc51f02151406006806c859f0b3c4344343868621748898f9280c30184258c343107d0eee4c28976870b40cc1dd86cc8687150c42042cf8a8621b2148c2b70932048c367422f802e07920a8ca191b6e28644184139845e1652030c5e300c20a8c09c83cb07a20f24258808d05a603c453289931d32072c2c88537089a0e1443e8b45021504e603089d905460b3c09c8575076e164453285011f4e3de41808e030b8a0af415b90ed21c23ac209cc061054604e416882d302a214ec1488353059e179c22e81cb821e044c01990ba82a3229c1d985950c22380a09cc06105460d0c34f82a30272072c2f1842d01e205421a1c06123ca264c16789d9078e3e9c53b90ed21c2417a167c06113b20a8c1a182bd06a63e9c2e282cf0aea164431083031ef21dbc15b852c859f01841a182d305460b3c739854906050b3e03091e513b20d0c1a98fa7057a17042f182a3010a0ec480283b507662984876853b0a6e150449282910b6a13c455a82cf093e1b9a167c2cf1ee90d0e03082a30686160c2c883008b070a8c2c1869f87a6029c1804583854604e40e581c913262764228842d0d3e03c40bb88dd1ea2043a1a1c061054607dc4c985c113b2178c0458089076240142c183b5078e0ecc0f385370a8213c455a83428dd34b5c42446e78216043c20b845125550d0e1a18ad5251e40ca367ced725411b361f084970b1f2b4405c84808a5739cc968808c8a030d4c1e3842d1ce6161463644f385a60bf225ac48d10790ffe0409174873b0ad44eb435385a60b442164341a052123c89942e585ba0b6c216428f8b8217f41f085ba80c30a3c1a9806107960f1c1e7891285c7018c171428b821a0a0c08a4061851e01841a9828b0b0a160c22883cf11ba0e744f282e5039214ac16282810d9a044c0878e0d1d6e0c8c55a42e586a60a3c030828b0b0a10b40b68583079e279422882e50d9a259c81e8aaf01b2163a172c28f00c20d4c145858508a210b41e585751e36172415e838323be032c1728863087a3912172c5c91c321884367876f0dce1ab44b590d28517077c17280f108a217042f1834105160a04089810f103e015406c8aaf0a6d0d0622885390a7616d427984f106f6314a172c45106823c6c17243418bc6072c11d8539164e0d021a9c28f00c21a0c1ff83530b06161425a81730a021ba48ee43538d060d4c0e586e983921a7e22883cb085a12fc0b783e1092e120458a8adf12f2036490143ff851e018434f83fe8dcf134441e46cfa352381234fc58508a210b446e905101e201fc28091dd039214ac3668e0d0d3e10ba366c45100aa0cdc1c7450186a20b1496685b912f247d21ffc28f00c21b340408501039211442f186cf0a6e16d42788341037625e46298613164e29540dc83fe8d9f0a3c03086cd01e214040e4845106a20e0c5e345018bc61402366c5e3085a072c280c5390a762ef409c85b5054203e4280469f865e0c8a2c7c5b512622cd20ddc5b5140206ea280d06506f61052217c5c11c1a484209cc5e30dd10186147842f0396018409c8175085904e603084a3051e1a0c09c857507810ffe5228f0e878317241e589292012218c6928e6a82730a3c1e3813882a33a6429b838307fd04e6341828f00c20f2c25f8929085e072c25a816f02aa02047db81df039209cc0f5813909320b247e389cb18860f040a844b5898e132422b84b486a70d4c5de83cb0d9910be147835300c2128c1e583cf1252244c34186cd098e172425f85b90b4a09a41338bbd207a1b3c0b9816f0aea16441a88383070243248048019021a12044168039256910b61e380eb879e0232030c0eb00c2072c14789291e3609cc1e583c7079e02340aa813887ff0e04089413987fe2c62075c28f0796018409c8291050207240e589291e36178c13983c7079e023485e8155059217242f687570dae0af47f980eb105a2cfc15c824d188503ae85e82bd1c3203ac2ba849924ca3d1c1c0853682730a3c1e583c700c2072c1e7808d01e209cc494842d085e438478d85c90bda1d5438b8501104e214443183d709ae05ec09c87e88a030a3c49483cb078e01840e583cf011a03c4139842d085e05541ffd0e10b92)) (q (ReplayFast.packedGroup 6 0x225c6774aa9a3aa0cfa54bc6af0d76399a310c5ed0e9638543108a8da1ea2052310d20b0c4129de12685750a91267e24a8ad08f3b12443ce496785c20b2c6ce491383b62f3247bc57521b646ba454c5711ef2097c4b582fe8223021c8a84061822201842b7866b12cd078e50085e1105a078a3c7c5b509662c0c6ba477b8572233a375c54b133e18aa179cbc505e50a662f082a30531151e01d803f02a50dfe2758f670622450a142c28502190446088806114ee0dfc17285e10d2a280495f862f0a8e05cc216454797320a821bfca7706fe010c030850b022215bc54685e10bf616fc2f38ac913ea151c31782dd134609ec54583d1014a23da2a3c1111402151c4168a6c8a8f04442f0837f00c216fc2fd8a7700864afc4fa9163036615bc730878f22be179c22e84b50dd6020495585468dd7280457e8a8d0b0e2a2c54984c101424ad497f88a88a8f05cc74d90d486ff29dc088806114024afc2f086eb05ca15bc7bf84ef0f420dfc48980fd0a8d1bae0308f7f0b6a044453b856f151a1e3c3bd86290dd52a366d585948ef7044453b80610f1e15bc56486eb05ba17843158a8b07a2044453b8061257e457c3c7856f15921bac16e85e10c562a2c4f68a0103423dfc1a785e708ba2a3452e8a93014a0284610821b057249c43bd4a8d8222018495f8f7f069e13b42fd85bf0bc2468454646eb8222018495f8f7f069e13b42b785fb0b7e178472387a114020dfc48986eb23420404546cc21105129de08880610bc24afc90b856f09de1e848b489671df20b943754a1982e60a82375c5b70dd5259e0888061257e259a500c2db0b123d2a4ecc49d1cdd26be27090a8930b473450d495f9cfa3d9a2cfceb7022904e600b81388a8f16dc2d484ed1d4e3c5209cc01500223aec2b9813885e7073c11c821683930bcc30a411182220f2c08880610ade072424d902f0b3e151c48689259c1a2ad4885459f801a0cec2cf89248a8f01840e4854712cd167e81785bf0a1a16d42d785a91eb9151e2b7902f0bc63ec488484eb24d10b4e35682658ad61fd20e4c1110392179c030812504ca15bc1e4895f0b2a25a40d88985064a167c2e2854722be1e3c16949858ade14342d48a9d1b2a03bc4894969921a2d3c28a495f82220f241e881c90bce018409282650b3e0a6c2b7890d0f4216fc1268a9312be06c40ee82071bda018c7fa835d0f1e25a459e91de92d3018428685b70b522a740798d711c322a9461087571f5e3ae24afc1110792072454985e700c20494132859f22be151c2b785151f0a0c9475b804123be10cc92e429b85463de2132c0610ade2b2448685bf0bc63ec488484eb1cc22cf4021898515f20c447b38f410d663134132863b256a086c5688607151a2d0c13e810a84cb01847d883110b223d020e4c0610ade0724030856f0222179c092922d130a13bc3d085a90b6e09944af859507a20e4c14c85af06b6151c2cf896900c215bc56485bf22d20694952878f0535257e03085e7024a48b42a3859f12be25a6192878f12d1151e54b8547132749ac3c34969a23a29d44d783d722c9257e03081110bce0494916898504ca0d6c2cf9169034a19bc3c7895f0537040414d495f80c20444916898504ca15bc27787a100f608ec415c3d1079227923c7c43f10550a6e6108a9720be1e3c96a916484cb15bc27787a10b5216dc14d82a124320bdc11d83d104c9072600b801103663e1209ccef9153a1432088c13903920184088829d866a4532088c29d034a044488e864f111123e653a887b112112d625a848d107112d625a88488f1f171429f429d80c2072409c856f0a2a1e3c1c3838905392376593825908591e860e791f322611e3e2b7851510b63be209cc1c900c215bc09c866b866a11444b441398272193e21c806e827307241e3813887fb0bbc538437f89de073c03d413980c2072408883fd027206943d9866b223a14fc0658389070e47ea09cc06103921a5408883fd0f6619ac1bf832501de005448690e1027215bc2df850f0b6a16bc2d4839b0f420a842b7850f0b6a1ecc3c7864f01911e869518bc523e608e42a482168f1f44742f687550e2e1d3437d80cb0806212473584d70f8612ac0bd88fc86ff19ac0e4806107fa1ecc077800d022215bc1bf9217034a0e2c065911d0a7d19ae0e4806107fa1ecc0778015001a243409c81110d2a15bc2df850d22d216d42d785a911ba0e6c33580c90f1e193c150478fa5461e3c041806a8c9f36540b6812d1d26193a3c7d2a3178a47cc5d88087163a086a335c10702063c521fed0e102220ff4192911d14ea224492f916487fb01840889169034a447444441398222072403082a302720cd433542d387ae0ff214bc2a305a603c414b466b85463de403081c90ade044409c833906fe485c3c78389070e04521fecaa907f90dfe46e80ef153904e634a856f0a1a16a42778353027104460e480610ade3bec2f1910906fe264c088829d13b23be214ec0d723f5044603081c9132615bc77d85e322120dfc19c84eb0d2a16fc500866b0f4224346288111097e0a7447c437f86fe31347b348f980c213ac2b791fb0f41157e21e843911f10a7607780bd0206157c20e866c822303bc2f1829d189a04441cc80bc8cd701840e4856f1df61a542f185bf09d60ce4500890d18a2475c3d080ef132644241988a190cd6) (q (ReplayFast.packedGroup 6 0xd7c2ba85850a3e126403984a30781147e44180e703760d7c2ba8e1f07963a3c494824088074aa4621424180c20b845fb85e70556220c39b8e19070e10ac6cb85cb04810ff661c8c0e86bf24a42b882b9079601842f382ab07fa0d7c70f81ed17ee0b8439b8d89181e368c1c38229186e365a1fec1ed00c2085c94090650a764a641c1864f0e1d0fee2e585c711ad0d7e1c18c4d0a7506ee44183cf03760f1c4414241848229d2167c2b50ae225dc0a641bb81ce220c0dd8543059e1ecc006806b06960f2c44180e70f6600541cd88c90b26039c2b8864f00c217242f382ab121a220c3d980ed06be165403c81a50a3e032c29f435f80c2039c2e4864f0bda1d5c36b87550e2e1d3437d85e7055609341039169242e16a41af82bd07f90d7e1928e8f0c9e220c31784a30716032c201884911da13543e1434ba112414a167c1bb11060f2c0738571225e0d2a0ddc0e7110606ec16783fb11060f2c327835f0f1610ac4318b3f091e438c47e435f80c2172444180e7079617b43a58e150bce0aac17087b3002a0d7c48681d1001a2fcc70c8623255a15d4251822b189e150459390cf08f515063d9800d121a313c00a8a93024e48ea1fdc883079606ec44180e700c20b3c88481a50bce0aac7d883870c9e2a32167c7b3001a24342b882b504be47940358ec68377172407388830d520b3c1e5864f0a820fec0dd930b0e211aa644183cb0fce220c073875f0d511c3e6df8d8b1b4a30441148c368d5324a42f380610556039c2b8888317ee1cdc5448e190aea1aa412690652502085c0c88c428d532fdc4948a890e1e01842e485ed0eae1b5c35482ef182612ac84947e79106039c3af83cb125224c4454878b10a2438c431475f80c2179c15a83cb05562fdc1708a89125238646ce8aa50aea1d5c2a486d7049a081c1c382ef1a52365c28188208b271ecc8e280150736232425045438ae22a4c5458594869706ec3af8543103e1e1210ec21d069514de2d28cb087f7164c03083fb0bda1d2c70a875f0a8614dc407475f83760fec2f387e7180649c4426473780c22fdc3af434399121302073c73701ce220c1a1829d09610d0e441873707961e6407383428f3315bc335473791060f2c39b84b500c2193c2e4879891930fa425e812709051f8e5f5851d0f4f326c62c8bed19cd1e662f68a750f321d348b290f50df62c6473142d3a1c21724169479990121fbc2b58a808e6f220c1e587368ebb443449c473781ce0fec2e490ed096a29d2378cc3b12711aa63cc90ab0f4d08ae256822a8ce340ac4a545939042150c4114343a1da0d0a29bc577216d110e4b98443130d14b64698443119114ae2d783991d6e3dfa1fdc52d0a6e06ea1a8ceb722d106ee717885c81cf220c03083fb01ce0d446d585810bbe19c40dd853886a3220c1e5888301ce14ac8eb835100c20b842f381b517ee0aac694843d22650d4644180e707f601846b883508a57211458185cb0bda1d343628ce903b635da1a8c2b7093e453406f8a0902a5039e494806101ce3c6c3418eeb02ea160495f851711060d846d582df0ce208ec29d83511c560e0429544f18ade16fc73740e79252220c1e580e685230a4445d4073885a048c2c980728523123445b40e781ce220c030829105c22fdc69280610bce0aac70c8aa51b3a15d43a590650d7606f44b886f0852301841fd8d7101ce3a3c148848511060f1c04686a9098e1614864847b0b5616d427885388d5302342c2853b09e3091435440e791060f2c073442b80c22052073c0e70a2e220c1b0806108564afc2ef85810d0619c463b82df1dd614e429d823b09e224a48328e2b0a57179c15581b51aaa30446c59207187110ae21589d718261cda215c8f921da2f12073c061110636ac6a38fb10ade0ce488483fb1ae20f1c29581b3190627742ba8291034a36dc073842b0fc6309a073c9d70eba38548b780e69b6f220c6d58d4711f344242e481a511f136ae3418d7f85b20b5c2164d77a4021fea6b8c0830102021417486a89a8f43b44948bc49a2f1e5c24788ba98e31f3c248893e8f3b23b424887a48f331e74462848f0f312a26544878a98c320f4247877c987712443e44c2788862352609c92920bd2fde030920d17e701849054a8980c2209c431885102f6110c5448814978f45dc70947e384da1ae487a89d70c010fee44183fb23ae44240d287e3079643824b2c8b709221e5a498c83909221df23f1c7f504da15ac72443fb92620fec3fa4509a5ee1f8c4b243fb960620fc2e58485035614241fd8838926343b449887f4978b018482f8a750b962052498c93111060f2c8968b69887a2172498cb6916050fde47388be8353172c0d483f691cf223448988f485a717b4169874c910724c441444d1892a13423c7c977042d1b1e8448d948353220c0d488e689a316a43c743f79106244c473424fa38a04920d4c1db1c160afc36186c70d8a2e841278e750d7e1b4413781a904f20bc41fb84d11d692c660d2916a92632c644984bb1966647ba5d1c6cd15bd21fe2b5887e96332c644144b7f896630ec3174b4f888e2cfe70787550e2e05ec24784d6951b0b846ce920b15192cd61b48c169667028410d4b1d891622e258cc43f1a2e44240d290f51607018440346f1901a1bc44024afd8916250a56dce91024612cc2b04aaf8bda1d343588a750ace) (ReplayFast.packedGroup 6 0x2da2224c52b0b750c2e24d844d0b3e1062066c073019a0c2c2f382ab0b9617ac22488ed0e9a0f5c63e44498ade1124470843f063311346de430b86320c2c03985cb0bd61d3435885050f5a44a447d45058ad21e7439c4319819a0c2c18c440389ca14143b58646863301cc2e585eb0e9a126c226831901963bd420c832516da100c2af43198b962f72066c31906161fc427b80730b9623942f487530e421d34358874b04da069488480cd22223faa066c26f005615ac47088f50f4a13a41a685d5019a149c1ee869397264bac34981ac8fe301cc2e588e50bd21d34888855fa1ae1ab218cc30b00e60c643cc85cb0abe17a43a6856f2222157c2e5895d11d90c6618580732222172c47985691fd50c2e18583190fe2154c1e5849d0bce049495f824f057201cc471887692bb1bec46fc3d71cc626bc3a048779192239a3f8c55310350c6618c807306161fc42f387a90b960fb447185e90e9a1c744798f1111c11fc606585cb00e62f7218cc07306160c642f387a90fe2154c47147f18b960c642f387a910ee17a43a6871d0fe121de476849d0572054c03388df089a3c4c64e47a9893a115c5b08b39029e052c26f8173172a003407a43198b96358a185c8f1063201cc185855f11da12341eb85cb155e42d447a431991e20c2c2e5807311e615a418c88ec8617172c03987a911ca0c2c84f47a98f52037c2e585e712ba29d443b912692bb23fc4694877893e23340398923022e172c2f4874d0d8a179c47f82b310ed248e1f0921320651ea603988f30bdb127c2f6430ba29a0c9438e8f09053a23ca005c5cb0bd61d34358826f25ce00ac2b484e516da069c3d48cbd0e824bc4185800b0dc210fc19447a9805617ac3a684e516da069c3a080af06161ea43ee40db81c6036c54e48ff8572127c12781df0f660cd448681b118ad23e62478fe88fe320843f88f8091a715ac43b43ef8ad2383c3a585cb07de29d2464c3d7216923161eb85c900e617bc3a688bd09ca1d02454cb1d0f2d13fe39c848509fd220e2fd847483fb07f43e244ffa1ea0c9427f8e5c90cf0d6c18d841090c70a8c95e470f81221c3a0a8c15110cd212621e8982903f024450547e7887a3952295c5ad0a551f460b6812c862b0c54624479f802a28f2146c28d15b11d7e303860311011cf62b48a028e6f15a487b47118132405218cc48d06311a2605886888e1f00a492446cd856a2942354c36d253519ee11c89e88cd7093433d462581362872310c95d0c4917b62f7874d0d621c742728e651e11164e21e87d08b0b01cc7f445439bde37dc1b38c308a83374460d83671b950e16366839b01122c6c1c2453f80e63a3c7f4452b8b722dfc93c451f8b761d24204911a896301cc7f543ef89ca2db41f78646885710fc49144038f5a122c47f43fd893a369c05c92a0846f037c24f8236878315dc61940e78226039c56143bb95fa1f221afc43d087223121accc6318960d2e245893483fb121c3e34199876a0edc63340e7822a02dc089407381ce220c03985710cd6066425841df866a45a20e3c5b90b5a3cfc5de41999106039c03981990572127c0e385b1222d071e2b88e9c8333220c1e7807301ce15c48e88199056a097c8f28403001e01ac1ce419991060f1c0738e1f0a2e0d8403085e705562fdc170819904b216445498da302aa0d2c6a6853b03be0e0c8648d29181e366c7fb81fd075232346bd8091038d0d2e94081cd1af6005c86782418aba366a0efcda313ba35346cb850324f9066603080e71c3e0b840398571110647445fb85e705560f2c63083cf0a2e07b41b08d8903322bac646809503be184c2a482010aea35ec120822308660d2c0dc8187032239646a6434b866e00fc20c41df95d636242b881ed0f1e1a84940803503bd066603080e71c3e0b840398571110647445fb85e7055636241e58c61079e145c0f683610696184c2a48575048210cc1ac8b9500f2085464681870332025472d8d4c86b3003c19b807906b210621a5cd8903da1e3c10f92810eca077e1fe8d4c837712ac1dd4171948a05240b840d7824203b40bb40738376039c2b8888300c20f3c1e380730f6624340ef91e50696035c8298d9504920ba41c9816d09d6073484d895e83bf220c1e581bb01ce01cc3d98015078e0e6c03085e705560d7c0ef864f110601842f382ab0a56039c15c8b0d0b2224343d983c7079e15c41e0854302424aa410d814902e23dfc75b83870e7905c62da85b70b5203240b981710c5d0f062c88575110601841e380e70ae2455c2ad8217034a18820efc0e700e62434030888303761ecc00a83c707360f2c2f382ab06be07440ef82591526193c1e08ff723b10f061b091691c620e1c6d68db51b7e35547568d2e86bf14ac48685bf079615c41b080610a2e13ac7d891091cfa3adc1c38cb11c260d7c2c889d10c9e36b46da8c111b1633ec6aa435f8ae201844ef407391060f1c1e780e70ae201cc7bc834b20a60d7c0a681a5125225ac87a842a86bf039c7bc9053057a15c40eb892912d610ac2e590b10bd901ce03984b083bf1e7c07340738bce0184155888301ce06ec15c8e1f00e601742c881df1396121424c892906be3f6c832873686bf41440738e1f0a2e179c03082ab11060d845fb82e10e6e09046cd8d2907020e1c1d48d991b2e0c3428189c080e7039c70f88830376)))) (q (q (ReplayFast.packedGroup 6 0x4dc6504671995a0d9c65745ed8ade13bc28941bf9bb606fc39645d5a11222b22bcc49b1c99157e2af851b0a3a36ca2afcd510a32356a284c2250a11155e42f884d157621b2295c4a51d29149e16b861a8a13026483782568a0b157470044ffa0ea214226ac01f003a00020c2c0970309110e6f38f8a880716d42d58bc687ef265c5bd90f287e3125462e43ef81163e221efcdb31ab614746e243dd8bfa126446740e38676038c56a430b928a121c4a640b58bfe02d40fe88f906150f068438944877b238484388f486970d2c3e1435f905a178424a84b31aea1ef41de839b18ba005409443558bc235d21a0c7db12c2122c3e9431987c2248c1898480861f1e0c185c48b10a50ace2e385c50885062e774857904dd002e1a0818b090a0c2c18782b30016179c18c83550f3e0f2c09284b307920d669198c5d239a16ac56d4355863217f42df834683170c3c159800b00e6062c1a0c30b00161e5c7a188b68317062c8b38e2c8317179c2b982b903150c2e159830f001601cc1a085e711860aac93a830a8683113476988b907b64afc85a88be861f0c3c00588bc863346c445b4317848e18b2187c30f0566002c03982770e9a1c747848325062e20241fa88c4862f12142268b150832037c45442b3801601cc18c8341090a0a4468b8317053a037c4668923022e22cc2e485e90e9a1b1468b829111461dcc15988c3110621c21a0c34106aa002c1af435580e6002c18c8341116e17bc3a686fb0e9617241eb8e63064a3ec445f84e90c8d0d060058341087a22ea1a0c07300160c641a085ef0f2e1d5445188bb0e2e05ec26b43418bce0a744598fe90ad623fc4384319801601cc18782911a2e037c2e4831715be2b542198325224222f218bd15311750c3e00581c104f301cc71642778b9217aa0e0c569117906a60d48740835b3ccc10f41a989c2144a0d3cf331811062e2df8ced01ab0f2c09240cd95264b1c04640b18f66093a037c5ff06b100be2d692a9193e18b2015c6130c223efa005c02b001602c403992e7034a44242e585eb0e9a1ac441c9129005d00ae039800b005602c403785cb0bd61d34358826f0196179c06a406f8b9617ac3a686b104de032c97381a5019a164c894806e819b10cc05a833513ee105430791fc816b10fc41740b18b96033403985eb0e9a1ac413780cb005610cc00585e70162062c3d482ab022a043c79980b4831701cc97381a52212172c2f5874d0d6209bc06586c503163eb4449418b826610cc0398a8503820f5485a843f035102c606585e7057223fc327849d0f52093a015c073005602c400592e7034a442441c9271005f23243e5402b805602c400585cb00e617ac3a686b10bce09bc06587a9019a01cc97381a50b9617ac3a686b104de127409984f70bce093c88482b9034e29d401783f1216a239a057c7d5069a1eda015c18b0162438400585cb14ea15ac03992e7034a216c88485cb0bd61d34358826f005613dc2f3921722d2138418b8aa1015e433c0d6418b801615bc2e580730bd61d3435892e704de06940c58485093229d48df856b034a216c884802b09ee172c2f5874d0d62179c90b84e1154202bc0d6c2ab03a236e46ac830f0d25062e00580b100e64b9c0d2885b0b9606b490b84e11542062c7478a750ad609dc1ed888684ef485c2d7877a83171e7c0c541ad819a01cc97381a52212172c2f5874d0d6209bc09984f70e96179c12782b9034e0fdc53a84e90baa0fc401741a780e6459446483f683173be48b440b18b9601cc2f5874d0d62179c13780cb01620356155830a8163172c066807325ce0694005910903be02c42f5874b01aa062c0d3894d128213a41ed85d4834f172c2f587550e2e13542528b4f1221062e3da87c70f961f14274870281ab172c0668073001617ac3a686b104de032c24b88cd1246045c2e585eb0e9a1b1459740b180e6033400584f707da04cc017d2e70b9617ac3a686b104de00ac3a586bb0d8a244c15f8b2f179a09e4058818b035a19dc06a400b80e609dc017800b087224e208cc43f123900be13b80cd034e0c641a08073099600bc2e586f114e900be2e585eb0e9a1d5c36b86c50ad200bc1f78a750916046218cc5cb019a01cc2f5874d25ce0694099802f0eae1b5c3628355057215c486c41a7834e09dc03983190b96142453a8341a21e49c486843198b9617ac3a6802f21be43120d3c1a70b96033403985eb0eae1b5c3a686c525ce069418c83550ace0ae486c4319834e09dc2e5867114e9069e0998073005f172c7109121005e17ac3a684e50d6209bc0d38aa107de0f741ef87d884ef172c03985eb0e9a1ac413b83190682155c85c85530a563e321a0c0730a090c662f382ab00e60c6413b80cd00e60f041aa85cb0ad238841a08738878301cc2f6835592261ff213bc5e70556172c03985eb0e9a1ac413b90b9061509de03985050bce0aac066807304ee113424d85530a4e1ce41aa89671da60eea1aac5cb0bd61d3438e84030e9509de066807304ee0f0488985cb00e617ac3aa87170e9a1ac41378a7501960d542288adf21a2434c5738942878301cc27f4277910613fc4ab83c104ed13fe2e585eb0e9a1ac42b484ff2241155e039800a8a573bd41dd4527889a172c03985eb0e9a1ac4293826f1dba2a82293c55717990d562e5835521a62d3c86845058016) (q (ReplayFast.packedGroup 6 0x43844eb82be85870a44070835f00e60bd447385c905850bd62f3806f00e60afc2c24291a2d20c9414b90e100e60acc148429787960a5a161c2c31fd50ace15989d71fd50a5e14b9168857f45944ae88da85230a442f74297a23a0c9403985990bd20a4632588ff09fd036e2da80db256502d62da85af0f5501ee070807b06a602d203dd10900f6038205ac0e1016a0b54884807b854601ec2e540b58bce049415f825f016908ae5d18adf162a0c4c1c240b581c202d414b829122120a8c2b783fd057e08ac17a807a845713c495d82fd12820af41154291852e0afc070910905210a5e05a85e7123602d44739109016a038421982bf08560a8c039856f10b6098c12d81cf052e0bec26f81cb07923c7456480ef15a2132217dc48520f10afe2f3812501c20afc05a80e107e60bec21984f107fa01cc8788ba3128241e2278c43d087e24b2115cf75194615dc11543fd928e458217dc2a305f50fce07083f3056e3c821f9c5e7016a246c07080b508660a8c79086110c26137c0e583b5143603bc4a29265188e167c58340b581c202d470b80b50633179c09243018a020ff20f4c49d056e1b3a05ad109016906a68e98c46816b07a412f80b480f70bf430892170cf601ea05ac0e103d206a414880730ade145415182631c4a4aac05a840b081e045205ad2ab1b7a101420686e714360c6405a892f11b50a463f98591076a411c919856f09e219ec14b41a983d2097c8b481a905222cf40f485e704c64aac90242918352458c0f480e104b6073c14882f500f6485a148c56f064a038403985bf0b060fcc17e82d51089088e8b185ec83d344242f381e90522038411182bf85460afa17dca65093611343f983b509e2251493d8b148447038443181e901c206a418182230c0e0bec18086211d6e156a310c6070b7e144401585b50b6e03ec3b3455b8b7e0cec2068405021603bc54e89a285f716a490b422381c207a40d490f10606184c53284f105f6287c1758ba30c4212fc11144f1889a1fcc5d190668447481c6c58c8f1afa36d467e8dbb012a088c1d381631dbd0bee4e181e683d3179c07081e903520adc17d812483d303840f48573056a085c151885b1e8a07da0f4c5e701c206a442d81e909e211740398a6510c6447450f85e918ea1d34383878d0ab6398459e8129162d156e63a85bf0a2216d42d785b70b521d9c50d8303160e1f921fec49d07fa39ea278c56f0ab6144c2d785a90b7e16d407085b703521d9c27885ca8ab7156c15b87e68b970a8c180455b967a03841e892ab05460c0408584f185a220aa1f9c5c51dfa1d3437d88f8857f0ad418141a9854603862f380e10352002c148c2b7049d06a64af80e100160adc2df856f10b61bbc0d4814d12c20fca0d4c1a92212257c148807322ce0afa0d4c00b0352216c36643f3a212156c0a641a981c2002c0d482b70bce093a0d4d1090ade13c44af8e8f0b9601cc2f582bf17ba1d348b289d70df623d419283f3035113c60708499001617f42784961945a07aa4afc0e10fce0adc005424f893e077c127455ba3ca0edc2ad47e78ade16fc7ff91c281c3038441c84390fcd2576068895c8fcf03843f3896500e64bbc4aecf071cd217a23f3c0730b962f74068877c880312f4545426581a2100489440e180e6099400580c301c21f9c41d40e181c220f24a3c44710fd099603980e1221232d463082651fd503860ef80e08edb13a43b640e1893611341e88947255601640708418928f002c94880cb00e617245ee494589be3e6c1804941887e3b323cbc7970d5924be27e8a1b0215247629a834d0439244e0b7808c8b3317ac3a686b11072111496a826e89ff24c42cc84fe91ff17fc731883891f71edc50b808303d523e61a588f58ad64594809888691cf21fc222916490af137c0b9885681e7178407948e5953a31420d1c5bb03463832079c2dd01e60a82471c76125692386729861a91b715ac3c648d5876e0ed431840cd8ae20332243c48710790afe15f8fe8919b22dc6d448cb8bf62e7c6ec458b85ae162a15fc2bf1fd5122e3e6848b128d215644a843511351c2642a87850e122172462c5d70ba6236a243c4871075230e3278861086a213a45dc0a707a51fe607a810c8fcb1fec91c87f88faf1f9421a87d691730b640944507869a141a45bc327125d22ce3088a9d0a251d0e62f8ca700010c5e0ea8743062d22b63138a6091532fac1b68be4914b389c775862c8a5b04b40b6816f0c5d0d2e53e82c398c60d2a15fc5c70b9614b205ac0b51fd102ce15f82c30165228e18f808c913b371c1b48dc890e310dc3eb454190e2150243bc3651b2d21c64388c1506da371a438c37306ca305a429d1ff211920be6ed83651b991fc60ed889c8fb71e4c29a8c4104391c2e627847c8a4b37846e9836d1839141e27185250e16141a3b5c51b0a323572191c5ab0b520c8a377c5fd1ed50afe48382bf11a908ae115876a86f30de437785e88fb324e42b688848f6f4bcc10b43278f6e0c9c4b647d591961f4e16188a4864f0c9c4aa47b7864e24f23d6d0cf09051ea66ea8d830aba37722c1c5fd0b051e5e245848f12811dce807897c845708ac25289808ed708ac4c34321864212944bd472d864e2212349c5fd1ed914166fe85051b0d19de5f2836b17d5110e6108de71f46110a338cbeb17ca0d9c62f80010ce2) (ReplayFast.packedGroup 6 0x5c417985e706321f3c1af856918950c662b48e8101a220e20b8c2f300c20c642ff8170863315a483c41a380c217242f58b6d09ca068a17dc5c107c2134422442f588be397a179c0e100150b3e7f5859718d1067e2a483d10792422417f402f833e00ba15fc49712450ace2fd8ee481e709a407942b195563a7a05ec0bb01790a6682c84f4852f15cc4b4429184be0b3a142c2d50531099e15c8fa884a71244796424f8b9e27ca077c2671651038e39d82a081c3038403980ef01c615c412f8a8700920b6454591e481c701cc07181fda58a1fd20ebd0e50c5503be07080ef029a079463081fd03ae47942ba825283fb00ac07080ef03ca21743c28a231096030c38441e5a3ca161c82983d1211103be0f280e3049e03ba0f2c1e501c600ac8768c61258a1ce43f741e581c2079407081fd05ae0a14071893114761ddc55f87f683fb32d407181fd049f06ac3fa41fd81c200ac0fe8589079620a45bd8d3d050a093c19e87331a721d341b185e8850b1fcc25c8a6c849f20a419e872d1a7107f631884b7097239cc63641e58b161a0c78d82d914d9038603980e083bf10cc73640e181c221120d1c74d0e960c948f340f1893a0e5c45140e181e203820b8c93120f103c612f857120a60af47e98e1a81df0a8c69840e3805620fa070c073005620fc07080e281d730141b38d2c81c7200c962886881c346d43fa40dd814a47ba06ac00f03a101ee15b86ee80a70ae41ee402ba21200ac06a805301c2216c03d92170f660ae450091c5078e0334090817080f700ac02980d50f66216c90b857300f603842d485b70b6a0ae417980ef0e4e0a8480581e481ab014c0ef916901c20354029885b242e15bc19c87a1078e16dc5008a9d01e603aa06ac0d500a60ce4192802b00e6485c42d85b70b52038c74782b301b9038e2df879f11c9014e0fe802b00a617ec23a885b057215bc52280671f09014e2b7802b00a6038c06d851281c7014c19d80d5005603840fe85e10bce093c0718a0103ce01ec2df81a308662a142da85b901e1068e029802b01be0ccc19d80d501c207f42f085e7049e038c50081e700f601cc2df85ef0e9a1b148fa80f10b6a13bc54e8a85039e15f47538117057a0ac2078c0df140217842fd81a30b76101407888e1219a1534140810e81c71e7c0718a9d11660a3c19991f480a703542b78053050a144c27085e7123614fc8b0887f0ad62234381888681bb17bc68e853e80a707f40708a010ade178401585bf0f3e12ec377828511662c1c06e8123028602340298044850b179c06a802b03fa038422e891b1402079c2b7813300e63e146a08d87007a00dc64c875b185d07f618c802a81ab0bec06a41e59e8a085a06ac02b0bce0352015c1fd086600ac0f2807303be08ac4a08e2c83fb0d4c070807b03ca0a442b7802b0bc201cc0fe822b25760aec17a8be70c4100ae07082910bc207940398567005610cc0ef8a0106a60ff414285c7216a2f741ea80cb082a104c3098376850b10f44a6402b86a60a440708a0103ca01cc2f787570dae1d5438b874d0e0e159c2f0807b0ad60a5c14282f50bda144c0f581cf0b6e13b475382bf156a0af40158217049a0bbc47887a5247223ba17aca010bc20cec1998377080a10341de42858ace079414282f4877b28042f085fb0b7e47d42dd84ef153a073c079857d0a5a12ec54989690a910a1607081e50522077c1a9822b0bc2159c500807b00e617bc3aa87170eae1b5c2b5829706ee184c199833b0e961c042fd91f5077a0f5414287c50f8e1f2c29587b4850b038403d85e100e617bc3aa87170eae1b5c2b58297045617ec2b38a0106ee184c199833b23ea0ef420485b50a5a46fc1428db5179215641028d7c850b03842f0852d0b7e17842fd8b17040a1d9414281a281e302040788c80877b16fc2dd883108250dde19d85fb0b7e47143db840723910a5e46982970f190d4e14882fb83c60382161c03911f507f62f78fe903fa1d3214bc74f22c10a460f2807b00e6179c0ef82c3052244742f5874d0eae1ac436286d709e20a5c39742f58a2617b42da84ed18a50a4616181e503be0a44169c43f12310a460f281df223a126c161843300f601cc1488fd6858707940ef856f00e60b0c16982f5064a144c2f684ed12a2256c48c834d10920afc4a442f5a23a17a43a986ed05e90b4e16181e503be01cc169911d0bd21d4c376832505eb256c1bb891885a715bc28985b519a10b0e039911d0bd21d5c36b874b1c2a1d4c390874d0d8a1ac40f281df00f60b0c1de86c903161f1a161d11d03ca126c03981df00f611342f482918e9638543a9872105220ef215fcab515a907f63cb81fc852f10f421f818b0f75079614b80e103ca01cc16182bf087a0f6c49a835f126d0b0e0f2829701c2178403d807314e217bc3aa87570e2e1b5c161835f0f861d3c49b42c3852e01cc49a83db057f42d449d429783ca03842f3829721ba01be1af806e852f10e403985ef0e9a1bec15f41e5852e193c0f242bfa2d6398a148cf9d17e107968b4807300f60afc88e80730bd21d5c36b807b14e224fc0f29003049a18ec89d8290857f447415f879d132631c42bb8ebe857f0c948f185e8852301cc85941e580f60a4416183cb01c2280442d81e522d23bb403982bf112643a401042c38586179c48d82d2857f0afc8708fe8857f))) (q (ReplayFast.packedGroup 6 0x1f2e71d852f02e6072a3e3c0fb19921bdc6a880270f7747c48f646f787da010440546e1a556044a32dc0f718110fb601383ed10ea47c46a88d5702f2355c228cd51083635521f6c6f71a9e1eec6a9830907da009c1b084511aaa037c50b8c7900520ca4370865b14f230241c187c581ee35443e1c41f19911eee01383b107a6489c37b8433162a414237bc40d1ab201cc2fc88428c6b16446a4454fa532354228bc1f103ea35149148d1488ef2a9c67a43a1826e117c1d08cf488e7145c039854e88cb117c7a6429381fe3322013c0a1014a31e46048b3b014a3024013846525320a4a232cc091aa20c161b68d588527353c128c3731ab102fe1ba8d58804f029c6a480a118f2029460480bf1ab6194c7be8be1004e07b40f88d15140a35120cbc15d02b6355c4f38d4c82f310a407d8cc8817f029460480a118f200740478179032e3b8c02581971aa20eb41288d57014e35241148d03011e194405f866502ae33d20cbc1971aaa09446ab84db014e3524114808501020e044cb835713b619e41ff8517060a117c6a9861707520e545ed86f684a3340c0ae80a118f2029460483af014e35240bc8d4f1e923e7c51a8d58832f05e46a780a71a9208a40528c09014231e400e8d03011e0dc43798651032e355c1d7815d0cc9065e05280a118f2340c0bc8d4f181200741b886f3017e33d409b870e817f194c7be8651014e352411480a51812028463c801d1a06023c0cb86250cca35340ac8cc9017e017c0998b82832f0eb41d48d511e7a354a0bcc0a71a9208a40528c09014231e400e8d03011e2c3c58892991aa20eb42398d5506d61bcc32886530cb218943328f7d1e6235340ae815702b2355c67a8cc9032e345423281f502f209420cbc0a5022a02fc052808113660a341498a0d0e92065c7238c8b08ee45e2239d2991aa20eb40538d49045215d40528c09014231e400e808f1e6a340c0408083161e2c440ae815b02ae05646ab8d4d19ea332426d89db04322ce42398477052603ec50d8635253e3b523dbcc831c211b0e2ec90f3137e18b230aca39146e18521d1c1db09d21b0c53b83a28d4707e472086a28f633d8462747ab87aa12044b142e380fe0b8c79783988f4b0f6406890ac8e0f126c95b46939eda18521cec49d056e118c2a3839c8cbb1c1c662461f895642fc30f4529861214a432e805e8cdb02241a383d28ccf16d42db80c88c7b15c466c4603850238222f8c4a321990fbe22f84be80c706d49538b00800b004400a80170bf617f400286930c0618e47af807f0cce018c1708ecb07de3d14912863d05d63ed42f88ebb03da3e0c124899b13ca19b47938f87074e3b7a301c6031fda40740e646938bf601640428ec90d251dce27585db22863b14045824706ae42620fbc77303ed0e8e2b583a28f3b1d340d28e348f3701cc7114797883610a4670479188a619f23c6c8e9124e24cc3df811b20ed1e0688e92728ee7414c15547678fda1dd43d8475b836206bc00c40e38b5216dc0718e988b27164c3eb474f859a21ca3a1c12505751cee2b78486832b06543cd473987561aa2243d0af219d07f6435883518821e220efc3a51eb5063603981fd031a077a167c043007a22020efc55301be121c2b482cf03be3fa2397c37700151c9e1ad84428dcf1b9c1b2837317f91c8e170807e8e3f38fc1ab471b81be4ada16fc08301020b7a215c42b20191aa604c82250d511c568bc8e46837706ec3b9470993f21baa383cbc318a91bb6905920c8dcf34341b68bfa8d9f164495c46cd8f0a15143c346c99ca647c233dc08301020b7c8c8464b9fc61052310d183025214bc241461193fa49dc73f45ed932e2dec31540eb81d634aa2f4c82510de21ac5d3880087170e2c28645cb8e862c5c1b18bea8b8f10441998ab48b3f15cc27781af0a2516662da907f1c19165e24d844d124a383419984108b0b3c3c72b84c88afb15ac0ed8ba1208a158a2adc5e31f6244241bf804324cd15661a78ebd0a19066e0cd81ce8a9b15343f4419ba2f2066a2a6c0d112dd14fe45b833d1a7114ae21a82528a0f03444274501912a03443c844ff9c3a130477f44f3856e13ca27ac1ab09e9123e2a2848e89eb151428344498ada1122268c4370811123e1eb84370e4511260d590c288130f5c2e98ea887e7082c03743dd810e02242c6437780e60dda1ded0890c590e5e2d3908e82ef12fc0bb4301802e42420f4c1e9060204c21bbc2f309ee0ddc0f2c0e10672097c0f280491afe15c412f91ef149a46ea11bc25f01860124912823686ef03840d288451fae0d4e3a6871d1f010ce60da80e0863337442918d60861f241c47e88170e350bee187848f0f010bce039806f034a15a46fc406f81c200ac03788f30f920bec4a5817b22260bcc030833912ae10f438a8f2b094622ba17dc06f00560c6437883bb0bfa0bcc17d833980de00ac179806101c223cc19c87c886330bcc015806f0632078c4ab431981c200ac03788f30f920c6445e80610673062c7eb431986720c647404339858e032c06889391dea250c2568b65026a319218cc56704de1abc3588e150da223dc85b42fb92ae178417d418b8e9a1d5c35886c50dae062a161c2c31101068e0308e2c80df01bc1798569034501be179806100de43842b4871f1fd23a040b8c3f9107101be17985e702e20c640378c708633) (q (ReplayFast.packedGroup 6 0x47e1df84db1ec9024607f8c0880ef1d941a3904880db340c03b873f00d901de0488077002245ca03bd27b1a9e047c63c802700d604cc6818039196635540ab8cf5015a1f7433a807702e6058a0abc157012302446ab4179883635420abc47902de2b8c372411f9aaa00e465980251a06024c09e80911aae047c67a84791c66353c1fc815719923ad4265821882af11e433f411f9a0602446ab8039196604f46aa80ad02ae058c0b980770cea1f741178d4f0d1a38cc7928d0a80ef1a3c03b40b7807232cc0b584771a0502466aa841b21923542036cd510762009c5878b110122047c604838d1a120f4c6ab80b718f200c403683470ec9047e0488d51007232cc04b811f0ca2195c371869102f204cc09e8c7919ee11e46ab8429143633220bcc0270302353c6ac811d1ab616440cb82c11a923c7407b817883030ec40138313070e1b941e98d570996335a08fc097007232cc00f8d51060a012a048cd51007232cc67a80ad026a055c0488c09003e025c0c0868f0d1a3e7c792804b023e076477141819aa202446048097007232cc67a8157026a10cc1d88391004e060426583d306c22acc553409199ea0ec401c8027071a34241e98d5709ba024463c803119b601aa117c039196604d40568d55045e1f7460482931a9d01de0138f1d076201dc6a490a104761d1a03bc039196602b40ab8687023e117c0138f1d0582356c03b8e5f1aa101de0ab83ad00ed0b0611e82491a9203dc6a64293862600dc1c48fc2845f00e46598097248e14c46ab8d4f249a38cc6a8845f06d62a9a0ecc45f1c65058e01c8eaa81ef026c77340b78996340c1d580391966009c0ae8093027a1f841108f1d02d610a46644091807232cc01283ab099602b40b1813b1a06024c50889a70fc21a340f682211e4a047c22f81d9073e08bc6a2405f883610a41498d54807303dc6a883b305820d5c07b8d510122017c01c80b706362c8c5a242c1879602da11fc36f1ab104fe01186f281ef017c6aa80911a9e0d8c01c8027142e31e409f8d53047e332407b8c090e1e29e4328841b0db2355c5418d0302e60e8211fc05f083e355209fc0270072285c63c805f1aaa1f0c02f8d550122353c01c80f71812106c6ab9245027d05e60b68d4c8123017c6aa8039016e132c94c8d510c7631e4048823f181229e432b841b083e1a446ab8cc902e6340c5088b1b19e9024694c8d5100be35541b5814680bf05e402f80911162353a048c0b7020a30241608c79003a024426d8d031aae0b246a983a7061204dc67a83950fae1bd21cac0b91aa600e41ca82db88be04ba09bc1370a510b260bc805f0cf10b060138039142d05e605b84db1aae05e46a8405f88ae02da01ccb11161e02dc02f8c79004e00e468c41479d6e302202fc2c919ea050468182c11812017c6a780b7093a2c4416d8d55081a0e1c0a342db812204cc2658027253235441b58a790ca6195c7be86910302491c0ad8d571a9a0ed450389b71a8a207c6a442c99a060b04604805f1a9e02dc2658a110d1e3e7c53c8361059202fc6aa42c9816e103426d911b1aae03ec1888cc908523542160c05f1a9e08fe0138105071203dc3704147961a0cf202fc05f0126340a02fc0b700be35540a38cc9020a04cc2658c091a061a5c3eb868e828f0b0402fc1471992017c32d813f99ea02dc265837114f2195c3488a111a05017e0a38cc90266017c6a88363005204fc32d405f9a0600a409980b70996009c02f86630d2206040ae815b1aae35341df8f3d140e084e4cd8ed4828f02dc01481330996017c33186910d2e340a09fca790122240205bcd031ab2084c63c80b70266051c6a7813f06c208fc6a88307059235540828c0914f2405c32881ed0dc62d046ad85910a2e3522164c1471a9e04fc05b8213047e10cc3e2838e847f31e4049802902660d841c189cf1811084e10980b787da02dc5a290ce816f08fc05b82c181f6355205bc2c118f20fb411f80b7058231e4109c039169a20745878b11042502de05b87448583356411f80f7028e10cc09f838f1812353c6a9830906c21c3c0488be11ef607b427b85031a2a00fc81a8d031a8a04dc0f8855d19ea35246ad816b047a229a11fccc91aa608fc1648d54847f04fc1c08d51085208fc6ab417f8046354404b815902fe3ef451386510abe19944f382c11a9908fe09f83811aa20e940a38d4f020a30240118d5906c208fc32886e3252e157c4f38d4d1a06189431a42c9999204fc219841f1aa20e0c089423f809e30220a3c13f070e0dec6aa8d510f8647dc013813f06f635441c38d55028e05ac20d8d57076a02342638a011671051e1f6813f1a060dec6a88389070e355467a81470c7631e409b841b0b26355c11f8852828f009c09f837b1aa20e241c38d550836355c1da8173011a214c26084c705b612644858480827f340c09f80270bea0fb45a280fb199221f43dd8d50827f1f2c2fa8027162204146048097027e19840a3814905921faa330c6f71a9e17d40828c09004604cc0138c7900be19847cf8a7910ea3b8a09fc6f71a9e17d40828c09004604cc09f8c7900be19843ebcf9f1f7a35623e5c5f507da11723e3ca9704dd17d66aa83ed12361f2c6ab8d55004e106c33e8d5106b60d742fa80110112177402c908c8def1bdc6a887c71aaa1f5c20d8d568faf1f1c1f68d551236) (ReplayFast.packedGroup 6 0x16fc8848fb10cfa176c22a8eb3016e06c41bf844b04fa27d2071c0e302d6136c33e416b82d615bc07191a30b0a419c1ee859481c7038c421416b833e0f2c0b5907d0ade16fc26c859520ce26dc0b984db00fe072a0cfc16b15fe0f7407184db0cfa210a0b5c4b9045a067c2c48a6c81c7136401580e3094615bc10c816b08d2419c043808902ea05cc1e584db03ba08841ee822f0b2908861e5802b1d7601cc2ad8ec522ba16440df907b05a505ae2b7816b257e12dc25c822d07a2088210cc00b043215bc2f385bf08d216141e58595024a0f244cd82bb0d2508865459089011a411c12541e993b635b2071c575044208bc11f825105260f2c1e483d1136e01b484283c90796132495f821912b2265c155806880db13642df89cb0ade05cc25c8f0f040e0834960890d221207a42da80e3169201b2149c56f0b7e4b2c26c84db1396419c57a82071e1d094611085bf0ade08fc12d83cb13c2136c26c817303970be40e5423fa0fa26dc03f422f879641f4015822f137619bc171422f805615bc2df822f040e38da117c22f0016179c2df84d9139608643a1422f84b600ac337856f0b7e13644f084db05f247fa116c4b7097239ca110c57525f9086625c8a0114d9084e030834a83d30d6c71881e8841f0aec58641e9863a144a0d3c7bf1f22249a0cbc19706ea0dac6e84197966a306a0c0cda119fe0ab46c041798aae20ca0b5c19320d1058e3f781ab101d057e8cd886882b71d8c7214147a54e2ba208fd029226605ec98240eb80160aac95380eb1069047621a870481e3319c0f485ab01e103de3ad802a81d301cc5b640bf82f63cac2f782bd16ee1d5205bc4eb0a1a29644ea40ad8b6a142c20b4093896635d4124862e81232004953922280eb152c97c918a80db0aac025c95902fa012a034c01f00bf49641ef404ba55a368201cce470a1d00c60b786670031009e041823d25d9007e00f8d02804b0f0c3148d94803f00940ae806d1aa600e4659801f1a9e00b40188069004e0d841c683811812354404b804b1f3e077a013c02502ba00e46598075004e31e425289aa804f007c01280271aa2024402f8ee2812300c401c8cb3003e353c016802502ba01b46a9816303be3e7c048407580da354c00f8d4f061200941d390a300e9024602580911811009e0138b0f162221f40088b4d10ea01ac5ca91c280eb00c40368d53004a0e9c0ae8163204d01a66aa801f1a9e01b46a980391966009403a8cf5015a024c03440ad80da354c00f8d4f004a0e9c0ae8031032e30241c18178812705ac251806d161e2c4420d8b391aa20ecc43e835d06362d1c4c2889880eb02b409a84670fba3f045334031804a009c0188c0900ea024430c8d508123017c012407587060e342284031803e353c128801f008e088401c8d4f004a009c0188d5107660234048810a806301d40368d53074e0d245138429199200c46a485910abe3562048c06d1aa605ac92d80b68063009c11382291a9a0e4c6ad401f803e3adc6048d5906da153a00fc0311aaa02fc67a809302d602440368d53004a00e46598027003e025c02586510dc6057c110808d076e0ecc6ad8d510af64a5a049c093004902fe0188d55004a01b46a980391966119c5538c0901fe024e66484290a9d00c6018802502ba00e465984cf028e007c3798fa1086100c601c8cb3026604f431d8c78804b01b46a98d57004a0e946a88031249a353a018cd57023e01b46a98025074a35440188d55007232cc0498c09003e1bcc32986cb07f20c2419440939aae047c0368d53004a0e946a880311aaa00e46598383131e353c1fc806902e6265c43e85f7002a3d3c6ac892100c203d2034c039021d00c66aa8361131e08fc6a74025823e355401280bf00623022012c0251ab606046a6815b023e35546ab80391966009c0188c09003e025c37982130cae089c11686911a92413c07b816f18f233d40ff81350a623f2c6a74031804a356c0c08d4d023e355c01c802700d200c4116904f02e6043a034c09b0c6900c66ab80251ab60f0c0c08d4d02b600e465980271fa21994798868b01ee31e40188093026604d40348cf503da05bc046823d01d23522049c15b0cca1a2c04940f782b600e4659813d012703dc31a4025830235340ad8039196608d408e8d4f034e31e40128093041e084c0a3420f823a353c08f8d551aae49346a883691ab1069e08e8d4f1aae009c5878b11041e0d841da8fcb034e18ea107c1811a9a08d40ad80391966083c604801f012e084e76d86f2841f04746a78d57004e2c3c58883b51f9618ec1c481a7857215c471b83d2823b047c6aa81811a9a056c11a8197181200e4659811d034e31e40498fc9204d069e1b08f32823b047c6aa81811a9a056c11a8197181200e465983f9064a355c0d38093013631e46a48031041e356410986db0dc604746a883830cde29ec68a851508324c1a109c06d1aa60c2401c8cb3065a140c4dd8d14834f01b46a9815b046a0c2401c8cb307f200b47ad86df0651065e1b880971db604fa0c0cd5702ea009c1da8b5500da084a0bfc7350c4a1a9a08fcd57023e009c67c41638126025c0d38c78823f0e1c1b0806d1aa6047c6a883a5007232cc0138d4f076a0e346048d59012e289c7de855f0ca2065c3328221011a05bc0b98cf5199204d40bf411f804e047a0abcb79097d))))) (q (q (q (ReplayFast.packedGroup 6 0xe6a0a0ccbb1a222f7c6154125896612541d883b709f5041608281251ae612cc24a85ab08f605048674093896618bc0498180828311345a241059ae604142598495024a16ac2ec85e108f649e41dc83b102820e5c8fb839b08ae00f4075c0f10ae206dc075419797720d9c5d641259aea0edc04984b30c5e04940c0c16d14d104966ba83b707e103c61e88d73089a03c42598ef7092a167424980bc81e304942598eff092a022c0428089076223541db80f10f7904962598495024a124c0c0847b0762124c0cb419f9a22343c1b38bfe832f12542598125030211ec15a839b002a04a404085d4830316ac1f488b90c5d0496259849524f211fc0eb83e7187903ee2c38a8b097a3bda05ec4b309be12cc78d835f079617ec22c803d02a202f445581b500de4a9c29f40bd867a002c15588cc816f324464a852318f5010e6b38df10a46379201ec3cb007a1cec24a856f00be11ec05b84db07a203ec6058b39008615bc02f80bc81f707741a840bd8b1e043205bc03d092a15bc02f804307a2121c23d899f0b1e136c006805923f5010e2df856f008600f42c1879f00a60f2c1e483d1024a48cc02f91cd063e302c26d890902822bd40ee810c816b37546c68c191b9a357c1d286a880bf0f8456440438ade00f43cf85bf0b060adc029849509660f2427c8358807b0f2c05b803d0b4e11342b785a90a1a458c0718043016a0c942e185ad1592116421982ab1686178402f80730bde1d343a986fb0e4202f4809890f127e421c49d40bd92920f04488405f8b7e00f42d3856f0b52143c05b844d079614348b180e303660d1c22c8325034a10cc3e6857f1279010e05b8459079600f402185e1024a169c2d6856f089a2b245a185a90a1e143473080e3067e03ec8b181a50b8602f42df87a100be15d48fc83dd14aa04ac678810b09fa268c954876700e606020b5c56f00db16a48be405f80860f2c00f80b708b200f42f081250b4e16b42b7844d15922d0c2d4850f0a1a038c19f83110b8610cc2ca805f203e256403982131b0215546e24043816e11341e5856f007a169c2d4850f0a1a3984071833f01f6002c8b18459017a16fc0d9834719e21f3408590a70ec213f201ec3cb0ade02dc226803d0a1e14340719163067e010c03680fb9ef23aea036c0b505460012021c0b7079615bc01e850d0a1e03ec0b58f2f06fe1134071833f06222be45648459017a01b40218197078a197c82c872b0c7201cc28e897e832f16fc2dd827b055505ae05b844d079615bc01e850d01f62be403f806d0c5e116456485bf0b760aac13e837f016e11642b7850f034a210c039878081f715bc01e850d016e11341e580e31cc2458c57c850f08b202f403685bf01f601fc317812519e2042c85381b302d62c34108820109fa06040398b9c82d7137405b40fb8ade00f428680b7089a0f2c071833f0a1e2b2422c83cb1cc202f42df804319e20e64085828d0b75010e1e5806d0b7e049427c85fb23a900f605b844d079615bc2d784ef007a3e14021849d0ef606ca021c4eb09de15bc3d083cb016e16bc01e80bd008605ac853810b016a16dc22c82ab0fa23a9a05ac44d0ade3e142df81b3056a3fd2021c0b7089a15bc1e5803d1f0a13bc0838043016e041c07d85bf007a13ac0cb80b50015065e05b80cb089a15bc1e58f85034a11642198963234e41b449e416b816e11342b783cb007a3e142d785bf0b6e27d4275834f09de13b42708ac908b202f40b58019170e002c46281971242249c3d287be832f1d8433887cc82d716dc2b78f8509de13b4564801901920404021cf79036500f605b8459001a00f42b78515007e16bc01d8043025e0f2c05e84eb069e20a4338877c80870f2c036856f0b7e05aa01ec00d09da16bc05b844d08b20f2c036856f0b7e446c01e804302d704944ec814b09f22b6a021c0b708b2010c01e84ed0796113488d800d09ba0a1c2b78ac90d0200ac275834f03f902de2b780b701c616a473c856f016e038c03683cb002213ac1ad84df0936127405e816b005645a431d911b021a429c0fe416b8ade02dc071806d07960044275835b09be184c006800f09361274242848707920f4405e81a5036200fc0219069021a0454221887f02d60a8c2ea80f507ba20d40399079085614120b5c2ab050643344c584b10f19038e90e850e816f0f2c2b7806d09be126c24e860507a202f42df8f85016e1434071856f016e143403684df09360f2c19f83111cc2458c7c281a507a212740358487017a35b433e85f9177e0aa459e84611212429c561808707ba07ac0cf816b0f26065c3d4419f8a6a2f443e087950f461ee4256919881c70cfc8b181b3167a043408a80e305560a2413f874882d719dc58b40b7879602f403684df093a126c2b78f850b5213b473c84eb06b6142c22180b681c747941c99052817b0f2c036856f0b7e02f428791690b5e16dc2d480370fe627d205ec3cb006a0f4402c40b7922e1ed47a1890e80db038c2b7806d20ce12dc5498a8f0b2901b605e907d02ea01fc0719053016e0f2c117806c817b16fc071907d02ea01fc1a39053097205cc040890d016e15bc1e5859507ba136c26c82971f6206c40ee81130556215c2cb80bd19e102de071816b20ce02dc0ba905282d712e40f440b781c641f42b79067011205d403f80b707ba0a4c2ca40b78ade) (q (ReplayFast.packedGroup 6 0x4224047927312b2069c1a68859026e007460f8bef17fa30a4612802917f100761a6837f003a008c648437f869a0dfc2848c01113504de6c78cc11b2632fc6438c0d1b22008c09b43958bf644fa1c8cf7f0b5218ac316803d06fa394c928437f869a12946148d930a1235a2185c02b034a0c2a1bec08701160b5c2c48ca886bf1e7413b435d84ee1d34358889700550d66223893684ef018413b4355836a01ba0d4c5bf03510d46730916304d50d3e31991bc86970f0c31480a8826b04d434443418b32171c209432d8b3e3d12101c5d304050a5614a8f1a865305b40b79062863f176478d858119a50c761e991f11be90686486856f03424aa412c859481ef01cc07b802a863701cc8524313878e0f3c844861305fd0c4677781b4861701cc06f90a4861301cc93941f3861207cc0fa8b3086132b840f88ae4860b31fc33581f31a4103fe05283051b82186407f8db0860b01640088305120a36c2182d2ab1b520c141b18828860b34246de40ff883636f407f842919a90b8e4a787cd1a4e24f2169c8610f1214ac42742d190b2129443042c9995609c2160c07325cd0a766e0851d1b5d0a5e1da8912852700f425040b18f3e02c2146c459226d0a2603992c4850f0b4479c428385b2149a13ed02d043d09ee412878902f62182132cef314e5083e2fd84a1041d094634e8860849701844ac87e30f1108fe1f09066846b16f42fd85d90e1108be2e985d7102108b61ad8ebd1e9d08ae3348f1484430adc7ee41f7890a104425a418b801a00441cd8ad08233266c17f40e9886603a449480df0fe606cc1da843f044204640c585fb03ee20a41e690888317062c0704221886603a449480df01c21fcc1da81b302ea08840c581f7856a07dc1f982fe844316c490a8b22831700f40da411983661fcc115906681bf002c06f81e301d1037e06f82790b9224a407480730bd615a401e85530f9223cc0c5895681d3193c074807300de03de0d2826d0d721d5c13b40e981d2037c13c843d21a503a62198a8501be00ac14e81a51c7a0ff41f283e301ed037e11785c50442037c11683cb02321904074422f845a037c117804308722142117c22f045b037c2a9822c845f08bc06f803d0eb908be039822f07ea17245b6422f81be10fc1e5890e845b0bcc11680df087e08bc01e8340845f3b343cc83ba845b10cc11580df045a00f4378422d81be010c2ff806f18e20694272879a844300f406fc0df05f6037c219822b0969037e25a8433095e12d42e08485086601cc1168221150a037c2fd83d50b5616d42dc83e307ca106419285c901d208bc015807d228642d4185422f887e2452116c43d096a0a748a685c9064a03a44a5422185f612d4242843309e2037c20c843d0b8a0c940748073129600ac0d2913c805300a409b42198a8a1ffa109c2590b1216520a2c2b90c1e0512108c4e30891080e2b684f4840345541cd41fb8f3e0aea0e2c03d0209050658f814082b7320c3d0414188a612d40fd856f0126056c22d88290ab207142b7850d0b5217cc0848107020213840498433100e08042b7850d09de138428a81a50bae4b2413686af0d6e191c38b83d709ae134c4268141084610841b98bf4838b20a42198325038a485c27082018402024c403856f086616f42eb8d1f109a1c0c42386ef00a60e8c3fb4201903620141eb82011cc507160498433034a0712100c6fd0d35071641481c5109a13a413687030d72211c300805322c907161928aef1cc5056e22d8453096a08040fd815b10a21e2c389882682b715bc2ac8829259210cc76081090202041c0e282030ba6056c3bf83d709d213442cd83250d7237a20adc5d302f6206c1eb876d225105061a6814119be35ac615865102b2025c7ea85411e8a056c6c2854309523b3a101c82302f61e1a0e2c19f064a18ec101834d0f0e071442642039a0a2ff466184d517961b3c7ea8d070daa14220cfc6e7033d080658f84530ade07ec2e78433096a2adc37d820111be1f4a100c433049d07ee22d856f0552114c2f98f7900d90666044819883ef17042bc413982720c0209fc371027d07a605d8cf083b7172446241d78c260c0a066c2b90199072e24882648333022c0cc41b3893a4a4c38d41818552116445a416185c2050e2fe8005040504962b78124827748bc59341259f6244244ea83110ee5048e2b988cf14f6086a078c4e9081103ae7bc82a901d6097c1e780f0820b01dc7a2905281e3041402480f0820b47941db86c681e3097c8f2829703620edc48682b50ae61d848f782910f66090c00a870d187a233c82984a124a2281c34f40eb921a15cc3cc80771e8a07da04aca010f6603cc216402d835613942b581db04da3a0c5b586b50d5e00b412a87251f1e07ec0fc85630aca0abc04a813b046a0ea40b08f68817b069403740b78cfa024e2b78fb113aa0df4188877319dd01de15a825f1761010e5c784950086041477a812507e2048c049859d0179010e547803d096618c40788d750b5649e40b68105036627fc122835516be3abc6b984571dea2cdc59c849508f60ee4879807717c60ae4005895923ee433c45b81b70086223c02d80b70c8a10a46c74077896635d42d592791ae6115c24a847b0b3a0d5487985fd02862c141cb818100ee03aa0d9c4b30c6235d42d5927902da04a400a8181892a12cc2d5847b024a) (ReplayFast.packedGroup 6 0x1ae3c792a9001e01ac13e4077853615cc03b890d038901ee12183b10b1901de03b85730f660f3c8f283b700f605341489053072609241748d95024213ac73e85370806344a03dd1e5121a00f435980ea80ef414c056807704be00f42df8e4f0ae617ec772831320a6026c03d81af020901ee231863b065901de058825f009200f41be82d9085a01ec01e857300ed02c62df82931c9d02b616b82d9085a16fc72780c300a601ec04dc25f11c6053203dcf451e32088a01dc499057202c2014d0b71d1a0ebc16386d70d72193417782f104da399c04d815d1ec500962b780ad0dda3dbc2b792c9007a109c41485410b2243a4192852508ea05e400ec76b0631002601e801d00724afc014800b0076002419284b5004a35b4047803d028208bc1eb8b8910bd00ee2198d6d118500a66e78009257e00e40ed8325007a007425a88c3004a01cc01581a5186900964ac80f1109d006e290808d1516165411d862c80134afc2b785151d7614342d486eb14ba2a7401d85bf0b6a00a40d280db003a00f4012800906c2110c22e9183239e04ba004c0250ade14542868a5d153a00ec2df85b50b5200a42908039003a00f400d820f007e0024781403f868618ba00dc829007a00941be856f0a2a0bac28685a90a42297454e803b003616fc2da8029034a036c077801d079e3bdc84482970c5a052c2c8877d02962f943d3803d0a123a2462d807305a5009695f856f0a2a3aec28685a90dd6297454e85bf0b6a148406d801d007a009403d818b007e20a41e780fb077900fe1b084431176117415481d6804b15bc28685a90a4248cc95f85151d761bac0d280db007200f400e803f004a0f4c73c8829025604be0978137807a05043c1412f8866094c047412b833e15bc28685a91cf204cc16f8541007a15bc28a81a502821fec0c186a281b715bc75b850d0b52036a06ec6a31135036e2fd85bf0a2a14342da92a480732c7c06e8038810707749558510807317842b780ef106e00e403ec2dd1432433201cc5e10a42280404680a50ade01f406d801d01063aec4bc807d01b6020c0d285e1007a156c2f6801d1236142c18d8038810715bc5008115007a01f42f085210ab6007448d84b50a2a485c01583251e46453c01289630d82020a06dc03d0ab600742df80da80fb0d7401e914f003a4afc25a886100fa10d40414115a1d2165203ec35d007a21848a7801d096a01f2077c56f19064afc3d040dda57e15bc0ad803d003a11742f0856f01de0b9475340db940217842fd8ee11dfe411c151819b098a13fa047c03d028224da041c6a50d5a1c943a68277112a2564274857c80fb0b942f8869c807f46140974025a57e00742b7803d0bf616fc27b85ed1592117448d803f004a00ac039800b14ba4c4472392a51be637f46178a01141a0c346f3808d1bd6023c7bd4025807a15bc00e8ac9257e17b4012862f0946453c48d84b504a1009601f845d00fa020c8748595004a02948e680db08862cf4730834f051603d206dc92111d224ac51f87be80fb2d648f7403f81023c3c8f74039888620d200ec799007e00742b785fb0b7e40bc03e83e12576036456a833b03f62a7401c801880fb01f406d802b1085036e2b78115007a47bc0508081007e00742fd85bf2622036c19d850b0a3e0e5435584070576471206dc56f022a16542c085891732297403e801d007e00f436491ef014a02840408521205e0d5c2df850d0b6a036c01482fb02560374338856104960c2c2a18861094a1f7a097c00b1085045601f859101cf029c316862b0476494206cd02f156a13bc06c40dd90fe09e448b40d9a42e322c286409f9376027c5048514815b19bc980851480fb35e401fc5df003a178400585a9241200f42b7902f0a1e0d6c01f80758bbe17644ac85e1055640fc034801f0c4e01c6168829c807f16a490485df0ade40bc1ad850f01c6176400e85e10016256495d81fb0032064415590cf115a01a200ec56f0566007419a8333007e16ac2d4850f00ea01c424b82bf219e297434040758ade143c01e866f01b901c62b7803f0b52143c2ef85e1007a0df481282b3003a069419a85d90b860cec03885bf14ba0acc097918301ea01d4207840d211a17ec0e482f900fa03a4421407d837e01cc4214075821a0acc75e84330efa2fac5f2882910860db461a403f803a01d42b782b3066601f424b82bf0976433c08b8681024e39cc01f859509c2142c2ba802b1d4631bc400407d8b7e15bc00e833b00ea00f419a92bf06fa01f416a82d9015a0364159852d1d7a01c41ca802b1d4607f206cc0a505aa17ec207840d0392039a056c199011901f600e803d00ea0ccc19d85bf0c5a18bc2c384c102e60e5490b84ef153a03640184075866a15bc2fd85bf0b6a16e402f83e5080e0c54202850f00fa0a1475b85fb022a04340e48f370c5d00fe19982bf092e0a3c25d80c51c0e1a0200ec56f0566007424b83e115aa163c7f88384805300fc1ca401d8ade145428685b509de1ca420a8453015a0b542b783910a2a00f4014858721120f3c1be908324420b6428685b505663ec405284ef0e52105452e8ac31ce610cc93681a5143e17ec2df8075004a14b400e813700e622a43e640ad805200f4317856f0722164436483130a2a143405684ef0e5104de41a81db111100a62b785a90a19007615e81db05d6))) (q (ReplayFast.packedGroup 6 0xd84158845b1d12027c57a85a9034a3aec52e850d24561cc407a83890cba0874595804b00a6106c66340538a321e5a025c4b5009618744488e3c8097325c61685511bf5007600e8ce2807f00942b78b1f016e00fc1549139230201b42f9403f804a002458f82e10ade1654025845b1d122bd42d48a5d1cfa0f7401f404b804a00242b78595076e00f402f403f81ea00ee376865c804b00942d48e7901d600ea012c90d0ae6143c94180e3004a184c15c8207007e014c0258071189e47dc23d40718b2a0edc0968b1f010e0ca4092858c8097014c01f85730a1e009410385950aea4a0c15c861300ee0c940d280e3007624343858b1f0f6e01c473c85c30682012a038c595076e143c0d2803d024a023c8c6805f93861632029c0950049012e6b68eb7253238cc038403f8ae6143c01282070b2a15d49418eb7253201dc0d2803b121a0ac41c3867d1ada39e43d085c30bba1cec0384025963e15cc9418025007e012c0298e890f661cec2d583871d6e017c018848280bf286c05c810c80a717f4071803d0b7e017c57c8e61067e47542ec8620809700fc012803d094215cc03b8025163e012c8e281610fd5012e74480e7072d00fe2b9803f072e35e201fc5732506102c33e8d6d004a0ac4207822d1cf2177403b863b257600f48c1812d0fb601dc1708bd10ef900962b980e3250616fc58f803f004a17ec2ec91851551009601e9283007e2c7c2b9924300ee143c0d2803b121a12fc170873b0e462c34025867d0f420094198805311ba152c2ba8e790b863adc2c8807185c21bb4038843511da1dd44284071816a376a029c0d70f65009633e802480972c7c22d8093004b01dc1708573007a04ec12c8024807f45248cb403b807a20f200fc5e7108600ac0d2803f0062243403b857300160aac00f8ff303a21edc5a88fb11e3605f48fb8d7b0482368a00fc0710362069403b82ab001600c4486803d0ae616fc00f82e102fa367c190803b189e012c7d880530eb601d41e3873b090611ec0938613152606841e7878e80eb13ac03b82ab1b4200f404d80750106303c1ba911910c2209413d86d480eb02148ae857501e1014e81790af06622d14241845d1436043a025c2e102fa2dc402585e50ed2014a00fc0770556007c038800b006200f478d895900ea0b446e0829d0a363dbc6e181390a9501d603b803d00e200ec058407180ee0aac0058031121a00f488492c112b207442da85a909da007c029862f0ac21bac0b687ad00e1014e00f895905c205f40258da10a96146c6d14031921a014c04381eb02e605bc0408031012a02ec2518077007a15cc25f85fd00ea452c92192bb08de03043c781a5049a03ec3d980c901962c7c744883d0b8609c435786b70d62385437e86d101860b243ea40c385de188c187407580ee0c2c01e8031097e014c01d80770bfa243404381eb02ea05cc0448095017616fc03a81cf01860a847ef85a9250647dc0ab849705c5030e2f282ab2316012a03ac90d0ae616fc2758fb101c6314431d92990bc6086c0e68fba80a700c401e852e807f38e413b4031a57e068404a8573006200fc96082170b521484549403f806202548e28573042600fc2168a7a807f00c401e803f00a60ed42604053812a47142fd80bb00ee00f42df805308de16ec2f085d9016100fe2b981a1012a086c13080310b52006a018c90d0ae61e8404a91c5017601dc04484bd02de05cc0ba807d001603040d880c3007e13b401888431ada041c760403f921a17ec03b803d0b7e4a0c2618075141a16ec8e98599007e1282061d1c500ee15cc53d881d230a1ecc1558667071503060b98081121a15cc9608515110213b41678a55029200c204ac03d0ae6184c15c81a1012a4b0428a85b50b52030431d82150b22036a060c3b523ee055a04ac03d0ae6081c2ca83b5018213ac8f5873b0ae6081c06084eb012a24343d080bb0b5201dc2da803d0b2a0d2c15c86130d92120450d82a1016235b40a0883c818315cc10383b50b2a184c30380bb007a16fc94191f7018216ec3138156818315cc1039299064a01dc15c83b50b2a06c40d286070176243401e85bf0b5616646278a0d097e04442608581039e0254079800b01de023c6b640bb817615cc2db850f040e0ed42dc803d0c264a0c8fb81570b2a0d2c34182b9012a03042dc826915a21b22060c90d0b7200f413580c509021b2204ac90d0ae6084c0e782b900ee00f404a91850163002c05840bb8186030401780bb0ae616b429085b70a1e16cc0ca81730d2a2a4c09140c38b6e3adc94140bb8b6e03042b985ad0a1e16cc01e80bb018603640f480530d91030e2db9283238a00f4085810d081611741538350817724342b98213257e073c03b8095230a1ecc15580bb0215030601e84bf07fe15cc2db92830b5a16cc06180c1255604140b9852e820b00f4089810b081a06a4921845c818316dc2b987b3017603041c540c38b5a01dc0618e890d2a0aaa061c5b7250616b495580c3054e39e42298350818715cc2db80e300ee00f401d82ab04fe47d481780c281f700f498140f1902620948e5886e81df0aac22e891b24822562075c03d0281039e01e82b10941036e0738594811f10cc047857f026d02c60d2827b01622302061c45d169501f62f0807c8163110441240ad8876093a04dc8e912561efc499817b0ea1) (q (ReplayFast.packedGroup 6 0x1b7423980b514c628ac563873517220924216816d026a2a6205aca9b0cb23cc47cf809907561ce42148a4b1486057439a8bd714b6180c52740b1977210a4539409f804e2d742148a5280e30f2c2de85c11186027c0388361005a009c5e78b63172e2ecc04c822702d20eac33286511535029e01386090b29027e03883cf004e18242ca83931e0a02565358bcf08522eca038c02d06f60254038809f14be2eac20e8ba8813f0f2c2de85c1013e009c3048595049210b40aa816d014e2d9c529841d16c5029e30585a308fa397c01180270c12165451a865114923c145358bcf17822a7c1d386990e2209cc0e18b2080e30f2c2de85c100e2230c5cb407186f60f2c2de85c100e2230c5d44071879616f42e08071013f230c5e940718796009c2de85c100e2230c5b14071805a008c04f81690b3a18bc2d183cb06c2182c2df85c10132089c51a8c370d0a19640f683a70dba11cc03883b915ee11ec28181ba813f17041e585bd11862f3a04ac0270c1216541bd83cf005a0e4c04a8b6717562f645cd8a350cb23cc404bc73515a50256016809b079e0f2c01386090b2a0254560802d01360f3c1e580270c12165404a809715ae00b401383611572008c0b48099044e28d43428659074e1b7423983b91595025e1bd8ac4812b0dec1b08027012e02545ad839300a22e349458658812b009c04a8b6317a628d41c9865925162e5a04ac0270b82133c09f8533126e195c0688691012a03e451082ed0726289204dc09b17022af404f83cb053e0f3c0138b530c120e042ca8b7507560e4c0bf8b6e813f00b42df85c1013d026e04d8b8081470cf45d5409b94ae00b420e842916fa2dd41c092990135027e19e809b90524ca45b9402d8c1616f42e0802d138a3c1426f891a805b272404d8995005a0e0421489bc805b16f42e0845d005a17042de85bf067a26e445b882908660d242e4807306f100b62df85c1079620a419e802d1399026e4d889c90c1616f42e0810101f227144ce84df1322133c49b841b07f2246c4de837b137102560ae818480eb009c2df860d0c12064403a408b86de0dcc4e24089804e07cc4f789e303de27aa041c3b310523fe403240818a3a256203acc43036901761808356804f164403a8027105216fc2de805d02a22734051930100b22eb4008835b17720d8c98b8bd280bb01d401385bf0b7a441404089cd00e601740da92a713410206051861880eb01d401385bf0b42167443e8f6f0766005c02e85910a7208e47f690e90672022a03ac027105216fc2e0833d008f011c016819680cb0dd41b88bac80632ea41b98bd2805b00b47e789bc805b0d941b689b8804f029c032803101060194013824d0b7e16f4304805d079600b40da92a700ea2bcc04a80890116026c897808101b9026e2de860912b24b2419540958106096c216408380ca009c2de8fb30062017472b89d3210a4414596895880630174018406586c2182c3068609012a09cc0308083170a019408481070202273456b82650c2902561e585bf0e5e21742e0801f0b9216fc3978bbb096a39ac255886881171834151805f04ba0a1c17e408385462e12013c02701d201cc1c08bd2804f16fc2ce860d0b7a1824013805d04c60f2c0da92a7005a01d404580810a423cec84480db225e18bc7288aed058a291c56e8275102502062df805d0b7a4a9c0418080811716f44a740838b8212d42de85bf00ba2edc12686a50e0a09540fc8854810316f42e089750a56262203ac5bd0f1100b62df85bd00ba4a9c0da83cb04c6096c2ce81e715c21fc402f82f7054601d45768a1525620a5c317889f005a1d3a03ac0cb0b8212d42de85bf176e3eaa013c0a700ea3ecc2d0859d011a08ec11e80270c5a16f42e0805d079612d42f440759f66022c453406581be01cc5e940638b7e16f401c8b6e80bf16fc2de81b5028d00e60be872f059500c62df85bd00c500163918005200a422a014c6ad0c021dbc014402b8d5a1dbc35e85cd09c638a456684231d19007e0158081003e00e2015c08104ee1d340158065096a00c47a1800900e6019403a893711da03a405f4031a1a21ab2015c08100be020c01581af00ea28040188dd9219a27b416e8a93011d0216222835880bf019425a805f052a021403089391192254a042c277218a1d3202fc083140201d402f80cd010a186a02fc083057215c450080750bf63c64047805d1526410418086ef0e2a017c1f581b91426099a047c5710572470430d408380ca12d413b874d00723e32032c08f010209dc3a68083140220b403a90fb007a12742fd82b9019a0d1c02e808d0a8e01943504083812a018438e803d008643b4356910d01063e0204ac03d00861f64356875d0e662212049c10901fd023e040835f00dd020e3ae8489224501d603a85e10103002400540758bb2210a038c1b7045501b62dc930925f2484a01fcc7f060a31ac6424009807e01dc004803f83ca00fa02fc62f078618b2029c20901c1012e82080e0807f00fc025837707f602f4184404b862201ba01fc6830b16177c03783391e320ad42b8825f16660a0a012cb1f00a6460405b8025001200fc01e856f0095014e012800901f600fa025c52f010e0f7408a403f807e44e40129181055205ac2f9403f963e00f4012803f138e15bc05b92c9007e0094787800905ce395c2f3803d09ee) (ReplayFast.packedGroup 6 0x15e00088ca80a30004377404f8002071a026c001068d012e0008298808f0004339403980024b0a01ac001200d00c60008f3e805b00044e5402b816608742528b2a8017400432140098012002a013c44d10ae1c1a004c33906ee20a4015802700de0694004844705822342004c06f034a00241bb802d21ea2362016c06f034a21ea013c377005a20a4015804b046e02140158377004e252a015c02b00e600c415a8035019628bc02980671a96012415e88a108662d344b5403580e63a5c018c377005b00244ab402b86ee01cc03781a525ce22f2013c001056e15c425386ef1075008e163864880371abc70a8f9d1d19001e01580288003029c003801b0062000401381090c16137c62680230b7a17041c188c30059009e003801b0c12183401885bf036a00d45208103004e09f407e809d189a00042ce85a513360a8401c40318002001c1c680230036009c2df860d0b7a1824018804d15f600b49538217250235bc1518047104901367828000806300041c18006805b2c845e985a10b3a16f45d9853d0101000600380270c1a182401681ad000100b697180068003001c79980070036040c08488290046182c30685bd0b82054c016800100622ab44f18afb027a21c2018c0230b7e16f49534001804e285451081f5000100b641485bd0b82225428084371461008e011802d019600c401c801b000e015c07e83c30b3a16944cd82a1189a091c046816f256201ba023c027172e2d8c1768ace8073001c02b801b01fa0424013860d0b7a04645b0403180e620a421f801b000e04245e9402d8036001c305860d0c12040c03986148047006c0038023005a04242e080070206193c518402d805a001c305860d0196054c799801b000e0424016860b0c1a032c0a78023000e16fc2e08383009a01843978b3917760252016c0230036001c0168031071a0e0c01c8047009b2f645e9841b1771011e00d80310b82007c2ba8007004e16fc30685bd00c20bcc07e8bbb0a9a2d848308e18807317044948a308063040c003402d8046001c05283b707a5008e00d80070c16042426f401b800e006c011838d053d008e5c2801b0b7a20a42e0802316ea0da40164023803616f441485c100462dcc1b7802d88ba2df2011c0070b7e17043ac401b8b7e16f42e083cb10522e1419e8b7300e60c9a003c01b0062001c2d0859d004614f430585bf0b4a16f42e083cf079612d4026802d003e18b402787ab151601f40ed873d12a900b62d2860d009a00c41e5802d0046009c2ce852f02e60bfc1508039008e26d2027c04d005a00c41e7859d0c5a100483e404d805a00c41e583cf076a006c013860b0b7e167430685bd0b8218242d1817501520b942938b550982007c24090cf002e0aac621805e803700b40b7801a804700c41e780270c12014401182330b29008e026804f004e00b43068175136a0bfc011803880a3013c01883cb005a0ed430585a302ad013e304912f0046170400f8027009a26b42ce860d0b7a182418b8e09032226a410b89a103de223a026c5c1004e167430685bd0c12008c026801f225e0c5c704800f0322085c5c58089111d0136011804780620f2c01683b506c2009c306852f097e02a40b7845f05fe00e45608a91259e2a9c5cb8a25020e018a01cc5bf0b7a00e2011c0270c1216541238ef1005a0ed401883cf0106091c2ba84a3004e16fc30685bd0c1201d410b802300c20a5c9538a7f15c20ab45764023960216fc2de85c1254e007c02e4007804e001c01683bf006216742d285bd0b8218242ca83cb079e0e040238083138a26544da8071134a0a8413a8bd4800f00b41df803106c2009c30483cf06f616540418007171a2d6c04c80510cb23cc439a8ac4800f011c0188027009a294c01683bf079e18242ca808316ae008c1b0804f0ca2292479480711616283c0038164809b008c01683bf00620f3c01386090b2a020c1b0809900ca0132041c2491ea9019632c804700ca01c60138609058a1652032cf3100ca2c4c39a8ab080cb3cc404c822504ae0bac2d2859d0542019439a8fd5148501962de82ab16dd017683d815e808f00b40b9801b8062167430483cf0796006c29740318062011c02e40318062020c02ec031086620a448f89b901162732018c03100ba2712018c02d008e00c402e898f1751017601684db1fdd00c62e085bf0b7a20a4193801f005a011c01883bf0c16168c33c84db02ad011e41485bf0b820cf47cc802d0b7a136c22e402d8b7e170401680711052011c02e833d1f3100c62df85c1067a00c4414405d808e01c4414802d253200c60328030808f01c42df85c1067a026c0388097005a011c2e085bf0c81011e2de85c108ba011c02e83a721922e9202ecac5008e0f241e8802716b601745d7817f171a0924046816d152a1cfc5d28467187e041c514405d82ba009c5ad80990b7e08a4786805d15e1011e0238828812f01c40168bd9105216fc2e08373014501c604d802d004e17043048361079e0f2c25a807107020e1c2ca809f16ce2eac5da8bd90132008c1838a350ca619647cf8f310dba11cc04b8a6f020e28cc56980ab1de6056439a863704e62e6c2eb8425030e09240ea842d164a05b4112818f1546077c2358aa6812f009c5b38393012e2e6a04fc0270c1216541c083610202041c04f809901622a6c32b86591e62)))) (q (q (ReplayFast.packedGroup 6 0x14402d805d00960e1c031883d00ca26344f8877c80cb44dc40c406380022112025c05d00b60004031806110be21b402584ab2272208c11889f10f0d018e012800110ba21a4025806322722082031c4ab046227c43c2405d988a201a02dc3cb007a2104030883e80b30d9c414405786d620a202ac34d1051012e21d8828808b117c098403f893220ea01dc497107500be2fe883a804f126c013401d891a0472007c03b108200742ba80250002003c219838d08a6024c22c88290a8a12d4434861f10b9003e58f80a50bf203f401d801d24ee00bc007803f1336010c28e8ccb083e357a021cddb083e337201fc03f0a3a1e5c672841f1bfd003e0528eb7163e00ec0ce800f003a17e407e8103005e000402182e10cb9010e73c85ab082a266c6e68dc702e232da01fcccf0852106c666402f801e2c7c021401d801e00ec0ce8b1f108200fc2fc802f079603f400082e10dda00740e980870a5e197201ac86921fa2172017cb1f0076210401f85f902063adc007819d1cf216ac20a8025000200bc414800105c200d2021c0010dd900fe0ce80a5071a042402c80d500d100ee33e81091d6500d60228ddb1ba20d8c6e5400f806a2c7c0528001226e0e340848453105201640ee8f3308b23acc25a800f033a0744049803b00d221b442f8811059a02b201dc433004a00042ba85911ce200fc01d85450ff900ee436861f10bd00d60108f79021244da010c035071a17e458f838300020b8407e803b006a0e0c75b838d1cf2008419185f9020616ac01283cb03ee170c2d38001163e0b84251852f097e05bc2388b090eca1bb45e887cf21a23dda010c035071a17e407e8e7900aa0f2c2d581030b862c7c2b8867d07060f1c00082e1004a00842ca804301161bb430982b90cba128c297816f02ae2f4403d8089034a3a14311878a808715c401a838d0bf203f402a8b1f07060f2c00082e10eca2e5492184bf0075008601a838d0bf203f473c80a50206169c1c183c70796000458f82e10ae2093412c859100421d9410681ff137610b45849243028a05da010ce790b5615c433e92c900020b84376865d00020e6c010861302ad00862b8865d052e052c5e8801d004100d658f8eb7004a0294000805903ba3ccc007800d002200cc715875f006a09642c889990086192c02540438a760b8404981090086157c10e404b933214ec17080a50bf200bc07e8829008a376c6e58cb907f2374429d865d13c2018c414928d0b9602ba022c89d06de20ba021c8290126042443b8d98806b15c403c8594805f20a448e87d51bc60b2a010c7af012221e2000c051000217848bd401f804a0142000c0510002007c010867b230a0c72010cdcf00a1000602885d91d1201442ec8e7900a2176400f80011cfe17cc18e82a905bd000602884530b1215d4021803500a217641fb8829000200bc25d8025003e0cf40468611036a17cc08381090552040445d80a1008a0b7c3d886410a82015c025813300ba2fa4010805b06da058c033405d984608643fe405b97d2016c010836d04ea359202bc14b0ce21ddc3c282030f0d010e00f9182800301442ec80350bf6015c021800106b5015e8c280508087007c02184b5005e01442ec84bb004a00d4414831d23060cf445d89c3014a02840478215088617cc0839041025219c402e404380a21764012803511060f8424b8f0b0096499423e806d051d00be02885d90976009401a85fb00ae22940178dd907d20f9c1f08571046a003c0c981e10086418c25e846f018e03343f580e5040a0d14066806503da009401a80a5085a20a432086710d9a308a02ec77f0f0a123c3c3404380a2176402b801f114a37640f0819300861b0c1a58b3705be15c41f3820108fe184c24c859100d5010e2ec84bb010a422201ccf15008d00d62c080430d0600d414a858b085a0b542ef8f1b0bf615241da830319a60174652803880cf346c63981f11a4500d601a804d9d66014201ac6830bbe3c6c2c0804d006a0aac1408cd2809b0b948c282aa80871a0c4db8f1a803f010c41d91a307b60134038803d003e13948ce81e300e90136021883b2346019c1ed84a30bf60134039803d003e15a423640678bf6013402191a300e620ec03b82bd0236019c3f9806e80ef468c78d807d0bf601340218077007a007c2b4883b219a01d41ed8ed081231b14358826d1e2e0aba045c57113f5022610a863d0ec902160508462803f007c4aa4083803e141a040c01f012101f600f895880ef007c2454075803e2302039c01f0f9901c600f880080df007c42740618a8a20a2028c01f1085013e6808ddf08ce375a023c7271051007e00f80f7107d007e02382f3003e2112023c0731fae1d2c3a6871d008e15a42728f09064a17148f340478e5e01840278569008d013e027806f05720142030c1a500c20d4c13b405388f620ea027c04f0ad2063402986ad096a014c3978061031a0a2438e83cb10521cb4784401f831a007a029c74d04ee1cba027c4f706a9011e41d81a3091220e201ac5d90bf63acc18f86831e36160412282810072013c65283bf008d002624e82b7030206cc1e5807700e222dc00480e105463c842798053041600d2038c077079606cc19e804d073a3ccc32a406781a218fa028c57100a101960468b5523250006000876880c70004336405f80023d5a02ec0010e3d) (q (ReplayFast.packedGroup 5 0x160068004802300fc0284005809a00440188033004e000401c80551ede0012013c01f005a0042002c027181d000e001800480ab000c376405196120142029c0030595013e744805080933ee402840479cf20142022c5db00a101062278050807b000c476403b8006206201cc00305c100de0018902806b000c411403188b60142016c33d0057114c028402588b20142010c0091d7a219a00bcfe300a1004e8d68050801b2c7c028400380a20aa4028800d051a12d48c0804d000621340128f7910961fdc030821080070144001800d051a12d48c080130042009400b402180a2000c01085d7230201340008013226e10cc37c86ff0e021ae4894878b0f0e12ac02a923080070144006828d096a44dc219800280430144006828d096a44dc219802b0007000c010402b80a246040268001002644dc219800d0056202440a88110ef208bc25580551cee4202015c2a500a1005e02891370866005a010cceb126d000e0018013001a1ba200bce632102324c3c24015894a12b44a8401380a20a3400982a50442000415b83030476460c1744013a3020142007c05103a600c42da9096801b44e4028400980a2003c0288e790b56002400b840f0c26009400685dd0bb6183c964803b093635b41f7849f226e18ec02581d92532022c2c891b7002604348208ac30056013a004c051001e008401d849f0936014473c85dd226e35b41708025036a00241f783c7005a0bd4398801505b600d43768d34806b0b843768cf308ce34ca016c38f009635046a1841b1a7900860288e790bba44dc6b682e1004a06d401d849f093600242ed83ef0b8612147b78021005a43b43768d3700c200d2019c00f00a100860288d3b1a7e015c0078c06803319f40284013802e18ec02886130c1e087c6228025002e103c24d801325124c04086918301e9004e00b832f078e0144309860f043e31140068017081e44dc5498013003203b4007810c802700ec232849b00020fbc00982db05c2012c376804e802f104420a8f5300a2007c309860f226e0084028867d00720c0400b82c2802317e4028400d80a20044006867d066e10540198f14801b003420a8033007900360288f95093600342078037230639e42ee87f8807b014400880410cfa011a016c4ad085d009e6cb80591b310026982913302be058c08f88ea8007009c001828d010601ca001c0cb093a0adc0a78117001200f400184db226e0202001c49d01960adc0a780091b4e2e2c001800d008a00b4780807e808b12740658da700122e2c0068003007a0adc0a78117009205b402280530b563a840404027819600043f9910b004e08fa025c0510f22) (ReplayFast.packedGroup 4 0x12d2016c005109900ae00680270efa001401d80d1108a004c0058032804f001441c803b001a1df4000801d225200ac35780271c2a000c85b401d8036235c00e88d880570f5c0e54023800a006c41c88450f0e2044068800a8043003401681428037006c00f883e8037001441c801b001a201a00dc06309c60f5c01d85770e3246aa008c02f0021005e002883880170b1c13787c70d5e1ac470a86bb0da242dc7468acd05de0bc42bb83af02ce445439b40098312002a002c001001a015401c801b008200240108005002d00860208009008e16ac208837b0096008a00dc0390056002402385ab008a104420980210096006a011c0431ba1006e6e880050085000e01f85770c2e15d400d80450032004c0278003086600ac25a8035004612d401e8c9307ae398c37e84e50d3500d600d8013003200ac25a84330c2e01140278003007e15dc2ba802300a6093c01b4023858e011401485670b2a093417786d30d7e399c0de853b177a017a00dc5771081001e01a87ff0ada06ac87780070046466424284cd0036217a00ec01311a20064015801d118d00fe2bb88bf0032004c0158033901a202400ec1c1003900c600980190056202440685690039005e00b8412800b03e4002402d80920012007c3b70766003c29d401b804a006a013cc9312ad))) (q (ReplayFast.packedGroup 2 0x6948cc8956801301140074007800600640038063000600ec004800d0061002600d85690051001e01280048007006c01680010036256c00d8865001a000c00b803b001a006c408800b0ba23dc485b91cb0ee2001c06980cf044a1dbc008800907b2139c3a040178076009c000800d002e00ac0114005800a) (q (ReplayFast.packedGroup 1 0x240018005001a018c000801d0076006c44580288007004c001400980060064012803b0002005c0088003000e0034010801d002a270c8c18009019a) (ReplayFast.packedGroup 0 0x6c000804f008a2102000c01f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38718 : (runProg 6 (evenMask 217) (s38718,get4 s38718 0) p38718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u26 := (R (R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5144 u20 20) u38 38) u84 84) u102 102) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s38718 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5071 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1107,Z6086,Z1107,Z1107⟩,⟨(R Z2161 u58 58),Z6794,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7851 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z5248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z6240,Z1372,Z1372⟩,⟨Z2346,Z6978,Z2346,Z2346⟩,Z3428⟩,⟨⟨(R u76 Z582 76),Z5631,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6394 u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2572,(R Z7368 u116 116),Z2572,Z2572⟩,Z3716⟩,⟨⟨(R Z780 u12 12),Z5831,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1849 104),(R Z6558 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u120 Z2856 120),(R (R Z7650 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5121 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z6126,Z1129,Z1129⟩,⟨(R u43 Z2200 43),Z6859,(R u43 Z2200 43),(R u43 Z2200 43)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5431,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1393,Z6280,Z1393,Z1393⟩,⟨(R Z2396 u102 102),Z7060,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3506⟩,⟨⟨Z626,Z5670,Z626,Z626⟩,⟨(R u65 Z1704 65),Z6434,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2631,(R Z7512 u28 28),Z2631,Z2631⟩,Z3780⟩,⟨⟨(R u65 Z856 65),Z5974,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6600,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4965⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z6172,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R Z6891 u28 28),Z2253,Z2253⟩,Z3324⟩,⟨⟨(R u65 Z427 65),(R (R Z5462 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1555 29),(R Z6314 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2449 u107 107),(R Z7191 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3579⟩,⟨⟨Z684,(R (R Z5725 u38 38) u102 102),Z684,Z684⟩,⟨(R Z1761 u102 102),Z6468,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2665,(R Z7562 u116 116),Z2665,Z2665⟩,Z3835⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6006,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u71 Z2022 71),Z6658,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7766 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z5001⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5176 u20 20) u84 84),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u120 Z1224 120),Z6204,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2297,Z6925,Z2297,Z2297⟩,Z3375⟩,⟨⟨(R u76 Z481 76),(R (R Z5587 u38 38) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1601 u93 93),Z6354,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2507,(R Z7288 u116 116),Z2507,Z2507⟩,Z3641⟩,⟨⟨(R u7 Z719 7),Z5762,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6512,Z1818,Z1818⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7603 u116 116),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z3875⟩,⟨⟨Z1050,(R Z6044 u80 80),Z1050,Z1050⟩,⟨(R u121 Z2115 121),(R Z6712 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),(R Z7796 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5092 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z6100,Z1114,Z1114⟩,⟨Z2171,(R Z6808 u28 28),Z2171,Z2171⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5261 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,Z6248,Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z6988,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446⟩,⟨⟨(R u76 Z592 76),Z5642,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),Z6404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u58 58),(R Z7441 u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),Z5852,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1857 104),(R Z6566 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2860 120),(R Z7688 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),Z6138,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2207 43),Z6866,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3257⟩,⟨⟨Z387,Z5436,Z387,Z387⟩,⟨(R u76 Z1439 76),(R Z6288 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u43 Z2406 43),(R (R Z7072 u28 28) u80 80),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3547⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5686,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R Z1734 u38 38),(R Z6442 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2651,(R Z7522 u28 28),Z2651,Z2651⟩,Z3799⟩,⟨⟨(R u26 Z881 26),Z5982,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1993 7),Z6614,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4983⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5150 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1175 71),Z6180,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2279,Z6895,Z2279,Z2279⟩,Z3333⟩,⟨⟨Z436,Z5468,Z436,Z436⟩,⟨Z1563,(R Z6324 u80 80),Z1563,Z1563⟩,⟨(R Z2453 u107 107),(R Z7217 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3594⟩,⟨⟨Z696,(R (R Z5731 u38 38) u102 102),Z696,Z696⟩,⟨Z1765,Z6484,Z1765,Z1765⟩,⟨Z2680,(R Z7578 u28 28),Z2680,Z2680⟩,Z3854⟩,⟨⟨Z958,Z6018,Z958,Z958⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6668 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7772,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z5006 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5182 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1277 121),Z6212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,(R Z6937 u80 80),Z2313,Z2313⟩,Z3384⟩,⟨⟨(R u43 Z509 43),Z5596,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R Z1605 u93 93),(R Z6362 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7297 u28 28) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),Z5773,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,Z6524,Z1826,Z1826⟩,⟨(R u62 (R u53 Z2777 53) 62),Z7615,(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,Z3879⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6052,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2128 121),Z6717,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7812,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5097 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,(R Z6110 u80 80),Z1119,Z1119⟩,⟨Z2183,(R Z6844 u28 28),Z2183,Z2183⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5267 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z6258,Z1384,Z1384⟩,⟨(R u62 Z2367 62),Z7009,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3472⟩,⟨⟨(R u76 Z596 76),(R (R Z5655 u38 38) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1689 65),(R Z6412 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R (R Z7472 u80 80) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3758⟩,⟨⟨(R u65 Z840 65),Z5958,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6574,Z1871,Z1871⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7712,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5132 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z6154,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2213 43),(R Z6881 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z398 1),Z5442,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z6298 u80 80),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2429,(R Z7078 u80 80),Z2429,Z2429⟩,Z3564⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5697,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1741,Z6450,Z1741,Z1741⟩,⟨Z2657,(R (R Z7529 u28 28) u116 116),Z2657,Z2657⟩,Z3818⟩,⟨⟨Z909,(R Z5990 u28 28),Z909,Z909⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6632,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2959 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4989⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5156 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R Z1203 u20 20),Z6188,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u76 Z2283 76),Z6900,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3351⟩,⟨⟨(R u26 Z459 26),Z5488,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1584,(R Z6336 u80 80),Z1584,Z1584⟩,⟨Z2467,Z7227,Z2467,Z2467⟩,Z3615⟩,⟨⟨(R Z702 u80 80),(R (R Z5737 u38 38) u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1794,Z6492,Z1794,Z1794⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7590 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3861⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6026,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6692,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3031 57),(R Z7780 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z5014⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5211 u38 38) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6224,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,(R Z6949 u28 28),Z2323,Z2323⟩,Z3390⟩,⟨⟨(R u76 Z525 76),(R (R Z5601 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6370,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7303 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨(R u71 Z748 71),Z5781,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,(R Z6536 u28 28),Z1833,Z1833⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7630 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3883⟩,⟨⟨Z1079,Z6060,Z1079,Z1079⟩,⟨Z2143,Z6732,Z2143,Z2143⟩,⟨(R (R Z3118 u116 116) u128 128),Z7816,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z5060 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,Z6118,Z1125,Z1125⟩,⟨Z2188,Z6852,Z2188,Z2188⟩,Z3229⟩,⟨⟨(R u7 Z340 7),Z5290,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z6266,Z1389,Z1389⟩,⟨(R u126 Z2384 126),(R Z7032 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3498⟩,⟨⟨(R u29 Z605 29),(R (R Z5662 u38 38) u102 102),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u65 Z1698 65),Z6422,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z7504,Z2619,Z2619⟩,Z3763⟩,⟨⟨(R u65 Z849 65),Z5966,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1919 u69 69) u102 102),Z6588,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u57 Z2940 57),(R Z7734 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4956⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z6164 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2245 43),Z6887,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3320⟩,⟨⟨(R u65 Z418 65),(R (R Z5456 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),(R Z6306 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2437,(R Z7143 u116 116),Z2437,Z2437⟩,Z3570⟩,⟨⟨Z656,(R (R Z5711 u38 38) u102 102),Z656,Z656⟩,⟨Z1754,Z6460,Z1754,Z1754⟩,⟨(R Z2661 u116 116),(R Z7544 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3824⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5998,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z6646 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4994⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5170 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1212 120),(R Z6196 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2287 76),Z6919,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3357⟩,⟨⟨(R u76 Z470 76),Z5498,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1589,(R Z6346 u80 80),Z1589,Z1589⟩,⟨(R u104 Z2482 104),Z7261,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3620⟩,⟨⟨(R u7 Z710 7),(R (R Z5745 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u67 67),Z6500,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u53 Z2729 53),(R (R Z7595 u28 28) u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3866⟩,⟨⟨(R u29 Z1025 29),Z6036,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u57 Z2089 57),(R Z6702 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z7791,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z5029⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5239,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6232,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,Z3422⟩,⟨⟨(R u76 Z575 76),Z5610,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1643,Z6380,Z1643,Z1643⟩,⟨Z2561,Z7350,Z2561,Z2561⟩,Z3707⟩,⟨⟨Z761,Z5818,Z761,Z761⟩,⟨(R Z1843 u40 40),(R Z6546 u28 28),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u53 Z2837 53),(R Z7641 u116 116),(R u53 Z2837 53),(R u53 Z2837 53)⟩,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R Z1098 u30 30),Z6068,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2151,Z6772,Z2151,Z2151⟩,⟨(R (R Z3123 u116 116) u128 128),Z7831,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z5065 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5072 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,Z6092,Z1108,Z1108⟩,⟨(R Z2162 u58 58),Z6795,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3197 126),(R Z7852 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z321 71),Z5253,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,Z6242,Z1373,Z1373⟩,⟨Z2347,(R Z6980 u116 116),Z2347,Z2347⟩,Z3441⟩,⟨⟨(R u76 Z586 76),Z5632,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6398,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2576,(R (R Z7413 u28 28) u80 80),Z2576,Z2576⟩,Z3722⟩,⟨⟨Z782,Z5837,Z782,Z782⟩,⟨(R u104 Z1851 104),(R Z6560 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2857 120),Z7656,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5122 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z6130 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2202 43),(R Z6861 u116 116),(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z5432 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1426 76),Z6282,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,Z3530⟩,⟨⟨Z629,Z5671,Z629,Z629⟩,⟨Z1706,Z6436,Z1706,Z1706⟩,⟨Z2632,Z7515,Z2632,Z2632⟩,Z3782⟩,⟨⟨Z859,Z5976,Z859,Z859⟩,⟨Z1977,Z6602,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z7740 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4979⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z6174 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z6892,Z2254,Z2254⟩,Z3325⟩,⟨⟨(R u65 Z428 65),(R (R Z5463 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1557 29),(R Z6316 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2450 u107 107),(R Z7195 u80 80),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3589⟩,⟨⟨Z686,(R (R Z5726 u38 38) u102 102),Z686,Z686⟩,⟨Z1762,Z6472,Z1762,Z1762⟩,⟨Z2668,(R Z7564 u116 116),Z2668,Z2668⟩,Z3837⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6008,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2023 71),Z6660,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7767 u28 28),Z3018,Z3018⟩,(R (R Z5002 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R Z5177 u20 20) u84 84),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R u120 Z1228 120),Z6206,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2304,Z6928,Z2304,Z2304⟩,Z3376⟩,⟨⟨Z484,Z5588,Z484,Z484⟩,⟨(R Z1602 u93 93),Z6356,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2509 57),Z7289,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R u7 Z720 7),Z5766,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z6518,Z1820,Z1820⟩,⟨(R (R u53 Z2741 53) u61 61),Z7604,(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z3876⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6046,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u121 Z2117 121),Z6713,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7799,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z5036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5094 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1115,Z6104,Z1115,Z1115⟩,⟨Z2173,Z6818,Z2173,Z2173⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5262 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,Z6252,Z1378,Z1378⟩,⟨(R u62 Z2358 62),(R Z6990 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3469⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5646,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1668 1),Z6406,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2596,(R (R Z7442 u80 80) u116 116),Z2596,Z2596⟩,Z3742⟩,⟨⟨(R u1 Z817 1),Z5868,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,(R Z6568 u28 28),Z1859,Z1859⟩,⟨Z2869,(R Z7693 u28 28),Z2869,Z2869⟩,(R (R Z4920 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5128 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),Z6142,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2208 43),(R Z6867 u116 116),(R u43 Z2208 43),(R u43 Z2208 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z389 1),Z5437,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6292,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u43 Z2407 43),(R Z7073 u80 80),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3548⟩,⟨⟨(R Z647 u69 69),Z5691,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1735 u38 38),(R Z6444 u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2652,(R Z7523 u28 28),Z2652,Z2652⟩,Z3800⟩,⟨⟨(R u26 Z882 26),Z5984,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1995 7),Z6618,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7747 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4984⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5151 u20 20) u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1177,Z6182,Z1177,Z1177⟩,⟨Z2280,Z6897,Z2280,Z2280⟩,Z3337⟩,⟨⟨Z440,Z5472,Z440,Z440⟩,⟨(R u29 Z1564 29),(R Z6326 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2454,Z7218,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R Z699 u80 80),(R (R Z5732 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u43 Z1770 43),(R Z6486 u116 116),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2687 u56 56),Z7581,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3858⟩,⟨⟨Z961,Z6020,Z961,Z961⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6670,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3022 57),(R Z7774 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z5007 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5185 u20 20) u84 84),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6218,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2316 u61 61),(R Z6938 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3385⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5597,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1606,(R Z6364 u28 28),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z7298 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u71 Z742 71),Z5774,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z6528 u116 116),Z1827,Z1827⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7616 u116 116),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z3880⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6054,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R Z2131 u107 107),Z6719,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7813 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5100 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z6112 u80 80),Z1121,Z1121⟩,⟨Z2185,(R Z6845 u28 28),Z2185,Z2185⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z336 7),Z5270,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,Z6260,Z1386,Z1386⟩,⟨(R Z2370 u38 38),(R Z7014 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3488⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5656 u38 38) u102 102),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1692 65),Z6414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R (R Z7484 u80 80) u116 116),Z2611,Z2611⟩,Z3759⟩,⟨⟨(R u65 Z843 65),Z5960,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),Z6576,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7715,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4953⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5133 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z6158,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u1 Z402 1),Z5447,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z6300 u80 80),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2430,(R Z7097 u28 28),Z2430,Z2430⟩,Z3566⟩,⟨⟨Z652,Z5707,Z652,Z652⟩,⟨Z1746,Z6452,Z1746,Z1746⟩,⟨Z2658,Z7533,Z2658,Z2658⟩,Z3821⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5992 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6638,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2960 121),(R Z7753 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4990⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5165 u20 20) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6190,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u76 Z2284 76),Z6903,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3352⟩,⟨⟨(R u26 Z460 26),Z5489,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1585,(R Z6338 u80 80),Z1585,Z1585⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7253 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3616⟩,⟨⟨(R Z704 u80 80),(R (R Z5738 u38 38) u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1797,(R Z6494 u28 28),Z1797,Z1797⟩,⟨(R u53 Z2722 53),(R Z7591 u28 28),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3862⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6028,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6694 u116 116),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7781,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,Z5015⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5220,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R Z6226 u116 116),Z1341,Z1341⟩,⟨Z2325,Z6952,Z2325,Z2325⟩,Z3413⟩,⟨⟨Z531,(R (R Z5602 u38 38) u102 102),Z531,Z531⟩,⟨Z1633,Z6374,Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z7311,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),Z5782,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,(R Z6538 u28 28),Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z7631,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3885⟩,⟨⟨Z1082,(R Z6062 u28 28),Z1082,Z1082⟩,⟨Z2145,(R Z6733 u80 80),Z2145,Z2145⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7828 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z5061 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5117 u20 20) u84 84),Z35,Z35⟩,⟨Z1126,Z6120,Z1126,Z1126⟩,⟨(R u43 Z2194 43),(R Z6854 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3230⟩,⟨⟨(R u7 Z342 7),Z5296,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,Z6268,Z1390,Z1390⟩,⟨(R u126 Z2386 126),Z7055,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩,⟨⟨(R u29 Z609 29),Z5665,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1700 65),Z6424,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7505,Z2620,Z2620⟩,Z3775⟩,⟨⟨(R u65 Z851 65),Z5968,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6590,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7735 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,Z4958⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z6166,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2247 43),Z6888,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),(R (R Z5457 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6308 u80 80),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2441,(R Z7156 u116 116),Z2441,Z2441⟩,Z3572⟩,⟨⟨Z657,(R (R Z5712 u38 38) u102 102),Z657,Z657⟩,⟨Z1758,Z6462,Z1758,Z1758⟩,⟨(R Z2662 u116 116),Z7549,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3825⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6000,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6648 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z7763 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4995⟩⟩,⟨⟨⟨Z247,(R (R Z5171 u20 20) u84 84),Z247,Z247⟩,⟨(R u120 Z1217 120),Z6198,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2288 76),(R Z6922 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3359⟩,⟨⟨Z473,Z5501,Z473,Z473⟩,⟨Z1597,(R Z6348 u80 80),Z1597,Z1597⟩,⟨(R u104 Z2485 104),Z7262,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3632⟩,⟨⟨(R u7 Z713 7),(R (R Z5746 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6502,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u53 Z2731 53),(R Z7596 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3868⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z6038,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6704 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u121 Z3046 121),(R Z7792 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5030⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5242,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1368,(R Z6234 u80 80),Z1368,Z1368⟩,⟨Z2342,Z6963,Z2342,Z2342⟩,Z3424⟩,⟨⟨(R u76 Z576 76),Z5611,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1654 u128 128),Z6386,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2563,(R Z7351 u116 116),Z2563,Z2563⟩,Z3708⟩,⟨⟨Z774,Z5821,Z774,Z774⟩,⟨(R u104 Z1845 104),(R Z6548 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u53 Z2838 53),(R Z7643 u28 28),(R u53 Z2838 53),(R u53 Z2838 53)⟩,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R Z1101 u30 30),Z6070,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2154,(R Z6785 u80 80),Z2154,Z2154⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7832 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z5066 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5089 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,(R Z6094 u116 116),Z1110,Z1110⟩,⟨Z2164,(R Z6796 u28 28),Z2164,Z2164⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5258 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,Z6244,Z1375,Z1375⟩,⟨Z2348,(R Z6982 u28 28),Z2348,Z2348⟩,Z3443⟩,⟨⟨(R u76 Z587 76),Z5636,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,Z6400,Z1659,Z1659⟩,⟨(R Z2581 u58 58),(R Z7416 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3733⟩,⟨⟨(R Z783 u12 12),Z5842,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1853,(R (R Z6562 u28 28) u116 116),Z1853,Z1853⟩,⟨(R u120 Z2858 120),(R Z7671 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5125 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z6134,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2204 43),Z6863,(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5433,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1427,Z6284,Z1427,Z1427⟩,⟨(R u43 Z2402 43),Z7064,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3531⟩,⟨⟨Z632,Z5680,Z632,Z632⟩,⟨Z1712,Z6438,Z1712,Z1712⟩,⟨Z2634,Z7518,Z2634,Z2634⟩,Z3784⟩,⟨⟨Z864,Z5978,Z864,Z864⟩,⟨(R u7 Z1990 7),Z6606,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z7744 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4980 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102),Z87,Z87⟩,⟨(R u71 Z1172 71),(R Z6176 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6893,Z2256,Z2256⟩,Z3326⟩,⟨⟨(R u65 Z430 65),Z5466,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1558,(R Z6318 u80 80),Z1558,Z1558⟩,⟨Z2451,Z7203,Z2451,Z2451⟩,Z3591⟩,⟨⟨Z687,(R (R Z5727 u38 38) u102 102),Z687,Z687⟩,⟨(R Z1763 u102 102),Z6478,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,(R Z7568 u28 28),Z2669,Z2669⟩,Z3840⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6014,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u104 Z2061 104),Z6664,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3019 57),(R (R Z7768 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z5004 u38 38) u102 102)⟩⟩,⟨⟨⟨Z287,(R (R Z5178 u20 20) u84 84),Z287,Z287⟩,⟨(R Z1229 u84 84),Z6208,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2306,(R Z6933 u80 80),Z2306,Z2306⟩,Z3378⟩,⟨⟨(R Z491 u90 90),Z5591,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1603 u93 93),Z6358,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7290 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),Z5768,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z6520,Z1821,Z1821⟩,⟨(R (R u53 Z2744 53) u61 61),Z7605,(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,Z3877⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6048,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2119 121),Z6715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u107 107),Z7800,(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5095 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z6106,Z1116,Z1116⟩,⟨Z2177,Z6832,Z2177,Z2177⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5263 u38 38) u102 102),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1379,(R Z6254 u28 28),Z1379,Z1379⟩,⟨(R u62 Z2360 62),(R Z6992 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3470⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5652,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1672 1),Z6408,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),(R Z7461 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3754⟩,⟨⟨(R u1 Z823 1),Z5954,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1862 104),Z6570,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2877 u117 117),Z7701,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4926 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5130 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z6146,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2210 43),Z6868,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z392 1),Z5438,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1461 29),(R Z6294 u80 80),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u43 Z2413 43),(R Z7074 u80 80),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3550⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5692,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1736,Z6446,Z1736,Z1736⟩,⟨Z2655,(R Z7524 u28 28),Z2655,Z2655⟩,Z3803⟩,⟨⟨(R Z887 u20 20),Z5986,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6622 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7750 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4985⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5152 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1182,Z6184,Z1182,Z1182⟩,⟨(R u76 Z2281 76),Z6898,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3339⟩,⟨⟨(R u26 Z446 26),Z5483,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u29 Z1566 29),(R Z6328 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2458,Z7223,Z2458,Z2458⟩,Z3613⟩,⟨⟨(R Z700 u80 80),(R (R Z5733 u38 38) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u43 Z1773 43),(R Z6488 u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7588 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3859⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6022 u116 116),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u104 Z2074 104),Z6672,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3029 57),Z7778,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z5010 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5186 u20 20) u84 84),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6220,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2318 u61 61),(R Z6939 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3386⟩,⟨⟨(R u76 Z520 76),(R (R Z5598 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1614,Z6366,Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z7299 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3656⟩,⟨⟨(R u71 Z745 71),Z5777,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,Z6532,Z1828,Z1828⟩,⟨(R u62 Z2790 62),Z7627,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨Z1076,Z6056,Z1076,Z1076⟩,⟨Z2136,Z6720,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7814,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5101 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,Z6114,Z1123,Z1123⟩,⟨Z2186,Z6848,Z2186,Z2186⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u7 Z337 7),Z5275,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,Z6262,Z1387,Z1387⟩,⟨(R u126 Z2377 126),Z7015,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5657 u38 38) u102 102),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1694 65),Z6416,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z7491 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3760⟩,⟨⟨(R u65 Z845 65),Z5962,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6580,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7728 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4954⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5136 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6160,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2243 43),Z6885,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3318⟩,⟨⟨(R u1 Z405 1),Z5453,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),(R Z6302 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,(R Z7133 u28 28),Z2431,Z2431⟩,Z3568⟩,⟨⟨Z653,(R (R Z5709 u38 38) u102 102),Z653,Z653⟩,⟨Z1752,(R Z6454 u28 28),Z1752,Z1752⟩,⟨Z2659,Z7536,Z2659,Z2659⟩,Z3822⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5994,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6642,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2961 121),(R Z7755 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4991 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5166 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1206 u56 56),Z6192,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2285,Z6905,Z2285,Z2285⟩,Z3353⟩,⟨⟨(R Z462 u12 12),Z5493,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1586,(R Z6340 u80 80),Z1586,Z1586⟩,⟨(R Z2477 u64 64),(R (R Z7255 u28 28) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3618⟩,⟨⟨Z705,(R (R Z5741 u38 38) u102 102),Z705,Z705⟩,⟨Z1803,(R Z6496 u28 28),Z1803,Z1803⟩,⟨(R u53 Z2723 53),(R Z7593 u28 28),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3863⟩,⟨⟨(R Z969 u67 67),Z6030,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2083,Z6698,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7783,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z5016⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5221,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1358,(R Z6228 u116 116),Z1358,Z1358⟩,⟨Z2332,Z6955,Z2332,Z2332⟩,Z3415⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5603 u38 38) u102 102),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1634,Z6376,Z1634,Z1634⟩,⟨(R Z2556 u117 117),(R Z7322 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3665⟩,⟨⟨(R u71 Z751 71),Z5788,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,(R Z6542 u28 28),Z1838,Z1838⟩,⟨Z2825,(R Z7633 u28 28),Z2825,Z2825⟩,Z3886⟩,⟨⟨Z1088,(R Z6064 u28 28),Z1088,Z1088⟩,⟨Z2147,Z6757,Z2147,Z2147⟩,⟨(R Z3120 u128 128),Z7829,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5119 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z6122,Z1127,Z1127⟩,⟨(R u43 Z2196 43),Z6855,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3231⟩,⟨⟨(R u71 Z361 71),Z5301,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z6272,Z1391,Z1391⟩,⟨(R u126 Z2390 126),(R Z7058 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3503⟩,⟨⟨(R u29 Z618 29),Z5666,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u65 Z1701 65),Z6426,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z7508,Z2623,Z2623⟩,Z3776⟩,⟨⟨(R u65 Z853 65),(R Z5970 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6592,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2949 121),(R Z7737 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4959⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z6168,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2248 43),Z6889,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3322⟩,⟨⟨(R u65 Z422 65),(R (R Z5458 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R (R Z6310 u28 28) u80 80),Z1553,Z1553⟩,⟨Z2443,(R Z7172 u116 116),Z2443,Z2443⟩,Z3574⟩,⟨⟨Z663,(R (R Z5715 u38 38) u102 102),Z663,Z663⟩,⟨(R Z1759 u102 102),Z6464,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2663 u116 116),(R Z7550 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3830⟩,⟨⟨Z917,Z6002,Z917,Z917⟩,⟨(R u71 Z2019 71),Z6650,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7764 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4997⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5172 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1222,Z6200,Z1222,Z1222⟩,⟨(R Z2289 u107 107),Z6923,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3372⟩,⟨⟨(R u76 Z477 76),Z5502,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1598,Z6350,Z1598,Z1598⟩,⟨(R u104 Z2491 104),(R Z7263 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3633⟩,⟨⟨(R u7 Z714 7),(R (R Z5752 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6506,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u53 Z2735 53),Z7598,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3873⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z6040,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6708,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 Z3048 121),Z7793,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z5031⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5246,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,(R Z6236 u80 80),Z1369,Z1369⟩,⟨Z2344,Z6964,Z2344,Z2344⟩,Z3425⟩,⟨⟨(R u76 Z580 76),Z5616,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6390,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2564,(R Z7358 u28 28),Z2564,Z2564⟩,Z3713⟩,⟨⟨Z778,Z5827,Z778,Z778⟩,⟨Z1846,(R Z6554 u28 28),Z1846,Z1846⟩,⟨(R u53 Z2839 53),(R Z7648 u28 28),(R u53 Z2839 53),(R u53 Z2839 53)⟩,(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1103,Z6076,Z1103,Z1103⟩,⟨(R Z2157 u58 58),(R Z6786 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7838 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z5067 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,Z6098,Z1113,Z1113⟩,⟨Z2167,Z6803,Z2167,Z2167⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5260 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z6246,Z1376,Z1376⟩,⟨(R u62 Z2351 62),Z6985,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3445⟩,⟨⟨(R u76 Z588 76),Z5637,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),Z6402,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u58 58),(R Z7437 u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3735⟩,⟨⟨Z811,Z5846,Z811,Z811⟩,⟨(R u104 Z1855 104),(R (R Z6564 u28 28) u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 Z2859 120),(R Z7683 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5126 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z6136,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2206 43),Z6865,(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3254⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5435,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u76 Z1430 76),(R Z6286 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2404,(R Z7069 u80 80),Z2404,Z2404⟩,Z3545⟩,⟨⟨Z638,Z5685,Z638,Z638⟩,⟨Z1726,Z6440,Z1726,Z1726⟩,⟨Z2637,(R Z7520 u116 116),Z2637,Z2637⟩,Z3789⟩,⟨⟨(R u26 Z873 26),Z5980,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1992 7),Z6608,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z7745 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4981⟩⟩,⟨⟨⟨Z141,(R (R Z5149 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1174 71),Z6178,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6894,Z2259,Z2259⟩,Z3327⟩,⟨⟨(R u65 Z431 65),Z5467,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R Z6322 u80 80),Z1560,Z1560⟩,⟨(R Z2452 u107 107),Z7204,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3593⟩,⟨⟨Z695,(R (R Z5730 u38 38) u102 102),Z695,Z695⟩,⟨(R Z1764 u102 102),Z6480,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2674,Z7571,Z2674,Z2674⟩,Z3841⟩,⟨⟨(R Z943 u3 3),Z6016,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6666 u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3020 57),Z7769,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z5005 u38 38) u102 102)⟩⟩,⟨⟨⟨Z290,(R (R Z5181 u20 20) u84 84),Z290,Z290⟩,⟨(R u121 Z1276 121),Z6210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R (R Z6936 u28 28) u80 80),Z2310,Z2310⟩,Z3382⟩,⟨⟨Z493,Z5593,Z493,Z493⟩,⟨Z1604,Z6360,Z1604,Z1604⟩,⟨(R u57 Z2515 57),(R Z7294 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3647⟩,⟨⟨(R u7 Z723 7),Z5772,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6522,Z1822,Z1822⟩,⟨Z2772,Z7609,Z2772,Z2772⟩,Z3878⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6050,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R Z6716 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7801 u116 116),Z3071,Z3071⟩,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5096 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,Z6108,Z1118,Z1118⟩,⟨Z2180,(R Z6839 u28 28),Z2180,Z2180⟩,(R u126 Z3207 126)⟩,⟨⟨Z334,(R (R Z5266 u38 38) u102 102),Z334,Z334⟩,⟨Z1381,(R Z6256 u28 28),Z1381,Z1381⟩,⟨(R u62 Z2364 62),(R Z6997 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3471⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5653 u38 38) u102 102),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1677 1),(R Z6410 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2608 u116 116),(R (R Z7466 u80 80) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3756⟩,⟨⟨(R u1 Z827 1),Z5956,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1868 u116 116),Z6572,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7705,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z4929⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5131 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),Z6148,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2212 43),(R Z6879 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z396 1),Z5441,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z6296 u80 80),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2425,(R Z7075 u80 80),Z2425,Z2425⟩,Z3563⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5696,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1740,Z6448,Z1740,Z1740⟩,⟨Z2656,(R Z7527 u28 28),Z2656,Z2656⟩,Z3806⟩,⟨⟨Z897,Z5988,Z897,Z897⟩,⟨(R u7 Z1997 7),Z6626,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z7751 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4986⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5155 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1196,Z6186,Z1196,Z1196⟩,⟨Z2282,(R Z6899 u116 116),Z2282,Z2282⟩,Z3341⟩,⟨⟨(R u26 Z450 26),Z5487,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1578,(R Z6334 u80 80),Z1578,Z1578⟩,⟨Z2461,Z7224,Z2461,Z2461⟩,Z3614⟩,⟨⟨(R Z701 u80 80),(R (R Z5736 u38 38) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1788 u3 3),Z6490,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7589 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3860⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6024 u116 116),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6690,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7779,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z5011 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5192 u20 20) u84 84),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6222,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2322,(R Z6942 u80 80),Z2322,Z2322⟩,Z3388⟩,⟨⟨(R u76 Z522 76),(R (R Z5600 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6368,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7300 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3658⟩,⟨⟨(R u71 Z746 71),Z5778,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1832,(R Z6534 u28 28),Z1832,Z1832⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7628 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3882⟩,⟨⟨Z1077,Z6058,Z1077,Z1077⟩,⟨Z2141,Z6724,Z2141,Z2141⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7815 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z5058 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5115 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,Z6116,Z1124,Z1124⟩,⟨Z2187,Z6849,Z2187,Z2187⟩,Z3211⟩,⟨⟨(R u7 Z339 7),Z5287,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z6264,Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z7021,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3493⟩,⟨⟨Z599,(R (R Z5661 u38 38) u102 102),Z599,Z599⟩,⟨(R u65 Z1695 65),Z6420,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z7502 u28 28),Z2613,Z2613⟩,Z3762⟩,⟨⟨(R u65 Z847 65),Z5964,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,Z6586,Z1908,Z1908⟩,⟨(R u57 Z2939 57),(R Z7733 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4955 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5137 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z6162 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2244 43),(R Z6886 u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R (R Z5454 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),(R Z6304 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2435,Z7138,Z2435,Z2435⟩,Z3569⟩,⟨⟨Z654,(R (R Z5710 u38 38) u102 102),Z654,Z654⟩,⟨Z1753,(R Z6456 u28 28),Z1753,Z1753⟩,⟨(R Z2660 u116 116),(R Z7537 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3823⟩,⟨⟨(R Z913 u84 84),Z5996,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6644,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2962 121),(R Z7756 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4992⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5167 u20 20) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6194 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u76 Z2286 76),Z6906,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3355⟩,⟨⟨(R u76 Z467 76),Z5494,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1588,(R (R Z6342 u80 80) u116 116),Z1588,Z1588⟩,⟨(R (R Z2480 u40 40) u64 64),Z7258,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3619⟩,⟨⟨(R u7 Z707 7),(R (R Z5742 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6498,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u53 Z2726 53),(R Z7594 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3864⟩,⟨⟨Z1023,Z6032,Z1023,Z1023⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6700,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7785 u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,Z5019⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5236 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z6230,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2334,(R Z6957 u116 116),Z2334,Z2334⟩,Z3417⟩,⟨⟨(R u76 Z574 76),(R (R Z5606 u38 38) u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1637,Z6378,Z1637,Z1637⟩,⟨Z2560,Z7346,Z2560,Z2560⟩,Z3668⟩,⟨⟨(R Z754 u80 80),Z5817,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1839 u40 40),(R Z6544 u28 28),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u53 Z2836 53),Z7639,(R u53 Z2836 53),(R u53 Z2836 53)⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1089,Z6066,Z1089,Z1089⟩,⟨Z2149,(R Z6764 u80 80),Z2149,Z2149⟩,⟨(R Z3121 u116 116),(R Z7830 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z5063 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5120 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z6124,Z1128,Z1128⟩,⟨(R u43 Z2198 43),Z6856,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z363 71),Z5312,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z6278,Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z7059,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3505⟩,⟨⟨(R Z621 u5 5),Z5667,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1703 65),Z6428,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,(R Z7510 u116 116),Z2626,Z2626⟩,Z3778⟩,⟨⟨(R u65 Z854 65),(R Z5972 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6596 u116 116),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2950 121),(R Z7738 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4961⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z6170,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2250 43),Z6890,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3323⟩,⟨⟨(R u65 Z424 65),(R (R Z5459 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1554 29),(R (R Z6312 u28 28) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2448 u107 107),Z7177,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3575⟩,⟨⟨Z683,(R (R Z5716 u38 38) u102 102),Z683,Z683⟩,⟨(R Z1760 u102 102),Z6466,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2664 u116 116),Z7561,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3833⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6004,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u71 Z2021 71),Z6652,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7765 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z5000⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5173 u20 20) u84 84),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u120 Z1223 120),Z6202,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2295,Z6924,Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u76 Z479 76),Z5508,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1600 u93 93),Z6352,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7276 u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3635⟩,⟨⟨(R u7 Z716 7),Z5761,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6508,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u53 Z2738 53),Z7601,(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z3874⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),(R Z6042 u80 80),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6710 u116 116),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z3055 121),(R Z7794 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z5034⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5247 u38 38) u102 102),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1370,Z6238,Z1370,Z1370⟩,⟨Z2345,(R Z6972 u28 28),Z2345,Z2345⟩,Z3427⟩,⟨⟨(R u76 Z581 76),Z5626,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6392,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2570,(R (R Z7360 u28 28) u116 116),Z2570,Z2570⟩,Z3715⟩,⟨⟨(R Z779 u12 12),Z5830,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1848,(R Z6556 u28 28),Z1848,Z1848⟩,⟨(R Z2850 u56 56),(R Z7649 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z1105,Z6080,Z1105,Z1105⟩,⟨(R Z2159 u58 58),(R (R Z6791 u80 80) u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 Z3191 62),(R Z7849 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z5068 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38718 ok38718)
