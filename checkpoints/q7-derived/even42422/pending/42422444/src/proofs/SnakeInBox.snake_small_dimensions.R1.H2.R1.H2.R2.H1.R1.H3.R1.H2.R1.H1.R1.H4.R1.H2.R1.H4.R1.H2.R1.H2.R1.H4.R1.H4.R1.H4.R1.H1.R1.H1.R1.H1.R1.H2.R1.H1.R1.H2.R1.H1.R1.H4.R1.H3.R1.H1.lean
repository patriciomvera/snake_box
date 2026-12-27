import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s20094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103496267847827476) (lf 155653) (lf 155653)) (node (lf 106114751783085) (lf 999910178688843850) (lf 106114751783085) (lf 106114751783085)) (lf 52232909840411) (lf 3277083)) (node (node (lf 11879456909) (lf 909828288926007304) (lf 11879456909) (lf 11879456909)) (node (lf 17114325167) (lf 909828291610361904) (lf 17114325167) (lf 17114325167)) (lf 123710025113761) (lf 3490145)) (node (node (lf 156136825372684) (lf 936825694213242892) (lf 156136825372684) (lf 156136825372684)) (lf 15503794375) (lf 136355080077512) (lf 126454038577176)) (node (node (lf 7046832137) (lf 111063023042582) (lf 7046832137) (lf 7046832137)) (lf 14966989007) (lf 1040507) (lf 139653278580836))) (node (node (node (lf 10000343173) (lf 6493920521460625080328) (lf 10000343173) (lf 10000343173)) (node (lf 12819259559) (lf 7674638258362913259556) (lf 12819259559) (lf 12819259559)) (lf 999920078253801626) (lf 3309867)) (node (node (lf 12013756563) (lf 8560226073697495678984) (lf 12013756563) (lf 12013756563)) (node (lf 106115557105825) (lf 1071953475720118320) (lf 106115557105825) (lf 106115557105825)) (lf 15504007363) (lf 3473785)) (node (node (lf 106113677910169) (lf 909815095591780372) (lf 106113677910169) (lf 106113677910169)) (lf 15638012103) (lf 1941709) (lf 105565599039546)) (node (node (lf 837765199746654370) (lf 7453223280784909303834) (lf 837765199746654370) (lf 837765199746654370)) (lf 123709085573321) (lf 2089087) (lf 116561655005256))) (node (node (node (lf 900803498022609028) (lf 792721504474628104) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105015911211163) (lf 7305703377987562766374) (lf 105015911211163) (lf 105015911211163)) (lf 14832853197) (lf 3522881)) (node (node (lf 1252017190694215698) (lf 7674512144379207122956) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 13624729795) (lf 1044943972181147718) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3506559)) (node (node (lf 12013838499) (lf 792714904183635988) (lf 12013838499) (lf 12013838499)) (lf 14698520779) (lf 974931) (lf 1572928)) (node (node (lf 6936768500368374268044) (lf 909811793030365210) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1794259) (lf 17249018049) (lf 116561923440716))) (node (node (node (lf 1302673) (lf 7453232278088559411208) (lf 1302673) (lf 1302673)) (node (lf 11732696719620923834398) (lf 909818390100131878) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 15101321375) (lf 3539285)) (node (node (lf 101165808427156) (lf 738667310608580620) (lf 101165808427156) (lf 101165808427156)) (lf 14295867525) (lf 57731273498697) (lf 139648178307096)) (node (node (lf 125355869642884) (lf 999883785980035094) (lf 125355869642884) (lf 125355869642884)) (lf 130306155323533) (lf 958549) (lf 126458065109076)) (node (node (lf 7449600047) (lf 909820593955225642) (lf 7449600047) (lf 7449600047)) (lf 1720518) (lf 3162383) (lf 139652607492186)))) (node (node (node (node (lf 548883) (lf 96767761621040) (lf 548883) (lf 548883)) (node (lf 97318457409680) (lf 130852622024792) (lf 97318457409680) (lf 97318457409680)) (lf 104576584816600607743361050) (lf 3490077)) (node (node (lf 14026940553) (lf 7453340364479616499720) (lf 14026940553) (lf 14026940553)) (node (lf 21475369022) (lf 7453340386469849055280) (lf 21475369022) (lf 21475369022)) (lf 1013431976714698912) (lf 3424613)) (node (node (lf 4228112411) (lf 1071933684510818316) (lf 4228112411) (lf 4228112411)) (lf 1646665) (lf 16040878251) (lf 116559775957036)) (node (node (lf 10994520702001000833058) (lf 909835981346619414) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 16040714443) (lf 1711434936395595868) (lf 2080894))) (node (node (node (lf 11074117765) (lf 666607517547266056) (lf 11074117765) (lf 11074117765)) (node (lf 12752191654) (lf 909828290805055524) (lf 12752191654) (lf 12752191654)) (lf 6510321755) (lf 3391803)) (node (node (lf 5704425491) (lf 8781695088973470040072) (lf 5704425491) (lf 5704425491)) (node (lf 141300197630113) (lf 936859785516154954) (lf 141300197630113) (lf 141300197630113)) (lf 1876069) (lf 3219847)) (node (node (lf 123705863905425) (lf 6493992585651732906004) (lf 123705863905425) (lf 123705863905425)) (lf 128106595147913) (lf 15906480301) (lf 119859250413626)) (node (node (lf 24741897609229) (lf 7453250302382673575962) (lf 24741897609229) (lf 24741897609229)) (lf 1008921229322191048) (lf 14093884496544902529086) (lf 123158724870216))) (node (node (node (lf 1155085) (lf 1044923083607834632) (lf 1155085) (lf 1155085)) (node (lf 846779546229620890) (lf 855785095410728998) (lf 846779546229620890) (lf 846779546229620890)) (lf 1008927827197329612) (lf 3227975)) (node (node (lf 1253401) (lf 8781316788803793485836) (lf 1253401) (lf 1253401)) (node (lf 14295834819) (lf 1044949469739286608) (lf 14295834819) (lf 14295834819)) (lf 128108608643271) (lf 94568200896536)) (node (node (lf 15235080355) (lf 101165002588180) (lf 15235080355) (lf 15235080355)) (lf 1679437) (lf 811091) (lf 119860189937736)) (node (node (lf 8707709974640019669132) (lf 1044919782925336602) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14698569875) (lf 3318163) (lf 126457528238156))) (node (node (node (lf 1695903) (lf 8781397851398063046664) (lf 1695903) (lf 1695903)) (node (lf 106115691405471) (lf 999890383050309670) (lf 106115691405471) (lf 106115691405471)) (lf 17114587355) (lf 3359067)) (node (node (lf 1269787) (lf 7453250294686092181516) (lf 1269787) (lf 1269787)) (lf 954875284611940484) (lf 7047274569) (lf 109961363914776)) (node (node (lf 15503515811) (lf 10738139158) (lf 15503515811) (lf 15503515811)) (lf 5436465227) (lf 8523817079) (lf 123159932829786)) (node (node (lf 16040468655) (lf 1044931881311469616) (lf 16040468655) (lf 16040468655)) (lf 66526963769429) (lf 3293455) (lf 126459138850916)))) (node (node (node (node (lf 1335443) (lf 1103492970520854566) (lf 1335443) (lf 1335443)) (node (lf 1532083) (lf 7453232293481722200100) (lf 1532083) (lf 1532083)) (lf 121510733439131) (lf 3260711)) (node (node (lf 7674638256168252833928) (lf 891787498916200456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115691421857) (lf 7674755358550294872112) (lf 106115691421857) (lf 106115691421857)) (lf 1153045214430625952) (lf 3285391)) (node (node (lf 6375858207) (lf 909808493555531796) (lf 6375858207) (lf 6375858207)) (lf 57730333745223) (lf 130857723052202) (lf 139649520484396)) (node (node (lf 96218878664867) (lf 122052099637270) (lf 96218878664867) (lf 96218878664867)) (lf 1712209) (lf 2105533) (lf 126456320278586))) (node (node (node (lf 1351813) (lf 855758700152012808) (lf 1351813) (lf 1351813)) (node (lf 16711622809) (lf 7453340379872779288612) (lf 16711622809) (lf 16711622809)) (lf 6510321749) (lf 3244351)) (node (node (lf 117108257235091) (lf 6051198665889813790732) (lf 117108257235091) (lf 117108257235091)) (node (lf 9445602264933595480224) (lf 999913478834339920) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 128108474425509) (lf 3441021)) (node (node (lf 1008894837821472912) (lf 828753600833699860) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 128107132035209) (lf 16040911023) (lf 136351925076026)) (node (node (lf 103915728511147) (lf 909828290133966874) (lf 103915728511147) (lf 103915728511147)) (lf 1008921229322158224) (lf 140754603065566) (lf 125357748158536))) (node (node (node (lf 94567664820356) (lf 7305649318299359805448) (lf 94567664820356) (lf 94567664820356)) (node (lf 12953559213) (lf 101166210547750) (lf 12953559213) (lf 12953559213)) (lf 53332690034719) (lf 3391821)) (node (node (lf 48929945329673) (lf 693631314334793740) (lf 48929945329673) (lf 48929945329673)) (lf 15369674947) (lf 131407143526599) (lf 112160387203096)) (node (node (lf 1351717) (lf 855765298966937620) (lf 1351717) (lf 1351717)) (lf 12249124504285802504204) (lf 2007267) (lf 116561923440716)) (node (node (lf 3288719399) (lf 909817295420342308) (lf 3288719399) (lf 3288719399)) (lf 102762974726248130400632852) (lf 3178761) (lf 123159530176596))) (node (node (node (lf 1140957193) (lf 7010555456314998652936) (lf 1140957193) (lf 1140957193)) (node (lf 17114341567) (lf 909828291207708714) (lf 17114341567) (lf 17114341567)) (lf 9371954918371161129118) (lf 3539291)) (node (node (lf 120409073868947) (lf 909828289194442764) (lf 120409073868947) (lf 120409073868947)) (lf 1026937276964864132) (lf 8121032777) (lf 9371864807339775852568)) (node (node (lf 2617548809) (lf 90165859352598) (lf 2617548809) (lf 2617548809)) (lf 5302214727) (lf 13872496543863466164312) (lf 139652607492186)) (node (node (lf 12819226791) (lf 909831589071503422) (lf 12819226791) (lf 12819226791)) (lf 66526426865689) (lf 3211543) (lf 139654620758136)))) (node (node (node (node (lf 872488965) (lf 7453115184498247565320) (lf 872488965) (lf 872488965)) (node (lf 12550824083) (lf 765702102512386084) (lf 12550824083) (lf 12550824083)) (lf 122610245001371) (lf 3162411)) (node (node (lf 1812127763) (lf 909801897425715208) (lf 1812127763) (lf 1812127763)) (node (lf 106115691323553) (lf 8781560002974881234992) (lf 106115691323553) (lf 106115691323553)) (lf 1876195) (lf 3375481)) (node (node (lf 12819095707) (lf 738678309751390228) (lf 12819095707) (lf 12819095707)) (lf 48933703852041) (lf 7315693645) (lf 116559775957036)) (node (node (lf 12550774955) (lf 101165808435226) (lf 12550774955) (lf 12550774955)) (lf 12396576851988690042896) (lf 1941725) (lf 116561118134336))) (node (node (node (lf 9740205143287027277828) (lf 7453178234893030866952) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11585104751532957909018) (lf 828755801064947750) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 761941) (lf 3375425)) (node (node (lf 954846693886673028) (lf 828743704692031500) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630403) (lf 999903577189843006) (lf 1630403) (lf 1630403)) (lf 9003074085041039229092) (lf 3359103)) (node (node (lf 2885984291) (lf 7453250299084138692628) (lf 2885984291) (lf 2885984291)) (lf 120410416455883) (lf 140203773452463) (lf 116561118134336)) (node (node (lf 97318390243469) (lf 855768597501820954) (lf 97318390243469) (lf 97318390243469)) (lf 1745107) (lf 17249067257) (lf 136352864600136))) (node (node (node (lf 253969) (lf 8560027915313891016712) (lf 253969) (lf 253969)) (node (lf 35738356244511) (lf 7453340380972290916390) (lf 35738356244511) (lf 35738356244511)) (lf 123710025195727) (lf 3342673)) (node (node (lf 101715094446217) (lf 909815095054909452) (lf 101715094446217) (lf 101715094446217)) (lf 15369674953) (lf 1044962122311188646) (lf 125354526933016)) (node (node (lf 94569074278532) (lf 1071938082557329428) (lf 94569074278532) (lf 94569074278532)) (lf 13758980237) (lf 1728691) (lf 136353133035596)) (node (node (lf 4228243499) (lf 101166211137574) (lf 4228243499) (lf 4228243499)) (lf 1098999269653364884) (lf 3178765) (lf 139652204838996))) (node (node (node (lf 5435957257) (lf 792708307113869320) (lf 5435957257) (lf 5435957257)) (node (lf 12819325087) (lf 999892582073565226) (lf 12819325087) (lf 12819325087)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 119859250946194) (lf 855760900920426508) (lf 119859250946194) (lf 119859250946194)) (lf 1468229558850879559) (lf 136904835899593) (lf 9371900836136794882072)) (node (node (lf 7046750217) (lf 909820588183601174) (lf 7046750217) (lf 7046750217)) (lf 7449731143) (lf 141303956185273) (lf 136354475212896)) (node (node (lf 1450033) (lf 909835987118014534) (lf 1450033) (lf 1450033)) (lf 66526426767385) (lf 3326231) (lf 1103472078591655956))))) (node (node (node (node (node (lf 286725) (lf 1103503964429336596) (lf 286725) (lf 286725)) (node (lf 106114751766673) (lf 1044946174962630730) (lf 106114751766673) (lf 106114751766673)) (lf 104576584825608357357961290) (lf 3375389)) (node (node (lf 14026940557) (lf 936849886690279432) (lf 14026940557) (lf 14026940557)) (node (lf 17114325151) (lf 936849889374634032) (lf 17114325151) (lf 17114325151)) (lf 123709890896033) (lf 3514795)) (node (node (lf 156136825323532) (lf 8781587004781436207116) (lf 156136825323532) (lf 156136825323532)) (lf 15503777987) (lf 15906660555) (lf 9371981900930087698456)) (node (node (lf 1333122666856742920) (lf 12348751894) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 16040730831) (lf 1007707) (lf 1884262))) (node (node (node (lf 11074084997) (lf 828743704423596040) (lf 11074084997) (lf 11074084997)) (node (lf 104465954128038) (lf 792723700276658212) (lf 104465954128038) (lf 104465954128038)) (lf 990912328639266970) (lf 3391789)) (node (node (lf 14161240211) (lf 999873890375893000) (lf 14161240211) (lf 14161240211)) (node (lf 106115288670369) (lf 909831590682116158) (lf 106115288670369) (lf 106115288670369)) (lf 15504007331) (lf 3506553)) (node (node (lf 123705863954585) (lf 936836693356052500) (lf 123705863954585) (lf 123705863954585)) (lf 13490512009) (lf 1941677) (lf 109963645616186)) (node (node (lf 1417261) (lf 828753601236353050) (lf 1417261) (lf 1417261)) (lf 123709085556937) (lf 69826975096895) (lf 9150539933640156676168))) (node (node (node (lf 109960827576452) (lf 101165808287752) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816351084699) (lf 7453277330577507614758) (lf 102816351084699) (lf 102816351084699)) (lf 15101305045) (lf 3547567)) (node (node (lf 152833727062034) (lf 666609716570521612) (lf 152833727062034) (lf 152833727062034)) (node (lf 14161600707) (lf 999910174259609674) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 3539327)) (node (node (lf 15235063971) (lf 8560081965106489327636) (lf 15235063971) (lf 15235063971)) (lf 14698537163) (lf 974899) (lf 136352327729216)) (node (node (lf 8707709976289488486564) (lf 8560199061995336056858) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728707) (lf 17248821441) (lf 9371900864724097204300))) (node (node (node (lf 1433745) (lf 7674593206973476683784) (lf 1433745) (lf 1433745)) (node (lf 11732696719070832476190) (lf 8560199068592405823526) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 140202833862863) (lf 3178841)) (node (node (lf 101165338624136) (lf 828753600296828940) (lf 101165338624136) (lf 101165338624136)) (lf 15369609349) (lf 7047274597) (lf 105563317338136)) (node (node (lf 1368103) (lf 90170691190806) (lf 1368103) (lf 1368103)) (lf 14832738445) (lf 2040053) (lf 1736788)) (node (node (lf 11879702699) (lf 93469226500138) (lf 11879702699) (lf 11879702699)) (lf 1818822) (lf 3211535) (lf 9371981940512506298464)))) (node (node (node (node (lf 1204357) (lf 134703731703882) (lf 1204357) (lf 1204357)) (node (lf 105564995960976) (lf 6494001601647080685604) (lf 105564995960976) (lf 105564995960976)) (lf 122610379350219) (lf 3522845)) (node (node (lf 11879587985) (lf 855758701897170952) (lf 11879587985) (lf 11879587985)) (node (lf 21475369008) (lf 855780692129726512) (lf 21475369008) (lf 21475369008)) (lf 1153045214564941984) (lf 3457381)) (node (node (lf 6375596059) (lf 87970862514196) (lf 6375596059) (lf 6375596059)) (lf 48933703852103) (lf 16040681643) (lf 123156845821996)) (node (node (lf 1342097980676988962) (lf 936859778536783894) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14966972615) (lf 2105589) (lf 139654620758136))) (node (node (node (lf 1155205) (lf 8559955857719852957704) (lf 1155205) (lf 1155205)) (node (lf 12752142502) (lf 936849888569327652) (lf 12752142502) (lf 12752142502)) (lf 6241869909) (lf 3506491)) (node (node (lf 5704458261) (lf 666609712141336588) (lf 5704458261) (lf 5704458261)) (node (lf 7121298999747529801888) (lf 999910180299456586) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13134604257418583777378) (lf 3375485)) (node (node (lf 123708011454617) (lf 828752501322055700) (lf 123708011454617) (lf 123708011454617)) (lf 15638077641) (lf 1957999) (lf 123157785346106)) (node (node (lf 26941055082509) (lf 765696604954247194) (lf 26941055082509) (lf 26941055082509)) (lf 8265082710607389065360) (lf 14093884496544902398014) (lf 9150593976835685220424))) (node (node (node (lf 5167751181) (lf 6125057697579801018376) (lf 5167751181) (lf 5167751181)) (node (lf 855786745484361882) (lf 891813892429758502) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826911) (lf 3260743)) (node (node (lf 13745439023113) (lf 909804095509020684) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369576643) (lf 1071971067906162768) (lf 15369576643) (lf 15369576643)) (lf 131407277777095) (lf 102264782405656)) (node (node (lf 12013887651) (lf 999900282278887444) (lf 12013887651) (lf 12013887651)) (lf 59928820162635) (lf 811059) (lf 123158724870216)) (node (node (lf 8707709976289488437388) (lf 1071941381092212762) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1744981) (lf 3350935) (lf 9371981929517390020684))) (node (node (node (lf 1695919) (lf 7453250292487068925960) (lf 1695919) (lf 1695919)) (node (lf 140200686117051) (lf 1044926379995103270) (lf 140200686117051) (lf 140200686117051)) (lf 14967070879) (lf 3391835)) (node (node (lf 6107389979) (lf 765688908372852748) (lf 6107389979) (lf 6107389979)) (lf 1026932878649868420) (lf 66527500738633) (lf 9150485864056349065240)) (node (node (lf 15503581351) (lf 127554087092246) (lf 15503581351) (lf 15503581351)) (lf 5436465223) (lf 8121147495) (lf 126458467762266)) (node (node (lf 11745452199) (lf 111063023747146) (lf 11745452199) (lf 11745452199)) (lf 53332287332377) (lf 3326223) (lf 136354743648356)))) (node (node (node (node (lf 1597587) (lf 1103492971191943216) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 747687704002871332) (lf 1466531) (lf 1466531)) (lf 121510733373595) (lf 3309863)) (node (node (lf 1204243) (lf 8560181037701221892104) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 909823887658270768) (lf 106115691389105) (lf 106115691389105)) (lf 1859683) (lf 3482023)) (node (node (lf 10805829787) (lf 81369766215700) (lf 10805829787) (lf 10805829787)) (lf 48933166964745) (lf 129757540335786) (lf 112161729380396)) (node (node (lf 11745468587) (lf 130849266401302) (lf 11745468587) (lf 11745468587)) (lf 44535523156041) (lf 2007277) (lf 136351925076026))) (node (node (node (lf 1677860873) (lf 909801896485765128) (lf 1677860873) (lf 1677860873)) (node (lf 136352328261784) (lf 909817290588504100) (lf 136352328261784) (lf 136352328261784)) (lf 6510321741) (lf 3277119)) (node (node (lf 117108257235077) (lf 6124985642184786214924) (lf 117108257235077) (lf 117108257235077)) (node (lf 9445602264933327044768) (lf 1044949475108126800) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15369789605) (lf 3473789)) (node (node (lf 1008911880453079192) (lf 7453232284685629177876) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1044949476249747592) (lf 17114718415) (lf 139650460008506)) (node (node (lf 97318390292621) (lf 936849887898239002) (lf 97318390292621) (lf 97318390292621)) (lf 1008921229187940496) (lf 140754603065534) (lf 9150611991234194735176))) (node (node (node (lf 112159850864772) (lf 7453223270889304653832) (lf 112159850864772) (lf 112159850864772)) (node (lf 105565801365676) (lf 999900283486847014) (lf 105565801365676) (lf 105565801365676)) (lf 69825364451407) (lf 3178833)) (node (node (lf 1261056275853246472) (lf 738678309214519308) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 14295867593) (lf 127008828350631) (lf 116558433779736)) (node (node (lf 6778363941) (lf 909808494495481876) (lf 6778363941) (lf 6778363941)) (lf 14027432139) (lf 2007251) (lf 123158993305676)) (node (node (lf 4228259887) (lf 90170691616804) (lf 4228259887) (lf 4228259887)) (lf 12544308438262711230484) (lf 3227913) (lf 9150593983432754987092))) (node (node (node (lf 3288473613) (lf 7305703361494888349704) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117039) (lf 7674755355251759988778) (lf 140200686117039) (lf 140200686117039)) (lf 1843297) (lf 3162463)) (node (node (lf 102265185853586) (lf 936849886958714892) (lf 102265185853586) (lf 102265185853586)) (lf 1630279) (lf 136904835916005) (lf 8265096191712208519192)) (node (node (lf 7046750245) (lf 1044925280483049494) (lf 7046750245) (lf 7046750245)) (lf 6375989323) (lf 1693419988264583272) (lf 125359358771296)) (node (node (lf 16040452263) (lf 936853186835775550) (lf 16040452263) (lf 16040452263)) (lf 66526963769417) (lf 3227927) (lf 1103463281693196296)))) (node (node (node (node (lf 1409359877) (lf 630578720528236552) (lf 1409359877) (lf 1409359877)) (node (lf 12819308723) (lf 828759099465662500) (lf 12819308723) (lf 12819308723)) (lf 120410684874907) (lf 3195179)) (node (node (lf 10403094675) (lf 8191264170624869285896) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744817) (lf 936845485422542896) (lf 141300197744817) (lf 141300197744817)) (lf 15369789635) (lf 3408249)) (node (node (lf 14966579355) (lf 747685509006147604) (lf 14966579355) (lf 14966579355)) (lf 57729796874249) (lf 7315693613) (lf 125355869110316)) (node (node (lf 102816082649251) (lf 909815095994433562) (lf 102816082649251) (lf 102816082649251)) (lf 12396644407632502292496) (lf 1941693) (lf 125357211287616))) (node (node (node (lf 110511187370117) (lf 693629115311538184) (lf 110511187370117) (lf 110511187370117)) (node (lf 11585104751532957843482) (lf 7453250308979743342630) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 761933) (lf 3408193)) (node (node (lf 116558232961156) (lf 7010429357724455305228) (lf 116558232961156) (lf 116558232961156)) (node (lf 1663171) (lf 1044939574134636606) (lf 1663171) (lf 1663171)) (lf 1892455) (lf 3383707)) (node (node (lf 2886000675) (lf 765693306419363860) (lf 2886000675) (lf 2886000675)) (lf 13893214411) (lf 1144045712428351662) (lf 119859653066816)) (node (node (lf 103915728511117) (lf 8191210137324945391642) (lf 103915728511117) (lf 103915728511117)) (lf 14698586323) (lf 17249067233) (lf 139651399532616))) (node (node (node (lf 385041) (lf 6494001586253917896712) (lf 385041) (lf 385041)) (node (lf 69823350956091) (lf 855775194571587622) (lf 69823350956091) (lf 69823350956091)) (lf 140202833862875) (lf 3391829)) (node (node (lf 101715631349897) (lf 936836692819181580) (lf 101715631349897) (lf 101715631349897)) (lf 14295834757) (lf 1071983720075411622) (lf 126454038577176)) (node (node (lf 125355869642914) (lf 855768595756695574) (lf 125355869642914) (lf 125355869642914)) (lf 14832771277) (lf 134155586912434) (lf 139651667968076)) (node (node (lf 7449468971) (lf 909818394931970086) (lf 7449468971) (lf 7449468971)) (lf 14967005383) (lf 3195149) (lf 9372062998708729348180))) (node (node (node (lf 5436219409) (lf 8560081958509419560968) (lf 5436219409) (lf 5436219409)) (node (lf 17114325179) (lf 1044928579018358826) (lf 17114325179) (lf 17114325179)) (lf 1585320401457348688) (lf 3342687)) (node (node (lf 981886983952621714) (lf 7674755338759085572108) (lf 981886983952621714) (lf 981886983952621714)) (lf 1468229558850871362) (lf 136355080093924) (lf 123155503644696)) (node (node (lf 3288637449) (lf 93464394285078) (lf 3288637449) (lf 3288637449)) (lf 7449862223) (lf 140754200461544) (lf 139653010145376)) (node (node (lf 4362477613) (lf 108862389289030) (lf 4362477613) (lf 4362477613)) (lf 12691792317210304249880) (lf 3424537) (lf 1103478675661520916))))) (node (node (node (node (node (lf 548869) (lf 1103509461987557396) (lf 548869) (lf 548869)) (node (lf 864788446912544912) (lf 1071967772726902858) (lf 864788446912544912) (lf 864788446912544912)) (lf 104576584825608357357961242) (lf 3391773)) (node (node (lf 10805715081) (lf 101164197281800) (lf 10805715081) (lf 10805715081)) (node (lf 9371810785588751483038) (lf 101166881636400) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 141302345375905) (lf 3539297)) (node (node (lf 1302559) (lf 999876089399148556) (lf 1302559) (lf 1302559)) (lf 15503843527) (lf 15906463915) (lf 136349643374616)) (node (node (lf 1333122667527847944) (lf 104459510726678) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 13893198023) (lf 1007675) (lf 139653412798566))) (node (node (node (lf 1122437) (lf 7010429355525432049672) (lf 1122437) (lf 1122437)) (node (lf 12752191666) (lf 8560081973902582349860) (lf 12752191666) (lf 12752191666)) (lf 999919527894007962) (lf 3457325)) (node (node (lf 945853788618653843) (lf 1044909887320686600) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 141300197695665) (lf 936857586492899398) (lf 141300197695665) (lf 141300197695665)) (lf 1859779) (lf 3539321)) (node (node (lf 123708011454623) (lf 87970863054868) (lf 123708011454623) (lf 123708011454623)) (lf 128107132035271) (lf 15906676941) (lf 112162668904506)) (node (node (lf 26941055131685) (lf 7453232287984164061210) (lf 26941055131685) (lf 26941055131685)) (lf 123709085556881) (lf 69826438225983) (lf 9371900862525073948744))) (node (node (node (lf 109961364447364) (lf 909815094786473992) (lf 109961364447364) (lf 109961364447364)) (node (lf 855787295844221098) (lf 792724799788285990) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101305037) (lf 3162439)) (node (node (lf 152834129723415) (lf 8191020978444014092300) (lf 152834129723415) (lf 152834129723415)) (node (lf 15235342531) (lf 1044946171204403274) (lf 15235342531) (lf 15235342531)) (lf 108203214782563847118798918) (lf 94568200896536)) (node (node (lf 11476983971) (lf 855785094202769428) (lf 11476983971) (lf 11476983971)) (lf 14698504387) (lf 1007715) (lf 139650862661696)) (node (node (lf 8707655931444491223180) (lf 936833390794637338) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728659) (lf 1157564758855778496) (lf 8265123241897275113548))) (node (node (node (lf 1695889) (lf 747672310840082440) (lf 1695889) (lf 1695889)) (node (lf 12953575611) (lf 936839987864404006) (lf 12953575611) (lf 12953575611)) (lf 140202833862815) (lf 3227993)) (node (node (lf 101165808427144) (lf 7453232280287582666764) (lf 101165808427144) (lf 101165808427144)) (lf 15369674885) (lf 66527500755017) (lf 7822320290746845429784)) (node (node (lf 1324114368627269666) (lf 12349341718) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 8707854109071898132620) (lf 2007269) (lf 136353669906516)) (node (node (lf 11879702695) (lf 101166882226224) (lf 11879702695) (lf 11879702695)) (lf 14899888326) (lf 3244303) (lf 136354475212896)))) (node (node (node (node (lf 1335429) (lf 792723702625468452) (lf 1335429) (lf 1335429)) (node (lf 105564995944592) (lf 828753601907441700) (lf 105564995944592) (lf 105564995944592)) (lf 122610379350171) (lf 3211559)) (node (node (lf 14027071633) (lf 8781505937789120135176) (lf 14027071633) (lf 14027071633)) (node (lf 106115691421881) (lf 7453376415266868084784) (lf 106115691421881) (lf 106115691421881)) (lf 9445746397716005126304) (lf 3506533)) (node (node (lf 4228112407) (lf 101165002047508) (lf 4228112407) (lf 4228112407)) (lf 57729796874311) (lf 130857723248842) (lf 1409068)) (node (node (lf 1342104577880981547) (lf 111056580591638) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 16040714439) (lf 2105581) (lf 9150566947541339553850))) (node (node (node (lf 11074183301) (lf 87970057207816) (lf 11074183301) (lf 11074183301)) (node (lf 12953526425) (lf 101166076330020) (lf 12953526425) (lf 12953526425)) (lf 6241869901) (lf 3522875)) (node (node (lf 5704425477) (lf 5682263784414951669772) (lf 5704425477) (lf 5704425477)) (node (lf 9445602264933595545776) (lf 1044946176573243466) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 107598678076773038304280612) (lf 3391869)) (node (node (lf 123708011454609) (lf 738671708655091732) (lf 123708011454609) (lf 123708011454609)) (lf 14027399305) (lf 17114718439) (lf 125356808634426)) (node (node (lf 11068532857727317475340) (lf 7453277323980437848090) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 941365585509941392) (lf 141304358887615) (lf 9371954905720602493000))) (node (node (node (lf 9887797121270329483268) (lf 6493992579054663139336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12953559227) (lf 909828290939273254) (lf 12953559227) (lf 12953559227)) (lf 53332690034767) (lf 3342663)) (node (node (lf 48929945346069) (lf 76971719704588) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295867587) (lf 1071978764487606360) (lf 14295867587) (lf 14295867587)) (lf 131407277777063) (lf 105563317338136)) (node (node (lf 15235113123) (lf 1071957876316946452) (lf 15235113123) (lf 15235113123)) (lf 44535388921869) (lf 679987) (lf 1638472)) (node (node (lf 1433647) (lf 747687708834709540) (lf 1433647) (lf 1433647)) (lf 48933972369429) (lf 3514795) (lf 136353133035596))) (node (node (node (lf 113261375897744) (lf 765686709349597192) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953575599) (lf 7453277332776530870314) (lf 12953575599) (lf 12953575599)) (lf 17114587343) (lf 3440987)) (node (node (lf 10404369013426501148690) (lf 7453277316283856453644) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1026937276696379524) (lf 8121032805) (lf 9371846792941266337816)) (node (node (lf 126455515504802) (lf 792723697592205334) (lf 126455515504802) (lf 126455515504802)) (lf 6376005711) (lf 8523800679) (lf 1785946)) (node (node (lf 12819226795) (lf 12349341784) (lf 12819226795) (lf 12819226795)) (lf 66526426865737) (lf 3195157) (lf 139653278580836)))) (node (node (node (node (lf 1597603) (lf 5460866824533992112136) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 8560036937906308562980) (lf 1466515) (lf 1466515)) (lf 122610245066955) (lf 3408169)) (node (node (lf 1543675923) (lf 8781541966586139164680) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389089) (lf 8191264192615101841456) (lf 106115691389089) (lf 106115691389089)) (lf 6913040483) (lf 3359091)) (node (node (lf 12819112095) (lf 7453178241490100633620) (lf 12819112095) (lf 12819112095)) (lf 57729259986953) (lf 130857051963562) (lf 9150503889449974857772)) (node (node (lf 102815948431523) (lf 738678310154043418) (lf 102815948431523) (lf 102815948431523)) (lf 53331750395977) (lf 2007261) (lf 7822338327135587500096))) (node (node (node (lf 4899086345) (lf 74772696449032) (lf 4899086345) (lf 4899086345)) (node (lf 34638576050203) (lf 999889283538681892) (lf 34638576050203) (lf 34638576050203)) (lf 794717) (lf 3309887)) (node (node (lf 83572884127876) (lf 6272559594774731063308) (lf 83572884127876) (lf 83572884127876)) (node (lf 9445602263833815416992) (lf 909831584239665214) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15906709733) (lf 3506557)) (node (node (lf 1008911880453079184) (lf 747678907909849108) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1663051) (lf 17114718383) (lf 109964048269376)) (node (node (lf 103915460059277) (lf 101165405241370) (lf 103915460059277) (lf 103915460059277)) (lf 1728595) (lf 140754602934462) (lf 126457259802696))) (node (node (node (lf 918828891648401540) (lf 7674584199774221926408) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564735) (lf 1044936279760633894) (lf 1564735) (lf 1564735)) (lf 12913153249393756454942) (lf 3211601)) (node (node (lf 88520954912905) (lf 747685508469276684) (lf 88520954912905) (lf 88520954912905)) (lf 15369609417) (lf 131407143297191) (lf 119856968712216)) (node (node (lf 125905692565667) (lf 936830092259754004) (lf 125905692565667) (lf 125905692565667)) (lf 114912724082829) (lf 1859795) (lf 125358016593996)) (node (node (lf 7449485359) (lf 1044925284241702948) (lf 7449485359) (lf 7449485359)) (lf 14295916693) (lf 3260681) (lf 9371954912317672259668))) (node (node (node (lf 5435957261) (lf 7453277314084833198088) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117023) (lf 909820589123387434) (lf 140200686117023) (lf 140200686117023)) (lf 53332690018385) (lf 3244383)) (node (node (lf 119857371898002) (lf 101164465717260) (lf 119857371898002) (lf 119857371898002)) (lf 1468216364308684866) (lf 128108608659657) (lf 116558433779736)) (node (node (lf 3288653833) (lf 101166210138134) (lf 3288653833) (lf 3288653833)) (lf 7449731147) (lf 1693419988264583256) (lf 126458870415456)) (node (node (lf 16040583343) (lf 104464342777918) (lf 16040583343) (lf 16040583343)) (lf 53332287234073) (lf 3277079) (lf 1103492968507588616)))) (node (node (node (node (lf 2483101701) (lf 720657313366704136) (lf 2483101701) (lf 2483101701)) (node (lf 12416606375) (lf 7305703376888051138596) (lf 12416606375) (lf 12416606375)) (lf 999920078253867210) (lf 3244331)) (node (node (lf 12013707411) (lf 8781559980984648679432) (lf 12013707411) (lf 12013707411)) (node (lf 106115557171377) (lf 999895880608448560) (lf 106115557171377) (lf 106115557171377)) (lf 15369789603) (lf 3424633)) (node (node (lf 14966841503) (lf 792721505279934484) (lf 14966841503) (lf 14966841503)) (lf 57730333745161) (lf 7315497005) (lf 9150611975841031946284)) (node (node (lf 12550791339) (lf 936836693758705690) (lf 12550791339) (lf 12550791339)) (lf 12396644407632502259728) (lf 1810621) (lf 8265060189303468556360))) (node (node (node (lf 110511187435657) (lf 738678308946083848) (lf 110511187435657) (lf 110511187435657)) (node (lf 11585104749883086422042) (lf 765703202024013862) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15101305051) (lf 3440961)) (node (node (lf 116558434312324) (lf 7305577262904345001996) (lf 116558434312324) (lf 116558434312324)) (node (lf 1728707) (lf 936857580050448454) (lf 1728707) (lf 1728707)) (lf 61029942616135) (lf 3408255)) (node (node (lf 11208532131) (lf 828759098391920660) (lf 11208532131) (lf 11208532131)) (lf 120410282221763) (lf 1007735) (lf 123158187999296)) (node (node (lf 130304007577741) (lf 891797394520850458) (lf 130304007577741) (lf 130304007577741)) (lf 14295916739) (lf 17249067201) (lf 9372062992111659581512))) (node (node (node (lf 647215) (lf 828753600028393480) (lf 647215) (lf 647215)) (node (lf 11732417495893935505438) (lf 8560181054193896308774) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101321423) (lf 3424597)) (node (node (lf 828750302635262088) (lf 87970326183948) (lf 828750302635262088) (lf 828750302635262088)) (lf 15369576581) (lf 1908841) (lf 1245208)) (node (node (lf 125355399856260) (lf 909811792090447894) (lf 125355399856260) (lf 125355399856260)) (lf 15906513101) (lf 991349) (lf 119860995244116)) (node (node (lf 4228243495) (lf 91270203244582) (lf 4228243495) (lf 4228243495)) (lf 14899888326) (lf 3244301) (lf 126458467762266))) (node (node (node (lf 9731940489) (lf 8781442887394336833544) (lf 9731940489) (lf 9731940489)) (node (lf 140200551866543) (lf 1071950177185234986) (lf 140200551866543) (lf 140200551866543)) (lf 1585320401323098192) (lf 3408225)) (node (node (lf 1812111373) (lf 909804096448970764) (lf 1812111373) (lf 1812111373)) (lf 13490512067) (lf 128108541542600) (lf 9150593950447406153752)) (node (node (lf 7046832165) (lf 909823886718533654) (lf 7046832165) (lf 7046832165)) (lf 14027448523) (lf 140754200461496) (lf 1867876)) (node (node (lf 3288702993) (lf 936859783905542218) (lf 3288702993) (lf 3288702993)) (lf 12691900407449987383320) (lf 3195163) (lf 1103486372243030036))))) (node (node (node (node (node (lf 286739) (lf 1103512760522489876) (lf 286739) (lf 286739)) (node (lf 105564995961004) (lf 127554087092312) (lf 105564995961004) (lf 105564995961004)) (lf 104576584825608357357895706) (lf 3440925)) (node (node (lf 11879456905) (lf 1044936277747367944) (lf 11879456905) (lf 11879456905)) (node (lf 1581121) (lf 1044936280431722544) (lf 1581121) (lf 1581121)) (lf 1153045214564942032) (lf 3391845)) (node (node (lf 2080595991) (lf 1044912086343942156) (lf 2080595991) (lf 2080595991)) (lf 1035941177416278210) (lf 16040878283) (lf 105564659515436)) (node (node (lf 1400875) (lf 999903577189629974) (lf 1400875) (lf 1400875)) (lf 14966972619) (lf 1007725) (lf 2031736))) (node (node (node (lf 10000375941) (lf 7453151213295266594824) (lf 10000375941) (lf 10000375941)) (node (lf 12349489318) (lf 891813892295540772) (lf 12349489318) (lf 12349489318)) (lf 1810525) (lf 3359035)) (node (node (lf 1220629) (lf 1071931485487562760) (lf 1220629) (lf 1220629)) (node (lf 141300197695649) (lf 108863999901766) (lf 141300197695649) (lf 141300197695649)) (lf 1859747) (lf 3187075)) (node (node (lf 106113677861009) (lf 1044923084413141012) (lf 106113677861009) (lf 106113677861009)) (lf 114912455614601) (lf 15906676909) (lf 116560715481146)) (node (node (lf 26941055131661) (lf 747682206444732442) (lf 26941055131661) (lf 26941055131661)) (lf 123709085524113) (lf 14093884496544902529118) (lf 119860189937736))) (node (node (node (lf 109961364504713) (lf 87970057748488) (lf 109961364504713) (lf 109961364504713)) (node (lf 855787295844221082) (lf 8560081975002093977638) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832804045) (lf 3211591)) (node (node (lf 152834129715218) (lf 8559955859918876213260) (lf 152834129715218) (lf 152834129715218)) (node (lf 14161633475) (lf 1071967769371279434) (lf 14161633475) (lf 14161633475)) (lf 108203214755541699262988326) (lf 7084324427007554584600)) (node (node (lf 12013854883) (lf 909828289731313684) (lf 12013854883) (lf 12013854883)) (lf 981897982156300482) (lf 1007699) (lf 116561655005256)) (node (node (lf 8707709976289488486540) (lf 999883785980543002) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14698569923) (lf 3252619) (lf 125358016593996))) (node (node (node (lf 1433759) (lf 8560036922513145774088) (lf 1433759) (lf 1433759)) (node (lf 106115691405487) (lf 8560226090190170095654) (lf 106115691405487) (lf 106115691405487)) (lf 14967070927) (lf 3277145)) (node (node (lf 828750302635262088) (lf 747674509863337996) (lf 828750302635262088) (lf 828750302635262088)) (lf 1026937276964864194) (lf 8121032807) (lf 8265042148516679974936)) (node (node (lf 11745419427) (lf 111061412429846) (lf 11745419427) (lf 11745419427)) (lf 1695823) (lf 2007253) (lf 139652204838996)) (node (node (lf 12819243183) (lf 909823892490108976) (lf 12819243183) (lf 12819243183)) (lf 53332287332425) (lf 3260687) (lf 9372063005305799114848)))) (node (node (node (node (lf 1597573) (lf 134702523793446) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 7305658340891777351716) (lf 1466419) (lf 1466419)) (lf 121510733439179) (lf 3227943)) (node (node (lf 14027202705) (lf 7674737322161552801800) (lf 14027202705) (lf 14027202705)) (node (lf 106115691421873) (lf 8560181059691454447664) (lf 106115691421873) (lf 106115691421873)) (lf 1153045214564843680) (lf 3457383)) (node (node (lf 6375596055) (lf 855765297221779476) (lf 6375596055) (lf 6375596055)) (lf 44535120453641) (lf 130857723248810) (lf 136350985551916)) (node (node (lf 1342104577880973346) (lf 114355115524118) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 16040845519) (lf 2105565) (lf 9371927876426256826426))) (node (node (node (lf 1220741) (lf 101164196741128) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 1044936279626416164) (lf 16711688377) (lf 16711688377)) (lf 761947) (lf 3211583)) (node (node (lf 10182981044251920580612) (lf 720657313635139596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9445602264933595545760) (lf 114361558040656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13134604257418583777316) (lf 3416479)) (node (node (lf 864779649745617040) (lf 6494001592850987663380) (lf 864779649745617040) (lf 864779649745617040)) (lf 15638012041) (lf 16040911055) (lf 1523770)) (node (node (lf 97318390292645) (lf 792718202718519322) (lf 97318390292645) (lf 97318390292645)) (lf 1008921229322190992) (lf 140203773386943) (lf 8486529204579442917448))) (node (node (node (lf 112711552868493) (lf 828752500516749320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107373) (lf 936849888703545382) (lf 12685107373) (lf 12685107373)) (lf 69825498701915) (lf 3195211)) (node (node (lf 48929945346057) (lf 7453178237092054122508) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369609411) (lf 1071984262045827160) (lf 15369609411) (lf 15369609411)) (lf 128108608413863) (lf 109961363914776)) (node (node (lf 8338730055520019054755) (lf 7453340371076686266388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 59928551710733) (lf 111830139851395718072385586) (lf 136352864600136)) (node (node (lf 3288719403) (lf 792723705108496420) (lf 3288719403) (lf 3288719403)) (lf 12544308438262711230546) (lf 3383707) (lf 119860995244116))) (node (node (node (lf 1187857) (lf 828759097586614280) (lf 1187857) (lf 1187857)) (node (lf 12953575583) (lf 792726998811541546) (lf 12953575583) (lf 12953575583)) (lf 17114587295) (lf 3490139)) (node (node (lf 120409073901723) (lf 792710506137124876) (lf 120409073901723) (lf 120409073901723)) (lf 1026937276964814980) (lf 7047258185) (lf 112160387203096)) (node (node (lf 3288653861) (lf 909817289648668694) (lf 3288653861) (lf 3288653861)) (lf 7449747535) (lf 2039929) (lf 136354072559706)) (node (node (lf 16040452267) (lf 127555698163816) (lf 16040452267) (lf 16040452267)) (lf 48933972287513) (lf 3162391) (lf 136354877866086)))) (node (node (node (node (lf 106663500726404) (lf 720652915320127496) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824099) (lf 7453250307880231714852) (lf 12550824099) (lf 12550824099)) (lf 122610245066907) (lf 3457321)) (node (node (lf 1812111379) (lf 7674755336560062316552) (lf 1812111379) (lf 1812111379)) (node (lf 141300197744825) (lf 8560199074089963962416) (lf 141300197744825) (lf 141300197744825)) (lf 15504023779) (lf 3252619)) (node (node (lf 14966595743) (lf 693635712381304852) (lf 14966595743) (lf 14966595743)) (lf 57730333810761) (lf 1941613) (lf 8043735273822407524396)) (node (node (lf 11611234467) (lf 747685509408800794) (lf 11611234467) (lf 11611234467)) (lf 101553310987325458780586000) (lf 2007229) (lf 8265060184905422045248))) (node (node (node (lf 4899151881) (lf 720660611901636616) (lf 4899151881) (lf 4899151881)) (node (lf 11585104751532957909034) (lf 1044925280483475492) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6241820749) (lf 3350935)) (node (node (lf 116558434312338) (lf 6493920523659648335884) (lf 116558434312338) (lf 116558434312338)) (node (lf 5033746499) (lf 936853182003937342) (lf 5033746499) (lf 5033746499)) (lf 15638241445) (lf 3539325)) (node (node (lf 1008911880453030032) (lf 8560036929110215540756) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1486230763086635074) (lf 140203773452495) (lf 112163071557696)) (node (node (lf 103915728511141) (lf 7453340374375221149722) (lf 103915728511141) (lf 103915728511141)) (lf 6107603027) (lf 140203706269886) (lf 9371981927318366765128))) (node (node (node (lf 112161729912964) (lf 738665111585325064) (lf 112161729912964) (lf 112161729912964)) (node (lf 35738356244527) (lf 1071957877524906022) (lf 35738356244527) (lf 35738356244527)) (lf 15101321435) (lf 3244369)) (node (node (lf 101715631349909) (lf 101165808320524) (lf 101715631349909) (lf 101715631349909)) (lf 13758963845) (lf 1071984270166999206) (lf 123155503644696)) (node (node (lf 125905692565637) (lf 999880487445659668) (lf 125905692565637) (lf 125905692565637)) (lf 14832738507) (lf 1859763) (lf 1671244)) (node (node (lf 3154468903) (lf 792724804620124198) (lf 3154468903) (lf 3154468903)) (lf 14832803989) (lf 3326217) (lf 9371981933915436531796))) (node (node (node (lf 3288473609) (lf 7674638242969750470664) (lf 3288473609) (lf 3288473609)) (node (lf 12819325103) (lf 8560199070791429079082) (lf 12819325103) (lf 12819325103)) (lf 12986944728738600517712) (lf 3277151)) (node (node (lf 119859250970779) (lf 7453340366678639755276) (lf 119859250970779) (lf 119859250970779)) (lf 12027736546106405347394) (lf 136904835915977) (lf 9150539907251877609496)) (node (node (lf 7046832167) (lf 909818389160312854) (lf 7046832167) (lf 7046832167)) (lf 6375989319) (lf 1693419988130267224) (lf 1835104)) (node (node (lf 8781505959783715651750) (lf 999903581619077182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526963769369) (lf 3293463) (lf 1103463281961631756)))) (node (node (node (node (lf 9463472261) (lf 6124985639985762959368) (lf 9463472261) (lf 9463472261)) (node (lf 12819308711) (lf 7453277329477995986980) (lf 12819308711) (lf 12819308711)) (lf 999920078253867162) (lf 3260715)) (node (node (lf 14161191059) (lf 936823495189987336) (lf 14161191059) (lf 14161191059)) (node (lf 106115557171361) (lf 1044931877553242160) (lf 106115557171361) (lf 106115557171361)) (lf 1892579) (lf 3449251)) (node (node (lf 999903581619609754) (lf 101165808386068) (lf 999903581619609754) (lf 999903581619609754)) (lf 14027399367) (lf 1941733) (lf 139649520484396)) (node (node (lf 12550758563) (lf 87971265708058) (lf 12550758563) (lf 12550758563)) (lf 123709085573325) (lf 1153055660864929980) (lf 8265096218100487585864))) (node (node (node (lf 83572548509828) (lf 747685508200841224) (lf 83572548509828) (lf 83572548509828)) (node (lf 105015911276699) (lf 828759099599880230) (lf 105015911276699) (lf 105015911276699)) (lf 14832853205) (lf 3506497)) (node (node (lf 1252017190694215698) (lf 7453151215494289850380) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1859779) (lf 8560226107782356140102) (lf 1859779) (lf 1859779)) (lf 61029942616103) (lf 3441023)) (node (node (lf 11476967587) (lf 7453277320681902964756) (lf 11476967587) (lf 11476967587)) (lf 13758980291) (lf 974947) (lf 125357211287616)) (node (node (lf 103915460010125) (lf 7674755346455666966554) (lf 103915460010125) (lf 103915460010125)) (lf 14295916691) (lf 17249018081) (lf 8265096220299510841420))) (node (node (node (lf 1216014783430770704) (lf 7305658325498614562824) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 96114251527134608856825886) (lf 7674755353052736733222) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 17114603743) (lf 3490133)) (node (node (lf 87971199090824) (lf 7453223273088327909388) (lf 87971199090824) (lf 87971199090824)) (lf 15369674957) (lf 66527500755045) (lf 136349643374616)) (node (node (lf 1026915284114751620) (lf 84668301131798) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14027432077) (lf 958565) (lf 123159530176596)) (node (node (lf 7449468967) (lf 1044926383753330726) (lf 7449468967) (lf 7449468967)) (lf 1818834) (lf 3326221) (lf 136354072559706))) (node (node (node (lf 10805715085) (lf 891813890416492552) (lf 10805715085) (lf 10805715085)) (node (lf 140200551866527) (lf 891813893100847152) (lf 140200551866527) (lf 140200551866527)) (lf 123710025212065) (lf 3440993)) (node (node (lf 156136825372692) (lf 8781559983183671934988) (lf 156136825372692) (lf 156136825372692)) (lf 13893181639) (lf 136355080093896) (lf 125354526933016)) (node (node (lf 7046733833) (lf 96762929217558) (lf 7046733833) (lf 7046733833)) (lf 14027448519) (lf 136905574121656) (lf 136354743648356)) (node (node (lf 4362477585) (lf 111061412544586) (lf 4362477585) (lf 4362477585)) (lf 1794139) (lf 3244315) (lf 1103492969312894996))))))
set_option maxRecDepth 524288 in
private def p20094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a262c18ad6847b161411e423b8b0a08ea11cc585047115de2ae8576879f15841e745a98b0216a2257c55f095d12ae2af84aa895b157c25645fb8d3e17ea341c69f0d11199635786ac8ca31abc32846238d5e188a302c6af0c09190e34b86648bc31a9c2f046418c861902316c6430c59182e321860a8d031a0c340466f8d0619ba32fc6830cbd182634186088d171a4c347467b8d261a2a2a7c6bb0a9d18de31b867a8cb318dc32c46778d2219da333c6910ccd162635b85888d671ad42c446ad8d5a1622358c6b30b111a5635885888a9f1a542a7425d846a04240ec825c96c302645b04be980fa0582313c1150c4d2ca60168b2897cf00c457f4b07811a2c1a25cc565097115ee2b1857a87b3159c1ec457f8ac615fa5f2c02316012f8e2dd859e97c3209c07e881897bf129400b436186c22bc25eec07f00a601440978bdd0a5209440e14bdd80fe014c0288131025e14a40df85c315b52f6e29481c29243236407e892091bf069c0d288de97b305bc518802317af19cc5514bd597a605bc318c631004626825e9c10d0276074c11a8bce8be717d42f9801f13c219cc53845f38be62e825b2c01f00fa2d925d0c99b16ab007c318c673136117ce09d81d3046a063c30e86970be6007c03e8b65017e26045df8966817f042405f45f5934a007c03e8b6512ee02640848a3b046a01f40e98b57031e063409c81a316aa2842229cbd1021208d40e980bf0bea17cc34886970c3e18c40c681fb1741098e5b480c708a617dc31a826297a3033c5304bcf8132063c2e3861c8c0303b4300818e979b033c53a4b9188e219e61e084228c032e4430046358cf218d25e5c58f0b3a0ab2159ca8102ea2202155c2b30b220aaa595c02316552f260e48bc78102082a5e2c01305dd2f0e09e815c8bcf0c041f0405f80be179c348867708a92b960128ae4978301fc0974bbf803e19ca5dec5e700bd2eee01186729773023c1bf806c976f023c1c0806c8bb3176402646a983d2082a327c6a90c9d2ed60f1806c9767194c1ce4bb183ca01b25d7c06500d608225d6c01900992eae032820a9753194c1cc4ba7834608225d2c06100ce08225d1c5d30cad17862f0805e974308d412e46338d2218ca5cfc061173b019c10546218cf218825cdc13f038d193631b864c8bb3176402f4b99827e05622f1c5e300bd2bde02f839d15ee17825cbc5d30bb902fe04c80be831308d40c44b9583ce0a125bbc55d16ed2e4e0fd828a8c531abc3144b918d22187a5c7c4b702b92df60408b7c971b022c10545df8cb218dc2ef4b8b80de082a5c4c081037208125c3c1e504152e1604081b916a92e0e095849097031a7431e45cb8b9619625bfc47107160f825bec1b904112dee2b98b798b121a6c35786ac8c2f1a4c30b45758aba0edc1f8842b0ae917362e6865e96ef15a42b94b5796ae1872335c6af0cd52dd619283ac96e7112c1ef469d8d3e1a722f4c5e900bd196e357865a96a701fc5a946b98d761ae45a04b71870601b25b3c07d16cd2dbe09e81588c4f036c31346198d4e1862307c6970c1d189e14a8085025d174e34b85d28bb71aec3134041804201022e7c6a90bb516ae2e785aa8c3715742e78b408bd71aa430d45d98bc21a9c2ec45cb80be172c2f545e58bca017a324c6970c912db61be806c96d71a5c2f94b6980be17942e3c5c70be6031a2f7c6a70bdd2d9e00f805096cb032401f4b63863e0baa5b0c107017d2d7e0f882268bfb1aa42fe46458d4e19125aec29905092d6e04c8b5980be17945abc5c70be603025aac02900a118462fa86910c21184e2f786a70ba117b635485ec8b9317243094161803e00fa0adc15b001a05825a9c02700a12d462b485a915a615c25a7c1e715f92bae0128aea969b16a42e7c6b90b9e1aae355858896970bcc1f04ad58ad22b525a4c0690509051e0a381490ab52d1e2b184f70af515d61e8865f0aea17362e686a2968b10d423c4b4381d603fa5a0c569167515f62b185c1045e15f259fcb11002d2cf632d86af0cf92cee2c085aa967315742ba4b378c0e197634f865c966b19bc341862a8cd31aec3344b3383da06821d9c69d0d3e19fa1d4c3a900ca0eca598c00b00260ba2597c141027e0922596c3db01492cae043803e9653027405a4af385822bca447c7c70f9a137c3e4430d911e227c1868890911f0c5c4508311111d2c9e05a801102b92c961278248964716f4590c2510b3d0c5e18b830b1125010604280d500812c7e002800106d60c2c17a80c10c962c7634885f496370e1458cc307162f13242ad4b158abe12bc589c5890d121a7c3584b118282050c2ad4b0f871e01b2586c44506c92c2e2aa83de8ce7021406d803e826f1a9c3394133826e01840994b098ac615f2583c481160b0e041d84b038416019c09a4b01810e010a57fc32f00852bf60458afb8546082a57cc3970c8a2bde353865295eb07a429d4af3870a0d1a578c4850906167a571c2bb15c52bbe1bf831f15db0ae41834aeb81120cb40214ae9822e12041c0847095cf0dfc193830695cb0224196804095c70d4c1be834695c305140d04adf8aba15cc2568add8d361a1e35786868c4b162431286930d652b6e222859e95b3156408c822495af10a420243a187420e9c0364ad58ae616a4569c69915a31aec35c43bf814603d21dec3bd077e005a2b8c55d0ae1) (ReplayFast.packedGroup 6 0x18c20dec483037a097c0eb813b0c3f27c411a818f0c3a2dac05f89668bc707a4104425f83ae04ec07e893f04be253c0108bd684bf075c09d8235031e18745b580bf151224420dec0590906075c09d88ed128e24fc0eb813b126623940eb813b16ce068c0c585eb0bc6082c09d81d716ce068c0c5861f0c6606f4472828713e20d9c0eb823504be16843568510928f120c0eb813b127e120c0eb813b1266075c09d8b67003e068c0c5861d16d619cc55180bf130123b624181d702760164476893f911208d40c7861d16d602fc41948ed83ae04ec4768933912e23da476c1e916ce06f428848e5821227c244bc235031e232c43ac61d10272dac05f4483934a120c472805901fa276c499808b149a0a8c06b812f00ce2bf2408c48102690976143825c8d5f079c242c2990415120e4ed845310c201645268a3b134a2044151848314be01e42428b4f14b112165c28a110272076411a818f0c3a174c357448381021a441068485090606ec0de859e8d5f2e14508801d00721abc5ab8a5e8d770a640f38b888d5f0c2404088110546082c106806b03761aba229c9a508a61aec4ed46b585261ad235dca89126603f447246b583ce082a229c45313b509a6134806c8c4f047431346ad8a76127c289418d8a46072202cc18d1502063402c8a708d270afc1764361871e0d82313c1f5161d16be24c851280b3063402c89b087272b1c1bd8ac286c316bc159418d831a0d841c98a4313ce26b4476862710ea03f449f80d7102605c40bc8a1f152e00b4349439387260634356899b0c4e1aea356c393031a01644f086270d690e4e4d2839314750d860c68361112e290c43a86ad13cd214e00a815c8d5b26b453681d70276204c356897d127e041c04c80cb0036214c0b88179143e2a5c5ea832b0d5e0dfc1c18a8d1532130c060861102c9237e1bf83aa8d5f01fc357485380fe075c548807911be00e42e888530bc1237e54883191525225e1b088970d6a28ea356c1150d59227614b859e912f225c1b0817500b220e244bc39313490d861b08be901b6279a429c36d10a6047454a485386ce0dbc03681f515310d861b0882797d2036c4f0480b8bc22ea21b0c01f00b219cc4cd42b383ea14ea04bc0d9007d01661c9818d02de05d40bb8059012e202c42289d113d6280c011892101b21a4a04bc1750276073c1b08a890566025c0c588330c3a206608380990b8d0d861b087f591e203f44a343618c4e2f8204bc1a711be2eec40c405982ee05d40b78059108a2744501807d17cd016608a807f012e0a5402c81fd819204ba04bc07f02ee05bc1598a2917ce2ab202cc07f022a05d409d829500b2025c0e2c0d7025d016614a8115039e01640fe818b0c3a2dac5e080db0389025e14a817502de2fac06d8853104e20cc04b889d112e01fc08a87f517aa00a41b0489d820e05bc0ba885317aa0a5408a81cf17e622740fa821b16c2092458e8285177a16bc1b6889a97e7073c1b78b5897e3259c06789fe940327f41b7836d140a16bc5004bef9622057a5f6c38d15d92fae03f8115052a04ba5eec8271066033444c436180a60d8409a41c58fea04543568827012e030441941c1838a166c0e045ad83ea16b41424bd985720c841764bd5805201fc0df8050965314842cf498b8022057a4c4c98b15de26221c9c39313b51a4e3498b29016a12c45e9c09f0ab52f3e25b815a96af0c645304b5185720bb2531c523038d0e4e0e7818d14c623940d3807316ae2184526839301ae2d421c9c29511ca006408a8977020e29840678b610be22c742e785d5177a013401c8393025e023452f4b5795122d4607e8932964f162458dc6410511298e0c68115163624cc5268b27142200a4408821b177e25dc43080cb00ee006c0c08b6114c62c742ea80390612298418c8a5f057e12dc1af82ea964f05ec5268bbf10c12c6e40886ad14990afe15f8b03857a156a309c61316c12b5e2dc8b088d5b035c35645f38b76117c2d84453977e29320c6c18d08a617cc4d688ed13ce03f449f8a89056621d406b8171143e2b56594822a9513021406a86b7804200fa2f9c6b713c21adc4cd818d0276074422985f302ee05d40b7861f0c661adc114884513e2097414389211406274406c80210d2608cc27c80448be7062c2f981a7119d1ade0c686b704521ad45dd816f142d1ade0c6845304521adc4db895d17aa1aee0ba88388d6f04ec0e885f30c3a2dac0ba86b717b2222235bc17502de042435b85f510651ade5dd8bd312dd17ce0c7818b046a069c47b4453831a114c54489ad021229b411a81d90276063c30e8b6b0bea25f2229c453031a17cc35ac17510d51abe1d8836107591ab60138bdc8be7063422985f28c5f063c2f5862e8be717cc0ba88888be704ec0e88175107220cc11a8109179d114e22989e708a617cc4f84453803e19cc114418d934a296451d8a43046a0764084845311ca069c0c6861d16d625dc2fac099018d114e4d28a591476290c2fa886108a625da2faca590bea290a131c11104c51a9e0878b568b5716042d5469f85822c6a30dc5810c351a5e2c08ad4861b13741864693805a2c9a348c08b1605058604381608d1f16045a8431786320c5a203c583080d100e2c1840287a715841e943d18ac20f422b9c55d0ae5169e2c085a6846f161411b44098b061022202c5830809)) (q (ReplayFast.packedGroup 6 0x1ae635c86989303230c06788aa92071454290834691f7023403f88c08c6318c4481837511f518c61b4863092fb00b405c46b38d021aca4bcc1ed00d925de579896f8a42143a456c095013222b24b3c031171d2586018801692bb16ec2d8495b80d601940b6800d00850bc61c282f0841b0904599405581020152103c20d00c6081a4a7c265042209124a3c787127f13b43be4939892a12b2499c4790d021b0205ec09b01e502de05e800b016d248627c857a85e30b0418342e785ce003c178491580560d64488c2bb05d123fe227842908f123de21f83bb07b1152632d8687095615241e748f184b608ea474c44311b30ee41ec416186820582467c1991649232e24c850c91370954123489788820d0420e488d8c121aca444c49d002d22062b48b3890fb07b4142467f8cfa19fc32d869d07a2150459c449b893a126c00b487187761072435c3c1083d2186127859e8d5f10ac357484597020a2241cc255051120ce0cc850e904f2de42b8481383320912408cb7916711fd6336869d16711abe1db84088d4f01fc036463380160562317c4410845187e01580528c3300b40ae45af8c32041c2d746198c32256c08789ba8c330434084811112c1180604688108b5f042c084898683ab075443881e110f9134624f850c83ab07540e9888c891f007c029448988ce114e1e0841c858b105c1df42c3891e163c2444263810e07160128afe831f04340604161878210f422b841c817f026c04bc11301e5016e28f85ae80b303cc07b80a3083900ce02d803312f201645e6886a80b3278453880250ce500ce02d80bf0066063c4cd818f00b601640b08097110202fc037826300b5025e04b884482c30584422418f88a6071402d82c300b102fe0c7805b17e202fa12ec4a717bd07f6268855a831f02fc02d818f12ba033c4e0418f80b2016c0c7825d01162e7404581fc84bb075c09d82990546097455141a980ce04ba05fc1a9108a016405f805a84c7032435b40bf84c6032405f426393362d9449041618192058449041a9831e075c09d805b0192016404581a9151220e430c812f03ae04ec0828115022e2224419889b046a0264131860083532f7416280c9035226c230cc2991112097611a862f04b9120e22f848688a7016402d82c31102016402d82c31362016402d82c585862d943fa42c3819206a604581a885430b14161855a831f016c229886117a225da05fc0870d6d016e02c8483017e016c0c7886b00e223a40b88b85142d063e02d89e1090602fc037805b031e23a403a8a7314e22eec06d8a17008e05cc1988a76831f016c5df8a7080b702fc2418059031e01c402d8947119d016e05f818f00e2016c037848300b20a8446c861911ee18cc46546198276225a242c1e70d750a8605f818f00b20a8403c848513fa27ac0f382930d75121603786ae85530afc17442a1831e120c05f805b00b205c4353891084bf0aa4150859e840b0dfc183418f817e120c0c7883900de2e844678075137e266c4d88bbb01b6011c4d0833102e6270a0c7c0bf090601640c7820513d6081403786331301081614981e7171507165448880831f120c05f805b031d06a61518b9d025d063e09d861f04be071409d818f0351071609d81a9177e24ca0d4c13b127d063e4788b670346062c30e8aa31026260205fc48300b202fc0d4818f14e208140e28938840b05c450b829303ce2e2447480fd1351071614989e1011604540e2418f817e29c405f8483035201640b88a17040a063c4f04205942e2e1447489a901fa24e20d4c0bf00b221ac53889a9012e24e441380fd11d102fe24180590276075c0d480bf03ce081424288cf003226c414986bb129e00e42e8861912f91aee047820a890b08140f38171134226c41498b88840b079c10289eb01161212102c8ff020e259c14988ff020e05c435d81e7011608140d1813b03ae062c30e860f0ba6245235dc96f14521aec4f5496f8526079c5c4896e91ff075c09d817911fe262404589ea934b0c84183498983ce082c14c89ea91ff23fc14981e70bd218844bec97d031523fe47f86b492fb068c10348ff811e022c03281e7140627f4500836f06d628144fc84cb0a7518c61b788fe817f02fc4db8631021a2572318c1a9017e18c4241494f937e0c644e0463182f2270c0b889a103ae04ec4ae8631129e062a4a3c171170a268214ec29d0b3d23b62dd845f0b6902fe0d4848302e2016447680bf14622a8c47b894713e1253e0d18bce928f03f44a7818f81ae2b5205fc48303ae04ec11a818f0c3a2dac05f860f0ba601640d4817111da24564658019007226340b28319062612ec4c448ed91da24465c28a3091db075c353c13b046a063c30e8b6b017e2e144b741bd8a42144a0d4c48300b206a40de86a71071239629985b08d4f021c0f386a70415025e04380968d4f0a4c4d841bd837a1a9c35a88808d4f1a9c35789eb0092025c49046a791ca1a9a04bc021012d1a9e47686b51302079c0eb813b1222047455586a7174e062a488c1d700da0d9c5ad46a781321a9a476c10712cd239631988cb003e19cc4c046338532079c0eb813b16c217c410285eb0346062a0d4c059035206f6043808b108906a624181bd136e06a441c46318c3a2dac06241a993362d54467895d021a06a454489148353075c09d8095018217c42f5818b0352) (q (ReplayFast.packedGroup 6 0x91263bc4f10e9927de2ae8b7893e727dc23a89f298eb085c10c801698e712740a74c71848a14242ad4c6f85a60ec2359c3f50d6531b6279857e848f084413d824698d7084413d824498d3199431d828a98cf005c10b8bf498cb029c46c40ff886a03fa631c4a30ab5318621a842f0ed120462ae881088ef0e5423b48278aba209a62fc5570489317647b82bb005e0baa0cac19503911f2e2b4856b0f95316e10882770489316621a843b0ea51d5621d875491372d04074889a8d1b146c332465f8cbe1a32341c6830c79222625c82e31111315e108822698ab19045c94c538c7a17ec0694b1b8ad62c6a628c12b0915313e1da83dc989b0e240364c4b849a084413282468c4b18940d647bf887210d421d87be989300a40294c4788761e52622c37d090d310e1e083e495bb2f5456e8a5e98830f24078841e9637137c2b94a918a322a42361cb1b0d8509e613c8244895b2c4c2564c3f8aba157c3bf4c3d817e122a61dc5b90b6930e60448042986f004c00780b8986b158c2df859e98670f0c00b480381d626d235fc8030d7d30c61e280168f530fa41f687a8985f02341d84c218b02308218bc3c50ab50c361868316985b0f14052407b80f6202a3fac5690fe930ae05585749853003c0ae4c2782260ac24a6c3e907a50ece1d9857692971ae459c49458746121a403c945129a16944a548038d3a2dda3fec8030ffa16944034c258aba15843b24c23822601b2610c6650d362dda60fc5810cca1a6c52f4c1d8d3615c260dc09b017530660898134982f16042b4881096f32de42bb4c1587ce0fa43a74c1387d20fac36f4a9189be2a42325c0790c9530461e083de93fb044c4fe4bdf8a462f7a3c8c10b0f2129de2b38a7689d7137c2754c0f811e1ed24d4c1e71351279e2dd89e6831307640c446978aba1a5a5f5c11b17d52f3608d8bcc836702040d94c0d83d22bf252cc52314b1302e04180528c03045c3004bad80e22eb249cc5bd1271232e28f88ca882f046c20b4c098b7215ea603c5bf161118ae00f862a980b046c1624c038b7216ca570c1eb15c130060f7806c84470844111493984e216ca30ac4e302a6146c49c418389c6054c28d818312721a1c30a4bff8022002c0ae4bfd8022092c0a383c101e92fee24c851f0971240e481850e957b15641134489827612224f5c46910d527462dd85b4930f00b405d47b393d626e218ac9d1133d0c3618a830c8f5f021c1054317862a228418b88a4862b0c5455e448f8f66261c3d744178146105a03ec07d091d2fe61dd841e817b046c05e4bf780ea0dbc2ec4b43885e2d0a5fac55b057e2fce251801697e3132c4224a1d8146106c07d4a0f941e05d450e4beb870e10642384be78a42129419f850c93fb27f407a4be1801e02d25efc19903852f760a381e502d92bde0e9807b15ed06ce0d9802b00a12f5e0988a73025d2f5628c84aa952315ac24a8a910ae52f4621583b7079d2f1621583b717892f3e2d38ad316711ace359847c979b106407a4bc58cb60f3a5e0c28b08fa1a0431f4bbf812a03025d4c10f01812e9e1a98ae311ee0ba25d0c095031d2e762208364943b05c450e42a588aa18dc2fc429d854a0a722e5c5cb07352e5e1878aae97170c64552431586260c3c18a8ac895831ae45bb49f9885627e255fc17114552af655e831906362b0255ecabd063a2afa5c4c49709712e162aa83e090f721ec4334b67888e23625b2c5690b4d2d6e1a0850c96af096c5a04837820e2d6a40bc81d102e03f441b4b55886211e2257c51b095d2d3e2e8864505e92c86293859e941f283c0bd8a40961f05bc0b88878961b0ee41f04aff87820f824b2c91f01962592573c6410d8521ee0b7887a95ab250c4108179125d2b0e0ba817114352ab624b84d89557130c439464b8baa192c18782f5000a00e2551c2a115cd2a56108824f048d21161c683068fbb0d643e4c2bb068d105e20b80fa8f23100407645f5820e17d2244c1d702c9031e08680c68673110419c84888c5701f40214517908a15da1a7c56b0be60d3c28b827b11d9145e2968790869f23b42f981f50ad62aac141853300da28443ee8a9504aa117c2dd85430a8214f42ae80eb047218ac31686090cde16242048517066a2ab41a78aa30f912ab62b58445069e1f22555c52d0be52a8e1d2848d0d4e2c321a7c34f02012a66046848a952b285c54a8a118782284254bc1fd15dd2a5621784390f9d253e126894e95231a6c34384aa951b09342cf4a818ad615c253bc3b90ab529ce2e18b2094e313f42bd46b184e21ac2536c11512f1297e2b48570922312e4018891094b312640c9850e9487005c1de83d9016204ba201c429089e100a51dc2cb05ba005a518c00b1789015e0158056945301c400c85d8895f054c2574a1f8d6611e250bc3b91423117c1ef4a0582560ad2501c3a30921197e32f83ce940314ac2d449fd887a04c24fcc3b707a11ac62de85b48cf71ac433d84aa93e3125c2ad49eb92a203f447c49e788be122a4f0c44f0809276e00c8039172e2eb22e6c5cd07a1274607e88dc938725244da80fd11e926fe0f5814502d905360f289b68297052c0a6855a937719ac33e8478936f04f40b649a5857226924d8c18114a926b608c824101e526a604589a1822a01b24cdc08b1313045c03647b586fe0eb2275c4eb0f69261e27284df0f61) (ReplayFast.packedGroup 6 0xac2b2856715a92c9601780ba95ab0aec68f439d80f20c641ce8ba30071202e0ec880a945f26fc0a681c8941708cc1124887886a2f02427c00905e905ce0b98a2f14aa05c44434173941605e40b9884e941728340bf885c926f2c9408c82448247048c161492f8246122a3edc6bf0fb5103608d840d01ed20ae41589cd02f220f2415c17f02e620fa40fcad5103e20ac0ba893690f70284079481f925e05dc40f417d90f605f45058d3110f605f4505884c82fb21ec0be817f02e6216a698c177109534be01280429a5b021c023435786ae102c67a4d2b801a00541764315862a2492497c179030224ba4cac27111d9246659a840886a3012c1a848d391a6265407e8918941705e40c0817f141522563248cd48983130444a48d581fa2352444c525111133a6178820506c918be00983c70c5e33a420e42198932004c0cc82191066016c592838901e20d1a5efc199049e2f7c694c1c90102014a693c4690b612b9e12d8ae71931349621a86649a470e241594d21807232fe2e885ef01851dce04a80c28e171dcc0a9870a90a700c442982ec807f009401f42758332253a139c8ed0be6120c4f3827304ea32fa57ccaf919a9347e1ac82ee9a3b0d7c30f4d1b824611842454d1987d20fc437d4d178bce1fa268ac1290921344e2918d11893e143a687c243180a31c2686c52d0a1d342e05e841c983b152460e4d09805e2362683c52d1271341629384b8996f32dc00b4a5f871e297a681c46f0b69291e1c7838709a128561e082c690f7285443d8858942b28540ba81711449285650a817b148d2ef603b81cf17792d962278b649a0310f407a4cff87720f7a46bc02f11d11fbe3f788d699fb026c04f841e953307bc65f468985461aa22d3c44f15a219a434485a693332a6424347ef81fa26623f4c7e90fdd1dfe0a9877e8fd3139c27687e88fdf1fac27187ee89df13bc3f5401d803a00e267dc14702d933e611680e499ef052c0d040598232090402c4cf5870e1f22679c3ff01e933c600c803899df018403483ac99db110c24842eb80160baa675c20f047133a608d80f285d7004c1754ce78b7e12424f9c9f313e9334e0f48bab15e9137e28f8cd2898f137c2634ce5868218ba622c43d08b6107a22cc459188a10721ccc3690731057e018815e99c70e1c1a34ce18ab20f7a090c12119bf09bc1554cdd878a0f825bcc55d08762de266dc031194d33662df857a96bb04545ae4cd7899e26920f5c1eb00d933561b882b705e90d56041837d06aa014c007834699a712642874bf9887e2fe263ec25518f9334624f8832999f0cd42864b138c5208e22e6cb1317a915c62e685709027093c4094ccd9066066462f48338a4620ca665c22b199315641f04cc789aa1b9a4a2c4451289192e1b5864a97bf093c5ef4c0f864a303a435c43d10d5259629389648f1f16043c74bfd842e2ff2346c55f0d193316101820100d9330e21686948a7314e42d94cc1805e0ba265fc08d16e12cde21783b701560f4459b8b4294bf07a44cd49499292221406589828d731ae452f4cbd804a011226dc50f15c2136a65dccab041132e61f08c9d07bd32de3cf8316996b0f7c659c559044917fe40c85fe9963329c2114b3b8aae089250cc11d0509259624e8155097121ae22b886a91d72594421478f8b0616143c748e18a862cea0d2c8e1034a06ac47548e191c2069c50c4caf84b608e2656c79f190132ae0f181e90a1d32a60f181a090df126425c803110dd05660a081588c6700443194a6194c222640ba8a92994f0aec00b4c1f8aba307a652c92512d2032c42342c7858e0d1a651c885150a05d45284ca1844e089464fc1f102d932761c583069933096c1444bcf868a232a5cccc9912a12b0e3cf855a8d6710cc35947e78fce213c5618a0c95a704741f14a8780c60184142486f8932144c5cc84b88f3f084c3cf47e78fce21ba3cfc215002d0eae1c083aa8dcf07cc0b646e58dce1b941fb879e8dcf0fc41f486e694f715a456949c994f62aec11a89c88f5715a45e747a388660e5423e46eb8f561bac3d187d28fcf05ec0b7885c8fb7221c543817514a91ef651d8715878a1c523d6c44b04d11de63de87ad0ef11ef63de87db07ce1f9a3d6c3ed07d21eb264ccc991309326e12d82369933032c445486f947e2b0c4374c97805e02e25e9c09d17a52fce08a82848d7f1afc51f817910dd1c5610a855a8d7f05dc0c0885c84d31afc5b2426784ce09a2311c4df0f05177e0a9871489c313843f744838b76120a1cdc5df073506b631181ac95cf2b9c2d4439f874a0e7c03644a189422fca2a6c54d0809226e1db869b0d3219ac568889b080932561f4876299271cdc1698734929715a44a54bef80622fba648c46d0b61323e1fb86f4926724cc59d498b805a262a344c5410d1132361188b08991711b417f83e296ff2dfc1ef415980620562569cb3915a616a23d1c3f50f45305e2ae8c16991331542c446b3872a1aca643c2310afd321610f824499070fa450f4c818782156a63fc22d044931f622585b498f7003400a82e893e315944f849e1876e27823d5c7ab0dd530561f483ed07e21b9a5e8cbd10ed91eae1f583ef0f551de63ea83f30f491d3e2b587848dfb1bf43a7877907ce1d9237ec6f7182a0fcc3a346f78e960fb43af46eb8dfa1bac1f386f6929b10c44a64c7998ea)))) (q (q (ReplayFast.packedGroup 6 0x12c21d862483af148c0cc851283a30d040de41af887210d43e9418d83ea26820b2c09b01e9044624784eb0f7100d629d83890a25001e19d80038a421342000c8af006a022c45b800103a622ec0e88d44800300d44568001000622cc0c6881502ea22da001c035000e000c45e818d102a0db42e388c4800700d41b580068003000c4598d350001000e01a818d102a05d445688b68003000400188b2800f23ec4574003831a205400187f7000e22dc45c821d0c220442003c8ad0069000645588bb021a00d40378065031a20540d7817902ea231c45b808f118217842f28b590ba2183c00080070072059418784bb03b906be0c689811029062e0d7820682930df417b4035806a14540c68815006a0604463818d102a05ec6a788b0822305ec4584035831a205445b8673118e076c01a88b303ca133c0a440358316230445b803503c204441b788c903d201b2088c20103be22d40eb818b11820bec45b8111045e1792100c8b9116e1ad469b41e183be22d409d81d70316230417d88b703b601ac1b3838b071a23144648c150bd2188417c41df831a20540b885c8831722dc01a867303b60dfc5d888b303be2ed445a813b064e232408882070346122430685eb0315077e33988c703b60dfc19281e103be303a0edc673118e08040ed826106560eb40f081df86ba077a130c2610ce6231c0ed8201050e22fc17bc32b0c990a1e45e867303b60c9c464837902220adc14382f70c8e17ac105820703c6068c45a813b03150a1e0c686f284c32e1c45941db917a23041b5818d102a0c3c17d82010222076c13088b50416079c45d8d370c923502130c035176908be3078488840301ac57d41df8fee0a7445c41118ce6231c08886a911921aec45984c3117a12ec4d2806b0415044635d88b3097619cc46381110bc60824464806b098607764d288bc822319cc463811103ba0c8445e41dd8ce6077446341118ce6080446386eb0ce612ec35d88b3045e230401a82f100da0e2c088838d1191044646288bf06d20bec14381df1a7e22ec2d281110bd218d4130422f806a0c9c46484c3045d1aee25d8673118e1aec375c1dd11791aee0f2818d02922052339c18d102a000c3fb817902fe22cc45888b9027a08744b04611827a25822fbc04312b62f022e4c8b71162078c6a642f98412068c0c5414d843a0a820a4c14d11622bf41c6814902fe231a0a4c14905f1171e01a838b0b8e079451745c78716184228acbbb11650c9e19388b7115e0e0c01a8673011a20540ba88b303e601b21d8c2b90dd50c9e46383830fee023c0f4832b075a078445c808f0d760a74294820883c30eb422283b083b734ec457418f8a46072a063c08f03b5000e66e88ab03c2024c001836707160dfc46288c1021e0bec5b4400380160c9c00188c1018e30e440a40c7818e22dc0098327060e05d445984cf0302231a063c0031182004c1938307006a031c0478bb903b62ed4481400380260c9c18384bb03c20bec461818d102a171c0c78981063222dc2fb8b1d0a2a17242ea88b30072000c0b245c78b8e05d445943278646205419388b30a2a184645b85c78302335c4634515802200d406381e50a290c9e191881502f20c84463418f9156024c4c080c2818f22ac0f0809300262bf40f481e503ce078c46488b3117622d408685c70bca0bec46080c7064a231c25f84890b920c9c2fb88151302063a063c3070976031c308848895fb00d4517c06d115b022c4574515915a232426a816c83c314546a582150fee07840ec88c9116a142418b45159166075c45a81df11921fdc2848714870b11d41b6839c829305240a28cd7070a1452456c36f06f22304117cbb91179076e0f48b708317076c0c541dd8976077445981e5041608241288a2f0a4e13ec11788b883bb130c46488b9181a22ba01acafd118200d41b688c5022e22ba01ac8af15fa230417d8035116604143398113022a205445588ad117607744c08b5885f701e417d4afd9aa200d4459806702ea22dc57dc8b915fa22ba326c35307590bee69c88ae85f3133c0b64035831a20544c08034831b19cc4574035820a019c40a8035136e05b44df88b1031a22d40bd88c903b622dc45582f90d7623044578d3100f2044c4568b58806b22ac57d88c7099a232426788bd06f200d440a42f9902a22e40bd88b7054622ba01ac8bd119212ec08280c50bf2193417c82fb006a00245ac81e11a952bee40a806100ce060445c88b715f622ba6a8caeb10290636458817f02f6231c45b806100ce13342f1820b137e09440c64d4f827a259a6a6c1af0411352e69a88ba9a9304ec0b286110be9240e464806b00c60dbc1bc837b118222f446283030602127c4818457076134c63fb836b06da22f469888c49a8f134c2ad4d459a6a22ca6a1c329099e256c1834d4183b217924b0c2bf12c134fe14988b89a7b0c8c02143318662011a69dc2a3117134e640a8673804a19cc45c4d37917604344554d35843e22e2699c3231a5d2eee0b788b102ea205445c8bbb115d305608788aa8c93192417c46f3902a0c4c46145ad8b5a189c24346eb86422fc2372c6eb0dca30541fc83f30de51fbe3f7891e9a630f6c0a344c7892a131a485c0cf01a2242a49bc24f126d347e3cf82248e131b140558708978715945e14bc1801e0c1a4edc07113b52e8e01380ba95ab) (ReplayFast.packedGroup 6 0x1d7a349c24f182202f43a98693086a10e447b87d48d27093c3a9873308b206bc2ae824f0ea61614332867d182202f4225877b168a0fa447b8766809301240fc81c0835f093c19e87530f16093c60880bd089603a419e825108b206ba2d5c25b0b021aac2d585db0a8632ba0d7c8f70b0230940d786650d561af42ed87310d231d0c12d863591c232ba313c87d0381119e21a8c16867b1934128824f067a16442ce8467078223642bd863512b50cf62c8857b04a2093c19e45e38aae1baa19ec5e30b3a165c2c883c1067a0ce4608846b0c4e19e432686910d3e0f82348c46705c21e7a313c87b11f5178e2c8864d05a6119e64686dd026602dc1308777124a0fac3b144598b223044233869308b22d1c4c0857a88b31a4c60884570896093c3a985e308b20f0412886270d221cdc3ac85e70f961d6c3ca83e90f2d1d6e26e85730d322b443928b570eb51cde26e87368d231a4c3488965111e165c24c8c80911f085451d46918d260f041f0830107820f8431386931822115c12785e308b20f04128859d0b2e0bf4455888f05de28c40158b2511be1a4406f88ea91bf07044df817c911f1a4c17e862708b2223c608846b08ce115c1278753078209442cb807d121a32b43cf84a70dd6005c11980d9165a00f420c806d11be064c0e0490d807604cc11989ee91572ffc5888cdb0845189e2cb8251049e304423588ab0b3a0f04313890d06a619e2486c601017a21ec486823301be2a8c1f046278b2e093c608846b11560f042cd8ce5068221ec0798b9d002206d402785110c4e2626373822a93030f044d283e0921b21ec37548df8b3606c457a85108d270f041f0824f0bc6304446f846b0b2e21ec0798c810542002c64e84970d25237e67284590ead22ae1e0849f19ca21ec64047378e6e1c943ad875904b61ae23e9c5971a8e08aa3a9c3c10b3a165c2c884691a4e141c48646d191562202326c4571821178e1e0859d049e165c2c886d105a60cf432688d90af60f8417085e30f3e1a7a326c6d116ce1d4c46f85970b3a093c36882d3067a1f4c1e08aff0c9a02746a382268ea7093c2ce86d105a60cf419c875291bf165c2ce824f0da20b4c19e87d304a208ca3e9c3c111b2232458685e311760bc23a9c30715fd1b46127859d0ea623dc2c888df05b60b244c0857b08b2094436886219192165c31046d191ee193467e84690eb21d6c39b86d10e491d4e3e9824f0b3a31744c446d18ea6191c36848eb846623ac368498987820bac21149818b3a093c3e983c111ee256e2f18c5d06422bfa490c4990e29232631788d888b3232422c87d385ca0b442cb87a3893232b231ac2d9078215ec16884f31971116646485910fa624841a4824f04a216742cb872f08b21d043b1874d0eee12641f3890d0f4618d43c44459878216742c884588fa7256c1e087870ec60fa43e9877692c3096c22584b18d862d5a22cc45708b212c2283c5070839256e3c388c90b22165c2ce824f093224341288c1108961cbc3a087891293096c4a5490d878211a44f585b50ab6046443d49038e561cf45ab877a891b33bc079409790d6115c04b848c91f72c641f048df90d6115c61e48c98a321df2310c4a71959108e3108422918f028407c462f816202cc00b45498a3215220c6c08d03190cee10a833a867b0cf431744c78ad6131a344c08d0d11116621e8458874f05d44d842f7874e0bda462c07119e1230e0f38b5c824308b409045378b7614da438c43f10e1020e0418d1c918305145fe48bf888a280a45ec42b13c122ee1098c62871b1434289838d180122e603f861e916f0c7c46f402d805a2cfa45ac1e51335193601780b485370df4326428f851e0a6c2cf48b385722d8a341c43307d230721d9c3f707662d12323cc991702191a31ac6350d0918962de86248c2b18543418b9291630fac5aa4549886e15222b8c0ab0ae122be2ae8c2090c314a443043838aca2c820c6c383031922b6476818d0be522ae5c08c988c3313dc2bf44b193320eb42434143828612c430c488d8ab2084410980f3196121d62488aeb01bd1f8607587e0907f036c023482f82a61df240ac51d1a491fde289850d03de14ea3e9c45707bd1bce0cf814e8dd7089411381f119f51aee25a84fc8c4b18942da46b585720f82354c55d16f508de12a82368d2b11a460846738782225a324c4930a7e2804287464787ee220231ac641193111de21984768a6f118c29b85b08c4b16f415782ad14be16ca2a6cb410d7a18a4335854d0471188607980f9023610720d4c06303511846008801518f62224176460f8b862a3209dc13b0a8b21d40c444ab8d2a1514255460d813e30ca2f4c45d05860dfc1f145e39a1619e22e4c88d1685009e0138c0a8b8f026c08980f48a2b01fc275c02700a5138609989ec885310a422789bb0809123e28981c907121f72088c11109e213843f544898a422d6a1bcc379091221040b889d6891305ec0b7883e86f3273c41e817513990d9e011804486bb148c0cc824f03910cee4a78265137e08aa193c54515bd0c0e1dc88d9161a02cc05883030f3e2fd211bc187046d0bee2c8859d1a350be6016802301c50bde09482c2850f004c5f0426181561d8a117c0ab0eb907ce0f98c4c84030e1c4c441e1849a0aba0efc94903be2434068882e83bf033c066882283bb1b9c28741db8a3a)) (q (ReplayFast.packedGroup 6 0x19dc5de837a831b03241f1837f14da06fc0838b610bf218dc0ea81cf06ea063456641cf839e20dc0398083120906fe53c897b036b042c152410980ba16742c880990916032423981af0346074c1aa81b5037e08bc0848331073e0e4c53c82a512f50e7e51a8971054b10041b982a516c10e4e0648139031218745b5817b16c20dee41a80db13050cc653a8a33131a04e42a2422f95722ad4085840106e6115433a8b6b16c226120e9c05d0b22167404c892f1332032423981af03a62ae4085898507c62c2c5b081f30bf22ad431b81d588020dcc22a41d380ba16442ce8099125e122c4cc81d503a632d20f9c5910b360cc20e9c07303a604240fc805d0b22167404c892f091626640648473035e166c06b80db07c62c2c1bf81f3045e07f4530833196da0b0457989450326143c2988204845f228c0ba8a6883e701cc0e9810903f207ac0e0813d198e25dc0f981fd01fa255a0fec40106e6017a0f9c98d072620da0eac1d30192241447a80db119a206c03b883706e60dec0ba88fd121207cc47340998132120404188dc8133120404c805d0b3a16440d189ed090203244b48b610be22c742e785d510ea03644238bad118a0d24184813b96622c92088cb5f1a3d026602e824f0346235c4748cff0902026447480d919fe12044f640998b2e026458680b107722bbc15c8bf501ca032410d862f028e052c4b489f513c604ec4ee4099817a267a02ec1af049e09442ce85970b22068c19885a10132235c47480b5050e004404e809b00ba257c088839f133d044646b83b9090e12444e2846108ba06a452186a7050a266c037808511a226e44d7883b03a6043400c810513821f241a482d30bb22fdc1b589cb137a07f4183405d813223a446b80b5013a0cc42d081af0b3a16440d1822f073e017408883b914ee13241f04111890e11744d28b0c80bb09440d181af013223a411781a90b22167419885a111ae02d41cf848708ba1184353824f050a16940088287148602144cd809d077211cc2bd805d03aa11643e4834905a60b7c1cd811115762b2454f8907114a2b3c0e9801917ed0e6e24f8a7683ab168c1f0405d80de16842cd833500ba1ab42848a7680bb0cd42d2805d1202206c48388ef11f218c418d8af680bb0e8c02e81d50b960d341cd8bac8b972adc0e98a9a88b32a4c44c818115890e8e2d2845906d20e8a2d2c109020e26121d1c98f113e2b2c08383750745168e2cb81fd0a7511661d1889f069a172a1d1c0190bca04145b585f5131d0e7e5748cfe845f23a446b80b5013a0ee42ce85970b22122c248846115c62b940418b0d15de2f4c24b88b306920e7c0e6896913fe211c46e81070d2628a2076c22f0da9026612781af0132118407b80b706621684128859d0b22166c0768a87050a21f409781f509220c541aa851081db093c0d7809908c203dc22e80b706621684128859d0b2e16442cd81a301da12445eb806f010a01fc04587b30746116412d873b0d9a2cdc39c44598d3e1b2a1d1c917122625044aa8829000204240e98019020a254c0a28bad103217720a2c3490f9104161a6867c81db093c0d780f7016e2ba40418314813302dc128859d0b221164243848b064a045404c80830f650266128824f066211642c8859d090e122c0d4832500d204540d78099020a2c2c67083e3016e16842cd822b01da05144ab80fd120a0d542864145835e16944ac899301fa02543b989090be20d540da85fd158e29f411a8790820b33841f185a1138e26e42d289cb045603b626a853a813316742c8848b064a045405b8099138e26e448b85a30b4a02ac34f8ae70e7102662ce859109160c9467083e3022a041424380b70b360264075822f12a2255c11a85a5127625641158145198d026634f895112260e8c04c85ff01d91a7e05587268747255c48985a5080225644a9850b15e60cfc1aa893b074633a40ec84bb09aa352449a46938b2e0dc41ba89fb152e282233ec3690bb10cc60d7824f04a216742cb859b0662112c230845f08ba03dc3a287710dc21ccc2178b3701d61d9c4cf88d711d206a42408bd7016a029c4cd8285138a01bc0498b4312be26bc4dc860303a609643348b6906d2101a198c1af049e09442ce859109160c9408a8d0319c22c2c3b886e10e662cdc53b8766864b2664097848a85430dfc150811519b208ac19284cf060d022604483308cf313244d246218b6a120c0c689e68b571dc459b86e088b316742cb85910b362664245811317ad0cf636f80ab0ec906be326833d049e1d4c22c83c10b3a06bc20f844b0b5618843c58c250ea61dec3998767086a161464146218b5616741e081af083e0cf412784590cfa18843a9855d08961dec39986e1086a16141fb8a1e8c4316740d786210cf119f63a9878a8b5716ac33e462191ee167401782bb0c4119f619e87868b5716ac30dc2510e8116ae3bb859d078206bc20f846b089619e4128824f0ea611642cb85ab04b610d430d45ab8aba16041e084350c36199450f82550cfa1af41fb83e90e621b2c3938b0d016202cc160888d002e119e0a3822a835f0944127875308b203a4608844b017a06bc2ae86930b021a7c332867d0d7a119c2d5873192062d141f488f70e4d119e22c81af0aba094412787530d261604608844b017a1a7c33286bd1206119c1f488f70e711a7e21a843911ee) (q (ReplayFast.packedGroup 6 0x6bc63082510132164401e80ad015232543af83cd01d60404102877503ee0c0449f83e30ae6112c2a18405166a07ca080c69b0d4218a4335868b080a112c1f185b50b620bcc18082550a561dd411c856b09ce152c26240ad8ed20fa43ae40a981520fa439c80338ece096c0e0803281531cf43bd825b0066112c1f183010eea139c0c4403d839e094400f8099035e02a43af873d0ed200f4368877a815302640d78251015202b439d86d10ee102b612881af0132073c15280ad0e8a03ac3fa88bc815b09440d78099039e0a9400f8c61034607ac05680eb05f615dc28b869b0d461a9412b82590c0a19ac340864102021abc23e828b00e6041217dc4ed09ce1e040fb8784854b1d7439c81eb0ecd02a60e7801f035e318412880a9007a1ce40ec82a1927e139c0fb87608153007c0d78c6104a21cec0ec893f09ce07dc3b5403d9916007c0d78c610132093c2c8859b015a02a4075823709ba24fc4b281f7111e00f44c485b2807b03241848281050601b407b806f007a257c690883a846f0edc2bb869b0c5219ac20286af08960cd42da8b0b04aa08ec0c38512846b231c07b806902360f9408c87d3060d08be3cf8017094e29da102c56b09ce15ca0fec4f5171107de27a859712ca125c3de41f589fe2fea0f9c5910a5a16cc11b8d1283d7113c4a441d98aee1a8c34085910a2e31f423c41d58aee2f1434d41d3907216d20e7c59d18c907063af844f0eb906ee338866f0c5a1b0431a41b188c20f7a0c6c825019e243a0b5caeb01c9007e00f82fb0b3a16442cd816b08be16d42f9848313ce0a044cc8b0b15322db4289416b803e164464680990c3606bc128878902d6112c64c863b0c7218a45688b570d2203ac3b7416b8132186c3c4825b003e0bec2c88c8d0b3a121c4cc83df07c62c2c1e1837f0f0e15a418f820515ce0624295806d09ba05ac26b418985122e045bb40a782da26fc0f281c0803f026430d801f035e09442ce85910312029c0d8818d08be1b843b383f10f1506c60d7861b0132062405381b1067a25840dd41bf81d603b20ddc2510b3a16440c641b18132186c12881af031216742c881b1089606362458325022a338450540a7877223a405383df089606340d8c25b036212c43b741b184b603ac5a1860315a2176c31a418d942e1e220c4c5970b2206342c885970b3a09440c4845f0f1206bc04c81b10c3506de36e8763036b0fbc3a641b18dba1d8c64c863b0c0a02ac5a1876c8313121c0c4848a831b323466c83b911ae23a41ef83e1050e0c8422e879f163106263008ce107c60a84192413981c2039401080ba822329dc084c1090f3d042e64e8b8482130ae458640c58a62134202ec965147500ce075842f0a99007e1278251003e1c84128824f035e017417d80330b2216742438491090611740948c8d003e01b422580f70e8a1d0c4a587ab04aa14ac52c81931a26062200fc05d05f616442ce8033090e124422e812900da064c02e82fb006616742418591090e11742488129191a0264128824f035e0444062801f02160f6c09c859b0212230c0f4822b0aae143a084c59d0b22124406d82fb01ee04a40c685ad036206d4084823510da05d451e4109821220ea0dac9af046a29ba0d8ca8b111605d452d418d8b221674646848303ee0954144863b0c7a18a434e87870da22ce42a187e1047105360bc8a44827306bc12780f70b2e08740f881eb02ce05346a380a5060e28ec0c4410b80ba02642c88c8d0b3a00cc2488129090e117412781af05f603dc2cb8b8507c21c542ac83c3027208ac0f5816703ca05ac00b818902ae042a0c4c7e909f6272209cc05d170a1674019848305f6093c128859b10fa07d4287410b8056070200fc05d05f616442ce8033090e1244241845d0252044406280e30272007c01dc3e1196607c455e401f803e003c17e8042803f093c128810b05f200ec00f8c9d02d608a44618626827304a403641118252235c4748b0d01ae0ae4036810b8f3e0442062c251049e035c06288c3050a21f40f88227042a2e8c4c381c0818b035c2cb8b3b04521c540f58ba3130e22d40e04099849e1cba03bc031096e2f62019c24f035e017417d80f7006626d403b824f035e017417d80f70066267c04c86890be6230a04cc03300ba093c0d782fb01ee01dc0d889ab137207640dd88d1011e0324128860101ae036c4e3891712be0f8c58585af10762e840f9807116d602644e04077849e06bc02e82fb01ee00cc4da824f035e017417d80f7006601dc41d80db133d01de12781af00ba0bec07b8033135e01dc06289b9043e04260ba89a6818b093c0d7805d05f603dc019895f0192094412a810d133e0314094860116d6271c1f18ce116160dfc11581f303d627044d583731a8102661b985e48067042c019805d0b22167404c892f1332032423981af04a2068c1f18b0b03e604240d881bb036e082c0e6818915d604e20c4c331156904e607485af037e0e7c09c818916c22644466883500e207f20c4c5f10bf217ac31b818903aa2ae2085c03300ba16442ce8099125e26640648473035e09441f18b0b03e61214084ca9d152606d44bf403380ba16442ce8099125e122c4cc80e908e606bc127825102120f8c585810b06fe07cc536818d050a07c4019418d86fe22b2085c0c907c60dfc53681bf031a2644085837303aa) (ReplayFast.packedGroup 6 0x1d022e6cd19191e1f42273c5cd09ce1e0a2ecc811182e1d3a2e7c16d03ca070a2e6c93f18ee13741808aad02d2172451d428d851a22722e5c49705ca0ef212cc3f304b117262b2892083bb26fc0ee45b782da1b9c52c45af9892071a2d6c79f14ed05662ab81588b570b3c444415982b212e22d4c06500d204d2242c2830909169621e859e8b4732cc67d459b81c203940108c3888fb04ac676447180c2019423844658ace0eec2ad43bd8ace0ef45614281850201b20e9c1c303a6071a1d0c3a108fa01b211cc537047211922b8c6c30b511536358838f127115162c2868c8993115c62144658b7611941d084c883c309940f04543842a089a26cc16909b1134e13884d28517159c5f740ff84b629ea069c0ff0c0e18242fd863f01a60604145454186022c3229cc24f1999099e1338c788a230fc42b84509888a1242278c44b01d22fe2277c5c3140913b6297853100d9136e2af867a89af146c644426b84d6093435889391a1e253a232c465125d134e11686248993345403644b1887610d43ce448b8a5a16da097c06500d204ba236c46d00d9121e41e89d3019e258a242c4650b6908e6140823888a30d0422844839792070a23ec12d092111e6127847888f702ac36741d988be076223cc19918d5119e23486b084e710f4139437b886e0dec29f85410cbe2f5222cc49f09b5114629080a888430b1c12588e483b307642f942418332317c0eb41d183a2090467241d18a420d040e88511093e0d8202cc8970aaa016220ac581082a1eea02cc4410682074402c8420882b1a5420a444d84ba156a214c45b12b9105e2208b28882b160c3d3440d8a5a16c2203c5230b3d0fde0b484d687cb023c5d843cd90c621540b788768793148c28743c784ca08aa1e1c82b13aa21240b889de874713e466c439f921620b4066881c8727160c66143898c2623121bdc5190d050dce28c84950b990d5655e83e0869712242aa8896866305ec4324325833e0922121c55b048633da0f7c50d0a2607bc67b4305893a04f425c42fb869a2eb20c7c01f031d0a9601080428543236c07e8922852f0a5c27684f10f610a5e27787b884b31bdc3f24257803e072a0fbc2ed05d214945c44023804604f45e181f70086018c4db825709a60ae465b4257827a008c5e1823e849710541c382c6847f0f845c28559047b2c0c65b42398b7614e211bc55b040b0f2410242358bce0f0c6184205878e005a0ffc2d902b907de0118bc3027a057425987bc83e732cc1f041eb80460572062c499018a1fda0ecc5bb0c4107560eb83891065074e014815c839f04a404841c18a46129c0cb850e837f0a5c54341af849e0664531418989f215fa09cc0f5049504461948d43099e00542fb806302d9042e08c823f10f504160858b0a8207054c3884101804a0bba076c2610db902b60cc84de8133105c05e840d07b1012628d85190e2500b622d89d0803f16442ce824f009200b404c801f035e1cbc3bb876d0ec6323405186dc813315ec646809881470fac59b4099877223641f08cff050e0c8464e402d805a1e1a024c02d00921e1a03dc11b01ed0126127872f00f616445a3801f035e093c128859d01321d2c64680a302661b3c05683eb0af61d1c1dc88d900920f82056c0eb133d0266128824f035e007c03d859101321ddc1fa8c8d0db902662c88b4701d6164464680a30266267a03dc1af0ed901260178111060a19e2019cb0d006633fa01ec0e1027200441e2809d0bce3282019c2b9193900b601e855d003e06bc12782510b3a165c2c88c61013200cc39587210e52160c056872707722364058807b07e61c8c16982d905921c94396862f0a3219942c4863b0c160a2c081802d0296012203dc07b051218fc061c681018633fa03dc25500f5036e2da86810187112c5a240ad87d202b433f8b4511fe198422587330c82074a019c01f0eee06bc3b6859104a200f400f81af18c200ca03dc0b307722c3408882b90aae119c317403381d616142ae8b430b92181c301860b0c12197433486850c7e02b4019873900f602be2258cfe80f711e4203847b07e60d2c649403381d60a24145825504b2095c03d8cff0b6a00ca04cc01f035e3184128803d0aba093c2c880990d961b5436b86cd0b0a03ac07f85c90c06182c30486690d0a18fc64c828905161b8412a825904ae16d403dc44b168a101c23d83f306960da403d40998132007c3bb801f035e318401e876d07ee16142ae80eb1686172430386030c161a742fd86690bb61a1459c857701a62d1423e85410a860c6c03c8451089a102411c823d0696202a056c3e913f102a629684d0807b073c00f81af013215bc1278251007a1bf405180a9026606fc4cf40a9807a093c0d780a3003e15bc0e786fd04a2026463085910b3602a40568802814703e40518013046902b607580c9133e257c06d8095018620ec2f88b1d003617b42ea80af076e02b439e8735085213c411b8744815b03ac36880ad0e961dec2788236815b02b401c84f103a902b603c81ff110d02a6630873b0ed21d2427886d103b21dc201ec1cf035e00f405480ad01d902a600f81cf007a02a40d78c610132094439c86d30c8e0fdc3b381d9039e0a82056c01f039e00f405481af18c202642b78251182602ac36681eb0b56076449f84e703ee1b6a054c75f01561b5a01ec1cf003e))))) (q (q (q (ReplayFast.packedGroup 6 0x98c10186db091e0a4427a84cb02761804309826f024a2bc423f829909da201c330847b0f4109be2e182af04de17a44bc42918aca15bc3de84fe81f3097c2b7851f0aca170c24c8bfb01f20a5414884f509190a4628f85650b86167c2b784ff05ba0b2c360879f0522089214ac5650a3e126412f856f001e03e45fd84e70b3a10f429881fd0642189421e84270b3a170c33e878f175e13bc15a847f189e0f4a12fc51f0aca12645fd825f05ba0b2c3cf83cf052a167425886db047912c62b2851f17f6097c14a899509610a562e182950b3d12c628f825f03fa15bc00784990aca2fec1e7867d00d600d44df822d05ba0b2c3cf832b0642139c21382c308fe1c541ee86e7076a1e3c1e9c3d30bee15ac25887c30a221bc2258c6a90a3a1c7a1e9c429115d0f3e2e185a5087a0a5614f86c084bf08b4305800f801e086e24c818585ca0b442d6417181da0f4a07cc5c30df2183a007c00f0932094428f85650b4a1b6c2e18bfb030a07e407c826303fa28b444285cf02e2294207cc51f0b8615940fc82510932169424781b3096204ec59880f9138507e612881cb11720ad2096c5c304e224e42a68485025a01520c2c51f0aca003c24c82510b4a1b6c3de822d0a3e15940078251093216942478a73084e12c45fd8637043606cc15181f9166203e45fd856f09fe139c2bb869b0d42196c30b825f02c608740c289f1076a0f3c3d080370de9097e05b85fa843709442e18097839622e401582b104360aa2007c5c30dfa1674126809704e224e42a68485005a003c29a83a0812f1bf42ce82950a3e15942e18bfb012e0cbc360825f0ddd025e37e824d0dbe16742e180968dfb0a5428f85650b8612642d2859f0df21b7c312c2710c491be613281e10cde2f2a14ac5c317f615bc14a859d049a0a7c360848d8a62025e598886b091a025a14ac51f0aca2fec2b785a50df214c419582950dbf147c2b78bfb0a6207f424c867d00d600d457086508a63126428f84ff18f61b7c29785310f92068428946f98a3e15942e1859f0b4a12645fd856f04220994625826b0df207f437086508df312645fd851f09fe2cc44f8822b1a0213340348a150a191bde34d865b0b0d0e4e214876d07261d5a328c4ff0cfa0cbc5d783308b0f2f443b1453793ee10a6386851d0ead10562a389f6872b14dc29680a908521f22043c08703950d462ae84e70aee1a6c2c38c590ca210543bb870d0eae0e541a845878b0e1ddc38688150ead1bbe516888502f62a1233bc76313f21db2310c77707e61d320efcaaf03be19da1a3c1970382016c2978346896318841aec02b06b9105620a84b113ed1bb61e786d7183e1f62007c51f093231ec59886df0a6a003c0d086708dd326fc0b384828997132c57988ca8c6b112c20582690a56232a305c6350c160fc43d0419b8336099a373cbfb0de61b4a370c9bf1909184e30987a507e21bb22d2c5c30b491b7e26f88cb034201ac3e446db832e123a0e3cbe91656071a304c49f0c12122a299ca0f10be05bc43940558a6a14cc03640298052015236bc7c10a3a1c6236ac15309591b4e51d84fe8d9f25cc06788588d9b0cbc198411f80da11b4141811e8bcb17ac15d805a84bb09742f28512804f14540138490801f003c00685350a6606841a38512823303dc08c811b0b69183630683de8cef19dc37446b38aba307c413856b0f961c0c3db86b30fc51b2e29f84ac871f0e3c3fb442f887210bc38b433986720d043fb445d88ba19f21a5c44b0a560d2a361c2f117da1432360c32b09211a7e34f87ea8d7b14fc5a646ad80c6019429d469f8a321f32349cd2903851a4621e8c40886b10bc21a87c4895b157c25646898a66324219fc5830b0a1e320dec33f03790126024871b0a3a1f1a010c02116010c365f6830c858711741614685867e016a341cc59104d17ee2fd8816871b126428f838c8cff0bc442288ca8cfb1f243fb467980260bb22fdc8d302e217ea287c6610a1d19de37d83950ddd19d62218a72897f29440678974897b12fc42f84bd10d119c6653805a8a1f2a9c5cb8884806b00d4287466f811632ea12ec25d0a1d0cc61988b0f10ae05d45114331948a0cc450944c1805e0bb225fc4bf098119a6208855a8ccb018c03381308cc31984441830b10fd19861898b8a8cbf327c11342598f5209643d0465d84f600b2323c519115d12ae2b9869b0d3a1a1c255463d887a2f8a31dc56f09fd18e603c80388c6f18ac13181ca8c6b182c37446318aee3154352462782ea2792237c1530e0d11b6237846c86f70fa41bd43278a7a0c9a23ec5c308f90fde25183f68483093c120412388c2048a242c5bb0909123e247850e8957157c25543278b0e0c9a308c00d0c2118862918bde8c3b147c437445b8ab2116c622461b8ab60afc1ea8cc08c270fb41fc86f884b315bc12c460b87da0fe437a41b98b1a16440e140558372015214ac45f11da0a541614609980a156a303c5c3170518162e1812b117d180e21c843b0ea1180609580e68bff10e421a87d08bfb32543bb45fb923623544cb45f78fae0fc438145f58872311a133c24d04cd141e21e85068b5f16bc0e1445b88b6042c4e845ed887a108a283c55508b6141c21445eb89be016c2f2c533068d173e4df85ce825b331409682510561176e45d85cb85a2172a229c46908a503fe397878901fe) (ReplayFast.packedGroup 6 0x341401584cb1992149c0fe849718f634142b2861b018a007c2e28449070500ae00780570246125c29381fd005632ac105808b1a0a098c5988b2501bd00ae01580570246149c0fe84971662341400f8637039622e45d180dd043a0de2015c057092e00aa09dc0570246149c0fe856504220d7415441398aca0eec2ed412987762b0a091c21b00ae048c27a8bfa824715bc091800f00ae04a428f83950dca081c1198cbd0ddd04a609180570a3e07f4305800f0ade048c02b851f046607f465e820717f6125c27385650fce133c2668459085208440948c810bea18c421741298aee1a6c32d84150dd9048e02b851f03fa04ec63d8bfb018a096402b851f03fa0d42062c51f0aca0e5432684cb07c608fc523846119ea0094062806d0252037a07cc3c516fd039e1f18a190455038637485ce812314ac667405780ae0b6403e805780ae003c2b780e1003e149c5fd84990b920242070c0570ade0382048c0e70d2a0242073c5c909322fec00f85650b8a0e0c2248c8104261b4a070c5c909322fec00f85270c9a024636d86d280af003c2b2856f0a3e2fec24c805701ce04e409980b7024603e407082dd05960cac10382330f3e02442ad8225050609ec02a850d143a1fba091c56f001e039c09c80b70266015c24c8bfb09ce1594091817106420b741658233195a2b4c2e480f50fdd048e09c800f01ce139c2b7812302e315bc3df86e50aee1a6c32d86ed0a8e1acc0b886d6827312645fd851f0aca15bc09c81f506420b74165879f0ab60f8c1b0824b0a1904e609c80f905ba0b2c3cf84990a3e15942e48c81045626fc12e413981ce12645fd851f001e159431d80e106420b74165879f0b9208f41f1822b195a2c9406f8471022e059c2d4806c81cf126428f800f0ade03e4070820701ce08cc09c8a110bca26fc3f3413981ce03e416e82cb0f3e2fec19584990a3e003c2b28c810cfa04bc161412384660b741658d1e81cf03e416e82cb0f3e003c1038bfb0656147c24c80e100ae15940e780e704a6048c09c82830c7a16ec02a855b0842143209cc4990a3e04e433e816980d62d2209cc2dd05961e7c24c8565046e05a45f981f103da31ca091c0570a3e126407c80e117f60cac0078207039e04e407c82dd05961e7c5fd83210932147c2b2812282d3126428f8011164a038406f4123990211741f140e78a3e126407c82dd05961e7c2b2812304f609dc0738034827312142dd80550b65048e07c8bfb05ba0cac165879f093215942e48123190208f40cf8138824b283c2998850824305a4115411f8aaa178a070c32f097100f6116812b007901f61dc82d119710086095807d0042039204bc3b911b20a1c65c407d82560382007c499030a003a015c5651901003e04b800f17f6147c2b2856f0056098c03e82dd05961e7c08f8449053a080a08fc02b0ade003c04b8bfb04c601f428f81fd024901f6372813b045a038a015c00f09322fec28f85650056112403e825103962c8c30f806508e219f426583e280fb00ac2b7800f012e2fec28f807d03fa0b74165856509321e7c08f851f024209c42f58ae10455048633e806b006a2b84113822d0b99047e4a780e7833e08f203ec6e5166214c409080f5189500ae04b800f0932147c2b780e704a2072c03e88b90056047c67c86e4823f159408f40e78ade003c04b8bfb024a13d43728c7b166204ec11680e6824b12642b2856f034213fa08fc2cb1959025e08f8251012e0b74165879f0a3e12642b28693032e08f208fc09705ba0b2c3cf851f001e159408f81f9024a1124101c28f044907e608f809717f60cbc37741258aca1e8a08fc09705ba0b2c28f800f0932159408f829d195a112208fc00f0a3e15940fc8449023e0a9c14f859e823f07e402b809717f60cbc1958091024a164412686df1272153408c8535023d049600781f90892147c04b81fd17f612642b2856f024a167c00885bd03ba19420fcc0970aca12640d0c2cb05ba32b2092cbfb012e0cbc28f81fd093215bc51d812503420ac42de833115c2077e0b380348343025c5fd821f0d99049616e82cb0f3e147c0fe84990dc21b9a04bcbfb024a147c1288637012e003c09d83a901c6077a096c4cd1195049604b8b3118f6003c24c8bfb0a3e15942b7813b00ae03e41d4812503f204b40d0828f1952137c266822883f32cc424c85650a620844625855b15b203d20d0c5650a3e2fec24c812d01ce32f40fc86650342137c2668ca283f3337c1558091166613b426f40e78aca147c5fd8499025a039c09381c501c5039e15580e716660094338412d8422099462582230ab6133420d850c824b015c09d80971662003c24c851f0b1e1be42248125195619bc104806101e60c52092c51f0932163c5fd86f918f62f2c599851309be0d5c20783b107b9025e09282510a3e159404b829d039600ac17482bd0d69025e092800f166208b464b851f0aca163c22480970546080c30f812d07be0f84205846b071904b622484110629025e1288096824b147c2b28125051a0a745fd80f9045a32f42b7800f0932139c3df812d0a6212642b28331043a3202096c2111896156c30483b50aee1a6c32d86ec824b003c24c851f0aca112409283c103de0d5c1ef4125842219a462540f98ade07d2007c21b001e147c2b285c309322fec12f80f904a229cc09681f90b4a)) (q (ReplayFast.packedGroup 6 0x69e11385570ab2018c40781a3034e090c51c42ad844e156401283e105721e7a13ac06500c62764042899b10ba28fc11383a70fce05044b3426580fe2762126c3691499091625f885c8483043c4ba4209833e293c528831910ba02144ec41b393b6069c2858a38833f02344ec412f89ce2b02052c12f0352308c0524165995616ba09dc6bd09b5049e07585a6808f1ab402340f1810a20fa077ca65153605d444f408f8832338a001c1af08390006126894f033e08440008245078d0006108826518fe0ab44a7819d04ea312c132824d0afa03bc00080030b26159c2c5856509a20e3c0ad852f09da0374047813b0561023e0d9808f06c9000e13a849f000203bc093815b01ba000c108855b01e2312a093c27504220994465861d099a08aa000cc4b0422127c000858b0ab603bc2c684d101e30994602822b09aa0f8a000c57d04ea03bc00084dd0c3a251a000c24d04ca312c13a838f01de000424f894f033e08442be80f502ca0efc115800b0026156c1de8593067a1344266880481df000468382ad129e067413a8c4b04ca09342be85050a1603c410481270b3e0e3c158856500da171c100815b0482037407741278002084424f858b0ab6312c2e1833501d215f43c383b5093e08442738a7718c203b42e685770d36196c33583d108121f3a081c77f0e1d03c64a785050002127c156821118960184078858b077e156a078c061189609342cf85530ace159407a85e7055503be2b2815b0ace0cf408140019a0e127c4a7819d042209d462582650afa119407880ef00020d042858bcd0686106c03689f10ab6056c2c58185024e0cf405b81038ff21ff4081838c80030f0462580ef0422127c23282ad129e067413a8265049a15f420e89f10ab6164c2c5815b09a2291c2768127016e04ec15881b3176e0d940c2833d0ff21ffc4008001071a0d342ef413b816e164c0458a990d4e02141b28185067a1fe43fd817b0fe5049e093813a855b0ab42ca8275072a09342c784170afa056c0c28786855b165413a839502e2312c20980f10822163c2cc8265049a084424c89f111961fdc3568baf055a0ac411689fc872b09341328c4b04ea163c1c7859501ea0efc005801303c20cea1c7cba5184d0e363bf871c80b312641718565049e01640cc883303ae1a1463c8c751a46233c49b83bf03c10e0e1f5829886f3095412f437385421e6a090c559024105e60ab8155002d04b62ab812c82ef05e41b9889302ee217a1b9c18102ea29720bcca8f10e605e4520435d89ba33621abc46f0e7d0d461f083e3078211c20f1c1c90396078c3d7434b865e32f21a3c0cf1091073e2a581cf0c910ce62b282a886570f6c58840918d361a643358ad10121077e4df81df03b90c9e05b891e859717bc3228377109e2ea215ec2bd05961b1a176c39f19490b2e0fd86c885871c640fd8798857b07ec37142b580d62eaa0c6cb99031a034406688308113011c044808519cd0abe0bb88788557002c33c408797d2021c02342a98a4a2b6a0f3c1e718050a9e28f80348547139c34b42a183f61c6a14fc2a1133909164df8c9f04890a763cf86ea853323fc59e89f880ab16ec02a412b842a30b2010c12b004100d624c8034852b11041a08422852315b4499407d827201f2147c5610ec508763f484fb144905ae10382970a022892010c02102d611f20ddc25b089e087407581ba850f07ec386415382a61c32141c559042a342405a83d88503158c2d1822884df054c362426b8abe10dc1b9425f8422204a082c4a50209097621d843484b3148444b8341035d00ce169803284970094176424189da001a0d7c38f0a19065e0cc81af032e26a463c423f8a420ce211ecbe712de067c00b4237802a30a2111c51b0da9087607588bc842710e43b142038d1e0d2c35c41fd8a361c32048cb650122100a02cc34103ae09042aa805883f3122444b852b0f5907d601e81228343085c0d04185801e06143be41ed803e094a02ac48500aa16c42d98463050106160c2875683c3127c561418589ce10ec28c818483a30ffc57941cf830e326a0c2c55d095614fc29e867a807b06143be4021825600f42cd80210c0e167427741bd8ac62c0a0d0c4a70de5065e25281bc832710ac44d417184d6312a02cc1d100b1037627380dc825b2f7411540dd81ba04b40b882510d62112c3bb84d307661b720c2c5190ead04b6007812d02e23164024870d02a6048a0b8c99501bb03743c4413b845a078206ec00f0ade251c09680dd02761d5c62c8646827704ec094c567025104ee30186470ead04b6007877c8253148c33a4123864e1b2c35440dd8f12037438684e716ee039e34d8687095d037600787ed001e139c2b4858100921d54354405787e611da015c5c318a1003e02b8123001e159424b82e505a204a41a385ca801f015c091800f0056149c0fe8497166214b468680a914b2245400f80dd03962eac3e440dd8a5a349c1e084690b1e122c4d6841e805704ec02b81230a4e125c0078d050056007c06e848f0996064c1f083e30ab2092c09680e681bb139c29381fd0ade007c3268c110ef2171431a83828057139c01580c58dee15da015c057092e048c29381fd166200ac64b856f001e08cc09d80c51956082c030808b010203cc3f740c58782007c29381cb122a17b4270402b801e15bc02b84970246) (q (ReplayFast.packedGroup 6 0xe2c0128c22805300a400c408393b2002452680051262033400d80790072175c32c83970692019a00cca4b0012293415b83710032020c2f8864f066d020e4ba8005126203343b94075960e276200cc075149e0d2452589d9009a0064471808310ba0cb41f184810755020e0048a4d019a067c5284019803201d61a48009149a2764033c34d1172238a02fc31d14a100960338a4f10ba01e40268025149204343ed80d1176a350451c402593521f6a00cc083149d0026004805f11c500264ec8005126201bc19a80250012294c20c8019022e0efc1f04019866a00940048a53022e01341008387000a0b0400c89a308320efc07a80f7001602840ce80e304ce0292012c02500530134699402594a200145258025149e0c2c5258a51000a24c40668a4f00ea03f44d189750126294c23a8028812730141f0402986d60b2c5d9400994a22934002893110ba006c0668009070a293a004c04d06fa00241a983ae80130d4c026814905361f6c0b9831f0052292c47180090032268a039c44305cd017e1ac804d0c3d01060028931019a013404a810f16b2073461189d8804b0aec012832d174d00261be8473009a27640898c23039a09041be8005009a0024038807310ba28fc0638bb505762b8c1a988f709be0402004c3770012017a00cc00501fa24c2004c3ff15c5001600c8a4f000a292c5288aeb10ba0c4c00c8a4f15d6217404188e3005e033446285d10baa17bc3338009079602ec04d8244801329440048473019a0fea00cc00514962944066804d0616006432b85d30082293404988e3118a027442e409386b213aa00cc005149600640498a5106160dac1c8802f001211cc066826510ba01e404f839711c60d244628cc105de17541998667096e06141fe409d813a1ada049ca5106160dac15d8c37149a010432b809310ba027606a89d8812700242398079013e04dc1cb404194a20c2c44a401994962944185836b001211cc026801905760b34526861f11c601d4079401987aa0f2c5258a5106160dac0048473019a0fec33186430c8a195c66a8a4d07ba115c1c38ce30fba0d244718075072d0016002809310b900160208009000a293c18f8c07164a006416f81a680330c7c1bf804d0759001600288e3003229440048473019a02741a4834d149a2bcc1ce836d08ae294a04ec0cd14a20c6446285d70cb201c40048473072e0dbc1b48a57149a06cc51f80d113b1001652880cd009a13ac04183590692293c52683690126217403c8319013e195c32a85d30c9e001401c4093805e013469e4041801211cc066804d0126026c4ba89a3020e010447184eb0106293c04e80c10bf2196404f8d2f10b9027e0418a4f009a13ac528800908e601e418c80bc813b0d64526836906120c8c190885d14aa01e405e86530bc2073410486be808325d404d89a305720334020830906460e2442e404192ea026c4d18107013e02740498a51019a203c0608b1d0baa2764020885d118a0c6418e8a4f14aa0dfc58c40bd86920d641268396811f0c64528401d86fe2dd2004c009009a00741a98242803b29340478009063e292c196885d06120334041814511c50026527808f13b225d4004836b14960c8419180d10fb500264ec802f003a02fc5258009020e02f209bc34d11c502fe09b8a53022e00bc527808f019a013415c83230716217403c806d039a20dc4d1809b017e30640cd801680132944527808f0612033458f80090ba2099431c885c84cb2a244ec40098c8a17bc17a8009018100160028336826f293c1b68a5108ea112c04789d912ea04dc13a826510b909d61848274826f043c06685ef026e2d8422a89a307fe171a13ac07906da11d45d9426586460f8a104cb7d02e5069e280829714a902f660d89a2811f02f45258a5104ea217410481a7163a0074066808f0489082605e8a4b003a03340268cc1057629340cf861f11c5069e2ea80cd0626192c4628a4f06be238a05ec02f003a203c5a88b25013a02f424b8316817b0ae433f408f81362c9200ec1a7149e294404782650e96082452582b907ae0f540d38a4f054a217403c8a51011e25d413280cd009a203c23a89d914a6045c64e80bd13462d8458e85d5003a283419588c9026102f6017809b18ce02f2152c08f04eb01341524265809a0c64152885c84130ee45a5408f834e08241908a4b05a60c245288a4f0796033402684eb11c60b24197885d0c96067c58e8667149a0fec23a8a53011e09164d18b6112e908262bf83b914aa0b6468b41a7834e0134104824386fa0eba104c209065a21740d3804d116e292c5288a4d019a067c4ec851511c508261d481a7809a069c525837f18dd069e4ec8a51019a0d7c169835311c62934020885d033f0c4c0a2c2b706e22d3c46240cd848a27640668a891261033652880cd12e903ce1a68af8806f00dc3a640d186de0db452b8a5f14a501364ec806500c2018c353808b11c628fc1218931009a069c037c0fd1345013606885dd00c2018c03286a711c6021442e801901e6067c527806f05f601340a28a4c81a3090c498806100c6019435388e3010a217410485d3118a03445284243810a022c113802f048605045c787da8487021404587e681e703cc4d1826511c603f4498802f044e03cc4d1826511c603f4498809d04ea2fe405d40f3844e0184050821101e5) (ReplayFast.packedGroup 6 0x16942fe804d001e055c02587890932016c22580570f55016e000804d001e016c033c0030ec601343ab843700961e2402f8429182e000c3b185fd07e210f422b802b0db9017e025878900061d8c0268757086e017c214807080bf012c3c48001009a003c02f872f00ce1d04001844b1292115c2fe406780020134007805b82aa055c10283de80af14ac5e78cac809700042b2804b0932116c640404b8002147c026800f02a2000c3ab85fd00ae017c214870d00ce016c05481870f06139c540869b009606b2033c001009a003c01883450002015c24c856518ea320202fc49903ae05540ab8219068a005a02bc00109320134007856500ae163c1e08469190216d4206810b0f0610942b5834500be055c656405f8e5e161400185fd0852139c341405780021cbc2c284e7000617f424c8763009a1d5c21b800f0aca27ac2298c81068a02840bc8536809b000424c856505c60b3c65640218002000c3b183ed05aa1d32000c77d00021ddc49f80570e9a00843c18b1b0efa00043bb893f00ae1d340108783092a15ac00187630aba1a6c35086990d0e1a2c5ea8757088a07643c4858100be0fc436e86050c9a1d043b683b70856153c346820f0e1a007c16b804d05e60bf426384c502c614ac11581c104aa005c56083c516e5017e3be80010eee24fc02b874d000600843c184950d361a1c5ea87570cb605842c3405780061d8c1f685770d36196c2a4858702c21d5a010c30100021ddc01084c90ed900862b780010eee24fc18080210072007c3a0804d80061d8c1f183e10896117c2ac878916ee2b040c9802d84b61cba010c4c90eda00b41168020805b26543c4856900061d8c36e80ed0ae9000601680570efa000c3b1862306f61d5c3c18b1b0d36196c21883e900021cbc2a2870d00be1e2402684670dba098433b405f8002000c3b183e9129a161c1e08ce504060a54050825518fe03b202bc77d0f062c6c34d865b00061d8c311837b0eae10c41f484730ade015c3c485c50b021a34386801f0b0e0f0412c8551082d015e3a080030ec6188c1bd875707d2019c02f402d89ce000c3b183e90efa0dec2bb87570d36196c24f8587078211440164033876e0242016c1f90f11000e019875700061ddc219818502a2139c01681f50ef900b601682d90e9900b6001877700661d5c27383f30aee1a8c34080af00ad000e00184430ace0c0c001839b08860a0a001c78300661d5c0018a910efa0b6403e40038f0615ac0018443006615743b6802d001e0b64168874d07f2139436e857311921a740aa8392805b00cc3ab842d0b0615bc3c1856b007a1fa4354400380661d5c03a876d00f2003c01884e7005a1e242c080830272000c5fc844b04d214ac5e784df027e005c043874104b61cbc056808e810f04a43194003810600b43c4858109ce00cc03c800f00ea1db43ab855d010e14ac0018155011f10a45bc400380ea1db401680790a3e110c1dd849900060d143c487ab08961604019800f00621d5c00b869101fe10ec2ec81290851021e46585810062054420c834509be061c09f80170d221cbc0ed825b0e1a04a43a04083805a1e24440869b0c5201d43b6803300f2003c01882a3025e14ac225887117f203a41a284df030e04fc00b869104761cba016c4e700ea1db41dd8507188a00b432e857701d20954232872f0d36083c58940798efa01d43b683bb09ce01e43a085770d3618a404187890a0e3114016865d01d209542328ceb0e5d020e27380750eda00cc3ab8add0926152c23282110e5e25242788cae80f300cc01e80750eda1d5c13987890876305a03aca170f12220434e83ff0066157403a8129072501d650b878911021a94320869d00660ffc2ae874107261b4414483790e5d00ce2b383b9059a0b840f0803280e3139c45740678b761ddc038806709ce15dc06186a280e316ec2fe869500df139c062406788e60b4c310405f8a2e15dc12a80db0d45013612884d28083111461a403f86ce021a01cc77d0e1a1e1c01c815302b6081c28d8741050e048c50d821d02d6109c11980e716ee1e2411c85410bfd00e62738786805305041134025925624f40bd88228013002466c857f181200941a88231007d00960048c0919b20f8c16a833307020d441d7401b90ca0abc4524009801215ec2c6801b04aa0f7c6708b0b078a12e402e82dd16de08aa00dc01b0af6170466c82d9190e04cc05b800919b20c7c4f98323031a1bea00dc57b0b82002416c857f190e087c05b83df078a01741918207003100265fd83db05fa002200cc0ed103d00262b282dd09662b0a002c9d9000a0d2400c8025063e293c004806714990016066802910ba009418480051262006c00c831f149e01e401c85d70cb200241cc8a4c804b01045278009149a006401283b114ae0dd4014885d14a20c640268a5308ea020a026c02900be2764002804d022e038c098405f8082293c0048a4d003200941d88a5706ea11cc014885d011e020a020c975009a006404988e306fe002452680250762295c1ba804100ea294a020c02910ba01c40028931008201ba012c02910ba00640268a55004a293c4ba809311c6017c0028931012a00a442e80cd197e2312049c35f0f6900964ba80cd0052217452a831b000a24c400d8079007217442f785d3072200644ec804d177e2d8408789a314a6)))) (q (q (ReplayFast.packedGroup 6 0x36406240f7861e1d3207ac3110e9903ce274874c81d70c743a640e787ce1d32071c3ff01f5037e1a0876c81bb115c3b640db887e1db206cc3c10ed900d628f803481af07c405140c78896031a06ac62b04ad0346186874c819b084404940ab888a02aa028c62b17ca0142063c44f018d030e00880c2818f19cc3b6400f8a46070c00781c8818b10743b6404d95a20132037c01f00dd030e10a8ca08183093c62d8482817f302422f85f307620f8a039c5bf0a1201cc67340bd94221db2037c06f080d02d603782be815f01bc58b40ab80de2ca2054c06f03dd029e0378860814b01bc56140a380de33ea04fc06f1181026e0378146813301bc0a5409780de2c4204ac06f0b3d024e037855a8113157c26b407d88821db2010c06f004101ee2538011001a070411e825280df158c000406d842e0c9202fc15b02f900e625e803880b3189c421401b80b2006a02dc4b7145500fe044859d007d00d600f803480b301640ba818114d501660a68a9e80af262c4be405586161d32028c02b03d500e64338893098622a201ac19900b200d2017c06f0e9900ae5cd81ca804f00bc01380b48017002c01540338a1e1d32005c02f11ee2c3400582110056155c17282e111d2148c12e8af30a1a14ac01882db0d860ec40c280a900aa0cfc34f8c3f0d561f943ef87f1024e1e4a015c109001729dc1dc856700be002c16d844c8027054c38d400b8b92004c2b38a310b16337418f800b002202541e285e707be009c095802b00661a5423c8118806716542a885970b16164c08d81af047e2b545f580f7032e1242015c5c90026159c518855100220f142f3802702560f7c10a802b041a0d844b7402b8aa2164c0ee822a80270f14013812b07be046c00988e911ee236404c80f90b1e167413d80330b65004e1e280270b923374190805100560f7c5188bff078a179c09585210016004404a811b042a004c06f8c870072007c070822b135202f2009c00b078a004c2f3829d00ae33641194057878a179c09982ed012603b4493405186463372015c02b004e04ac1e283df0236002c0088cdd0bce025418f832306420cec03d841900a209b4036805700b612cc2b2871480b70044518815f0a52013c5ce405784da00440b68543052605f2028c02702560f141ef85e7067601ec3268cdd06420c8c10a800b002231fc115816d137e018c33281e505da015c5ff809300a2237c00189d480af004c00580110aca2fec2598cb68057009c09583c507be046c2b388e911ee02640b880f8804f0f1410a800b0022027c04b8cdd0bce0254191832100ae06c466c802b0b8602dc16982d907ae009c5ff805b01ba09b411580a702061fa451b86cf0e0900ae04b8cdd0642015c66c83c50bce027c10a80110056282a02bc0970016004404f805703fe02da02bc09719ba0c84191800b002202541e285e707be027c04d80b70ace0b4c16c83d7030a01f438a857d078a085402b80a5045633ec33287e901461c12052c11d04e20a342818b9080fb00441e285e7026601f464f83c280fb159c0998715078a179c10a822b044a04b411989bf0af606e403e8373057a054c2434097813e0f14009800b0b9213041758567088e078404b40a3940e0d1c4b5409f8026004431780a50b920044005815d19ba0c846438011001608d4051809f01ae2fec3f489d481470044009862f0016054405180d9046208b406b8cdd014a08d41908bfb015602ba05ec5290396074c0278978815f05441e140ab82a2002c008816d137e018c0f28051031e00e2052c5c90555028e0a8809f842a150c009800b002218bc66e860d0716335c650830103ed027624a84e30445025617f8cdd18660f82049c70109c61bfa048c0a30eed014e1e083be80a30144029801f17b5023e18c874c810f0c4c3a6408383d2079a03ec9cf108205fc4f44079957e220a01ac499079200d4356816480eb1b242b184450b7e007c203405988f20162038c499037a19fa037c3f507de1f42033c0ab0705017e24f810480bb128c26c400180021e1a003c52f000d016e2e183a080af154408f405591b2163c2bd404d84b6073a025c0eb123223c2019c27b042231c41628246805708cc32f400989f20022010c44510c1003e6558bc6800709bc36c40018006012c026800100061d8c01086dd00560fb4007874d05ee0152015c001069e000c02586f716710086000834f00061d8c0258c2b0ed9003e000800308be17f2000c057001e1e242b4872f00061d8c025876d08560edc2c180330002096c3a084e70d522ddc214869b01d630ac222866b080a1b74225802a80031e2400082a30a56016c465400f8f12016c0198001119614ac0018763003e008400784b700be0fb43a685c900b9017e02580030dee2202010c0570002159401082a90b8603fa02dc3350f1215a402b872f00961db4001876301d61abc336869d09ce15ca02bc04b0002126402b81d703aa20cc295805b0f1201641638af309ce09a422583dc80b711e402b40338002126428f804b0eda000c3b187770bfa00cc440405780ae000c3b1805b07da0fc43a686dd00be16ec476845f0d1209fc13e82f700d9017e3c4856900061d8c02d83ed0e9a0004025876d0856160c27386a905aa10a202dc4e70006012c06240578006012c026c5fd00dd012e00180010aca147c02f806704a2) (q (ReplayFast.packedGroup 6 0x3fc03b8011002a005a008c1550226004402a8a7f0032289a011c03b000a04342c8858d00b600a408b8033028e008c06a4029936e00a2019c04900560014027816507ca00ca027c00b021a1634002859100b603ec014815505ce00ac07f8257009e047c02f403b8076012602d8005099e030c015810d0b2201dc018815100d62692018c9bf03e2035c110812301b233cc124402b800a016c0348cd715a607ca002c02b02ae001401882ad00b101165698cca806300ac08a8228805700c4015805b06520d52021c4ad092a1e0a015c031029600ac3f3823701fe002c06d822705f21e7a018c07701fe016c01880f906a234ba018c05b001600ac07d87e6805701dc1148c570291006e08b805a802304342c8858d00b6045c0aa801b0022328c2678aa680372a143158051145a072c00cc15302d500561a88b0507c5004602a80f711090036012800d0086004400a8965020a05c464b81130b1a0c1400c4015801a00543cf801b023201c200dc031022600ac012800d0086011400d817700aa03d40434045805600c4089800d004a010c25b80ee806300ac012800d0086127400a801102f21e7c0a78191023a03ba015c02b18f6149424e83050232077a015c077004a00ac0b3821f08da04ca015c025001a010c09884b701de020c08e4025804a0034018802b002a1e7c0228111044d011607f807706a100c602d8025001a00ae0968044804b002c029803109fa0034008805300ba00ac25b8049025602ec07280ed0049012602984b7009206840308049021a087c04f405f81ca036a02ec053009202040058d2b096e12d4089824f0329014e029800b18f5014e0828011027e0034024849b0b56164404980d90199012600a80490022003400586111a5604f40bc8113017605c400c4049802a00c401580610022003400584fd093601740948077014a04b405c80d901c6014c35d8c7b029a02541b1804880a700c402e812900a60ea40ba814d06b6025202ec03100ca0054029830706a1014e0058053088a31ea029c02b001631ec1d28140806305ec082858d0b2200c404d8099012e018c07e811302f900c6082859100b604c4018812100da06fa018c06100a500ae03f808b00ca00c400a805d17e204142c8858d00560c1c26a8011001a1284042805f09720564054809300620054032807f00ba2fc418381050b1a022c042812509aa017c2c8802b02b201ea02fc5910b1a00ac02f407b827208aa02ec05d00ca0054018817b060d017600a806500620fdc1834031810a023403f807b00ba0344018810480bb01ec02e40318016163c2c68d2b0c2231ec018836480f701ec092835080f705ec092806500c6002c695853b18f6049c03d833882f7046409fc00b1a55049603b80bf020704b408440ef81de040c1984031857600c4259800b19ba0ba4653813f12dd021e04388a081df03bc0928087079905d629284fc80eb05740018a20800301d400040fd81fa120a05fc0bf000101ce03980008107020c00040c181fa0302007c0fd001d01ee07e807a82e70e8c0004171990e00020b4c0fd02d100fe01f800082df2d1c000407180e20002020c041000105ae07e837282cb03f415a416181fa2e320afc0fd0585057607e82bc82af03f45cf415598da00020a8c2810001053607e81ec82970624000414981fa2e520a3c0fd0f5d051607e8cd28283339c000413981fa2a1a09bc0fd10f904d661a8000826730ec000413198120002097ca71000104b61188000825715e400041298b720002093c5bf0001048e07e8284823f03f409a411d81fa082a08dc0fd0dc504662798000822f13dc000411381fa081a087c4f9000104365848000820b15ec00040fb896e214a07cc0010572071403289a509e6002c125400980120002075c0fd020903861ae8000815f03f40c540a199b2000203cc0fd0e81016e2bf8000802f00042bf800101fa016c27c8017145601e410383571506054c1504079802e016c0508005065e01e2050c001002e016c30c8523003e00a607e80e0802f000402d84f917fe08dc0188017027a00a203bcad70001016e00080fd00b631b4584858d0b2201dc315805103c6000407e805b18da01dc584858d0b220144515862b180e2abc103870b01f6039c005871880a301440ad40778016000402d857f155e220c0438aa5099e001403b807880b70004557805b05e2043444180eb15662bb4034838b1612163c06280f919e60f1405080ae821b016c697806515d9016e5528001155e03d4043888315ae34bc55982631506018c27e805b02de00144df82a68217002c429410981fa04ca083c1b5111504160d48b8c820701540924101803e02aa06dc0fd01da036a07fcc07000103f62be800081b704cc19340b594ce03dc52e40af816a02bc65c40bd816e2492026c55f0b121aac26d862d009902ce2ff842b017902c606c83de815303644f840938022085c597813f04f233ca047c08f1099012618a8817011e0a7a005c21b00160ee405885990b1e109c06d8447000215ec26e80b30092054c2c184ad092602a404940b38162110c000857d0b1e3234099800b07720a2c06d8583088e109c103804906e6273c4048c6906ad02a62ab821107c2074405440b191b2009c46c80b1161a0ae4059822e81f303e455440fb91e62a0c0d58a2a81f32ac420089b2818b) (ReplayFast.packedGroup 5 0x43c1856d000a15c200fc00b0036032403c876304aa2a5407480a10eee0fac05b810901a6249a00dc0230016006c0648113003e250c02b800d1449007e00d813101c2002c2ff870d0f1201e43be85810111006e004800b014200bc09887770f121d8c14c800b0c3a147c00d84991221007600587628037037c30e40078036001400f8007002a000c25d852b022604bc26f88cb197a26fc17886dd006e06d400e800b02bd0076555885a800f001400a801b021e007436480070c2a1bfa00ec01b000a0054012810f001a056c089802702d600a40b1834b06420072014c1830e19009e1a5884c804b001400d810f001a056c089801f019e25b4011c28700f1007e0028015003612ec00f810f0226056c0068a2302ba008c1988857137e25c424380cb125a2d4c0d2870c804700541a5401f802a1b7400a801b000612ec295812f006e137c4658cbd137e0bc443284c31121001600c852b0036008c00184dd0b421cbc03c825b000a1df439785810016007c037876304d61d5c055809100f9001601181c1002a12ec08784df119616dc65e82f1001601143b181370009008e0e08523002a097c056883304ee093c0cc80230286074c0e3816105d9008e29181990181007642584c310a1006e00d801d0016005407984bb0a56137c465851f09322fec4df80af05e232f4488803902ee0d4c26180b4803b002400dc77d01421ddc00a80790b02002c2ff809d0a561b74386876307d6006c148825504b614e4397401b8896113c0584007802a046a002c037020d000e09580048003002c0008025022e04641734001802a0014003800b004a045c07880b701d6004c001870900460002001c007088a000c294814d0269001e0818004800700140968005004a045c005800701e204640958109016e03ac009802102b61c240118005025a044c0ae800300ea023c51140078016009408b808d000e007458383e2800f001409680b7000a009408b8007185e03c4009801b000100960028105024e040a00dc005025a045c00d81130016004c3848023806e20a441081b502bd006e005811702320b9c002812d0a52042400f8040802f001409680bf0212005c00c82ed069604c200cc005025a1b7200bc005025a009a00ac12d0009004e05b81a301da01e436e8013022607ec00a815b001a24a200ac173006e32f4410401380f203b405b81fb03460424089891c802305a4159400d905e004a002c02b000a04342c880770092337401d800d0036028c2ac803104490036011800d02aa056c008400d8076012466e802b000a04342c8805b01fe002c03b816d09fa00940068b05006232d2008c0230092))) (q (ReplayFast.packedGroup 4 0x1cbc0058015001a02dc084803500262492007c00f097613f4002400f8012000a006c0050006002c0878015036d000e3be80018016000400e800f03fa044c254815b00f20a1c002800309ba00343c48a23101a02fc0598777008605bc07340018016007400781fd022612a40ad8079050e001400184dd0b0200345118019000205bc0738b150eee109c21582e700e60d4c06e80c4803301e4007870d0c2a1e0a007c00b002e003c29580070f060064012872f0426002c294876300f234442688187066a007c06f401980161d8c00280790b021374254803d0eae10dc2918025009a1cba007c00b0ec6005c2d08581000a13742af84a9001e1cbc00d8019007a1d5c21b813a80330014001801902021dda00cc00b0ec60014001807900de06ec03e400f80161d8c2c0800500061374007878304d61d5c01080a700fa1ddc0338018801f0014001816f049e12a40cc849f0216003a012c52b000e33443c14017802e1e2200fc3b70095001600a80050db9006e3c4802d00f1001600582610009004e00580130e11001600581310f121d8c03c80050e5e006c01b81b518a6326200dc00b02621e2403c825b0b021d8c14780a10bfe1ddc1448b270c7e0024340803d018e22c2002c00b01921d8c00280a10eee0fac05e4005803e006c03c81310f12) (q (ReplayFast.packedGroup 2 0x4643c140018002001c004877c800f002c3bb80bf001a001c3c4400d801e002c3bb80bf0976003400080050efa008c29380150dba00fc01b8035114e004400d888a801f002c3bb80bf097600343c48007002a1b7401b800f028a34b4453400f9542011c43c400b802e003c23984bb00f216842b6800715ce) (ReplayFast.packedGroup 0 0x80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20094 : (runProg 6 (evenMask 217) (s20094,get4 s20094 0) p20094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6150,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1210,(R Z7476 u16 16),Z1210,Z1210⟩,Z2310,Z3446⟩,⟨⟨(R u71 Z363 71),(R Z6842 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1597 91),(R Z7691 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2489,Z3762⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z7027 u108 108),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,(R u107 Z1799 107),(R (R Z2718 u84 84) u120 120),(R (R Z4895 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),(R (R Z7251 u28 28) u75 75),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u71 Z2012 71),(R u62 (R u57 Z3125 57) 62),(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6737,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1378 91),Z7517,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2345 u125 125),Z3524⟩,⟨⟨(R u65 Z430 65),Z6876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1646,(R Z7729 u108 108),Z1646,Z1646⟩,(R u121 Z2547 121),Z3862⟩,⟨⟨Z790,(R Z7076 u16 16),Z790,Z790⟩,(R u98 Z1847 98),(R u126 (R u117 Z2806 117) 126),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),Z7314,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2061,Z3211,(R (R Z5669 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6782 u16 16),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1487,Z7581,Z1487,Z1487⟩,(R u126 Z2382 126),Z3619⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z6896,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u65 Z1698 65),(R Z7828 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3885⟩,⟨⟨(R u65 Z845 65),(R Z7124 u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1905 117),(R u57 Z2940 57),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1123,(R Z7384 u108 108),Z1123,Z1123⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3303 126),(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6812,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1578 u27 27),(R Z7619 u108 108),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u107 Z2434 107),Z3715⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z6955 u108 108),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,(R u98 Z1756 98),Z2669,(R (R Z4798 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7185 u75 75),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z1966,(R u62 (R u57 Z2971 57) 62),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R u7 Z1149 7),(R Z7428 u16 16),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z3382,(R (R Z5836 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6305 u16 16),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z7485 u16 16) u108 108),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2320,Z3456⟩,⟨⟨(R u71 Z367 71),Z6850,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7699,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2502 u108 108),Z3778⟩,⟨⟨(R u7 Z719 7),(R Z7033 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1818,(R u117 Z2758 117),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R Z1044 u5 5),(R Z7272 u75 75),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u71 Z2019 71),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6744 u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z7525 u28 28),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,(R u62 Z2351 62),Z3591⟩,⟨⟨(R u14 Z447 14),Z6883,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1652,(R Z7754 u28 28),Z1652,Z1652⟩,Z2560,Z3868⟩,⟨⟨Z802,Z7084,Z802,Z802⟩,Z1854,(R u126 Z2818 126),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z1082,Z7337,Z1082,Z1082⟩,(R Z2077 u120 120),(R Z3233 u64 64),(R (R Z5690 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6791 u16 16),Z247,Z247⟩,⟨(R Z1498 u125 125),(R Z7588 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2396 u78 78),Z3645⟩,⟨⟨Z546,Z6900,Z546,Z546⟩,⟨(R u98 Z1740 98),(R Z7844 u108 108),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2642,(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),(R (R Z7133 u28 28) u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1924,(R u57 Z2945 57),(R (R Z5355 u26 26) u90 90)⟩,⟨⟨Z1127,(R Z7393 u108 108),Z1127,Z1127⟩,(R u121 Z2128 121),Z3326,(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6817,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1582,(R Z7627 u108 108),Z1582,Z1582⟩,(R u107 Z2439 107),Z3733⟩,⟨⟨Z599,Z6976,Z599,Z599⟩,(R u98 Z1760 98),(R u20 Z2676 20),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨(R u91 Z958 91),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u7 Z1981 7),(R u57 Z3019 57),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨(R u71 Z1165 71),(R Z7442 u16 16),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2254,Z3388,(R (R Z5854 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7495,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2328,Z3503⟩,⟨⟨Z386,(R Z6865 u108 108),Z386,Z386⟩,⟨Z1635,Z7718,Z1635,Z1635⟩,(R Z2506 u108 108),Z3823⟩,⟨⟨(R u7 Z725 7),(R Z7047 u75 75),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1826,(R (R u117 Z2769 117) u125 125),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z1050,(R (R Z7287 u75 75) u108 108),Z1050,Z1050⟩,Z2030,(R u126 Z3203 126),(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6755 u75 75),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z1430 91),Z7533,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u62 Z2360 62),Z3609⟩,⟨⟨Z470,Z6887,Z470,Z470⟩,⟨Z1656,(R Z7760 u28 28),Z1656,Z1656⟩,Z2590,Z3876⟩,⟨⟨(R Z806 u78 78),(R Z7097 u28 28),(R Z806 u78 78),(R Z806 u78 78)⟩,Z1863,(R u117 Z2864 117),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨Z1104,(R Z7356 u28 28),Z1104,Z1104⟩,(R Z2081 u120 120),(R (R Z3258 u123 123) u125 125),(R (R Z5695 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z6799,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u126 Z1541 126),(R (R Z7593 u28 28) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2405,Z3672⟩,⟨⟨Z561,(R Z6928 u108 108),Z561,Z561⟩,(R u98 Z1746 98),Z2651,(R (R Z4788 u26 26) u90 90)⟩,⟨⟨Z864,(R Z7141 u108 108),Z864,Z864⟩,(R Z1950 u34 34),(R u121 Z2951 121),(R (R Z5363 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z7405 u16 16),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2159,Z3351,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6830,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1586 91),(R Z7646 u28 28),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2451,Z3741⟩,⟨⟨Z644,(R Z6995 u28 28),Z644,Z644⟩,(R u98 Z1764 98),(R u20 Z2686 20),Z4858⟩,⟨⟨(R u20 Z973 20),(R (R Z7211 u75 75) u108 108),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u7 Z1990 7),(R Z3092 u64 64),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R u71 Z1172 71),(R Z7455 u16 16),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2258,Z3424,(R (R Z5872 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6725,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1280 121),(R Z7508 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2336,Z3517⟩,⟨⟨(R u1 Z398 1),(R Z6870 u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1640,Z7722,Z1640,Z1640⟩,(R u121 (R u117 Z2538 117) 121),Z3858⟩,⟨⟨(R u71 Z745 71),(R Z7068 u16 16),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1836,(R u62 Z2789 62),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7297 u16 16) u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2053 u56 56),(R u126 Z3207 126),(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6773,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1470 u30 30),(R Z7568 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 (R u14 Z2367 14) 62),Z3614⟩,⟨⟨(R Z490 u90 90),(R Z6891 u28 28),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z7791 u108 108),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2608,Z3880⟩,⟨⟨(R u1 Z817 1),Z7112,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1899,Z2869,(R (R Z5342 u26 26) u90 90)⟩,⟨⟨Z1114,(R Z7366 u108 108),Z1114,Z1114⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3291 126),(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6804,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1556,Z7599,Z1556,Z1556⟩,Z2429,Z3696⟩,⟨⟨Z586,(R Z6940 u16 16),Z586,Z586⟩,(R u98 Z1752 98),(R Z2663 u123 123),(R (R Z4793 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7169 u108 108),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u98 Z1957 98),(R u121 Z2963 121),(R (R Z5371 u26 26) u90 90)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7413 u16 16) u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2185 u108 108),Z3372,(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6835 u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1591 91),(R Z7682 u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2477 u16 16) u64 64),Z3756⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z7005 u108 108),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,(R (R Z1790 u3 3) u43 43),Z2706,Z4867⟩,⟨⟨(R u20 Z980 20),(R Z7232 u75 75),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u7 Z1996 7),Z3115,(R (R Z5401 u26 26) u90 90)⟩,⟨⟨Z1182,(R Z7468 u16 16),Z1182,Z1182⟩,Z2262,Z3430,Z6114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6158,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1222,(R Z7477 u16 16),Z1222,Z1222⟩,Z2316,Z3451⟩,⟨⟨(R u71 Z364 71),(R Z6843 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1598 91),(R Z7692 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2495,Z3763⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z7030,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,(R u107 Z1805 107),(R u117 Z2751 117),Z4897⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z7253 u28 28) u75 75) u108 108),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R u71 Z2013 71),(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6738 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z7518 u108 108),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R Z2346 u125 125),Z3528⟩,⟨⟨(R u65 Z431 65),(R Z6878 u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1649,(R Z7735 u28 28),Z1649,Z1649⟩,(R u121 Z2548 121),Z3863⟩,⟨⟨Z791,(R Z7077 u16 16),Z791,Z791⟩,(R u98 Z1848 98),(R u126 (R u117 Z2807 117) 126),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z1076,(R Z7322 u28 28),Z1076,Z1076⟩,Z2067,Z3230,Z5670⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z6783 u16 16) u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1490,Z7582,Z1490,Z1490⟩,(R u126 Z2386 126),Z3620⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),(R Z6897 u108 108),(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨(R u65 Z1700 65),(R Z7837 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z3886⟩,⟨⟨(R u65 Z847 65),Z7126,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u117 Z1911 117),(R u57 Z2941 57),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨Z1124,Z7386,Z1124,Z1124⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3306 126),Z5716⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6813,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1579 u27 27),Z7621,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2435,Z3725⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z6961 u28 28),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,(R u98 Z1757 98),(R u20 Z2670 20),(R (R Z4835 u56 56) u120 120)⟩,⟨⟨Z917,(R (R Z7188 u16 16) u75 75),Z917,Z917⟩,(R u98 Z1968 98),(R u126 (R u121 Z2992 121) 126),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7430 u16 16) u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z3384,Z5846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6326 u16 16),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7490,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2323,Z3458⟩,⟨⟨(R u71 Z368 71),(R Z6852 u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7701 u108 108),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2503 u108 108),Z3780⟩,⟨⟨(R u7 Z720 7),(R (R Z7038 u16 16) u75 75),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1823,(R u117 Z2761 117),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7278 u75 75),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u71 Z2021 71),(R u126 Z3200 126),(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6746,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z7526 u28 28),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,(R u62 Z2354 62),Z3595⟩,⟨⟨(R u14 Z453 14),(R Z6884 u75 75),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1653,(R Z7756 u28 28),Z1653,Z1653⟩,(R Z2581 u34 34),Z3873⟩,⟨⟨Z803,(R Z7085 u28 28),Z803,Z803⟩,(R u98 Z1856 98),Z2825,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z1088,(R Z7339 u108 108),Z1088,Z1088⟩,Z2078,(R Z3234 u64 64),Z5691⟩⟩,⟨⟨⟨(R u14 Z267 14),Z6793,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1499 u125 125),(R Z7590 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2401,Z3647⟩,⟨⟨Z548,(R Z6911 u75 75),Z548,Z548⟩,⟨(R u98 Z1741 98),(R Z7845 u108 108),(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2645,(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z7134 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1927,(R u57 Z2946 57),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨Z1128,(R Z7394 u108 108),Z1128,Z1128⟩,Z2136,Z3328,Z5746⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1583,(R Z7628 u108 108),Z1583,Z1583⟩,(R u107 Z2440 107),Z3735⟩,⟨⟨(R u14 Z609 14),(R Z6978 u108 108),(R u14 Z609 14),(R u14 Z609 14)⟩,(R u98 Z1761 98),Z2680,Z4847⟩,⟨⟨(R u91 Z961 91),(R (R Z7200 u16 16) u75 75),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u7 Z1984 7),(R u57 Z3020 57),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R u71 Z1167 71),(R (R Z7447 u16 16) u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2255,Z3390,(R (R Z5860 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7497 u108 108),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2330,Z3505⟩,⟨⟨Z387,Z6867,Z387,Z387⟩,⟨Z1637,(R Z7719 u108 108),Z1637,Z1637⟩,Z2507,Z3830⟩,⟨⟨(R u71 Z733 71),(R (R Z7049 u75 75) u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1827,(R (R u117 Z2770 117) u125 125),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7289 u75 75) u108 108),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2031,(R u126 Z3204 126),(R (R Z5584 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z6758 u75 75),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z7553 u108 108),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u62 Z2362 62),Z3610⟩,⟨⟨Z481,Z6888,Z481,Z481⟩,⟨Z1657,(R Z7761 u28 28),Z1657,Z1657⟩,(R u98 Z2596 98),Z3877⟩,⟨⟨(R Z807 u78 78),Z7101,(R Z807 u78 78),(R Z807 u78 78)⟩,(R Z1869 u108 108),(R u117 Z2865 117),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨Z1105,(R Z7357 u28 28),Z1105,Z1105⟩,(R Z2082 u120 120),(R (R Z3259 u123 123) u125 125),Z5696⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z6800,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z7594 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,Z2415,Z3689⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z6932 u16 16),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,(R u98 Z1749 98),Z2655,(R (R Z4789 u26 26) u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z7159 u108 108),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u98 Z1951 98),(R u121 Z2952 121),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u7 Z1137 7),(R (R Z7407 u16 16) u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2162 u34 34),Z3353,Z5772⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6832,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1588,Z7673,Z1588,Z1588⟩,Z2454,Z3750⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z6996 u28 28),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1765,Z2694,Z4861⟩,⟨⟨(R u20 Z974 20),(R Z7213 u75 75),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u7 Z1992 7),(R (R Z3093 u28 28) u64 64),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z7456 u16 16),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2259,Z3425,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6727 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1368 91),(R Z7512 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2339,Z3519⟩,⟨⟨(R u65 Z418 65),Z6871,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1641,(R Z7723 u108 108),Z1641,Z1641⟩,(R u121 Z2541 121),Z3859⟩,⟨⟨(R u71 Z746 71),(R Z7069 u16 16),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1837,(R u62 Z2790 62),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z1060,(R Z7301 u16 16),Z1060,Z1060⟩,(R Z2054 u56 56),(R u126 Z3208 126),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R Z6775 u108 108),Z182,Z182⟩,⟨(R Z1471 u30 30),Z7572,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 (R u14 Z2368 14) 62),Z3615⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z6892,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7792 u108 108),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2613,Z3881⟩,⟨⟨(R u1 Z823 1),(R Z7114 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u117 Z1900 117),(R Z2876 u120 120),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨Z1116,Z7367,Z1116,Z1116⟩,(R u121 Z2115 121),(R u126 Z3293 126),(R (R Z5706 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6807,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1557,(R Z7601 u108 108),Z1557,Z1557⟩,Z2430,Z3708⟩,⟨⟨Z589,(R Z6941 u16 16),Z589,Z589⟩,(R u98 Z1753 98),(R Z2665 u123 123),(R (R Z4794 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7179 u75 75),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u98 Z1961 98),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z5372 u26 26) u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z7417 u16 16),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2226 107),Z3373,Z5788⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6837,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1592 91),(R Z7683 u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2478 u16 16) u64 64),Z3757⟩,⟨⟨(R Z651 u69 69),Z7022,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1791 u3 3) u43 43),(R (R Z2714 u84 84) u120 120),(R (R Z4886 u56 56) u120 120)⟩,⟨⟨(R u20 Z982 20),(R (R Z7234 u75 75) u108 108),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u7 Z1997 7),(R (R Z3118 u108 108) u123 123),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨(R u20 Z1193 20),(R (R Z7470 u16 16) u108 108),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2264 u43 43),Z3434,Z6126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6162,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1229 u84 84),(R Z7478 u16 16),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2318,Z3452⟩,⟨⟨(R u71 Z365 71),(R (R Z6844 u28 28) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1603,(R (R Z7693 u28 28) u108 108),Z1603,Z1603⟩,Z2500,Z3764⟩,⟨⟨Z705,(R Z7031 u108 108),Z705,Z705⟩,(R u107 Z1808 107),(R u117 Z2755 117),(R (R Z4901 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R (R Z7261 u75 75) u108 108),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,(R u71 Z2016 71),(R u62 (R u57 Z3131 57) 62),(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6739,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z7520,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,(R Z2347 u125 125),Z3531⟩,⟨⟨(R Z436 u75 75),(R Z6879 u108 108),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1650,(R Z7749 u28 28),Z1650,Z1650⟩,(R u121 (R u117 Z2550 117) 121),Z3864⟩,⟨⟨Z794,(R (R Z7078 u16 16) u108 108),Z794,Z794⟩,Z1850,(R u126 Z2815 126),(R (R Z5329 u26 26) u90 90)⟩,⟨⟨Z1077,Z7326,Z1077,Z1077⟩,Z2071,Z3231,Z5671⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z6787 u16 16),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1495 u125 125),(R Z7584 u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2388 126),Z3642⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z6898,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨(R u65 Z1701 65),(R Z7838 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2634,(R (R Z4768 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z7128 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1914 117),(R u57 Z2942 57),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z1125,(R Z7388 u108 108),Z1125,Z1125⟩,(R u121 (R u107 Z2125 107) 121),(R Z3315 u120 120),Z5725⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6814 u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1580 91),(R Z7623 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2437,Z3727⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z6965,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,(R u98 Z1758 98),Z2674,Z4839⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R (R (R Z7192 u16 16) u28 28) u75 75),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z1974,(R u126 (R u121 Z2996 121) 126),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7434 u16 16) u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R u107 (R Z2241 u75 75) 107) u123 123),Z3385,(R (R Z5850 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7491 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2325,Z3500⟩,⟨⟨(R u71 Z369 71),Z6855,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1633,Z7712,Z1633,Z1633⟩,Z2504,Z3782⟩,⟨⟨(R u7 Z722 7),(R (R Z7043 u28 28) u75 75),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1824,(R (R u117 Z2766 117) u125 125),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R (R Z1047 u5 5) u53 53),(R (R Z7279 u75 75) u108 108),(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,(R u71 Z2022 71),(R u126 Z3201 126),Z5564⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6749 u16 16) u75 75),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1426 91),(R (R Z7527 u28 28) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u62 Z2356 62),Z3596⟩,⟨⟨(R u14 Z458 14),Z6885,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1654,(R Z7757 u28 28),Z1654,Z1654⟩,Z2582,Z3874⟩,⟨⟨Z804,(R Z7091 u108 108),Z804,Z804⟩,(R u98 Z1857 98),(R u117 Z2862 117),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨(R Z1101 u30 30),Z7347,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2079 u120 120),Z3246,Z5692⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6795,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u126 Z1530 126),(R Z7591 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2403,Z3651⟩,⟨⟨Z550,(R (R Z6913 u75 75) u108 108),Z550,Z550⟩,⟨(R u98 Z1743 98),(R Z7850 u108 108),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2646,(R (R Z4786 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z7136 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1928,(R u57 Z2947 57),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1129,(R Z7398 u16 16),Z1129,Z1129⟩,Z2140,Z3337,(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6825 u108 108),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u91 Z1584 91),Z7637,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u107 Z2444 107),Z3737⟩,⟨⟨(R Z625 u5 5),Z6986,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u98 Z1762 98),(R u20 Z2681 20),Z4848⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7204 u75 75),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u7 Z1986 7),(R u57 Z3029 57),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z1169 71),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2256,Z3413,(R (R Z5861 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7499,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2332,Z3509⟩,⟨⟨(R u1 Z389 1),Z6868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1638,Z7720,Z1638,Z1638⟩,(R u57 Z2509 57),Z3833⟩,⟨⟨(R u71 Z739 71),Z7062,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1828,(R (R u117 Z2771 117) u125 125),Z5266⟩,⟨⟨Z1054,(R Z7293 u16 16),Z1054,Z1054⟩,Z2041,(R u126 Z3205 126),Z5598⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z6760 u75 75) u108 108),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1461,(R Z7561 u108 108),Z1461,Z1461⟩,(R u62 (R u14 Z2364 14) 62),Z3611⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z6889,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1658,(R Z7783 u108 108),Z1658,Z1658⟩,(R u98 Z2598 98),Z3878⟩,⟨⟨(R Z808 u78 78),(R Z7103 u108 108),(R Z808 u78 78),(R Z808 u78 78)⟩,Z1871,(R u117 Z2866 117),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨Z1110,(R (R Z7358 u28 28) u108 108),Z1110,Z1110⟩,Z2083,(R (R Z3260 u123 123) u125 125),(R (R Z5699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6801,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1553,(R Z7595 u28 28),Z1553,Z1553⟩,(R Z2423 u43 43),Z3690⟩,⟨⟨Z583,(R Z6933 u16 16),Z583,Z583⟩,(R u98 Z1750 98),Z2658,(R (R Z4791 u26 26) u90 90)⟩,⟨⟨Z897,(R Z7163 u108 108),Z897,Z897⟩,Z1954,(R u121 Z2961 121),(R (R Z5367 u26 26) u90 90)⟩,⟨⟨(R u7 Z1139 7),(R Z7409 u16 16),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u98 Z2171 98),Z3355,Z5773⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1589,(R Z7674 u108 108),Z1589,Z1589⟩,Z2459,Z3753⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z6997 u28 28) u108 108),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R (R Z1787 u3 3) u43 43),Z2695,(R (R Z4865 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),(R (R Z7217 u28 28) u75 75),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u7 Z1993 7),(R (R Z3094 u28 28) u64 64),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u71 Z1175 71),(R (R Z7457 u16 16) u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2260,Z3427,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6733 u16 16),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1369 91),Z7515,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2342 u125 125),Z3521⟩,⟨⟨(R u65 Z421 65),Z6873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1643,(R Z7727 u108 108),Z1643,Z1643⟩,(R u121 Z2542 121),Z3860⟩,⟨⟨(R u71 Z751 71),(R Z7071 u16 16),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1838,(R u62 Z2792 62),Z5301⟩,⟨⟨(R u117 Z1064 117),(R Z7302 u16 16),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2055 u56 56),(R u126 Z3209 126),Z5656⟩⟩,⟨⟨⟨Z185,(R Z6779 u16 16),Z185,Z185⟩,⟨(R Z1472 u30 30),(R Z7574 u108 108),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u126 Z2377 126),Z3616⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z6894,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z7823 u108 108),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2619,Z3882⟩,⟨⟨(R u65 Z840 65),(R Z7118 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1902,(R u57 Z2938 57),(R (R Z5345 u26 26) u90 90)⟩,⟨⟨Z1118,(R Z7379 u108 108),Z1118,Z1118⟩,(R u121 Z2117 121),(R u126 Z3294 126),Z5707⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6808 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1574 u27 27),Z7616,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u107 Z2432 107),Z3710⟩,⟨⟨(R Z593 u75 75),(R (R Z6942 u16 16) u108 108),(R Z593 u75 75),(R Z593 u75 75)⟩,(R u98 Z1754 98),Z2666,(R (R (R (R Z4796 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7182 u75 75),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u98 Z1962 98),(R u62 (R u57 Z2966 57) 62),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7419 u16 16) u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3375,(R (R Z5829 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6838,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1594,(R Z7684 u108 108),Z1594,Z1594⟩,(R (R Z2480 u16 16) u64 64),Z3759⟩,⟨⟨(R u14 Z657 14),(R Z7023 u108 108),(R u14 Z657 14),(R u14 Z657 14)⟩,(R u107 Z1793 107),(R (R Z2715 u84 84) u120 120),Z4887⟩,⟨⟨(R u20 Z983 20),(R Z7242 u75 75),(R u20 Z983 20),(R u20 Z983 20)⟩,(R u71 Z2007 71),(R (R Z3120 u108 108) u123 123),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u20 Z1194 20),(R Z7474 u16 16),(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R Z2267 u43 43),Z3443,Z6134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6166,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z7484 u16 16) u108 108),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2319,Z3454⟩,⟨⟨(R u71 Z366 71),(R Z6846 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1606,(R Z7695 u28 28),Z1606,Z1606⟩,(R Z2501 u108 108),Z3776⟩,⟨⟨(R u7 Z716 7),(R Z7032 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1814 u67 67),(R u117 Z2757 117),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7262 u75 75),Z1023,Z1023⟩,(R u71 Z2018 71),(R u62 Z3181 62),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z7524 u28 28),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,Z2348,Z3589⟩,⟨⟨Z440,(R Z6880 u108 108),Z440,Z440⟩,⟨Z1651,(R (R Z7750 u28 28) u108 108),Z1651,Z1651⟩,(R u121 (R u117 Z2551 117) 121),Z3866⟩,⟨⟨Z801,(R Z7080 u16 16),Z801,Z801⟩,Z1851,(R u126 Z2816 126),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨Z1079,(R Z7328 u108 108),Z1079,Z1079⟩,Z2074,(R Z3232 u64 64),(R (R Z5684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z6789 u16 16) u108 108),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1496 u125 125),Z7586,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2391 126),Z3644⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z6899,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨(R u65 Z1703 65),(R Z7839 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2637,Z4771⟩,⟨⟨(R u65 Z851 65),(R Z7131 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1919 u69 69),(R u57 Z2943 57),(R (R Z5353 u26 26) u90 90)⟩,⟨⟨Z1126,(R Z7392 u108 108),Z1126,Z1126⟩,(R u121 Z2126 121),Z3322,(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6816,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1581,Z7625,Z1581,Z1581⟩,(R u107 Z2438 107),Z3729⟩,⟨⟨(R Z598 u108 108),(R Z6967 u108 108),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u98 Z1759 98),(R u20 Z2675 20),Z4842⟩,⟨⟨(R u91 Z954 91),(R (R Z7196 u16 16) u75 75),(R u91 Z954 91),(R u91 Z954 91)⟩,Z1977,(R u126 (R u121 Z2997 121) 126),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨(R u71 Z1163 71),(R Z7438 u16 16),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2253,Z3386,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6410 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z7494,Z1235,Z1235⟩,Z2326,Z3501⟩,⟨⟨(R u71 Z370 71),Z6864,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1634,Z7716,Z1634,Z1634⟩,(R Z2505 u108 108),Z3789⟩,⟨⟨(R u7 Z723 7),(R Z7044 u75 75),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1825,(R (R u117 Z2767 117) u125 125),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R (R Z7283 u75 75) u108 108),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u71 Z2023 71),(R u126 Z3202 126),Z5565⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z6754 u28 28) u75 75),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z1427 91),(R Z7529 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u62 (R u14 Z2358 14) 62),Z3608⟩,⟨⟨(R Z464 u26 26),(R Z6886 u16 16),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1655,(R (R Z7759 u28 28) u108 108),Z1655,Z1655⟩,(R Z2586 u34 34),Z3875⟩,⟨⟨(R Z805 u78 78),Z7096,(R Z805 u78 78),(R Z805 u78 78)⟩,(R u98 Z1860 98),(R u117 Z2863 117),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1103,(R Z7349 u108 108),Z1103,Z1103⟩,(R Z2080 u120 120),Z3257,Z5693⟩⟩,⟨⟨⟨Z289,(R Z6796 u28 28),Z289,Z289⟩,⟨(R u126 Z1535 126),(R Z7592 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2404,Z3663⟩,⟨⟨Z555,Z6926,Z555,Z555⟩,⟨(R u98 Z1744 98),(R Z7851 u108 108),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2649,(R (R Z4787 u26 26) u90 90)⟩,⟨⟨Z859,Z7139,Z859,Z859⟩,Z1934,(R u57 Z2948 57),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R u7 Z1132 7),(R Z7400 u16 16),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2157 u34 34),Z3341,(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,(R Z6829 u28 28),Z334,Z334⟩,⟨(R u91 Z1585 91),(R Z7639 u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u107 Z2446 107),Z3739⟩,⟨⟨Z641,(R Z6988 u108 108),Z641,Z641⟩,(R u98 Z1763 98),(R u20 Z2682 20),(R (R Z4856 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7209 u75 75),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u7 Z1987 7),Z3071,(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7451 u16 16) u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2257,Z3422,(R (R Z5866 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6716 u16 16),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1279 121),Z7506,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2334,Z3512⟩,⟨⟨(R u1 Z392 1),Z6869,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1639,Z7721,Z1639,Z1639⟩,(R u121 Z2535 121),Z3854⟩,⟨⟨(R u71 Z740 71),(R Z7064 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1835,Z2772,Z5269⟩,⟨⟨(R u117 Z1056 117),(R Z7294 u16 16),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2052,(R u126 Z3206 126),Z5601⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z6764 u16 16),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1469 u30 30),(R Z7562 u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z2365 62),Z3613⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z6890,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R Z7787 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u98 Z2602 98),Z3879⟩,⟨⟨(R Z810 u78 78),Z7105,(R Z810 u78 78),(R Z810 u78 78)⟩,(R (R Z1894 u5 5) u53 53),Z2868,(R (R Z5341 u26 26) u90 90)⟩,⟨⟨Z1113,Z7364,Z1113,Z1113⟩,(R u57 Z2089 57),(R (R Z3263 u123 123) u125 125),Z5701⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z6802 u108 108),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1555,(R Z7596 u28 28),Z1555,Z1555⟩,(R u107 Z2428 107),Z3691⟩,⟨⟨Z584,(R (R Z6936 u16 16) u28 28),Z584,Z584⟩,(R u98 Z1751 98),(R Z2661 u123 123),(R (R Z4792 u26 26) u90 90)⟩,⟨⟨Z909,(R Z7167 u108 108),Z909,Z909⟩,(R u98 Z1955 98),(R u121 Z2962 121),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z1141 7),(R Z7412 u16 16),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u98 Z2180 98),Z3359,Z5782⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6834,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1590 91),Z7676,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2475 u64 64),Z3754⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z7003,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R Z1788 u3 3),Z2700,Z4866⟩,⟨⟨(R u20 Z977 20),(R Z7221 u75 75),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u7 Z1995 7),(R (R Z3097 u28 28) u64 64),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1177,(R Z7458 u16 16),Z1177,Z1177⟩,Z2261,Z3428,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1372 91),Z7516,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2344 u125 125),Z3522⟩,⟨⟨(R u65 Z422 65),(R Z6874 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1644,(R Z7728 u108 108),Z1644,Z1644⟩,(R u121 (R u117 Z2544 117) 121),Z3861⟩,⟨⟨(R Z754 u75 75),(R (R Z7072 u16 16) u28 28),(R Z754 u75 75),(R Z754 u75 75)⟩,(R u98 Z1845 98),(R u126 (R u117 Z2803 117) 126),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7303 u16 16) u108 108),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2058,(R u126 (R Z3210 u125 125) 126),Z5665⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z6780 u16 16),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1485,(R Z7578 u28 28),Z1485,Z1485⟩,(R u126 Z2380 126),Z3618⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z6895,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7825,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2620,Z3883⟩,⟨⟨(R u65 Z843 65),Z7122,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u117 Z1903 117),(R u57 Z2939 57),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨Z1119,Z7383,Z1119,Z1119⟩,(R u121 Z2119 121),(R u126 Z3302 126),Z5710⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6811,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1577,Z7618,Z1577,Z1577⟩,(R u107 Z2433 107),Z3713⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z6953,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,(R u98 Z1755 98),Z2668,(R (R Z4797 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z7184 u75 75) u108 108),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u98 Z1963 98),(R u62 (R u57 Z2970 57) 62),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R u7 Z1148 7),(R Z7421 u16 16),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z3380,(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6841 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1595,(R Z7690 u28 28),Z1595,Z1595⟩,Z2484,Z3760⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z7026,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,(R u107 Z1796 107),(R (R Z2717 u84 84) u120 120),(R (R Z4891 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),(R (R Z7244 u75 75) u108 108),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u71 Z2010 71),(R (R Z3121 u108 108) u123 123),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u20 Z1199 20),(R (R Z7475 u16 16) u108 108),(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z2295,Z3445,Z6146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20094 ok20094)
