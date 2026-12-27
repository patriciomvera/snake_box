import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20472 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 134702523793446) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 999900283352629284) (lf 16040468655) (lf 16040468655)) (lf 122610245066955) (lf 3490145)) (node (node (lf 5435957261) (lf 8559982879317617229832) (lf 5435957261) (lf 5435957261)) (node (lf 12684992669) (lf 8781650092559614853200) (lf 12684992669) (lf 12684992669)) (lf 61029942616103) (lf 116559775957036)) (node (node (lf 981886983952629915) (lf 7453151215494289850380) (lf 981886983952629915) (lf 981886983952629915)) (lf 119311039013001) (lf 2007251) (lf 119859653066816)) (node (node (lf 1368103) (lf 936849887629803542) (lf 1368103) (lf 1368103)) (lf 1008921229322190992) (lf 3178765) (lf 1130488178260787212))) (node (node (node (lf 2483134469) (lf 1130517867491098672) (lf 2483134469) (lf 2483134469)) (node (lf 105564995960976) (lf 999900283486847014) (lf 105564995960976) (lf 105564995960976)) (lf 6241755165) (lf 3424633)) (node (node (lf 10134659219) (lf 8191093033839028895752) (lf 10134659219) (lf 10134659219)) (lf 106115557171377) (lf 8121032807) (lf 136350985551916)) (node (node (lf 103364630315148) (lf 828759097855049740) (lf 103364630315148) (lf 103364630315148)) (lf 119860593516738) (lf 2007269) (lf 8265123241897275113548)) (node (node (lf 1333122667527831560) (lf 101165405077530) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 102762974726246480931749908) (lf 3277083) (lf 138001058529300))) (node (node (node (lf 13422895236) (lf 138004682096708) (lf 13422895236) (lf 13422895236)) (node (lf 12819259559) (lf 936845484885573680) (lf 12819259559) (lf 12819259559)) (lf 1843297) (lf 3408255)) (node (node (lf 116558702747780) (lf 972878683709308936) (lf 116558702747780) (lf 116558702747780)) (lf 46734412161093) (lf 7315480619) (lf 123159530176596)) (node (node (lf 14966579351) (lf 6272631656766815633428) (lf 14966579351) (lf 14966579351)) (lf 5436465227) (lf 9445854497302812360888) (lf 9150593986731289870426)) (node (node (lf 26941055082509) (lf 972874282441244704) (lf 26941055082509) (lf 26941055082509)) (lf 8120967257) (lf 3440961) (lf 1130493676758532122))) (node (node (node (lf 918820095555379332) (lf 6493920521460625080328) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1414164371814629418) (lf 1044949475108126800) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15369789635) (lf 8043645193033766928412)) (node (node (lf 50029725442067) (lf 8560226073697495678984) (lf 50029725442067) (lf 50029725442067)) (lf 57729796874309) (lf 130307430383788) (lf 7822284280641524072506)) (node (node (lf 11476983971) (lf 8560226080294565445652) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 25636487262) (lf 137997836353544)) (node (node (lf 8707709974640019669132) (lf 1044957166320730144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 136904298930377) (lf 3391829) (lf 138001460477984)))) (node (node (node (node (lf 1161964990027153412) (lf 1130522264866586662) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819226791) (lf 8560226089090658467876) (lf 12819226791) (lf 12819226791)) (lf 1126021967331868826) (lf 3506533)) (node (node (lf 3288604689) (lf 101164196823048) (lf 3288604689) (lf 3288604689)) (lf 12953575599) (lf 16040927463) (lf 136350985551916)) (node (node (lf 18143888236565) (lf 8559955859918876213260) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 2023603) (lf 136352327729216)) (node (node (lf 15503581351) (lf 8560145016600784257046) (lf 15503581351) (lf 15503581351)) (lf 696403) (lf 3326221) (lf 1130500272888872972))) (node (node (node (lf 10000343173) (lf 138001461477438) (lf 10000343173) (lf 10000343173)) (node (lf 1532083) (lf 7969930279830390702118) (lf 1532083) (lf 1532083)) (lf 794719) (lf 3539321)) (node (node (lf 10403111059) (lf 7674593206973476683784) (lf 10403111059) (lf 10403111059)) (lf 1153027620231151792) (lf 7047258185) (lf 125357211287616)) (node (node (lf 4228128799) (lf 936849886958714892) (lf 4228128799) (lf 4228128799)) (lf 42336231399437) (lf 2023655) (lf 125358016593996)) (node (node (lf 102816082665643) (lf 8560226083593100328986) (lf 102816082665643) (lf 102816082665643)) (lf 1098997070630109332) (lf 3178785) (lf 137998775877654))) (node (node (node (lf 9887652997286160605188) (lf 1130534361910591562) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 855785096216887446) (lf 8781623053369664536624) (lf 855785096216887446) (lf 855785096216887446)) (lf 12986944728738600517712) (lf 3539327)) (node (node (lf 10671546515) (lf 7969849198544423469064) (lf 10671546515) (lf 10671546515)) (lf 55531042021381) (lf 1630363545496207434) (lf 136353669906516)) (node (node (lf 53330676293661) (lf 828753600833699860) (lf 53330676293661) (lf 53330676293661)) (lf 7449731147) (lf 2056411) (lf 125359358771296)) (node (node (lf 97318390292621) (lf 127555697704992) (lf 97318390292621) (lf 97318390292621)) (lf 991321) (lf 3195205) (lf 138001058578458))) (node (node (node (lf 1216014783430770704) (lf 8559955857719852957704) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015911211163) (lf 1071984267011932264) (lf 105015911211163) (lf 105015911211163)) (lf 1035953273856082082) (lf 8265060165114212745244)) (node (node (lf 10404369013426501156891) (lf 8781623031379431981064) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 57729259970569) (lf 909359) (lf 8043699252721969889338)) (node (node (lf 15235113123) (lf 972859988789952534) (lf 15235113123) (lf 15235113123)) (lf 12396644407632502292496) (lf 17249018081) (lf 1130500272620437512)) (node (node (lf 3288719399) (lf 7674593222366639472676) (lf 3288719399) (lf 3288719399)) (lf 136354476007624) (lf 3539285) (lf 138004682096672)))) (node (node (node (node (lf 1335443) (lf 138001058709546) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 7674638259462424887334) (lf 35737416622125) (lf 35737416622125)) (lf 6241869909) (lf 3441003)) (node (node (lf 11879456909) (lf 972852292208558088) (lf 11879456909) (lf 11879456909)) (lf 864796144299262110) (lf 16040911075) (lf 8043645201829859950636)) (node (node (lf 10478164982626875818004) (lf 7674521151578461880332) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 6107521091) (lf 1859795) (lf 125357748158536)) (node (node (lf 7046750245) (lf 7969930271034297679894) (lf 7046750245) (lf 7046750245)) (lf 14295916739) (lf 3260687) (lf 1130534357749841932))) (node (node (node (lf 11074183301) (lf 138004280049768) (lf 11074183301) (lf 11074183301)) (node (lf 12550824083) (lf 7969786166841337839658) (lf 12550824083) (lf 12550824083)) (lf 123710025195727) (lf 3391869)) (node (node (lf 14161240211) (lf 7674611221371986198536) (lf 14161240211) (lf 14161240211)) (lf 5033730115) (lf 136904835915977) (lf 1638472)) (node (node (lf 6375596059) (lf 7969669061156398088212) (lf 6375596059) (lf 6375596059)) (lf 130305886871693) (lf 206716307144792) (lf 8412697198885266473044)) (node (node (lf 95669055742114) (lf 909817289648668704) (lf 95669055742114) (lf 95669055742114)) (lf 188022797303890) (lf 3195179) (lf 1130500273559961622))) (node (node (node (lf 95118293082253) (lf 1130534362850115672) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287171734) (lf 118759604551748) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 140752589668568) (lf 112160655638556)) (node (node (lf 2214780937) (lf 972852292208853000) (lf 2214780937) (lf 2214780937)) (lf 15503843523) (lf 893029) (lf 125359358771296)) (node (node (lf 1335331) (lf 7674638249566820237332) (lf 1335331) (lf 1335331)) (lf 14966989007) (lf 2105595) (lf 136354877866086)) (node (node (lf 130304007577765) (lf 122052099473440) (lf 130304007577765) (lf 130304007577765)) (lf 66526426865737) (lf 3260747) (lf 1130525562596212762))) (node (node (node (lf 1433759) (lf 828744803935240200) (lf 1433759) (lf 1433759)) (node (lf 9224227824150619963546) (lf 999913472794427460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678076773038304280612) (lf 8486457122796149047324)) (node (node (lf 102814874558611) (lf 666609712812425228) (lf 102814874558611) (lf 102814874558611)) (lf 57730333745161) (lf 16040706222) (lf 119859250413626)) (node (node (lf 6778363941) (lf 7674584207470803320854) (lf 6778363941) (lf 6778363941)) (lf 123709085573325) (lf 3187075) (lf 1130517864806744072)) (node (node (lf 4228243499) (lf 7969759141945038684196) (lf 4228243499) (lf 4228243499)) (lf 51133398212635) (lf 3359067) (lf 1130507971080994852)))) (node (node (node (node (lf 872488965) (lf 1130525563669954602) (lf 872488965) (lf 872488965)) (node (lf 106114751766673) (lf 101166210383910) (lf 106114751766673) (lf 106114751766673)) (lf 6510321741) (lf 3359091)) (node (node (lf 14027202705) (lf 6493992579054663139336) (lf 14027202705) (lf 14027202705)) (lf 175926223028256) (lf 16577781927) (lf 8412697176895033917484)) (node (node (lf 86321998758028) (lf 7969732107153134878732) (lf 86321998758028) (lf 86321998758028)) (lf 120410416439491) (lf 991349) (lf 8265096220299510841420)) (node (node (lf 3288637449) (lf 738675003700281370) (lf 3288637449) (lf 3288637449)) (lf 981901281160872082) (lf 3490073) (lf 1130493676355878932))) (node (node (node (lf 598025) (lf 1130517868430622782) (lf 598025) (lf 598025)) (node (lf 12819308711) (lf 936849889374634032) (lf 12819308711) (lf 12819308711)) (lf 123160269373598) (lf 3506557)) (node (node (lf 117108525670533) (lf 8560081958509419560968) (lf 117108525670533) (lf 117108525670533)) (lf 14161633475) (lf 136355080093896) (lf 126457528238156)) (node (node (lf 10671579287) (lf 101165002129428) (lf 10671579287) (lf 10671579287)) (lf 1062963875027697804) (lf 141303956185273) (lf 9150593983432754987092)) (node (node (lf 1417261) (lf 792724797103849504) (lf 1417261) (lf 1417261)) (lf 6510288981) (lf 3391803) (lf 1130517865746268182))) (node (node (node (lf 112710479093893) (lf 630578719186059272) (lf 112710479093893) (lf 112710479093893)) (node (lf 1531963) (lf 972888582535184458) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 136349911810076)) (node (node (lf 5972959253) (lf 7969903241739952013320) (lf 5972959253) (lf 5972959253)) (lf 15436726472) (lf 7315693613) (lf 136354743648356)) (node (node (lf 11208532131) (lf 8560145015501272629268) (lf 11208532131) (lf 11208532131)) (lf 16040714443) (lf 2105533) (lf 1130480481410842632)) (node (node (lf 6936768500368374268044) (lf 999913472794427424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8120967257) (lf 3211601) (lf 137999849668640))) (node (node (node (lf 1187857) (lf 8781325793804024987656) (lf 1187857) (lf 1187857)) (node (lf 12685107373) (lf 8191291228506517274698) (lf 12685107373) (lf 12685107373)) (lf 1099005867797004452) (lf 123155772080156)) (node (node (lf 120409073901723) (lf 6493920523659648335884) (lf 120409073901723) (lf 120409073901723)) (lf 15638143177) (lf 811059) (lf 8265060184905422045248)) (node (node (lf 125355869642914) (lf 7674638250666331865110) (lf 125355869642914) (lf 125355869642914)) (lf 123709085556881) (lf 3318163) (lf 1130534357481406472)) (node (node (lf 7449600047) (lf 7969786163542802956324) (lf 7449600047) (lf 7449600047)) (lf 12765570287955625001034) (lf 3318163) (lf 1130525563267301412))))) (node (node (node (node (node (lf 286739) (lf 138001058676774) (lf 286739) (lf 286739)) (node (lf 11745452199) (lf 1071957877390688292) (lf 11745452199) (lf 11745452199)) (lf 122610245066907) (lf 3514795)) (node (node (lf 2214731785) (lf 738665108095631368) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 8560289168072744091736) (lf 1564735) (lf 1564735)) (lf 1612349146718330978) (lf 119858310889516)) (node (node (lf 981886983818403986) (lf 7674512144379207122956) (lf 981886983818403986) (lf 981886983818403986)) (lf 128107132035209) (lf 2056439) (lf 123158187999296)) (node (node (lf 1324114368627269666) (lf 999900282413105174) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1008921229322158224) (lf 3195149) (lf 137998104789004))) (node (node (node (lf 4630618117) (lf 1130525564072607792) (lf 4630618117) (lf 4630618117)) (node (lf 105564995944592) (lf 1044936279760633894) (lf 105564995944592) (lf 105564995944592)) (lf 1826911) (lf 3449251)) (node (node (lf 10403094675) (lf 8560027915313891016712) (lf 10403094675) (lf 10403094675)) (lf 141300197695665) (lf 7047274569) (lf 1523770)) (node (node (lf 1302559) (lf 7969786150348663422988) (lf 1302559) (lf 1302559)) (lf 1679437) (lf 2007253) (lf 119860458373196)) (node (node (lf 1400875) (lf 936849887898239002) (lf 1400875) (lf 1400875)) (lf 102762974726248130400518164) (lf 3326235) (lf 1130514567077117972))) (node (node (node (lf 13422952585) (lf 1130517869235929162) (lf 13422952585) (lf 13422952585)) (node (lf 12819259543) (lf 972874282441408560) (lf 12819259543) (lf 12819259543)) (lf 53332690018385) (lf 3441023)) (node (node (lf 1237015) (lf 999900281473581064) (lf 1237015) (lf 1237015)) (lf 55530505183301) (lf 7449894987) (lf 125358553464916)) (node (node (lf 14966841503) (lf 6493992585651732906004) (lf 14966841503) (lf 14966841503)) (lf 6376005711) (lf 9445854497302812229816) (lf 8486529214475047567450)) (node (node (lf 11068532859376786292748) (lf 12348588064) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 794713) (lf 3506497) (lf 1130494776270176282))) (node (node (node (lf 918828891648401540) (lf 828743704423596040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1414164371814629402) (lf 999917876880851032) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15369789603) (lf 105563585773596)) (node (node (lf 50031738724379) (lf 8781587002582412951560) (lf 50031738724379) (lf 50031738724379)) (lf 44535120437257) (lf 1957999) (lf 8043645209526441345082)) (node (node (lf 12013854883) (lf 738672804677025814) (lf 12013854883) (lf 12013854883)) (lf 53331750395977) (lf 25636487230) (lf 1130493675550572552)) (node (node (lf 8707709976289488437388) (lf 1071978764487606304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123159866671304) (lf 3424597) (lf 138002265882656)))) (node (node (node (node (lf 1204357) (lf 1130525563401519142) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 8191327236412815376420) (lf 16040452263) (lf 16040452263)) (lf 1126021967331803290) (lf 3359079)) (node (node (lf 5436088337) (lf 74771354353672) (lf 5436088337) (lf 5436088337)) (lf 12953575583) (lf 131407277777063) (lf 7084387488397454164012)) (node (node (lf 18143888236557) (lf 8781316788803793485836) (lf 18143888236557) (lf 18143888236557)) (lf 50032947060803) (lf 2056419) (lf 8412634141893413404744)) (node (node (lf 126455515504802) (lf 909809593067536406) (lf 126455515504802) (lf 126455515504802)) (lf 6107603027) (lf 3162383) (lf 1130507969470382092))) (node (node (node (lf 11074084997) (lf 138002266783818) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 8560226090190170095654) (lf 1466531) (lf 1466531)) (lf 6510338127) (lf 3187075)) (node (node (lf 12013723795) (lf 7969741112153366380552) (lf 12013723795) (lf 12013723795)) (lf 1153027620231119024) (lf 8121032777) (lf 1572928)) (node (node (lf 6375612447) (lf 972854491232108556) (lf 6375612447) (lf 6375612447)) (lf 44535388872717) (lf 2039929) (lf 126457528238156)) (node (node (lf 102815948431523) (lf 747687700647411744) (lf 102815948431523) (lf 102815948431523)) (lf 134154714497172) (lf 3277089) (lf 1130493676490096662))) (node (node (node (lf 9887797112474236461060) (lf 1130525566220091472) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1107989974287270054) (lf 972881985465417790) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 12986944728738600517664) (lf 94568469331996)) (node (node (lf 10604437650) (lf 8560145008904202862600) (lf 10604437650) (lf 10604437650)) (lf 97926681079912863791333380) (lf 1630363545496207402) (lf 126458467762266)) (node (node (lf 6509830161) (lf 7674593213570546450452) (lf 6509830161) (lf 6509830161)) (lf 7449862223) (lf 2056379) (lf 126458870415456)) (node (node (lf 130304007577771) (lf 130854232637472) (lf 130304007577771) (lf 130304007577771)) (lf 53332287332425) (lf 3162443) (lf 1130507970409906202))) (node (node (node (lf 1302673) (lf 6051207670890045292552) (lf 1302673) (lf 1302673)) (node (lf 102816351084699) (lf 936859778536783940) (lf 102816351084699) (lf 102816351084699)) (lf 1876069) (lf 8486421093999130017820)) (node (node (lf 10404369013426501148690) (lf 8560289124092278980616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 57730333810761) (lf 16040902862) (lf 112162668904506)) (node (node (lf 8338730055520019054755) (lf 1044917583901622294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12396644407632502259728) (lf 17249018049) (lf 138001058430984)) (node (node (lf 4228259887) (lf 7969741127546529169444) (lf 4228259887) (lf 4228259887)) (lf 1117015867454554312) (lf 3359063) (lf 1130496975964553252)))) (node (node (node (node (lf 1597587) (lf 1130507971483648042) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 7969786164642314584102) (lf 4362477613) (lf 4362477613)) (lf 6241869901) (lf 3457387)) (node (node (lf 14026940557) (lf 1044909887320227848) (lf 14026940557) (lf 14026940557)) (lf 1581121) (lf 15504007335) (lf 8043699245025388494892)) (node (node (lf 10478164980977407000588) (lf 828747003226963980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12175256455500821782594) (lf 1859763) (lf 126457259802696)) (node (node (lf 3288653833) (lf 8560226081394077073430) (lf 3288653833) (lf 3288653833)) (lf 14295916691) (lf 3293455) (lf 1130485979774369812))) (node (node (node (lf 738671712145571973) (lf 138004682702958) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12819308723) (lf 972878685991010346) (lf 12819308723) (lf 12819308723)) (lf 123710025195679) (lf 3416479)) (node (node (lf 1220629) (lf 828759097586614280) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 136904835899593) (lf 116561923440716)) (node (node (lf 4228112407) (lf 8559964871516177481748) (lf 4228112407) (lf 4228112407)) (lf 130306155323533) (lf 136905775456441) (lf 119860995244116)) (node (node (lf 102266259734699) (lf 936838887815544864) (lf 102266259734699) (lf 102266259734699)) (lf 1540282755513466902) (lf 3309867) (lf 138001058545686))) (node (node (node (lf 112710479126669) (lf 1130534363252768862) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989973884518550) (lf 122058139484228) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 140752589668560) (lf 123155772080156)) (node (node (lf 5972959255) (lf 999873890375729160) (lf 5972959255) (lf 5972959255)) (lf 13826064578) (lf 893005) (lf 1835104)) (node (node (lf 2885984291) (lf 7969786154746709934100) (lf 2885984291) (lf 2885984291)) (lf 16040730831) (lf 2056429) (lf 137997837049864)) (node (node (lf 130304007577741) (lf 936859778536783904) (lf 130304007577741) (lf 130304007577741)) (lf 5973385289) (lf 3342667) (lf 1130531060154433562))) (node (node (node (lf 1695903) (lf 7674521149379438624776) (lf 1695903) (lf 1695903)) (node (lf 9224218816401005428890) (lf 1044949469739221060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 107598678076771388835266596) (lf 116558702215196)) (node (node (lf 120407060603027) (lf 6051198665889813790732) (lf 120407060603027) (lf 120407060603027)) (lf 14564335817) (lf 131407076245678) (lf 125356808634426)) (node (node (lf 125905692565667) (lf 7969732112650693017622) (lf 125905692565667) (lf 125905692565667)) (lf 123709085573321) (lf 3195139) (lf 1130522262853320712)) (node (node (lf 7449468971) (lf 828759099465662500) (lf 7449468971) (lf 7449468971)) (lf 52232909905995) (lf 3391835) (lf 1130514568150859812)))) (node (node (node (node (lf 2483101701) (lf 1130534359763107882) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 909828290939273254) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510321693) (lf 3252619)) (node (node (lf 936845489248239752) (lf 828752500516749320) (lf 936845489248239752) (lf 936845489248239752)) (lf 175926222913568) (lf 9076870068535266394278) (lf 119858310889516)) (node (node (lf 103364630364308) (lf 828753600296828940) (lf 103364630364308) (lf 103364630364308)) (lf 981897982156300482) (lf 958565) (lf 8486457149184428113996)) (node (node (lf 7046832165) (lf 101165404782618) (lf 7046832165) (lf 7046832165)) (lf 51133264076869) (lf 3522841) (lf 1130494775867523092))) (node (node (node (lf 9664798852) (lf 1130525565012131902) (lf 9664798852) (lf 9664798852)) (node (lf 12819308695) (lf 972878686393663536) (lf 12819308695) (lf 12819308695)) (lf 1008928926708908190) (lf 3539325)) (node (node (lf 85771907383428) (lf 101164197117960) (lf 85771907383428) (lf 85771907383428)) (lf 15235375299) (lf 136355080077512) (lf 1671244)) (node (node (lf 12819095707) (lf 936830091722489876) (lf 12819095707) (lf 12819095707)) (lf 129756131049612) (lf 141303956054201) (lf 126458065109076)) (node (node (lf 26941055131685) (lf 101166210138144) (lf 26941055131685) (lf 26941055131685)) (lf 5973385289) (lf 3350935) (lf 1130525562327777302))) (node (node (node (lf 112711552835717) (lf 7453115184498247565320) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638576115755) (lf 1044946176573243466) (lf 34638576115755) (lf 34638576115755)) (lf 827491) (lf 7084387479601361141788)) (node (node (lf 5972959241) (lf 8560199052099731406856) (lf 5972959241) (lf 5972959241)) (lf 15436726466) (lf 15906676941) (lf 1884262)) (node (node (lf 11476967587) (lf 936830091722784788) (lf 11476967587) (lf 11476967587)) (lf 1827023) (lf 1941693) (lf 1130484879457419272)) (node (node (lf 8707709976289488486564) (lf 1044949469739221024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123709622493385) (lf 3260753) (lf 138000118136864))) (node (node (node (lf 1140957193) (lf 828747002958528520) (lf 1140957193) (lf 1140957193)) (node (lf 12685107357) (lf 8560226109981379395658) (lf 12685107357) (lf 12685107357)) (lf 1099008066820260004) (lf 126454307012636)) (node (node (lf 120409073868947) (lf 828743704692031500) (lf 120409073868947) (lf 120409073868947)) (lf 14564270217) (lf 1666395640378834994) (lf 112163071557696)) (node (node (lf 125355399856260) (lf 7969786155846221561878) (lf 125355399856260) (lf 125355399856260)) (lf 123709085524113) (lf 3350935) (lf 1103463281961631756)) (node (node (lf 11879702699) (lf 8560081973902582349860) (lf 11879702699) (lf 11879702699)) (lf 12765570287955625000986) (lf 3375457) (lf 1130534359360454692))))) (node (node (node (node (node (lf 548883) (lf 1130507971215212582) (lf 548883) (lf 548883)) (node (lf 12819226795) (lf 936838887815807012) (lf 12819226795) (lf 12819226795)) (lf 122610245001371) (lf 3391845)) (node (node (lf 3288473609) (lf 747672307484590088) (lf 3288473609) (lf 3288473609)) (node (lf 4362592315) (lf 8781650096957661364312) (lf 4362592315) (lf 4362592315)) (lf 15638257891) (lf 123156845821996)) (node (node (lf 981886983952621714) (lf 7969660049559096819724) (lf 981886983952621714) (lf 981886983952621714)) (lf 128107668906121) (lf 2023651) (lf 125357211287616)) (node (node (lf 11745419427) (lf 1044936278686892054) (lf 11745419427) (lf 11745419427)) (lf 1008921229187940496) (lf 3260685) (lf 1130493675819008012))) (node (node (node (lf 4630814725) (lf 1130531061630828592) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 1071957877524906022) (lf 1466419) (lf 1466419)) (lf 6510338139) (lf 3473785)) (node (node (lf 12013707411) (lf 6494001586253917896712) (lf 12013707411) (lf 12013707411)) (lf 869299194305118384) (lf 66527500738633) (lf 136351925076026)) (node (node (lf 2214846491) (lf 101164465553420) (lf 2214846491) (lf 2214846491)) (lf 44535388921925) (lf 16712130791) (lf 9150566957436944203852)) (node (node (lf 3959791659) (lf 936833390257668122) (lf 3959791659) (lf 3959791659)) (lf 119311307530389) (lf 3391773) (lf 1130534358286712852))) (node (node (node (lf 1155085) (lf 1130525565817438282) (lf 1155085) (lf 1155085)) (node (lf 12819161239) (lf 7969930285327948841008) (lf 12819161239) (lf 12819161239)) (lf 53332689952801) (lf 3473791)) (node (node (lf 188435) (lf 1044936277747367944) (lf 188435) (lf 188435)) (lf 55531042054213) (lf 7449698347) (lf 126458065109076)) (node (node (lf 4362346525) (lf 7674584206371291693076) (lf 4362346525) (lf 4362346525)) (lf 7449747535) (lf 9187586568371679461560) (lf 126458467762266)) (node (node (lf 11068532857727317475340) (lf 114361557975072) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8120901705) (lf 3522881) (lf 1130496975293464602))) (node (node (node (lf 918828892453732493) (lf 7674512142180183867400) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1414164371814563866) (lf 1044953873154637912) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15504007363) (lf 7822338307344378200092)) (node (node (lf 10404224882845128286226) (lf 8191327221019652587528) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 57730333745221) (lf 909415) (lf 105565599039546)) (node (node (lf 15235080355) (lf 792716001010778134) (lf 15235080355) (lf 15235080355)) (lf 101553310987325458780586000) (lf 25636356158) (lf 1130494775062216712)) (node (node (lf 1433647) (lf 6494001601647080685604) (lf 1433647) (lf 1433647)) (lf 136354476007636) (lf 3473749) (lf 138002668584992)))) (node (node (node (node (lf 1335429) (lf 1130534359494672422) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 828755801064947750) (lf 16040583343) (lf 16040583343)) (lf 1126020317460381850) (lf 3457383)) (node (node (lf 5436219409) (lf 909801896485847048) (lf 5436219409) (lf 5436219409)) (lf 12819325103) (lf 16577798375) (lf 8043618180232095678508)) (node (node (lf 15944730714125) (lf 675616914483101708) (lf 15944730714125) (lf 15944730714125)) (lf 6107537483) (lf 2056403) (lf 112163608428616)) (node (node (lf 3288653861) (lf 936831191234412566) (lf 3288653861) (lf 3288653861)) (lf 745555) (lf 3211535) (lf 1130514566540247052))) (node (node (node (lf 10000375941) (lf 138002669437008) (lf 10000375941) (lf 10000375941)) (node (lf 1466515) (lf 8191327237512327004198) (lf 1466515) (lf 1466515)) (lf 778331) (lf 3219847)) (node (node (lf 14161207443) (lf 8560036922513145774088) (lf 14161207443) (lf 14161207443)) (lf 1153027620096901296) (lf 136904835916005) (lf 112163608428616)) (node (node (lf 2080595991) (lf 6493929535256949604372) (lf 2080595991) (lf 2080595991)) (lf 100344827939109294114947140) (lf 1693419988130267224) (lf 136353133035596)) (node (node (lf 102816082649251) (lf 792723697592205344) (lf 102816082649251) (lf 102816082649251)) (lf 134154915848340) (lf 3227943) (lf 1130494776001740822))) (node (node (node (lf 9887797121270329483268) (lf 1130531063778312272) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1107989974287270038) (lf 111063023042628) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1153045214564909264) (lf 8043555121041219354652)) (node (node (lf 2214780949) (lf 909801896486141960) (lf 2214780949) (lf 2214780949)) (lf 15503794371) (lf 1630362445313294378) (lf 1785946)) (node (node (lf 6510092321) (lf 6494019607249497178132) (lf 6510092321) (lf 6510092321)) (lf 14027448523) (lf 893021) (lf 136354475212896)) (node (node (lf 95119232770189) (lf 1044939574134423584) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769429) (lf 3195211) (lf 1130514567479771162))) (node (node (node (lf 1433745) (lf 6124994647185017716744) (lf 1433745) (lf 1433745)) (node (lf 9224227824150620029098) (lf 1044946171204288580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 57731139018789) (lf 112160655638556)) (node (node (lf 102815008792731) (lf 5534689831825006821388) (lf 102815008792731) (lf 102815008792731)) (lf 48933703852041) (lf 16040902830) (lf 116560715481146)) (node (node (lf 1351717) (lf 1071939182068498454) (lf 1351717) (lf 1351717)) (lf 12396644407632368042000) (lf 17248821441) (lf 1130507969201946632)) (node (node (lf 7449485359) (lf 8560036937906308562980) (lf 7449485359) (lf 7449485359)) (lf 1794139) (lf 3424599) (lf 1130500274499485732)))) (node (node (node (node (lf 1597603) (lf 1130514568553513002) (lf 1597603) (lf 1597603)) (node (lf 11215908654132681342992) (lf 8560081975002093977638) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6241869853) (lf 3285391)) (node (node (lf 11879456905) (lf 1071931485487104008) (lf 11879456905) (lf 11879456905)) (lf 35738356162593) (lf 16577847527) (lf 8412634126500250615852)) (node (node (lf 10478164982626875768844) (lf 101164465258508) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 120410416455883) (lf 1728691) (lf 136352864600136)) (node (node (lf 7046832167) (lf 8781623039076013375510) (lf 7046832167) (lf 7046832167)) (lf 14698569923) (lf 3326223) (lf 1130488178797658132))) (node (node (node (lf 1122313) (lf 138001460527166) (lf 1122313) (lf 1122313)) (node (lf 12416606375) (lf 1044936280029069354) (lf 12416606375) (lf 12416606375)) (lf 123160269373646) (lf 3441021)) (node (node (lf 5704491029) (lf 7674638242969750470664) (lf 5704491029) (lf 5704491029)) (lf 1728707) (lf 1117020816129425608) (lf 119860458373196)) (node (node (lf 6375596055) (lf 828747003763834900) (lf 6375596055) (lf 6375596055)) (lf 129756332400842) (lf 136905775325369) (lf 9150566961834990714964)) (node (node (lf 102266125508770) (lf 972867685371379744) (lf 102266125508770) (lf 102266125508770)) (lf 188022797303830) (lf 3391789) (lf 1130507970141470742))) (node (node (node (lf 112711552868493) (lf 5460866824533992112136) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711688377) (lf 127555697705028) (lf 16711688377) (lf 16711688377)) (lf 140752589619408) (lf 125354795368476)) (node (node (lf 5972877321) (lf 1044909887320522760) (lf 5972877321) (lf 5972877321)) (lf 126457663258818) (lf 892973) (lf 136354475212896)) (node (node (lf 3422855203) (lf 8560081965106489327636) (lf 3422855203) (lf 3422855203)) (lf 1695947) (lf 2056381) (lf 138000118751274)) (node (node (lf 103915460010125) (lf 972888576092618784) (lf 103915460010125) (lf 103915460010125)) (lf 8120901717) (lf 3457357) (lf 1130534358689366042))) (node (node (node (lf 1695919) (lf 7969669054559328321544) (lf 1695919) (lf 1695919)) (node (lf 9224227823600260169882) (lf 1044953867785797700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1099008067021611234) (lf 8265123215508996046876)) (node (node (lf 120409073885339) (lf 6124985642184786214924) (lf 120409073885339) (lf 120409073885339)) (lf 15638077641) (lf 131407076245678) (lf 126456320278586)) (node (node (lf 125905692565637) (lf 828753600967917590) (lf 125905692565637) (lf 125905692565637)) (lf 123709085556937) (lf 3227907) (lf 1130525561388253192)) (node (node (lf 4228243495) (lf 792723698934480932) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 3440987) (lf 1130517866685792292)))) (node (node (node (node (lf 4630585349) (lf 1130507971886301232) (lf 4630585349) (lf 4630585349)) (node (lf 105564995961004) (lf 936849888703545382) (lf 105564995961004) (lf 105564995961004)) (lf 6241820749) (lf 3375481)) (node (node (lf 1204243) (lf 7674584199774221926408) (lf 1204243) (lf 1204243)) (lf 106115691421873) (lf 1908841) (lf 125355869110316)) (node (node (lf 103364630364300) (lf 828755799320117260) (lf 103364630364300) (lf 103364630364300)) (lf 113263389532354) (lf 958549) (lf 116561923440716)) (node (node (lf 7046733833) (lf 936833390257373210) (lf 7046733833) (lf 7046733833)) (lf 102762974726248130400632900) (lf 3162395) (lf 1130496974890811412))) (node (node (node (lf 109960827576452) (lf 1130531062570352702) (lf 109960827576452) (lf 109960827576452)) (node (lf 16577454265) (lf 1044936280431722544) (lf 16577454265) (lf 16577454265)) (lf 123160269275294) (lf 3359103)) (node (node (lf 116558702747794) (lf 909828288926007304) (lf 116558702747794) (lf 116558702747794)) (lf 55530505150531) (lf 7449976907) (lf 136353133035596)) (node (node (lf 14966579355) (lf 972858889278324756) (lf 14966579355) (lf 14966579355)) (lf 129756332400780) (lf 136904835801273) (lf 136353669906516)) (node (node (lf 26941055131661) (lf 936839987327189024) (lf 26941055131661) (lf 26941055131661)) (lf 8120901717) (lf 3375425) (lf 1130534358420930582))) (node (node (node (lf 112711552966797) (lf 7674476113383164837896) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576115739) (lf 972891881070067792) (lf 34638576115739) (lf 34638576115739)) (lf 843875) (lf 7527109337371195686940)) (node (node (lf 1261056276323008520) (lf 7969930263337716285448) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 1646665) (lf 15906676909) (lf 136354877866086)) (node (node (lf 12013838499) (lf 7674755343157132083220) (lf 12013838499) (lf 12013838499)) (lf 1958095) (lf 1153058959936815292) (lf 1130485978969063432)) (node (node (lf 8707655931444491223180) (lf 999917870841004064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 136904298930389) (lf 3342673) (lf 138000520839200))) (node (node (node (lf 2214731789) (lf 693629113969360904) (lf 2214731789) (lf 2214731789)) (node (lf 12953559213) (lf 8560262142076933308496) (lf 12953559213) (lf 12953559213)) (lf 1099008067021611172) (lf 105564659515436)) (node (node (lf 837756402579759250) (lf 7010429357724455305228) (lf 837756402579759250) (lf 837756402579759250)) (lf 15638012041) (lf 2056437) (lf 116561118134336)) (node (node (lf 1026915284114751620) (lf 8560081966206000955414) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1008921229322191048) (lf 3514795) (lf 1130484879725854732)) (node (node (lf 11879702695) (lf 936849888569327652) (lf 11879702695) (lf 11879702695)) (lf 12765570287955624935450) (lf 3408225) (lf 1130496976098770982))))) (node (node (node (node (node (lf 548899) (lf 1130514568285077542) (lf 548899) (lf 548899)) (node (lf 16040452267) (lf 7969930278730879074340) (lf 16040452267) (lf 16040452267)) (lf 1126021967331868874) (lf 3424613)) (node (node (lf 5435957257) (lf 792708304429383688) (lf 5435957257) (lf 5435957257)) (lf 12953575611) (lf 128108608643239) (lf 1409068)) (node (node (lf 1286173) (lf 8191020978444014092300) (lf 1286173) (lf 1286173)) (lf 1044953874766045320) (lf 2023635) (lf 126456722931776)) (node (node (lf 15503515811) (lf 1071957876451164182) (lf 15503515811) (lf 15503515811)) (lf 1728595) (lf 3293453) (lf 1130496974353940492))) (node (node (node (lf 9463472261) (lf 1130534360165761072) (lf 9463472261) (lf 9463472261)) (node (lf 3959840787) (lf 936839987327434790) (lf 3959840787) (lf 3959840787)) (lf 6510338139) (lf 3506553)) (node (node (lf 14161191059) (lf 828753600028393480) (lf 14161191059) (lf 14161191059)) (lf 1153027620231151800) (lf 8121032805) (lf 112163071557696)) (node (node (lf 2214846487) (lf 909828289194442764) (lf 2214846487) (lf 2214846487)) (lf 44535388921869) (lf 2040055) (lf 123158993305676)) (node (node (lf 10994520702001000833058) (lf 1044919782925172762) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 134154915848402) (lf 3440925) (lf 1130488178931875862))) (node (node (node (lf 42334217805837) (lf 1130531063375659082) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577454231) (lf 8560226095687728234544) (lf 16577454231) (lf 16577454231)) (lf 53332287299617) (lf 3506559)) (node (node (lf 253975) (lf 1071957875511640072) (lf 253975) (lf 253975)) (lf 55531042086981) (lf 6644391979) (lf 1736788)) (node (node (lf 6509830173) (lf 7969732111551181389844) (lf 6509830173) (lf 6509830173)) (lf 6375989323) (lf 9445854496202495295672) (lf 136354072559706)) (node (node (lf 97318390292645) (lf 122058139484192) (lf 97318390292645) (lf 97318390292645)) (lf 729161) (lf 3547567) (lf 1130500273828397082))) (node (node (node (lf 918828892453707908) (lf 7969660047360073564168) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015911276699) (lf 1071975470918910040) (lf 105015911276699) (lf 105015911276699)) (lf 15504007331) (lf 8043699236229295472668)) (node (node (lf 10404368998033204142098) (lf 8560262102494514708488) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 48933166948361) (lf 909391) (lf 109963645616186)) (node (node (lf 12013887651) (lf 101165136347158) (lf 12013887651) (lf 12013887651)) (lf 12396576851988690042896) (lf 210014103650366) (lf 1130496974085505032)) (node (node (lf 3288719403) (lf 828753601907441700) (lf 3288719403) (lf 3288719403)) (lf 136354006204616) (lf 3490133) (lf 138003608223776)))) (node (node (node (node (lf 1597573) (lf 1130500274902138922) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 828759099599880230) (lf 1450033) (lf 1450033)) (lf 6510321755) (lf 3391851)) (node (node (lf 9731940489) (lf 936823494652723208) (lf 9731940489) (lf 9731940489)) (lf 12819325087) (lf 15638257831) (lf 7822284272944942678060)) (node (node (lf 18143888187405) (lf 7453160222693544607756) (lf 18143888187405) (lf 18143888187405)) (lf 6107553867) (lf 2056371) (lf 119860189937736)) (node (node (lf 2617548809) (lf 7674755344256643710998) (lf 2617548809) (lf 2617548809)) (lf 14698586323) (lf 3244303) (lf 1130525561656688652))) (node (node (node (lf 11074117765) (lf 138003608961118) (lf 11074117765) (lf 11074117765)) (node (lf 12550824099) (lf 828759099868315690) (lf 12550824099) (lf 12550824099)) (lf 778319) (lf 3375485)) (node (node (lf 12013756563) (lf 6494019600652427411464) (lf 12013756563) (lf 12013756563)) (lf 1597507) (lf 128108608659657) (lf 119860189937736)) (node (node (lf 4228112411) (lf 828744804740546580) (lf 4228112411) (lf 4228112411)) (lf 114912724082829) (lf 206716307144808) (lf 8265123246295321624660)) (node (node (lf 837765199746654370) (lf 101166075904032) (lf 837765199746654370) (lf 837765199746654370)) (lf 6376071191) (lf 3457321) (lf 1130496975025029142))) (node (node (node (lf 9887797121271134814221) (lf 1130534362313244752) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1107986675349635222) (lf 114361557975108) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 123709958062288) (lf 8264916049926136627228)) (node (node (lf 1543675913) (lf 936823494653018120) (lf 1543675913) (lf 1543675913)) (lf 15503843529) (lf 1941613) (lf 136354072559706)) (node (node (lf 87046201075363972919820304) (lf 828759098391920660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1712335) (lf 208914994790492) (lf 136354743648356)) (node (node (lf 97318390243469) (lf 118753161936928) (lf 97318390243469) (lf 97318390243469)) (lf 6510288981) (lf 3244363) (lf 1130517866014703642))) (node (node (node (lf 1695889) (lf 6493929528659879837704) (lf 1695889) (lf 1695889)) (node (lf 9224227824150620029082) (lf 972891874627551300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 107598678076773038304280644) (lf 8265096193911231774748)) (node (node (lf 120407194837147) (lf 5682263784414951669772) (lf 120407194837147) (lf 120407194837147)) (lf 57729796874249) (lf 131407076245678) (lf 8265123232001670463546)) (node (node (lf 6778298403) (lf 828752501456273430) (lf 6778298403) (lf 6778298403)) (lf 114912858317001) (lf 141303889002688) (lf 1130514566271811592)) (node (node (lf 3154468903) (lf 828755800930730020) (lf 3154468903) (lf 3154468903)) (lf 52233044189259) (lf 3490135) (lf 138001058660388)))) (node (node (node (node (lf 106663500726404) (lf 1130517867088445482) (lf 106663500726404) (lf 106663500726404)) (node (lf 106114751783085) (lf 855785095410728998) (lf 106114751783085) (lf 106114751783085)) (lf 6510321749) (lf 3482023)) (node (node (lf 14026940553) (lf 6125057697579801018376) (lf 14026940553) (lf 14026940553)) (lf 175926223028272) (lf 16040911015) (lf 8412670155297269645356)) (node (node (lf 86322065875085) (lf 828752500785184780) (lf 86322065875085) (lf 86322065875085)) (lf 120410282221763) (lf 9224480056518695862450) (lf 8043735291414593568844)) (node (node (lf 7046750217) (lf 8560289131788860375062) (lf 7046750217) (lf 7046750217)) (lf 14698569875) (lf 3424537) (lf 137998641659924))) (node (node (node (lf 139273) (lf 1130514569895690302) (lf 139273) (lf 139273)) (node (lf 12416606359) (lf 909828291610361904) (lf 12416606359) (lf 12416606359)) (lf 1008928926708908190) (lf 3473789)) (node (node (lf 117108525670547) (lf 7969786148149640167432) (lf 117108525670547) (lf 117108525670547)) (lf 1859779) (lf 128108541542600) (lf 123158993305676)) (node (node (lf 6375858207) (lf 792714901499150356) (lf 6375858207) (lf 6375858207)) (lf 114362968260748) (lf 141303956185305) (lf 123159530176596)) (node (node (lf 102266259726498) (lf 999889283538255904) (lf 102266259726498) (lf 102266259726498)) (lf 1777753) (lf 3309873) (lf 1130514567211335702))) (node (node (node (lf 95118293049477) (lf 828739306377019400) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 936859785516154954) (lf 16644571321) (lf 16644571321)) (lf 1859683) (lf 1277980)) (node (node (lf 2214764553) (lf 7674755336560062316552) (lf 2214764553) (lf 2214764553)) (lf 15436677314) (lf 7315693645) (lf 1867876)) (node (node (lf 2886000675) (lf 936849887495585812) (lf 2886000675) (lf 2886000675)) (lf 14966972619) (lf 2105581) (lf 138003608412254)) (node (node (lf 130303739076749) (lf 972891874627551264) (lf 130303739076749) (lf 130303739076749)) (lf 6510288969) (lf 3178833) (lf 137999715434528))) (node (node (node (lf 113261375897744) (lf 8559964864919107715080) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953559227) (lf 1044957166320730180) (lf 12953559227) (lf 12953559227)) (lf 9003074085041039229092) (lf 119857237147676)) (node (node (lf 102815008776339) (lf 6272559594774731063308) (lf 102815008776339) (lf 102815008776339)) (lf 14027399305) (lf 811091) (lf 7527172407557188288576)) (node (node (lf 94569074278532) (lf 828759098526138390) (lf 94569074278532) (lf 94569074278532)) (lf 114912724066449) (lf 3285391) (lf 1130531058946473992)) (node (node (lf 7449468967) (lf 7674638258362913259556) (lf 7449468967) (lf 7449468967)) (lf 50033349713947) (lf 3490139) (lf 1130522264732368932)))) (node (node (node (node (lf 1409392645) (lf 1130514568956166192) (lf 1409392645) (lf 1409392645)) (node (lf 97318457409680) (lf 972878685722574886) (lf 97318457409680) (lf 97318457409680)) (lf 6241820701) (lf 3408249)) (node (node (lf 1812127763) (lf 7969732104954111623176) (lf 1812127763) (lf 1812127763)) (lf 106115691389105) (lf 66527500755017) (lf 126455380754476)) (node (node (lf 846763051944411276) (lf 7969759128750899150860) (lf 846763051944411276) (lf 846763051944411276)) (lf 119860593524939) (lf 2040053) (lf 9150539935839179931724)) (node (node (lf 7046832137) (lf 828753601236353050) (lf 7046832137) (lf 7046832137)) (lf 102762974726248130400632852) (lf 3195163) (lf 1130500273425743892))) (node (node (node (lf 109960827576452) (lf 1130534361105285182) (lf 109960827576452) (lf 109960827576452)) (node (lf 12416508055) (lf 1071957878195994672) (lf 12416508055) (lf 12416508055)) (lf 122610177917086) (lf 3383707)) (node (node (lf 116558232961156) (lf 936849886690279432) (lf 116558232961156) (lf 116558232961156)) (lf 55531042021443) (lf 7449976875) (lf 119860995244116)) (node (node (lf 12819095703) (lf 1044916484389994516) (lf 12819095703) (lf 12819095703)) (lf 1695823) (lf 9445854497302812360920) (lf 123159932829786)) (node (node (lf 24741897609229) (lf 936845484885409824) (lf 24741897609229) (lf 24741897609229)) (lf 729173) (lf 3408193) (lf 137999044313114))) (node (node (node (lf 774704907479523460) (lf 666607513789169672) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34638576050203) (lf 999913478834339920) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 8043618171436002656284)) (node (node (lf 1269787) (lf 8191291192222633558024) (lf 1269787) (lf 1269787)) (lf 48933703852101) (lf 15906480301) (lf 2031736)) (node (node (lf 15235063971) (lf 7969930269934786052116) (lf 15235063971) (lf 15235063971)) (lf 16040845519) (lf 7449862207) (lf 1130488177992351752)) (node (node (lf 8707709976289488486540) (lf 1071975465952673824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 136903762026697) (lf 3375445) (lf 16845832224))) (node (node (node (lf 3288473613) (lf 7674539163777948139528) (lf 3288473613) (lf 3288473613)) (node (lf 12953559197) (lf 8560289163674697580624) (lf 12953559197) (lf 12953559197)) (lf 1892455) (lf 112161729380396)) (node (node (lf 981871590655615122) (lf 666609715228344332) (lf 981871590655615122) (lf 981871590655615122)) (lf 128107668971721) (lf 2007267) (lf 8265123235300205346880)) (node (node (lf 125355869642884) (lf 101165136642070) (lf 125355869642884) (lf 125355869642884)) (lf 941365585509941392) (lf 3383707) (lf 1130485979237498892)) (node (node (lf 12819243183) (lf 972878685588357156) (lf 12819243183) (lf 12819243183)) (lf 12765561280206010400794) (lf 3440993) (lf 1130500274633703462))))))
set_option maxRecDepth 524288 in
private def p20472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba40f68b4101122cf45aa829300d2162c2b885d710122ba43d085530a16140c27e87f70076010404782fd163e126c23a8b110d3e05e43f5818d0f091fde40487a115d21554005802700522c1c09087f71086142c28182fd05ee126c3e7884d09022caa3fbc027163e00ac04487a115d2142c281884305ba0bf417d836b06ce126c22383250d3e24ac3fb484395f2003c3d0854b0a16140c021806b00da01bc14882d504aa12ec24d4293967a2ba440481ed0a96152455e8843108e010c020806b00da00ac1488b3b05262c4a423c549157a0bf40ca8846958300ac5604b55868a0d244214b53828610fa421c549157a210c04b82f700852cf6574880903262d4c3b384c516792d4e2a5820503662c7c0e68b4296a30d2459c8b4f81a21eda5a6c549157a20525a5c0d10f5d2d064048ae91682064c3b04b49957a1f8a5a3c61b0b592d163d7879d019e1d9a59dcb3b0fe52d0e0c681930ec51fae0e081bd0fd52d060f6854b167e00ec035806d011e025c1488b1f0f061f941498b11162606f43ed4b3f805606343eb4b3d8a922af43b7480984761e843d687d901a2033406987650f36202401482fb00812cee0dc81bb1622205259cc549157904b6093812d0f7d160e3168582953b13ec2a78a9d0c312cde28c857f8afe159259acb3110952cce017805e807b0bdc01e4b3186b62c8a597c58b0c561602596c02700bd2cae2a585490e8a1bd4071867a965300f4593c555004e00a408f432f869a0cba2bdc0690af61652592c58f00d10cbe2a4832e9647152421f4b21802206da582c205036d1a7e272869e8f4308e410485550aa2152c1568291048a01ac3d987df160a033401d80290f412c660158aac962702341a28592961f00a401d4b058ed616de06887de8b2701a42c982150af315e42db4aeb898a1eda408c2391021168630a85a095d32bac10dcae90ff6086c58c880d031e2c3a574c7e9160a2ba43bc4b05843600bc58c803a95d30344574421b84362c7c3f485550aa62c140f08b13027e1ef406880cd16412c4e10d8b1f03fe152c5894b218f4a1de40188ac296272c4c1484b058f22086c58f87e900fa2c140ff81b90a9615240e381b70ff6004400a8021160e1f5408580490b0215c42ce8b21052201cc0a1813f0642214c3de8849013e0fd40734b2184362c4c58fc5550aa6152c0ef81e3040a2c6a58cc21b0aaa154c2a5806b00da0a4410c8b1903be2c760f18b1b82b606da58cc21b0a9601ac03682910432209c2aa8551011e0ab43bc823915f7064c40648338c5a163210dc21b106521462aa85510a962bea2e8c0690ba216a22bbc54b0a92040210dc54b10a215dc413829f052201ac10d45779622206c2bb81bb0ff606f43c887e916321de411d80d10f792c660178b17811e00ea583c13b15dd21460368b11103615dc0ff882703761fec0de879104761ef401787e901a200ec3bc45778aee20cc14f882710a205e43fd818d047220322bbc5770a960a44428820903fe2034413818d02f21fea2bbc549160e01ac0a1813f0276214c3de87d5013e15dc5784b1587ea2bc2589c29f10652c462a5817e865f0cbc18f4b0f8ef22c36013803a96171904307c6330c1d2c260ff8091043d19362a585490c9905fe10281b282f305e4006817e960f1fa4582c1230a96152409281270faa19343de4ae995d21ef2326c0a902091746315858a8aef1f543f48b0315fe15542a483f50c9a039c08e811b0b4200b403185770646174418982b110812c0e083810902161e943c88b01805a017a57fc549068e2bc655e884890a3154c28584fd08ea2bc4428853d10652bf61048af782b2062a578caf115ee1a8257dc06d012a0ab41484af98aa6142c27e802b08f52bde1418851076e127457ac563152214b2579c00f002a05da2bfc63d0afe18be317854e95e3154c28584fd08e92146574885095df152c2a4810490a321443de8549075e214c0a18aed86b610fa305c61d0afe182c2414aeb847220ca574c23b10650e9e039829082cb148c1d3416382c6059428b4ae78a3e0f7c258853e95cb148c2ae4ae38836051c2254ae180a60cf256fc14305222b7603a843c95b7149c28f856b04aa150a2e1c5c305312b660ae801695af053414c45e38892178431985fc8a63146429845998c46178a2bec57d0b31177e2ef85f18c7e17c22f5c63f0bd52b562a5826f04e208bc0d84ad38a2e11a6008801308d12b46029811c959f08140d74acd840606c2565c4db06692b262968449070b188431185fe86fb0df40378384948714841d343bb8a3a0eec1c4839c925724ac0e08a42958f09bc55c815b158b08140d84ac3812a00ea560c30500812afe1598aa6957b0d541598320957702ec008817a84e7152c13c82729573152c1394ab784fa157255ac485091a145a0afc54f0c0e188c31a415d82ba057c28b4ab386aa0b4a558c35706412abe2928544955b0c0c01f45478a3e151a555c095007d2aa610084f2954f0d5418d44398ede0fd43ba4435887201cc21a4aa5869e0bdc1c14aa385021572550c27f0ab92a7e209830d09a60fe42a785f1153b18fc3174a9b8c3e181631986049533029c058811a952f0dcc1bd8076952b14bc549c56315231874547c63f0c792a3628c83c90a612a2e1e083bd0e6d2a261c88393002d2a1e2078425071a0fe2296c5190a59) (ReplayFast.packedGroup 6 0x20fa3c9cb6f10262e6c57f430f861e2d340a08085024601cc038854900d21634316859f157a2e6c2b8879301ca027c57587bc8f272d342b881430846097c3d54571810a2dbc41487da861f2d340a0857116ae0c3c3c2cb490fd10c3e5a8830e8eff0abc16e82d2861f0c3c5784571969a050c0428b6f173a15c42c9caff174115c65a68141173a048c2a480690b1a18b42d88571157a164c59f87e88b27038c08381410b2602145b78109021603443c9877f16661e122b8c08516de15c25a6cb4d169e2ea43dd4b4f969a15241fa8abd169e1f8a5cecb9d01092e9603980710a9213c45cb8ba4969b02145b78b4d027e15245ab8bab175b2ee44294bab97560fd42af8af18a922bc25d5c54910762af41fa8836969b2d341fa88189743204c0f9883e8f572eb40688ba08f3b1f6c084879c8f0b1ebc3bf87ab0f0a054c5d54b9f80d62db6038821e830302145b7818116971fbc3ea4829810a2dbc4144aff83e22e7a2c9c08516de164c407807300e2152455e881f17361314413431184be001418880ea8b2701cc03884f10b261fa4042859316de1f6c2628b6c8b2715442aa808500e601c427887a105522dbc2a5859304261b940d2881b1026157c40c882982822d2a2c9c08516de01cc03884f10f422bfc2a885550552060409188290a96164c37284e7170e20fa414c295010a20a406887b4974320ec0a087b49673162c0344b15852a097c3454829847e20a257fcbaf03d6204a042c07300e213c40424825891220923fdc25f0ddd021659c813f010a1ea63d481f703f220123d4c80d03ea20fa042c085167204fc5d080710a961ea440687e9107e214c57f881b036e056c0c787fa95ff06043ea812315fe01a42c6862d0b62167c035854904be055c0d381b916062c5407447a997421ea45d9880a97770d245d34bb3976620642a48bb9898a2e9a5d9c0710a9606dc3fcc15b031e1fe23d4cb39027e1ea45d98bb90abe20125dcc07103261fb60c787ec976f1f0c0c987c68f5306042a487a90f862edc55e87ee976f06045dac7b1031e1f023d4cbb30f521f640c78b948f530d2c042812300d22ecc2c5862b0b022ce409f855f00e2152c40981b3170206e43d4878a97672ce409f8549157a2ec62af8b6b898a20da042c0710106021403d80870fd21f743c187e517020cbc3ed8b3f898a1f8a59ccb6b00e2152c3d68b390f5e06dc0ad818f0f552ce65b5807300e22cfc5b58b3915d52e86287850302862e0e0a08252969315241a48b4896d72dac0688ba100d601c40c987df17061f725d6c1430fc12eae0dc81a6974303443ec4b6b81862c425abc0730faf01c427847a98032042c024479790361ec43fd41818a1e140c326813b04a601cc0388bab17422dbc0c0879701a21f6a3cbc1810276193409185490a962dac3d480d10fc22eb43cb81f10032028c03481030b16041c3158581009206e40df8b570fad2dae03d8b6a975f07c40f3881c975b1e0c428879696d701cc0388083010e1f943c1832f16d61f8a5abc15916ae05da5d5c181027a2ea606887e6974b2e945d3cabd10892e96039807106922e6c4294ba3898a21125d0c34b09e22bfa5cfc1f910352dae2628b6a8303193409e87bb02761ed40c087ad173a157c3de4b9d80e601c45cdc49709e92e66222836a830304ec326850f0a0606041294b9786962bfa5cac7db0f621f5a5c9c34700d120ce0048069106615ca5c8c0a11637032c09f824a8fdb152c3f68b1b101d2e3e0508b88970f2e1c3ea47b182b61ec25c6c1fb09e12e2e03a8382971305040654b8784be206a5c2c15b03bd2e0e14f82209703152c0e481b296ff080427847b3965e01a23d8c54b038e06d23cfc79f019e1ec23d4c0cf0f511e5601887948b6f16dc3d94b7d84be069a5bdc40f071a2de621283fa96ef07fc1484b6980e22da2297c5190a5d2dd657780a302412dce109829a96af15542a4854b001600c40178b5696e307ec0db4b6f8a962d7a5b6cb390fc52dae27887e88b7318cc2dc484d95de028c326884d0f261ea606b87a896d301ac1104b6780522b0a5b2c071019517e62ee85bb0b1116ce2d985f90b0d2cce04881cf16652d8e31085c08af715ec2ee4b6184720aa25afc161040606da5aec52f16b7153c30f86330c6116be30b85ae96b3002c0138b578242040a2e8c5d1029d2d560358b0e968308044184b3f89e21ef259ec38508952cee0c687f08be718cc2f946218c461882595c64d0f912c7e2f786030c8d178631985e09623143c281825295f310a42b2492b8a9606d40d9801100e22bba326c1390c9921462a4854b0146045c081484d81a2033c3cb4843841a20c61a984f08c7b18fc31e85648fdf1f1426287cc825b083c3d0812d100606340c981950fde1dac4188843108f01ac428484380561fde17e803e887310e43af47eb86be13c23d3c35300ed04b6096820f10111e6610684f08f2b05640bb478580d62c0234fc69f0f0a1df408487808f0b043c08587948d3f1e5c3df810d0f0504b634f812d041a1e14014802b167e08ec0c68799019a1eaa3c2c03b00de13c23adc0cd0eb51a7e096820d032606543bb848909d915c65a587da89fb01cc278412d852604b409185490c9a2ba458884fd098a2af43f181270f6d04b611d812d0f4e04943d444fd82461f6c09281270f8a19343d74293841e)) (q (ReplayFast.packedGroup 6 0x152c37842af8a9213943a2400180022dbc0fe82af067e13c45cb8003166216b2157c571000207f400182af048a173441f858e8b9b0d3c2c7c7e501a21ee2157c571000207f45b78003055e13c43bf858f0b991dfe41f8838855f0d6c1ae877f055e157c2d6477f86ba0d3c4274593869e205a2c7c55f00ee026442745718ae2163c00045718ae200042c98b810b9b2dbc00185490b6f10fc2d6c549175a20622c9c00116de15242c9858b0846157c3fd45938ae22e8c0004571800215c42c7c239048a16da2b8c57106b6001a2b8c00116de0d742a485710b172d44409457180022dbc1ae859300d202142a4854b0f26157c0a8825f0de105461ad8818800f04bc098883a8003000c0008151067e001c5bf81ff15d22e5c1a48b3515d62cc44224007867e2c8c0034151800215c40a8854b03fe000c148829f107e20b20a8c5710002000c04285490aa20d84591845302a21f64405830b888a1cfa0a8c15103fe0a0c18584f1105515c62b880010a9607fc0018291053e0d3c4164571800615c459881508ae300041ae8ae90a9607fc0018291053e200c0018b310617162c18585708b17000c0ff854b05220a7c3ef430b83ee01a42c5862b0bae00e45cc415182620c2a000c00102a220e404c80030a92163c5bf882b157a20dc03b81fb0f15163e0008151055f0d3c41c4151800615240a8833f087e15241578b971776214a157c33f16fd05463cb815116fe2034000815116fe1ea42a48abd055e2c0c001855f10962064188c09902450abe09780690b1a18b42e685b10b3e0214427878515e2026412f815706220c4c07481a70646011c08381b900ca1e420a8c00106ba0d3c425855f109d001631685cc800300040018549000a10fa091c1fb00ed00161ad8001810a15240008007000a20ec0988abd106e2dfc3d4882b00d2163431685cd055e163a003c54906860d045d3400580022dfc3d4880d0a922af40978069000a1dfc0038b03025e02142c6862d0b3e097c075809d0006032c09140058a922af4002815116061fea0a8c549157a001e2c6862d0b9a02140a88784800b1634316859f0b1618ac2eb812f00090006042854900ea0cfc003883b02622af41ae88370f5220ac034858b0b1a18ac31685810b9a163c00085ad0f17131440945ad8a9603840d9878b03720c9c026458f898a0c4c409832701c21e2a157c549157a20dc1588834800f0cfc0428549025e0d743d480690b1a18b42e68abd0f26001c58181518abe211440c831301c20c9c3c7400786ba0cfc09787a900d220340a882dd0b1e186c2d682af000e0b5c23f81828f271634316859f025e2bc43c283110f252036405855f101905462a48abd172a1e4c2af807502a11e4e2c6862d0b9a0cfc042884115e105463c9815110892e562c6862d0b3e162c31585d7025e0cfc002c085000a03ac073818f04be2e540a3836a90830c4c19288408ff70d842a88453010a15242a588530fd21e1422287fa8f3b032c09780750a96004404e80a1036e03ac073825f0f392ece1a88076975f02445d44bab8a920c825d4c1fd00ed2e961718364974707f427848258326065c4124ba180de01d410f4b9d86be2e0610584f0969f0d7c5bf47b580062c8a042c0850f2f000c598478590362dbc406818f0f2d15ce0f581f50ffd06061af843e810b152455e8181010a020c3f340e183f62e02042c7850302214c42280e1107602140a845718006152c0ff87b5052102162a58b6f040a0212185c1250fcd03863c2818110a603845b7815081c31e140c0885301c20546262881881c30604405878510a60d2409781f900d203840c9882281c3163431685730b1618ac2c081810a9607ec5c081b3036e1e3c0dc8151003215c4024830b01c20022404c80910052c56048833c95d70d3441fc09900ed20ae574883e8303152455e81808ae30064026418187ea06044158837041207fc2b8482b87ea1e143fc41818f0a0fd40c08848902301bc110418190221fe441b824503012046001854b100e157c41b8291032620ac14f881e8ff3157c42447858f0a07cc100820b1046064c40547b5853e20ba3c9c54b16de02123c2c1f307ea152455e820b040215c640f8193100d0c3e0de8b1483e70d742784181905203443f14085836e1fe4405407b86a6081c27840038006020c03d8783010e1f9419787e3010a2dbc3ed8b57098a1fa2001c08500e601c42a48003157a2e6c0c041238f7a20fc04f825f01d5000e1878085024601cc038854903e6050c0a0879316ae000c55e85710f6a167c316858d0f0a01a23dac0e701d2027c12f87b480072d5c0f981410a92000c55e8784800720445ab807100e602140f981430f260504187812300d61524034858d0c5a167c2d88003157a2bac04f80eb04be03443f048118ae207ce0428b6f169e2d5c03880730f262ba40f98810969f2d5c0428ba5061e2dbc0918069169e08e409f85b6969f163431685b10b3e048c2a48b4f01d22cfc12f8b51969a20fa5a7c12300d6152459f800316922d3655e8b6a9693152455e8b038abe2e8a001c7e9107e2c0c12f81b901d6000c0d34b3f90262cce40c855f103516562ca806890531eec1fa87b68f57214c1fa8af0861f021403980710a922d340a181410f260c3c55e8b9b0f0b1eac06887848f571ef41a487b68f271e4c0f881f31736) (q (ReplayFast.packedGroup 6 0x69e2a4854b052a069c2af87570f1e07ce0858661026e196a0d3c54910a61e441fa810b0cc106062a488270abe2bb441141498aaa154c2a58b1d036503960008779010b13143b34037806e152c10381b702b6000c0428807103e06343f94085800600dc10384fd0aa61554103854b036606dc0ad81e3000202141af8077011e03943b440858aa21554154808501ca023c1f740e580022d0c3b24085800215242a8854b0ed21f74411808f07ea01dc1a984531042111437f82850ddd00de5ab8003006e205412f881f0aaa15242a882a90fc60a540c085490a961b8c2168844806f00dc1a98549087e0212034c59100d102162a8855500060aa4023821b0aaa154c2a581df023a021412f80e502920fd43f3830f0f1d05262a4854b0dc61a3414a81bd0f0503962a4854b0fba1e24411810b07ea197a042c549101e1e1c3ed881902160a541fa8660808f00042a4854b0ece1da43b0843904be021201bc0370ffa097c00187ff0aaa15242a8854b05521f6414a86e307ea06044054037800600dc2b985550a92154415480470302023c09780e104be055c0f9858d0c5a167c2d881a703722cb40a4810701d2039404f882883e707cc41087e5109602245c941f3868201a4046808b0fb905260478555165a046c099c0a1019503862a884530a92203c3ed8819102e0a541fa84450dfd011e2a8855500060aa42a48553067204740c085550aa6077c2a485510a96114c099825f01c20fd432f86e90dde1b8c346804702921e0a099c55108a6203c3c387db1032205c1938295088a1be201bc0010ece097c2a48181000d000e00180710002152c0f9876d100a00dc40987b1036e1fc42c58191107900de0f98133006d07ce287850303e6094a2c9c4c50f5507ce0018141026607cc26143f387ea157c1f941f380e601ac0f944c380021de42af877483e7142c281803b0086003c17e849b05b504ce5ab800281c3152c3c787e71096042c193865c800f154422980010a92152c21c87750ee21d8422286ee8007000c00081330ebd000e001800102661db2001c1f30a96000c0fd81b3037203843d8812f098604cc003458b812a00343fb40078002001c3b744c381320d3c03b41338006152c0fd8133036d001e00087790692001a12ec38d153d096e04c8bb28267025409941f380060d745c64133801a00ea003c0010eca1dc43b1875903ea008419380810f660132001c00302662d2c5988006826707cc3e58b4f026507ce5a7800682a3009c01f413784ba0fdc1f884c3097a2a72001c50f0a06000c129401b84b604da001c00303e6006c0a880368ae31314415415196622d2c5a4825f166202542a4854b0fd21eac1f982f71652054432f810b0f210fce429855108a6213c2a4854b04be157c37784450fd1006e000876f098a1de2001c3f30f8a000c00d4151804e2aaa00dc549087e2cfa001c7db102a206c1a4801b000601a40458592800705442c6862d0b3e000c40943f380021d9c04a820107df0d7403b421b804e2c5a00dc01b03e207bc402401b8ae2204a001c3f50f390006001801b043608e400087c88437086c001c0031099086e2c5801b0002000c28785030a9607fc148829f1656093a00dc549157a086c00d8b6f0f2e15242a58003020a028c32687930436006c5b787970a92152c0018105014619345b783ef006a1e042628b448037006c2c585490a96000c08280a30c9a1e7c0c983f28b1700045db43ef8b161ef210dc35d1702006c1ae821b0c9a000c2a4854b020a028c1f783f38f5a033c3cd43ef80360d7410d80030a92152c0828013104a0b6a10dc0010b9a1f0a09bc3f307de2a7200dc54903e6006c4158b4d003604dc0fd8812803707cc00185490aa6006c3c28b6f03fa086c2db879706c20c7c58a8ba88f0b152455e81f30a1e140c3c280010f862ed43cb421b8aaa15242a5821a8f2f00045a545b78002000c3e787d515d61fba00dc001003601d40f980030a92152c2db834f0f9d1e163268252803707cc00080030a92152c1ad81330f2e2dbc57f801b0c9a04140518b6f16662d243c2479780020d6c09981f30f5201d400185490a96006c2dbc64d020a004405181b7157a16dc3c284c50f271edc06787a28f0b1ef43c0c0cf0f4916de01a8b448037021c19f8075000215242a587d5157a1fbc3e687b101c206cc3e08781037201a400d8327165e01322d6c64d1621162e26287ae8ae307d43fe421b8aee0414051821b00ed07ce10081f28437024409041378002000c2a4854b0f96204c5908104826704cc09b87bb0c9a1f4201bcb6b1055000601b8000810b0a543714001800202143d0821b0326202210dc0010ae202143d0821b0ffe162c40782050fd9162e2a48abd098a207a042c571000615242d6878516de162c042855f0b6d02162b8878516de162c06f80848f0b1e143da87850f26157c0c9879710151e4e2b88afb0f0916b62b8879316de16b42c5c5490b1516b65b7857101be0d6c2d647938f0a1e4c3dac19310091e4e2b8835b032620322d6c5ad0abe02165c380848f0b00042b8881d104e1e143da877e8f0b00041ad877f8abe208a2b8c57106ba1e622b8c5710b1f0d745c0457186ba00042b885cd100915c62c7877f06ba13c410385708eff00041ae8b810ffe173641284ea8b1f097c042457183261ff2042c0850a92) (ReplayFast.packedGroup 6 0x1db636f876b894e1b5a3b4ca8f0ac11d9e1c483b9073d16661c485988ecb10a457c844b0b26191a2ccc3b915f20e7c2cc86428ec7129c29647618ad61572060c0a301f902f6060800b01791d7e218831c8ebb0e3c0b244f386be13ca3adc2b305a91d662d886108eaf024c03147558b1a150a3a9c40f08951bfe2f0860508de13dc1ce46f9871e0eaa378c53f0b161332377c51108e91ba6141826e8dcb03d420443fd884e0ff2371c6270a61153e2cc839e85970b2c2a785d88d3f02e41d5469b88c6118400b4691871e101a346c2790ab918ee208863a8d172d8c14c4661877a196a32fcb5b0a5919760ad81b08cb72d6c298463f88b6133231dc38b07fd18e600581768c6f0cf418f4635806205ea277c35309dd18ce09c80a901f918c626f833a8c5b01bc03684f08c5707fc10f46238102008c195804c8c37087c03a837e86030c0402146198132087a21bc3ed086d12561a8843c8923124424a85168c2f0adc15a85168c2b02641104613868616aa306c0110175181e148827b04522ae2123c2470486145a301c35b05b1180609f81328bef0d6c16945ef8656012a2f6c0971559179e1a782d283af122416d41d583ae07542ae45dd841a13ca2eac34f05b507762ce854483b307742ad81d88ba7083414845d18bae0d920bec01102f917362ce82988b9704c42d545c9868a0d9a128c0a116aa032a124c2490a1209422e3c087174917160188aba8b77152c56345b7806205da239c51b08e50e8e28e83a2874314741d0439f8a3a0e7a1cec51d073911be28d846e88e3146c23845b58c4617b22cbc6230b2d16c631186068a8318cc2a045ad8c6616d22d2c6330b49002630d80088b5718ac59c459f8c56172a2cec5c70b89166e2e3859a8b27180c30045918c0617da2c7c6030bdd163630185e68b17185c30945778c2e18322bac6170ba913ee31f84fa8ae716ec2ee45718c2a16aa2a7c62d0b91151631d854e8a8718e42a745418c62153a29fc6370a9d13f631a854e89f7186427d40098aea0022273c52515cd131e28f8aae8987025c55244778a4211da137c54b04dd130628f853e88131524204440b8a92102a206c5490819101e2a4840688eb148423a447d8a4211f223cc52108f111ee290847a875b148c1d643a98a460ea21d5c523075510ee28f85408873147c2a243f78a3e150a13ac54b04e909c62a5827084db152c13643f385662aca1f8c02b15550fbe04b8b18867300043bc430b80021dca157c0010ee10aae000876e854b00043b4421580021d9a0f9c0010ec1069e000875c82a300043af413780021dda042c4df0669011e0f58214807b0aac2ac82a4803716ec2e940078c561672001c003000204dc0018001007a02140238b6f0aa215541548003000e193400087690eba1d8414a875b00021d9c3b487530aaa15242a9854b10a2028c3ac81df15de06f4348813d0d161304263801b0ee904de003876c807b1dbc003c137007a155401d8b1700d6001a09bc0a316aa2bba072c1e101c3024411040858006021404a803d0075021602380010ede163c042407b80021daa023c5ad000500f601485550a92152c5ac4007824215da001c00700062dbc2c78b4a800f000c5b781a70aa2155400382a900062dbc2a5803d103e1f8c40a829507dd00f62a88555000e0aa4001804700f6038404b813704be039401e4137812e15442aa82a916de203c40d87db052a0bdc0a887db0eaa15542a4854b023a07cc3c340e18006001c2a885550552011c5b7807b026e097c07280e1007615240c0c06b00de10fa09bc5490a96203c40d87550fb60a5438081370dc9038607083f304be208c3f38295030103962a485530a9600a40138b270d3e0cec32f830d0cb901ee2c78002808f2dbc0238b9d01c9001e00380010ede01ec0014007800e000c03d8001010b1de40008b6f0109001e003800303fa1faa003c00316de001c0d3c8371026163c2b840078006001c03d84c2800f000c5b78b41000e01ee2aa8037012a07f45b78553043e2c340f0403780562b0a003c0010ece097c00340038006143c281825302822cc2001c003006e1f2c2a8855505521f0c3e387bf052a01ec000875f012e06340ca87c116321f4a03dc7d10f7e00043af87cd0a9215442a987cf08a6111437f830d0df2086c19c4037806e000c41b807b034e2074402882b0a961e2c15781b702b62cea157c07100ea2c8a0d3c83700021db441d83f5034e0c2c1f8882b0a16140c24d82ae87e3025c2aa85530a960c0c58c803f001a009c0f181b4861720ec4158bb11025069e41d81a70fc101ee402830b00f50c3e015803e86170d7c3eb8b2280f720ec1fa830b00f6204c000876d012e20742aa85490aa6152c37881a50d36076c0ca8b1910790c2e3f0883b07ea069e2a885491072114c185414987ee0fc454e4037806e143c2818149034e1fe45c18844834f052428785031706000c01b81a70efe209a0c0c5490a96164c3714149800600dc2b9812f0a920604403881f10921f8c14a84390ff221140a4830f087d052640f87e3011215243c68149021601d421d84e70882174221cc81f0fc60a542a885550552152c40a83ef84be1b920c0c003006e060459881a6861f152c03a8351036606e40e68b13031a1fd20d3c003006e069c10d84c2834f15442aa82a9023a069c3f4855f0fcd)))) (q (q (ReplayFast.packedGroup 6 0x149c1148b6f84f62dba5c0c0b3023517f61dc85fc96ff117c24e84789653136c5944b6f84de09b407680f116dd2df626d847a8bd31dc414385e896e710a45714b6f907e1f425b5c52908ce145a5adc83f04d92d6619e811707552b1655c8ac504dd2d4628c865a8cbf146432f4b4f850609c259ecb3d0a61196636a841b0cb12d36114828d04d9194632886b70842194a328c419083619425a5c38f169300c41d546e98aca037c3744b458a3e152c11485270a2d2abe55781b08f1713443c587c6968724445858b3a958713642a047ad88222b0a304c7c70f5a1822561c2c715852d060af87c6955f118c55747df8a961f7a59fc4d50a852cee27285608dff0b1c37f4b398822107420b8720966b01d400a81b09667063447a4b2396461822598c2290ee20a1c2938255107e092a597c28f0f01182e2148560893f127c1e2860b0a612b1e137853105062b1c30e448388ba1394241458f8b1e2caa596c4290afd2cae1c4842907612ca613d80f50812144428a85bb08f52c9e11489358a52093a2e0c59d16e5165e2e0859701b91d5628e87548f2f014c3cb45e9907e22b22cdc5e90b36037236ec4e50db91f6e15c87da8d2b134434a491188ba1394264467f89aa134c33f466f8cde24d4488827b01ea1e5a497c27704520a1c137469589aa134c34a466f8022004c4974665964e2ca433284190cdd2ca620d84210e312c9e20e8417083e19a2591c58d07452c861cb80fb08111d9e1a6831c8bfb10a42fe8766963b152c114877e8f0710a43c1464985660d5418e45cd8b9a1922238c15f08e12c6615c80b1002d2c5e1a6816507220e3c190468d8a961a3258ac34d07052c4e037832096232a240b24b0d816e005a57aca3515e9129625286b0960710b42bf4aff86420d3419e461184fa1d822d8c6110b621f1a40dc81b08f90816102813b05212bee009800f017d2bc61bb807695d7147c2b4855c8c7f134431f47638c421d8a574c58d0c112b9e09c80a901fd15ee256857a959b13943a5473b89ca1cea561c38b158618ea563ca8f15f12b0e2ef839c8bf717c42fd4abb801e05ea3b0c51f0ec10e161c2852c956f18f42984ab38852112a557c15b08f52ab624d84b105a519162c586450ac52aae0ba847a954b146428e86c8952b187c2974a918c3e14b2378c51b09a21bc251ac4e50db5169e31085a68de3116c37847dd8782196a3cec4d10dad11ce2688472809b008402645ef88221e72098c1310fb9020604085ee87fb103c1fe498d83e22df2422c519152901f61a08844803f007c03e47e981521fa23b3c4170ecd259e04a87f6907b121c41e49119222018c49ac00d001e24be0d880750639247607a840a922301b403781b1002a0c72486c0f5109922b6114824a90bb059428384c090a70044005817a80cb024c032485194b629a42628a3488e70b1c239472989a61344394425d885a0972427c095044121361c78408909704f4060484988ce005a422c2b1064a0c4a420c4890fc920fe0b08acc89db192c0b8865489d713ac03a84ec907b141427f850b0a22058c0fe818a8e730efc1e183c90e711fc604a87f09077010c020806f1073003c169446f89ae11ba41bc41107160e7241ac409064120b62b08a910a6120ae20280fe905305dc23d46e38762163c371407d821e01f4025482788ea209628883aa809b0704026457b88be11d21b4c57b06d1208e31e852e9043235c194885c8f3710443cd481f88b61344238481d88be11da3fcc7f91159206e25d84b91033117c23d481789be017419e4815850a1592409c5070a2a094a2fec5e10bfa105c22547f584f61fd23dec52704aa1ef2407c4dd0ab920361c4839c901706340c788b6901314440b24807819a21c2402c80501a2035c49748059272033c4b347ff81a2271a3b4c7690bf51ff614b87fb8b3a19223fcc18d11711dbe140876e8feb03d408d47f38326063c4f947f1860a010a3f7c5110a2a05aa3f6c2290fd709e413747e98272032a3f3c165017d1f6601387d88fcb0d7416a47e3891e2bda3f0c06f00da13d23efc27b0ab91f761fa80ea8fb70aec28b47d9811e00fa345c68b0a591f5e08e8121014604123eac30908151f4e1bc84528fa3032c129477184ee1dc23e7c54b04ee1572161c4d705851f362b68ab68bab175418347cb805201023e4c3df02c91f1e22d846e85870b0c252846e8f8b155c15447c395d208342764599882e16623e0c11d023600b403147b788be1eda1fcc40f084e0fe23dfc5250f7b15ac21d47bb8bd60eca3dcc41f016a1e4a3dbc4af08e91ed60e0891c8f631ec4488832512191ec6193832913191e0e3c1844a8f5f0dd422a47ad8b1a0e723d5c939126a042c47d47a987b605923d2c45b08e11e8e20b8519079a196a3d0c1a509951e7e18683f88f3b0f3c3cdc38b073d1e5e05f811e8f270e241df839e8a9f153c27e47558eaa0e72101c20302c2062a3c8c1fd15ed059e0b381690a2d1e3e28b816915711e361ae82d88c7b18f430e478b953614ba239c45b08e51e26193832511fd1e1e1fa83128f0b00c405f47838b26150a3c0c20500ed1dfe23287798a52145a033c47b09b61374033477780ea01bc0c5800d007d1d6e1aa875a8eeb132c14181a304d9181e14882670c0d1dce0e982238122018a10ec22300da08723b8c287045209b23b7c05d0241) (ReplayFast.packedGroup 6 0x68c562800d04de0a0c18984d90a7e1e8c3cb8077062a0d6c205453f8a3614fc59b858b08461f5431f41498be2014c13d840f09a2146c344845b167e16440a48a868be317c402987470d670e3c35945f180a60aec3a780530be21d32360c0530dbd18be07a892e8be308a402986c109a21b9428d84170c5e17c438080df16f21b3a380c6c109a2146c20b827b0a821904137828315f11b9630485150d6511ce1638b2308e51b06029873c8d7f0aec3a445f98bf20d9235bc08d06cd1abe2cf85808b6316c4265469389a205c4253857e8b9f014c3a6457f8a5a2a6c3d2434984522d6c456405380a61b4a189c27b00222ee2029cb3100a5002600483490b9e0c4a0bec03102f908962658b0b0acd014e15d86d70576014c34986950afd0526207862f0be215043208af916f608940a4457f84f6109c207851b08b60e342bf8bb7153a089614180df044a09ba349c2bb00a61abc38086930832146c34a85410b7e2e0c1418ad68d271a4c5c1828315f2084c3fe45cd89aa134434e43fd87fa1592225c7690895014e02980df0d5e1adc0a68b830506173457c46b78e022dec2c886471739014e114827b158a2ae40b480531689191632284ca80a71abc13d8bc1158a00540088399074a014c13d8ac5157220fc00685bb0d5e10d402086b68997116c26546b7878610a44728a0b031e28b2029cbc10d5e09ec562801500220e641d28abd00a60dbc19a855709ce13ac21a8429146a2a044f184471509014e357827b158a00541378ab9051e014a35ac54b0f1e2b12357c6af0d6519be07a866f08151ace07a827b174e1b92304c0f50c111abe1c78bc886630cc408e46ad882e103c39845df8bbe17ba330c417081e1afa304c27b16522b122f1c36f15e1014e190878100a60ddc19b43a187422ba43e345c1858e1d522c7c61705b515d616386088a8b046c08e83f9805a02fa15dc6c105750f2e5498530865b033422542bb8da60cb415d8bc309b619842598aa4877705342e0854485770aec363827b0a3a2e9218fc357063d0cb61968660869b0d3418f432d85760cb41fc84ad05760eec27b85370da61b1c10e84eb146a1ac41e58a490d0e084c35543f9975a0eee1dd86b705760eec35983bb0d6a147415d857507761ab41e5867f0c5e150c2f8858d0e310eee15d827b0da60c8c33f857507761b1c191867f07f10eee35f86af0a3a0f2c2c78542865b15ac27b86d30d7619fc2ba83bb0d621b1c1e5832c877715d435f86af05820d8c1e584290bc60eea1fcc30d0a3a0fe25c9c00d17252f2607a827b17912f3e41f8bcd847209b25e5c45f178b136c23a4bad89b62f0c552cbc508e91b0613d80f5175a0aec3608229154a2d12594c00d00222ca25e4c515154b0e5c414cac5001a2ca2360c6c10dbd1e8e20c84170d651b0636082bb105219fc3d186c68e5f01bc21e46c1857620a436086b7083a2a943974b398a8219042b046d586ae0c72364c41d0e4d1af620c871c8cc320a415d8575154a19fc35e86cf0576198435f46bd85762ce436488290d7a1b54552838b084a2a7a59cc82905762a9459c827b17492ce615d85750d821cbe33f86608e2f056c5d845e588be11e22bacb390e2d0cb61c5830d05820d8c1ce832d0aea179238cc27b07162de41cf80df17011c5e38c8419081e1c5a38cc71908261cba3bcc52108be1de25e3c42316752de61c58b78978b118c2308bba9787136c007805915fd2eb6289846315892ca605f8bc0852f084c14b482984f620a407a8b2915aa136c21e8351062a0cd23aac3890ea92e4e00880be955f08bc136482989b620a45574b8d81960922557c4f70ade136c57f80590ee22abc0d68bba90530054007846110512a0e28c854094f30f04367485d87d2059215dc27b175a1b4c1e182bb1506127453c83df10ba2d0e0b285570ddd29e615d8b8d0da610d41be8429157a1aec36686b1061a29e2541c2bb0da610a421a8b4307be12cc5414b4385762e34369867f086a0df45c986d3095a1aec36686db084a2d0a5c9c6bb0d9a1ac4216836314fd2e3626d84f7171a02e45e181650a6e2e4c23a4ba58cfe1aec5d286cc977f0f6436942bb85761b7c33f85190da62efc2a0861f15192f0613d811a963312ac35842bb84f6136c58c82bb08ea11f4289846117810aee27b856f16322f0c0b283e909b60bfc15d83349787136c13d85110a2a0e4423d8bc18b76045c57f4b1989b609ec1d683ab07d20edc288851507222d3c23d84750b762bfc24e82ff00b20cd458c815b04da0a0c57a86de977f106420786b4977b08bc1374bbb84f608bc00b8bb981e22b12117c22f0462005a5dbc62f0be22dea57fcaff06752ed619d8bb381260e0a5d8c1fb03612eb61c7890d01ea2e9e206835715aa10f25d2c30d07f121761ef84b310b91dd622e84e50eea158a5d1c4ad08712e761fe8af894f30d8c53c4b43861a2d0a5ccc0df04dd2e5e1418b958ffa158a3e8c28704521f425c9c51108c6118458683aa971b0eb41d585370ddd2e1e216856096b3126c1ae82d295ab01c40a18ad4969f136c3db44f78a42136c3ef43fd85062e0a1fcc40f0c5e17c429f858b084e0ff41fc80df09ee13342bf81a3169d2cd60ae817685771dc415d831f166a2a9a15dc4db125e1dc4557806d00ea0c8415c82bb02ca2d6423a82ff07050ffe06f83fe9707)) (q (ReplayFast.packedGroup 6 0x174318416989a205a2265c4d1099520a62b684528f8f137c555407f89a21f1a026c07f00991e8e26e87a28e87152c3a1480780562b62402c51b15851ffe10c821700ed13f620984fc8ffb00a401f47f387b611423eec32513ad18f631e852c8fab078c0f08217036d1f4e04780628f77035c066886e8f6b09fc09047af884611423d2c38f072604123d1c46302e611da3cbc121023a1e3e05187848f03005c0788bbc8eeb2014444880710c51da61c883aa8ec71564090475f850a0a5a3aaca2f0f6a27ba252c4a51462248c0df89f8894b12940dd81c1123d129648c81bd13e1098e1428262825b0a94096800281e703cc25240818aba2dd408e4023804602023a8c15b03691d3609d81048c73004431c4461954e118423d47478e8e24f443380d112611d1e3a3887501ae25a23a3c0cd019e2242352c6a50d111d0e00a80110a92041458380731756000a3a0cb1b049d1cd6288847a8e670e3c42e4731885a10a43a04725918228ec0c98a1e8e3f08240c542d586b60b5238cc28505311c0618b83348dd3292c531855f14cd1b961cb80f30dca1b5420646e5881203cc00b46e381de1022367c5290c8a145a2c8c59111361fcc4f346cb849e1b0605685168d7f01b403582908d4b0694352464584561afa2c8c6450b211afe11680168d6723ac4cb80d113c11ab6105818a8d33230c3ff89828cdf287c4ff818f1181198609f82908c8b06640c688a68c13231451e8193144517c65448017016e0ea22e0c5150495098614282608b23283c3f988b28b17149c2644575814a029c28b44c9845a092a1fdc3fb141e065c45944a5872e10221fdc195033e229a1e3c6bb06e30d8c358422580b20f241124331878a1ac2112c05300b20edc11281fb06620f1c38a433180b20edc2e0422580b20f242e68059044a0edc114827b0e7a0cc42ba8746866308a4029827b01ea0cc45688ab904de0dc4597433184f603d455c8ac5066206b42f8422580b2014c2b48b83051e0a341db822487a70efc39e433180a609ec56a844e83f71d741fd40c387a61ac202cc05304f6152c061852300b215b42ae84e10a96014c061852304f601642b6855d06621dc4497828701da0aa40fd821f00de10fc3e94331871e0cc202cc22900b1097622d82c280b3016406184a50b16146c366825d0d7512d62168a9e894b014c2c881650a0e2dbc147828d06f22bb422743fb86ea05941c884550aae0cd4558844e80b3014c061805907f60f6c26484a50a5a1874547858b0756141c5b782830aca10b4366405987f6030c02983db0b9a1324252852d0c3e181413d87a502da0eac2838b6f0506048408d805904d22a243f7818715e90fee264805301860f6c252852b00a60e9405c83db0a460fec27584b504ae28d4534453f834614fa2c5c05304f60e3c07a8ac5002a162a264c4c90dbd1646029827b01ea24341378ab915a21a6421887808993014c13d854b15d613842b484c90b211706029827b0a962bac27085690b232e0c147828d0be21984228458b921a1d7c206453f86121332271cabd06691326061805307ba1b7a1fdc54b0b150aee2838164844b0de422a416988b61322061c229044a09ec2e680c302d2146c15d86cc82d3164439940c38b9a089413d80f504de2b1455c828302d2068c41f80c30c8a14b42718a35093a14a424d43b18e66104c38e422584520892198c27b01ea0cc4206422587621a541fd827b0e7a08942e0853f0aeb146c15d422584f603d455c883f03462b140b4801504de0a0c39e80530cde108c218831d081a0e1c283822509c613943a8872d0936107424e857487630ec4304469984f603b456a456187661582304c4d10a3609ec39e86090e8e0aee20882ba87fb09ec07a882887631a64216838d07620ff234cc0530d0615a4399838917060a34147828306f2114c21183b10ac91a5e3fd85628d2700142ec465b8a4a196a341c27b01ea09bc146828f0be1198621f837108a9196e2b483e10c8712c4260463f8ad20f843d745f184f6014c07a8ad100ee0c54218891c8b83170420884130e3d170639a841d0e4914fe2e0872487f709ec029854b09c22baa1bcc37906e201da15dc42d07f5014e02986bf04521b0402982bb04f614fc2a6840f0be21acc1e085310c3e18743078a8f0eea2be43a182830a522dba2f8c053057609ec1e086ad01ea2b1a29fc6c100a60aec13d853f0d6617c426a869908520f0431f45f18b9e1b0229fc6c100a60aec13d83c10a7e2d4426a86970d320e2421485f08a7f0aec029827b01ea09bc141864309aa14fc34b464384f603d413782830d82146459645cf8a321f72029c22900a51646216838d0dc5119623288488763190c2da83b087f70e342a18b030b220a0c5cc83fa829310b40a4405380a62efc2e740538b9e014c34986848b9f014c2e743b3963e0eca31fc38d0be314c40a4c61f0c3a17cc54786e907f5014e0a483d900a60524268851b081e196a189c4170d8d030e30f861d0c1e2a3c31f85650612108c2054053829209ec029854b0626148c3598a790852030c34f8a8d0c3a2a3c59d86cb0b171dfc5b58bba81870e1c28387630c862be4141826d107e094c29880c30f761872189c1490a36014c189868314f2198426c865a8627052413d80f504de0a0c146828f06261a0429fcb810b310c4e13d80f51572) (q (ReplayFast.packedGroup 6 0x23e40ca819b11ea23cc0158159002e0adc0bb41578112242459488f1107202540918b31175223dc0ff88f502ae23f444c812905ee240c0c18b41168e07e2044c08912160bf4420800f0081022617e80890262240c5a08345013a23b445288f902c223c409382fd088a0da44ae81310f12240a09ac2fd091e1ddc16c40898112241a098c303062103ae47c818b02b202c60cd88f2813b006c3a64069813217b201fc0af0162079200dc06911da006c009809d067e0d6c1aa834f120e24044818135168216542b9803f05ae0b741b388fe807f02741ad890700d223b419f8135069e240c5a0801b075e24142ca857300de002c167803f10aa23ec07589090a7a0f9c097c393075503ae177842906d5027600982d300d223b45998b2c80d301a405680ab0efa1dec04e88f903fa23d4075891310aa065c55a890881d701a403a801305b50276597806900da002c0c981950fee2152034c06913ca23f2034c0a911de02ac04e8011050603ac03485a102620d7c1ac812f120d04c607580ad01561df43bd849109ea03aa097c9010262097c0f7406981d6096405488ef025e02b4055801b0efa1dec034825b06822404248892c84b7004c05580ad01d602a4477812f00362c2c47a825900d220e419f807704ea241c481825b012e23e40c9885484eb1df43bd834309222cd43f24259907201e45a0807706a6240a075c83901d601e45a08077069e240a0f7c1ef11ed03ae48580a911de04bc14180ab00360274009801103de23dc12f84c51202096403485a101d60fb4558855f120d09660098839067e0d1418e89030bc6179a0f7c1b70fd606c20f2c4930932145a00dc01b03ca2c1c48541e586ba006c0f28b9a83d31fac41f82748037079447a81f7121613c447a81ef11ee079400881b703ee242c1ac890106be241c0f4890303de23dc0fa88fd013a096413488ef07ea04c42d1801b00fa23fa0f4c1f7121620e41a981e88f4f131448041f9868a07e4592474d9072032a304c35d1072080459845ed84021e9a188c097008502262fb800f16b624242f6800f12ce23e40b088f101120acc48088ff056a004c3bd89030c120d0458f8905088e0b7c1b285d90bae00142d5831100fa049447e83ed11de180c58e874c963f2c7c56088f296b717dc15988ff16b60cdc304890305c21c325adc5f7012e2452594c83903ca07b459888f8913306440ca88f307e223e241ccb2910aa01cc035883911312d0604588f0967f01ac0214b3782ce06da41cc2fb107200fa596cb3710a92c1e0fc8b069133241447880d311da23ec5968905167e2154478806b007600ac47988990322242244cc0db11322152594cb29167f241406d88f0965301cc594890911f614f417c82d30ed20f9a594c8fb032e23d45948b3781a223c2583cb0711f91b0605586c0966b240c04b82f311e2215406d8904966723c417d80d312091fde3fb89089663025403b4311825207ac2d541e983d207bc47c831111ed2cbe47d8b2d847e23d2594c23f11d92c7e301848f166505860f281e703d207b447b88f502c2242a58dc06f012a23e458d82fd0336242258dc01505a50236046836a961708fc47d42b986ae0ae2583c23911f5279611d88fa92bb0fcc4804913914a24240c8803711e5229617e8b0291330bf402147ab85020144090468192261eaa325c64b016a1a02304c60912ba0ca4481460986560c944804367864a0d9a1fdc3fb0c11225e05780fc8ff31fe445289e5112e1fe445289e5113122963fc819b033a06444524897832a225a581c09500851c6e20f84210e350e7e1c483bd073d1bbe37787a895e30f6c1d64aed837e06f44a14aa389be2a8a4f2c197033e06744f248af834a22ba574c8f308da23fa56ac3df075920964128b7c923f004c1ca840d123e101a568c279159206ac5574ac9802e03ec5de4ac7862a10c42034aab89ba2aaa561c1e1154f02440304aa588c605cc5be4697850a1a5c38c46d188361502342c6d102e21a1254fc4d11681285629482528803148c55142b98572100419049ed8496093c09f86cb0195212e206884b080d09ce0d582729147137423b47f993da1fe445149ed93da064c0c789fa93db27b40cc8a14953b11140a74a9b8ab60472549c1590c692a1e2a4855c8fa7109456443b387122be421483b90765009e01387d294f3072c10e479f871a1e7a4cdc35f0f31244e53c899b12252a1626d847c9503028c053840894f3043c48945c18a0e1702534c207036d292e1a782d8947b15a41ee84c0922b003c01f4913922a0424489499b821a266a518c1710db125ee0158b34923b12a43a7486f90de036c068897a90df28c4437486b90d6036c48e4a3181a622da435c89f01a621aa516c15d0c6927c613f811c8917059c0d7416182c2122c0c549ef87da03fa4f1c06b00e60dfa4ebc3dd15b5265e18484069307048c3b8491f827a03f23ddc91f0f762182180c097060105de015817b02ee25ce26e847492d315a422a4931805202fa496c35505660b6a41ec20110222aa23a9c83d0f2211ea1a5c34b068a11222cdc4250ea50d9e1a083668747166c1d1442f885e01a2491c56907c2130248fc0d701a224b248ec0d112e524663fd8718921b10642a048e584f609ba0afc15f08dd224e06780cd112522462f0880c90eb137442ec82508f51ab624b86ac9093) (ReplayFast.packedGroup 6 0x26e62348574936b10745a8466b883a19aa4d6c20315ee076a13ac275011126ae4268357134f0e3c425472f80d61cba4c7c529049609340c480c900ed26362918549071e145a4c5c52315121b3a448c8910c812626146828f00ed261e02d8afe92ff10f409e840c92fb260406888be92d70e440b241e9845222b412c81e891f7076c47d81de92c7171c1d5495d86121a423b3c34f0901184e54b8454886314a40ff82010c250c662188407158e20a418c8766927f1fa412943cb850a0f2a493c0a1049d2496294849b059e13c246cc28b00ed0426084839e911b0a04445c05d0239220e21180df109903ae2b680ea836b077c0ae88fa82cf059c0da43bb89b20eea435c5231541132e0d284ca90b721ac42d89b501aa258a42dc86b110518ae31582a68fbb1f7406a80d3111a222c192888e8fbb1f7406888d111ba0c9446c47dd939e1f744ea4821927e2084193832512492086526832b124d157e2af8821064a0cac42d493f9252295c1948a4e923f04144f847d3881e1f4a489c2811225039607281da82371fa408d491d8a2a120248bc13b02350a6e0a2829a844b031c112468d93c6114a308c4df0c210ffe3468a90823f0a0402e8849023e0c241ff491389be01740f0430d861a05a242cc27d055916ce53b8a6d07ea269a0a9c231017504061348100809300840df8153009216cc4c646c18d82032a2afc55f10b1153e1c4854e921f15b413f82ac921726bc500844513f924263ae843e920f148426e87cc90db0f8456d438d871a21bc06d80d310d6063443640e7910e259406a89c0813f027c073431b87da0c6a073c3ed01cd22ae26e84008fa30f0459e46e78502017426f81e28c670a0426e8aea82bf135c22c815e8917066445540a98c6602a409c87d084d7145c135848a86c71b9c1b186ea904f136c413490589660f7c5a184c08eb3141c1ef8a4282d301fc3ac8168920704842ad833c8e2b156408d471193b603344b044a78e2a129c25587108e2b247438a41bb8376245a480c27904d91eb618687ac8d43084c35048ff95120eaa3d8c96b13120a544be4397872e0e5400b403f859a00fc00b44f58f6213d447f890e82ef04d40bb48ff8656263a0bbc02b007601b457b8159092605da47ec02b02f5185630a807511e123ee017817a8e9310a43a448f981aa277a1acc359063923de09d8267112d0e0e0358073070523d6576801a91e71de40c548f181320e0a1b5c41d058e2c8c1b548ef8a12144c24d48ed80ba137c57f48c7872602ea452c1650a222df244cc51b153d22160a2880e903b12bc40e4299850a0a6242fc4d30e39215622f81ee85330a645b1852e9083062c10181fd03b120e626986ba906726144b7846d12fd203e49f885f033e24da3fdc93f112625aa0fac513041107c60fa81f114191fde1428ab68d1b135c34647eb862e247a3cfc4130f3d1ade1a286b68b6300442d847bf89b60cf2112c46b04490166235805883f70f6c0fd44ff89fe1efa3f2c56d08a11e0613d87808d9708b436547d584fa1f52372c525155916c600586e488e7107423944d189a216c2349c41116f119761158b6a8b8f00c456c4347868e0c94222807d0d26171a103c2070cb91f7e1ee856908991efe28285130a1610ca232c0b9016e11921c2c3d9070a2b8a3d3c05309be1f7a3c8c18b0f22118c23b405180a2026a3c4c4b10f7d1e1e1ef875c8efb276c29e89c48ef7061c0b547778ff6159237fc0cb014202b41d4468d883a1bfa063c4df0d19031606380c510651d36290880e8e9705145468b630e311cfe4e5898701a2231a385c4db062e0cea233c1710dad06de23381b68dc709ec07a8ac484130934127820901111a2e4dd897501a2229a2a7c51d0a9d185e28c8b5c8c27055c24d4609850a2be22f6c121023209ec3d245a385fe0df22cac3db017d040e07e8103027a101a2afc8cf064e233227ac7b11315126602281bd0ea9120630b82d288df15b43e7444f868e1e1a225c11d005a046a1d0c2c7074103fe05180fe80c300b403044338c2e0b5a1e6c42708950ebe21986e2873b0f3432f438d871a0e74443818f13710e760cc818d11090e364d68883032626aa1bfc02b00810dae163846e86d3117c257847886bf051434543558502046a1a9c013001e02ea19fc6c7016a195a187c4290e7d09d628385150499096e13f827701f909663f4824c8417137c1bf41f986b6058a0f7c4dd08f505261c6814883070e24163841d0739058e0a1843c82c309ec2a58ae482af144c282824a81d709fc15440b18116184a04ecaf305b5006e04e88ed00362cb2044c1630315006e04489090036242c30488f90162058404489090036242c30488f902ae01b457b80ea82c30224484801b1216182447c849701d5055e00d890b0c1223e41ae8089121220e403b820b01d7065447a401b8112242400d80eb08fe120447a820311ee055c479802b02b2005c15987a682af022448480eb090223d423f815700da2c6c0c5415781122424075847f090223d410188f710721e9c1aa8ba9033623e2075c0891212055c1a783551206240407588f902c20b3c1f888ff066e1e242f28ae905c21c2a0b0c157011224241a7890311e20d6c48384450e96113c17d88990eee23d2075c157041e01bc03a8089121206540cd88f511e603ac167830e82af0224484801b02ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3400880bb05d51b463c8815687d714ac478817e846719fc32f41b38ea6055a0bfc67f07020196339865e804f20b422f81ef00ca20b41f5802700a614ac22f85211036154c0b381b3025b0fa41d680b91621009e13f852908be148448780eb04660a1c145823902fe26344338027025a154c0b587790f4a112a1f5c06504fe14ac40d8557055a0194295882d10361c742ab83eb04fe0aa411c848b004e1b4238ec55304fe243c0758233050e0a2c3bc8a990a8a041420183e70fc90196416845f03de0192387c56d0e1d01960328665905a24cc33f83810cca1c7425246658cfe0e0437c84a58cee197a096c56d0a4215741ff84610259019633f80650cca2d42032c0bd0a4220b4499852b0ada20642a985e502ce0f9c0328455026212920d9c22b0ef5059e29481b302ce01d448e4819903220b2499c52904520a1c3b8892f015320fc0548a14923f1c7437c490d8cee185a47fc461000520b629584ff105913262648b89049123c626e881a90cf1b1448f44a5894a192c4a988670332251a473c67f0da6243435d48e38856185a46dc67f0d9a13f435d48d583de02dc43a46ef8dde1b1a468c6510cbd232e04a81e28e3b0d4c38e479b8d8e1e6c3664415882a1502443c13d00ed0616101818501c921de3f282ff10510f2e1e586fc90d3080c5e6482d897211e21ffc56d150d09b65d8829f04d90f561ea83fe8fbb0f0c5b945e38bc60cf227ac7dd09e905ae0b585168f771eec3e5416b82d62a22405c0730639019603284548e13072c07546a18d421c22111c02f0445057e163815e80bf1be402f47fb95162d423ddc7fb00751cee3dd8937110e033c4b246ed91ea2502375c80b04dd0f2e39d83cb0dd910ae375841d0dd904460a2811086970d2c215882c875f0ebc03b43d387920f4a175c2eb10ee21a244fc8cb139a035c4ac47fb86f611523e1cb1506751c8656181da8e2f15a41fb4415882a106c39044718a3611c236ec6dd0f85193646289c901a2261231bcb3703b1129e5238a2b031a28220d3c5490aa618dc0014137897604da0a8cba111e10496092812702a219340d34137894e04da178c3f511b50bae3fd80d701a224ca172c89f0e2e0bc417282eb119d227e38b889f05ce0b7c470489f91aa0bb4539489388be273a38bc71711260b8417188e6912723741748a7c90ef224c43b455f8072157a405c7e904911c5e53a8a6f05de2342245c48b1016227c0c989f88917284c24589ea891b123424041c7838e1c5a458c8e311ae1314458461b86a2114204cc0990c3519c626d8ae4861f10b418743b18ce20ec2412c0b90df1017e02f88248ceb106420984210ce9017e26d876915fe00bc47f8aa500be01bc049832115951fae11487eb0c89265e2a68911132e2cea4edc92d066926d64128aa502ea23fa4d5c79b023f02cc08f453f88b614fc40f485d8ab621721e2c3c50e19135626a8686934f195c20a86cc930f136c380495d828a194a3f7c1e116e2078a370c7d90da31f2c09040b7817202dc34d467d82e219f2347c6e1034a1a3a29fc16d0a7d19a626a86d08ccf06ac3f746638cd2199a329c6530cc51f4e4b582d6886307f421843c187821f4a489c08b122516c62b68454820304ec08044d7802616c21d0c4d707410f3620783cc873b105c1ce479183fa1e4224cc20f093102c609580b0922704ac54e453f922614fc4244653829a194a492c507123920de00789868ed70fcc001471d934e0c7403980c113551b163da80a313e11ae635c841d0d891c6e2ab855903b519c620889b48447073c1114669881e19a2335c6710e3619aa371c5490e9919ce371871d084219ca07bc2790026002c5578bbd035203dc03b46718e3619c23a3c031002d1c8e211895c8e27137c57246778e2619b420986768e27108420a87228e1f060422946ef906e1b32371c41f083a19b2364c2810e991af610187128bab00bc0188120896b134c39544ab8d460f2c35544a184521b8a1f2c56d15410e1e1c386bd0e6d0e1e20b86c887031dac24e838109420e1c1f286ef15e20f6c3d485570722175422a837b161d0e1e3b584a10702276c26e8553093a0e1c57887a90bca14543ca8924870f1dac25089db09ba136c22f85290a322dfc57986390e8e0e1c1c784ab0e1e12d438649978846265a4dac41d0e451286250876b13b6133c26d86c70d760ef44da49db93be1daa492c45f0a52148424d82cf12492026404847893ab27540c54827978a209c4e7c5050a26142c2888521041202840658071027e273a1c0c3810941275603a82da92c7004c0078af309ba2752389c18b03fa076a316c55b0aae0a9a250c4a10db50f9625584a10e250e063b5849d0a52117c1c08b1908f218b418383b70ed62c641f287b70aa6127422f84790a52148416782cd12c6126c4928515045a1d1a4b1cb190ed60f9424e82cd08be11e43db855b0aa6133c5a78187131600bc01881210ca22d42492c52916ae1e643608a1487cb1dac1c08b1908be14a4295849d08f20f94183862d805600ec0bb862d09351d1e290849d08ea154c4b143818ed6117c24e8973093a1dac1a7845f0a5214844ed8b4f13be154c1c0806d00d6025c49282f308f21b042958795075a1ce43a349df88be127423a49db893a2f2c1be49d5893a1a6c23a49cf88c6062c0ab49cb8276174a4e0c37f08f9) (ReplayFast.packedGroup 6 0x5c60b8868687ab1d0457e8af716ca09321e9c51502c909d63e1837c8383149c28f82750491006e00d88f5038225321e5c13302350f16360846901950ed61a987688763155c2ad82ac875f144428a89ec82bf146c20e815e8753224430543a787e60cea07bc98901ed0e865c88934870f130c19b4355960a2d7c125434d82ca231c1d6434b86ee2b8215ec2f909350aa616985e706b620a2150c28b0b8d0a7e57d8afe853b02842a2428b802a2aea136c1d50f2d04f609e868c84d70bfc0b2425d8cae107c363423389b21a1a106c59f0ba107d61f68abe83df1d6448241858aa2152421a845506ea0d34001837316a505fe116898e82df24ac135414b883a0e82096c319075d03162b68161050e1c243b84025804e14ac3b6812d02fe1aec297861f0c0a01fc40f80250c4e164c30e85eb151e0af4369841902de0f641a5860b08521f44274814b018a0ed20bfc12d0a5e187c2f986050ada1aec0bf825d0d620f6c3f9875d08461e7c366417f87aa1b1a096c0270dad018e10682a8804f018c42a802680cb0a04371402787920e0428c852d0c42236c0138063070214b4314859d00ca14a422f898d04521a1c351875f0d5502662a4838f0d9d01960318369004e14ac03183810cfe0f24296861d151e117c290825704660ec42a4806502ce11ec2ab838707ce28cc096809911c504b6096868e80cb15241e48529045227b40328187094104b620e86a680cb19fc03240c997121142031c063025a235403183810a3214bc31286210aee032433f8617071e14bc30e8a8f0c3e183c4cb86da81e308a449f826e819319fc13684fd09061d12031c3c9025a009c290852b01e207d426e828103de144c2828463030a095c0bf81570e8203240314185830a1af20fac0f1004e0e041e5867f0cbe107435d40f1825a009c1c0852b03ea07bc12b889301e107d611481f509ae0ff2136c4830e5503c613d8355024203c402b869a83eb19fc1d8865e8367186c22a412d825a0e0428c81f5076e09b4297861f05161d7430b867503650a2e1db80270a56133c23d85110752095c4e7426d83ea0edc096838104da1d74486426d899e09b439a87a884db134c1e241f5825a0e04296861f03ea09b4013852b099e19fc23d8257112621d2136c651150507d61c0812d03ea0f6c3d4875d0a2207bc33f84a483eb07d409683810a5a187c307861d151e09b45a886770e562cec391891084db07d425a845d09ca127c38641f58a560e0429686250aee07d45a88421090619ea0fac4cf103506ce20a866282ff095c0d9412d870214bc30f86250aee04b442f8a83090619aa096c3bd02fd02663d7881480c72c145bb81da80c301d41d34027804e0da4030806311aa009c0318381025a0a2414581f5177e02620fac56d07b6184a096c02700c601840968ba1173e02dc23c81f5177e009c031812d174201845cf80b708f207d41c080998a5a026430f41f587b6242443b412d80c6018413f85f1016f144405b83aa81331464473406380c2018c0968a8b00c2018c04c812d89ba14841f280ed8a1607ba04cc381070e04b2031c06301320a2c1448283004e0e0454b88290846208a031c1f500c2009c1c0852b00c62e7c5d0852b01da0f4c296861f0c1e08cc215867f0d721a1c22e8a350f4103b64c180ed06f620a20fac06101d60262031c73900c5026633f83870ff5018e33f847680c3009c1b48061050e0a242908063053e0a7404c84dd03de11f43a985110a16144c2828b3704d9026604c838107d1018e030828701320e041f484dd04fa018c0ed41b38a22142c0fa4061804e11841b48541076e202420280610c5a06ca030c405004e11842a083b706d202641c082a10abe0fa426e81ef0432144423183a900c21f521f4c3e91529157e114892f10d2157a202c381080a2a520d9c1b308f515061c0802706d20264296861f080a1944332823309ba150423e4665870214b430f840505420a8c33281ef0a161d32332c381013219441194405804e0da436882770cca1012368c461013214841f484dd04fa078c0ed81ef0a22142c2828b3700da018443a43e98a3219441f4466586d208a413b892f10d21fa412985050be31f1423d455f8eba2b9c15d82528a8313740d981ee88c30264545817e880b08a43b882030dd50fa633f854081330f242b6802702fe0f6c04c82890516184a04cc02702fe1ea428881ef07b61d742b6809917422e7c21f87f28133009c0bf87a90a2211ec2ad809884db1d04005872082ff0e04339812d9072197a04cc56d0551018e0f784631609009e1e4852b11e214ac0bf809904da009c39983e90122018c006812c87d32e7c02989f1020a0044005801307d217c204cc02702fe15b413f85211606026426e87cd0dc611841f5c003053e01ea04cc02717420264414840503020faa202c17f004e0264414826d0ada2c0c13f8521104a2a1c3b989f1080a1ac42af86ba81db24bc076862f087d09b629588f10cfe0e041368477870e197a136c0270a5602642b683e708a905fe136845f03de19940bf43eb96da10fa136c52b11e219fc1c088d107d609b438e80270a562e8404c84b90ada114c23b828b123e10fa23bc2a70ab61b4423b471d845209dc1438771107e1baa136c3eb0cfe009c1c08b0304da247c486426d870214ac25c8027054208a4497826d0fd2)) (q (ReplayFast.packedGroup 6 0x20c28a85090a26001c48d8019048608a41158a171432028440088030fd2267c08582b114360acc49683f30b8e0af44f38a6900922832003c035011a035c4a4868b0106013409c899f027e285c038802d144204ac0508229045602ec0838007141a07c4216825f01d216842174007835e07240e68590800b001428489bb000e246c04788a7008e041c06b8949005a127a003c007144226ec04b8a1d088a0d0c2158079003e0d942ec85d70bb6160c2b880231226012c01080190162279c4538037141e08440274023804625244dd807d00d6041c085809a8047025c50e8007144226ec2228343085601e4087802280fb001c00285150812011c083800500d602bc11480fc808f26ec023891b012e28740038a21068610ac03c84450047286419585f90045013634580ab0195011e04b8a1d000e28841a1800500f2024450789bb008e090c50b829503d6244c27e85a8808f023c3454007865e011c4dd800500d6023c48d80070216043c4cf8949112e00a40a940079432025c50e808f1236011c00289bb00fa008c2c08007009a090c47b818112ea027c4cf404d800a14242644047943200144dd807d0856025c50e8079020e011c1978095011e283c48d8a9b0656008c57085850b1215c42b986b7144a266c50b803d052a053c37b844705f6287a023c32f020e28644dd842b012e287403c8095011e283c48d832b004601342c385890af215cc35b8a251336285c14a804680fb04a40938a17048625d2026c0050a26142428a806d100206e40de816f141900164dd8005114e013406d8a1e800b013450f80050856025c50e807900d6023c48d89bb088e28641958101020e043c0858949133e105407f8a1b07da0d04106807c8203023c48d8097143a2864195804d143e26ec223842b00f2008c2c4857306d9026e07f899e811b26ec1f788a6809b0014037880110060134046891b011e02441fd408d80de28642158097143a01e4195809b141e0254453808d0b9228945548a19012e28741958005085601e4400880309220ae450d834106ca1104397408d937617642c1808d0555026e04b80450856083c35882fb0135013617c848d0c0500160028097143a288422289ba803f025c2278a1c800b2884230800514360acc00f891b011e024450781ed03ce2894506835900aa081c2c8401f9442025c50e8343003e16242b98503141e0254197401f944211840028a1b056604044538095141e26ec0f681e7144a28341ac8323157a013400f89e712922a040ad8746820326ec04680d71291023601a806b09c5001604b8a1d068601ac04685d9000a160c0808a0f0122025448d89bb064e007c19c44e382661a2a080c097143a07ac0f38a17141a138c48d8a1900fa008c1f683f5020e04044cf44e3811e229c4dd80d70d1618044a4408d8856025c50e807906ca0c9c48d8091011a283a230c097143a28841a184611236023c0488a0f0a06025c50e834300f2175c2e584e30d15140e2158097011a2872230c461137513f62e584e38fd2267a230c097143a28841a180b10856025c50e80790bae0d94227c32b143110ae04b8a1d0856287c16f8a188857025c50e842b14460b8450c442b85ba13f45128097143a0d1416e807900de01ac1f98a1914360b4c17183250026229c04a808f019626ec507891b12ea10ac0f681270f6510ae0268ac113cd1056083810b133e028c4154097812e0cbe45389bb00d60cba1f7c68b01ae2e3c4a4432f8d16035c19743398d160cbe09989488557007c4a442158702208a033c5250981000e28584dd08ea15240018415039a0852001c50b0f8e155414f84dd0006019c0f040038a92000c10acabd0c61000e26e80030a92138a001c32f07de000c10a82ab1086131419c429f853e2124140876f1116028c1598172853f23543b782811116017426e829f085603d423044158a1a140c285850f08290fa61e183e8882b148423d85530a2d09b642985d504da10540bd426d84da05e21cfc7e100850ca65148a450326237208fc38b082214c430f85e10be6047c1cf42b185620ca422786af0095183634f8b0c87fb146c1fe401b80361bb2305c00d0c1918261f684348bf72bec09045f194621a222f5c525174511e6292847889a72464304447788ee1c120bac4d3122105ce0ba8173002d0d9e293825685970c941b382b10595174629384388b3f048408e80a312611676342814d0b3719f435445778ca6051c4ae8702824715642ab821d16d2048c0f04561895a228a2afc54b0cba061c333454188ca0eaa28ec8bd11860fd443d45058702185a196c3b90852105c1c4860b0ac2190432385e10b260cb43c944fd89121e32274c0bd12710e361c6848a89b3074410e44d780ea2042098c13112d1130e10d88cb008512d6021809708a9129616c82d700de2452250c5270e2d127e1a980bb0c8a249a24ac89b08da22ea241c22d15a50ebe28383ae88fb0e044224479895a10ea23bc2130d3911a63f48a9a884310ac21087a888c70f7c56d446189ba1fba22ec7a3002e05d4542442b89ba118c0b9847a884314445558a88872b149c2b4843a862f24b4525833484df0c5c1ca425984520964137441f8bda0eaa20ac7430a89101628e86c687fb14743614395872a1c0424a8406874314a41d043e996f617ec2cd431386261b4a1f3c2130d0d) (q (ReplayFast.packedGroup 6 0x11d41b4852912e617a400e855b09b208a42dd85530aae11e41c08521049e061c0bb8069006200fa034c6a1019d00762578087092e0b3c00e82fb07f610c4278401d895e131c00e8087169e192452d806914c22954192872c80d3125c257845f05ee25cc1fd8b9f00d1021e29484af08be126c5a78649095e117c4b9883f10a100762578b4f059e0b340e28a6107920b742358a6505f62954462831d003a021c1658a5a838b0bcc1e48a6481cf21bc07341c380de211c0d341bf89ba000c47f41318a7a04c2033c067116d06f613d8aea836b1d5424c81bf13e505f60be878482df05bc47e41af843609f4581837f0762078a0d6c351110d06ae2b689f1027a219a0d2c28304b1068607f80d301b621e207cc0f915e5060e11a8bce819f253c4bb80cf1165060614488d882eb06d40ed417389be20da0b7cb8503c505b600b822f04e505563ff83b082a72d240bd414f9386272423689ae829305c434e4147831e2812095cb61055904a617286b0823f0bf441d4117817a086c2cf411580da2e2a089c21b16aa1e9408e41118f960eb2087c8530f09042e55e8084821327dc5088191094d04060ee829a81ff225447c896c81f7149432140f9915613743c2847a81d3053426940e3808a0eaa055c501015503264b1828a818b117c2b0400980121b7a05bcbcb104d02c605080c8815f00a43dd40ab8a1a249204dc23510d1026631782870ee203140758bb1035a1864387821e812f0b043584093895a1792046c2eb0476227a041c9570a7a257a033c8b30a7a22e202cc4ad00cd0116283851507260f5201bc11d0896024c01b40398fb2167a004c0390d8e0114366841100121354282400980120e04297861d151e01145c386cc80130e04297861f0bc2002426e80390d8e01143668411146a1edc35883d10dde0b0435d829f00b212f45a8405980b21a8c02286cd00721b1c32b80e30c7617d43108a8c80b30e0401c86c7008a1b34208822900b209e40a4852e80b30e0401c86c7008a1b3420884d50c2d01160228839070200e436386bb083a185a022c0390d8e0ef41c0800909b614842958519008a016432b808308de1b4c296861f0cd21a1c29084db08de24bc3b8828701f603e40d4808d04de2b42046c4db001e016c3e3845d0bc6117c25c408380720024022805904ba0e04290852b0cbe1354063856f010603e414787ec810709e41148083120206ac0d48379130e2b2402d87be810708a41c085490a420a0c146863d15ea0de4211845f0ef2261c59087c7072e05cc2af4059853e08a4341404580b21b4c01c83810a5a011432b825d0c4e164c0a38ab280b300e435183810a5a187c022865704ba2d4426a85e10b72002426d85490a421b1c3e686ab09560a6414284bf02120992022c6a300120a7c34381a500fa0e04296861f0c1e16e42d684db0a92148401c86c7073a1b4c1f286ab00b20c240224059899a13e41304045853e1a1c26d833b008a084c0e1400980721b1c28c86d7077a0e24298861f0c3a18142f0860f03061aec1c0808d07da025c3ce808308b6207c29f82c9057e13ec343805902aa1a8c0d284cb044e0024266409780721b1c1de85310c3e17843dc8656811b1b5c01c86c7077a14c430f85e103061aec366879b08222014343811f067d017e14286a2807300e435d805f0da6106441c850481070e043c5405f879200e402f86cd0106009c046809716960e3c2a4852308be1de404c86f904520d4c35182850d5615b43648af2812f14c430e8a8f0c3e183c01c805f0d9a1aec36d8097178e1a4204bc30902e9023623e8a350072017c3668083004e085421186911696148c22f82b30131020e36b838101061aac296861f0c0a16e402f86cd071e00e435d808d08ae13e422c86db0a52263411486a30fee220c131408d85861ea4358408387021b5c01c8729004a05b42bf405f80721aec209883916a100e602f80390f3a020a02fc0390f3a023201cc05f00fa00e202fc0970792017a04bc09b0702136c2918549011a13543e6809680bf0e0402f85a70a59017e4d386cd0136017c05984db0cae148c1da8aff008a0454089814501c61aac23786a28137195c36983d9070214b431385930fb9025e355854d0cae14bc30f85a509aa26d421080b306621d2c088835f0d46037c14187ec811b0234369809b07b6025c5a889a7071e2b1c04fc3b505a5026e04b8b510eba269a04bc097134e141204bc3b70eb9023632b841b0b9d020e1c0852f0c3e183c30280390dae207c29f817080730e0429786250b5e0a7c05b8b7d02da020c0fd86b115e600e40d083e705521aaa041c0b716fa05b414f86870a460e04297861d151e187c30785ad0da6014c3518617034a103c0e286cd008a15241c78b4b0e16265c36786da80fb1e7414f84d4805b00b40518117017501e61d1836b033a11ca027c38b135501361bf84c280971b5c0b88179043a1aac1f3825713e501264b7889b01a226ba023c55b0aae18ac1d840378666082c3ab402392fe10d2010c3ed0641007e17386b0800b00144dd401980721ac2003c2ef0d61001600388a70032252406c8a1f05f600140214019800e229c0028b0e800f00d406b80db0d16252450f80a1011a288400380cb0fd20e84039899f125a0b6450c8a1b05e60fd41a38a1c800f00d406d8a1f011a288406b89490d16) (ReplayFast.packedGroup 6 0x126a10bc217024901e622d82c700f104364d48a7f07ea29ea081c929134604344ab40c18146040c40580c0845f235c1fa88de844b27644e983f5133908660908027016e1d6a10bc6d5015d085604c8164841b09ec55c82710286181a0d0c1a114ad081607a812a83e7028c4f7409180f60ab402a809103a6011a0f2c50d0a2a08ea0e1c8eb05e222020dfc981019a27120d0ca5f07ea268a07fc1a101fe265406888e8835b0b8c35841ab89461ac20c2c4a90d61060617086b082df0ba4358413d85da1ac209bc3ed087d04b61f68398820b0fb4082412b88161b32092c40d0d9903d607a86cc82431524366407d80fa20e2079c3b901e5023e04781c2809f104402740f3882e0ea2077c4db062d03b610d80430f9601ac20f405b80b6054a075c269040902be20486cc815303cc3664099871e1b32040c54b0452012a02bc057024101963ec83f102dd00c6037854b0061018e37c86cc80bb150402540518a1a08ba013c4070d99009642686cc800715b401284dd120e0a7c03281e5004e06ac00187d903e6049402881cf121e0a94149828900b9014601280ed120d009e2b6802500ca0a7c48384dd10da014440e80270dba06fa028c0250842241c123821b039e018a012c56d0102009410d86c50f6a02bc0148594804b00940758099010202a404c835b004a01440c080ea81530d441bd81808133020401280eb10520dec1b9818080c7243c075856d04fe07cc09282a50526018c02ec99b106220a2012c08100ba009404c80a905e620a2054c549063e0faa04cc1850fc9009610b821904fe02a40e9811d004a16c40d687e4804b020410c821704fe02a40e9811d01321b3406f81d110da01741db83db004a1d3c39e87ad0e590266077812d152e100c414408184fe1b84040809904aa09fc37080810ada04f4095813700d212ec3fc413d810209fc37081d3026e083204cc90f00f6074c054408184fe01742b6811d027a098c2b6827f01021b1408e8aef0f6a02643eb87a5063205543ff80eb047a0a24112821484c71ed457d82a884c31fd436640e584f22d34072425f94a629341fa89a0836301b400681b0806f156c01b425790fa0fd4466424785021e5a122c6cd0a9205ca0dec1bd137105d60de8174848706f4136423b837a1d9a117c1bd075d08ae0de8482844f06f41e24089837a0222112c1bd0541059e0de816682d706f40b54223837a1f6a10fc1bd086508560de8636842306f455a420d837a0f92105c1bd0d8108260de8224840f06f41234201837a2cda0fdc1bd0f4d07c60de820883db06f424041e5837a11ba0eac1bd03c905fe0de8a2c82e706f4551415d837a201a089c1bd0d9502060de8080821706f42ba40fd837a163a07bc1bd0d6902de0de865c815306f43e6409d837a1f3a042c1bd0efd01a60de81d480b706f40ae4055837a1572025c1bd0a2d011628d83ba807f016c02a8069007e1e1c025403f80d2016c01f805506ee011402583b515aa0f7c580808501f6155c57f4085808a00fc1da836f05b5011602a808503de095c022408580b600fc1ba805506ee012c56a83df086a02e401d81790d9a021404e885b0fd202a418788a101b6282a054c9b713320fd44d8409d8d0a167421383c313b9021602d803f00aa012c1ef8b1680ab016c01f837506c2118c034805502ca0eb43ae808500a609fc08986cd02f210d404e85f10e62228450580db136d02761c083c10da502163668179010a0e0404e868509da109c1c2409d886a0c3c1e48a0a810b10d40bc85f10e62282c1e186d280d300fc03488a505fe2a12034c03f06de2d3c02d809c808b2d3c01f80b705fe059402288a480b700fc179875d00b625ac476405b82e60d3202ac2f3007f01a426f89db007e042c034403f837a14a45a7806909be0cf402a805b010a205c2a4875d0df20e3c3c38701062a1fac1ed865d002e028407b88530152095c01f817e815309f40c08713049a094c1518b5f0e3501a60de80fd0a921d7437c838f0f0e07ec1db81ed169e0b3432e804b00d218342e6838f0df207c41c0865f0da6106c27680a883e3212c18481f080d308a403441f18db21a9432c86f083db03f40fd838f125a1a440f5c35b004503f607e800883cf05e43fc40fd95aa1f241c880fd0052086c01d8b13066d03f63e4839108c608740f785cd07be07ec366830709620b6c039812f01ce03f428d847681fb05e442d86850b3a103c1e18782807f0e3c56f803f109a2a0407e412f826604bc06541dd869e027a0bdc3a7069e2eca02ec1bd0ada09f426f80c71546017444683ff106e1d0c0bd87ee83b7149c21d403f82c604ec2044039807200fa0ebc3d70d6100e62ad8038839b0b1435840c7837a031a0e4c2df0d6107161ae81d6837b147c00441bb8a9606f20dac3c70da5069e3ec87fd0241000e001856d00ca1b240758223037d033e3aa81b503762482031c20100c502a62bf8654810f12cc49140698a5224bc14387710c5e02a2001c003120d00fe1bf847a80631afc0d3401d86d2117c257897300621d4423a855708f200741c08b4f007e05dc324849700d218b412287950ee901a635084d9145e28dc2628a3e807f12bc22f84750aa625cc1b485210a52126c167879909e21704218897b07f500c622f84af08ea156c4b98529069200c4122849b059e1e62018c45f095e)))) (q (q (ReplayFast.packedGroup 6 0x240f7879682df02d44f48197141105ae001821d02ab05540008a1100d2065c523400182aa00ec000823f12f203444df4001801200ec0158035000201a40b78527047e0c1c249810b001200ac1ef8785006a05ac0ce897101a226ca0b7c00903fa062c5c980e787be0c1a06ac7b713a901a60048155007614f4258806901ce08fc06a800309ae07f40c5801505b5035652280d512f1039e004803b0a7a05ba06dc1d300a901a60aa802b031e002425980db007614f4034818481b7000c10e817913ed01a6004803b096614e429e8001006a036c03485c50802074423480e6831b100434a4185821e036e50380db136505560c9802b02aa061400481ef15260f7c0b7418582aa06644f4800900760f7c01a823f10b505be51480db137905560aa81850012000401d819f033228244f485330962062c11a816e830b2e4c01541558056083c0cf80090076000401a8155060e28ac29a8a930f2a02f426e823505021edc4d6816f80ea03f20aac0090966043a09ac00307ce166a041c0030aed00ae01c800915aa00240aa89610106256c00f8865008200240b7895102aa2584041895b003e219409a894b005606344a2416f8012000c4ad815512c2020c00f886512ce003c26b82d282ab05544a8895b02de2c0c4324155833625144ad816f06fe2192092c009093a248c0c240398d8e00e41e78441062610a422485ff0b6a0f3c59541098452239406f869301e9041e4de888f032626fa05ac0b5145606740cd88a902072d9c08440b58322063c0c688e116ce291a01cc6d3001200e41f0803d92d2002201cc6c70012000c0ff8103007a00640c280b50dae117c01c82af0c6608741f388b4816b02f432b80b5028a24ea081c0c303fe041c0618657024a006408141258012000c2b4803b0f962c0c02084b50dc2010c005853d04f601ac35f80cb0e221ec2081c009020600ea083c009020e02d405e808312c1040e470853d11b902be057812506ae058a008c009000608b400885270316093c330858a81b30024140854507be0852032c06502f100ee01d89c481af030c0eb87368077036401d88bf01ae25f44ab80a117120fcc3f48133034201cc0128afb05a503660048003007622fc4e280db01ae25f452e895707be02843c2813313fa2da40cc8a388077271401d8a5d01a603644c0825112ad00ee004825704b2086c1ef8103037e255c014893115f602f401d80a3153601bc1a5872f02aa02a2081c00304b2086c4e282510fd20464081865284b3002412a83e104af1f2c020804312ae002c03580cb037d095625080088433053444742178006006404e88c483d70fcc0f5807680c71f2c03141ff80061aaa060c00300be1aaa00bc003067e0302001c00904aa000c00b833f00122b6c10b8003002e02f40ff84a50431085e00487890006005c05e833f042d086600c88628007002410c801715b6095c00183e284af002410c801704fe15ac1568ba1054e2c242fd82d28433002456d81ff85f21ef2024c179009207fc34c4217803220ec43141af807a06142f286d682d700243be897d0a7a2384068899282ab0c6c0d040e3830a1b5a01ec1ab0db5005e0048adb07be055400b80e30aaa00f400480e302aa2b6c00b8ac107be1f2c42e40e380122b6c0aa80170fe214f42b582ac802f002410b806302aa005c56d853d02d60f7c4eb860901c60fcc16c82d700e6004c4f781ae81c7002456d81550a7a085c00b80e300122b6c0aa853d07be01ec4eb8217002e15ac25b837d10ba19c210bc00915b605541ef801702d60d4c16b41ff884e1a120e5cbb506f9070e504889d02de28120b5c00902d61ef2086c1fb06f9001e08681a5000e070c0b7822f10fd070e53583f51349001e003818104ad06960d280070302234a0d2c8df02de29c2086c1c30b6606b4086416b80122b6c1ef827f0ad614f40b5801705b20ab45d088ab096d05ae004827f15b60f7c370807a82ab1ef4004415181ea2392060c57709d10276369809d01821b1c51a832c8183027418986d300121274292843b0ab2131c1db86ab029a03a43b281a50d45027600486d3093a030405c8525098e10ec1ef85570ab206140a887490e0a03a404e86f282a315ec00440c1801212740d583df0ba102e60048707085203a437a852703b6156404ec25905061ddc56b4097801207bc1be40918f9604a2047c133102501de04c8026808f01c456e4033812e203200bcadb0a7a275c2588017011e168c3088151076205ea00bc155096212b4047803d15b614f42b58525090a0fcc023827d0e26216415381ff00660e9408580910422005c1a988f70bee085a00bc27d01720474133813b00ee04141ad82d10432005a019c56b15b614f429284b1011e12b401e8155091e1214023827d10b20eac3b080910a2a07440e5803302d5011e023886b013a027c039820b0ee902761f98335074a0d4c04e85f70182085e0d7821682ab12c4256808f007a2b6c29e856b00d601bc1f9809f04fe21ac0aa8091066e13820d7c1a1019f097c0d6851c807b2b6c29e89d70ad60c4410d81af0f96010c3f8837f00820ec401e806b00de0ab4006800b10d609dc12d83ab159e1a0404c80cf0c9e13b421b890a811f12c4132807b0622023c02142658a1a14f40b2426391f6056438d424787e60cd40bdc17b06f908f6289850906ba) (q (ReplayFast.packedGroup 6 0x1540aa817909d6009c1ad80a30d0a2b345014027925a0674081815504aa0194036803505b60ad4053802680db0674073855104aa011c03640a78b9a10b41fe8313012b28d459c4065814e01cc0ce81030096055403280e70aa2025405a80610452089c12740b5833a039c05382a100ea040c02581550ab215442ab8095115a17041008174814f0674081804b016a0bd405340b58096067417e8102814f029c0258065012a029416d40a7833a040c025815500ca039c2ac85510aae025414f892d05b603f419a8015001e0a2c11487ef050e2a9c1e582488097095402540a587f616440aa828a8147111c22189c6812b028c04a829f05422eba04ac0a5033a039c2ac85570206095404a8262814b06740818255040605ac02540a3833a039c08185570ab2028c2478202814707840ef81fd0fc5028623884590db502760de804a812b0554025406985ea01a2048c4e50e5502160898b8c80db058c042843c80cb05ac10a404b80960154032837d0fb20fcc41081d70e4d019602587d907e60e1a025c0651496012c01d40658336039c2ab804b0121015602a806d00c902460bd803a80cb066c07385590aae08540b5829b00ca123c392406594761f6403289ff03c604d2036c055042a05ac0cd80e705420a6401d804b012a0fc43ec812280ab01b45318055146a299a042c141038101b6275806d14ca108c496819d01ce155c04882db010a005438f86e88123294452c834f00760cd419284290e4d021616c82db02aa0bf4145866e80db1274034c19d0205015602384f28097012c0e4813d1175012e52881ad118100f603989ee807319e41b8866c805706f4228401f839e0a940e84001800200ac01e804b00da00e402a803b054a1f2c157816501220fcc0538099015601cc00f89ef0106089200fc03b054a073c3e5848f02ca02ac03a80730dfe204c0c882a102c20ca4034810701a6007a025c03b000200f401587cb055e0a94036810f074a012c02a80b70a26029404e8b59047a027c04280b50385021607c815280970fcc04281ed009617dc039807708ca07cc003403d800200e41f1803c813b08d40ea403d805600043e58039007901b6000802b00da00ec0158001021e180c16b875b0f96004c00782b7056a02fc16c825b00ee01cc0828006807302740628038813b0004015809d0fa606f457d82d5089902763e582af0336027413f80918122059204ec1bd089a2bec2fb4069919e289c034819305462902048c35b0a2a07b2036c7d315f60b5a00fc873003e2642034c8cf028e289a02ac001005600ec0df80c9012100f600c80d711b900c62ac8116800300040158039006200fc02a8873007a223a02ac2af0076028411b81330fd22e24152807310fe00941178223063500f60cc80d311b900d64b582da806300e40cc802b000200d401d8b0f16ce086c152806f00620f4c01e86350b8a05e40ad828103be155c11080fc807b015401d802b054a00e4128819907a6094c587821b007a00a45b3806d04d209ec034406d83320d32034c11d01d6076402940558056000401a803b152601545878b670052086c036806f006201a405e8931054a0ff457d8b93021608e40c58781036e097c0ec83130b9a1b4c2a1858d0e5e00ac05380a3015220d4112814d0bde065a034c03b00560154587821b006201bc0ce823501fa00ac0cc8029030e2c4202ac02b000201540cc88dd007608fc43980d3111d015601a8069013a097c549889d030e02f40b986ad007605ac18380c900a905ce342821904ed0156157828102e601543248271116102760fe8b930315000e001809c8173000c05c41db80060832018c0030061039600180e48013076c0044087810e00220ddc1bb0011019e033800880c3000c03042a78006272a075c00301d504c6098800880b3016400440fb81f60022049c0930011048e0018122854b000c1b340e180060382151c00309b10a8600184d6853f000c5b4429b8bd6002214cc0030c290a4e1ca8008852311e400441c1838200220f7c1ef00110a263198008850f000c5bb427f8fbe002213ec003109d09de001859a84e7000c41e4271800629e2137ca3d001109b6491800884d3000c35f42658c7e002212fc65b0011096e5a2800884b31b9400442578006174a110c4e7001108760018ade842b131c00441d387c200220e8c5470011073e2608008837f14e400441bd8ad200220d0c5350011067e2998008833b149c004419b8a4a00220ccc3df0011065e00186fc832b000c37d419180060a420c7c0030441061600186a882df12b4004416b896200220acc003043905562598008821f14f4004410388720022073c3f70011035629b8008819314ec00440c587ba0022034c009006a00ec549889d055e22d40cd88e10a6612c409a81bd001212c410183f903b100d600484b303de00d403481590f2a05dc26e88e101920352034c003001201a4470889d033622d40fe821d01c21e8c062884080d3000c587821b00622c3c03689311726029c05288f2806b00242598035016a27a4504889d032a040a01ac009000607bc2598035043a18e449880e6806b002401a828103de12cc034811701cf23844548195116901a65b380e6806b043c0044001801200ac01a8069000205540b5816f01ce1714087c1ef0179039e00481cf05020614073810e830b) (ReplayFast.packedGroup 6 0xfcc0f6803d00c5004600680990002141c1378609002e073c1d28199001e09ec086811b085a0122006c00d002e000428381cf03322cfa006c0170002141c0e781990fb20e942f6809f002e000428381cf033201bc0214001803a0eb400e81650722000400b822103de0bf416d8073054204bc006863513aa0e32006c60b001a00740b28391002e000411082db00e604bc17a81c5007e02640fa82fd0726003c008802d01fe13d4048401184f601bc0b687c0800300741d68001001e152c00e87d3045208441c9802503da01cc06582a1002e016424780110b8a0e32000c00f0452152c012823b0036005c01181fb016606d40004023803a0eb2008c01d0221003e0088017033a003c0cc81cf0442006c0d9802b009609ac1d68099016204dc03884ef146a03fa008c00f03320594008800f007e005c11081ef0a1a026401186d3081e109435186d300a2146c04a405181d20612011c017099e0632008c00f03320eb43058353001e066400b822102ca0b6c4ea807300c2023a007c00f033a004413786d2802300740b2819d03ca0042009c09903d5004600d86d3001f1104007801d0046182400881dd085a020c4ec89e103022742008c3f300a21104011834f0bce004c00883830209014600780ed0882008c304801d07e6018c3f4842d034a1aca011c02307e601da011c44101320d6c1f98022801f075c0888017033a073c185800f00ea01bc03980610fa601640c7848f090a122c105881300b5003e088830b033a07b416980ab045a003c3f387688097066400b83030576073a024c1a505d5006e00b80c508a9005e00b803f0aae06f4123401783fe006c0de86d30dae1aec0a683c30a36106400b401b806206f42ab801b03de270404b8128808f0f9c0ff40038262000a020c183000500ee04680028073026c0014037847e000a018c1bf0005009e0d08002804b067c001401d821e000a00dc0c90005005e36987290f050056001827b0305004601b81ca801705343694005800602f415281b9067e07fc0028159042600240bc8035128500260dc8087003221843ec804100860dfc0d8801a800b07fc19f80bd042606e40ac8083126d000e0018293023e009c00181d30526001425b807b033a123c242848900a2020400482590516164414f8287010900260ce8051010201cc0308084800b01ec001802703a606f40ce8291000a0b6410f80730452082c00a4005837a0a4401381d309fd000e013800303320012001c003001600640418888800b005c001c005001601ec0088003006200941c1801d0072121c004855907950096013803b008e04e40a083e3004a0fcc067404780f600742498039833a082a00ec19d003900c6001800500160044124848f042d000e008816b00621fa400580030c9900c6008816b0012009c0cc80050ab206742a280a3045a093200ec157041500160088027000a05ac004855900620f2c01c8b27030e0a342ab8199003a011c075805311f603940708796808f0044013800502d600242ac8031079600e45938199001601ec2a28a99008d00e60c88257031223bc49a4031802200140b580090ab2009c0cc801d00160674038813f028604ec48b828f0a8a04745c9822d10a602a407083550e360122002c0050062155c0bd4005801601ec0088005001215640fc8039008e012c49a8b2711de0a9c032404b827e0f2a023c24103a900e600280090ab2002c03d8011033a009c288851500a20ad40c383e303da0e944c5806100ae014a002c011000a123c0284005800a009c1d583e2800b0044005848f00a205bc242848f00f606740bf8207000a1642018c37d022a0e0c0fd81908017004400580310fb2009c18087cb12060152018c027033205ac01c80088017009c036802700160f8a017c0610bb9005603a8061038100460ce802700d611ac034819900220054145885307aa1e1428a850f02ba1dd200ac01100d2009c0cc806b05f20024419814f01a2033400a80390062012a00ac495118900463f4809d033a01a4013819900d611ac0518009060a01ec02380cb027e0a7c00880510b2200bc0bf81188023011c0658071002201a401381990fd202740518009060a01ec17f819d00d62bdc044818b002a04b406c86d302e2242a017c19d014a1644125802f0c89011e3f4809d00d2009c0cc80a3033a0024182806b08d601ec056822a80230274304804717122e3c13080108147156414e8714813b01a4013806d8332005a035c6d30852009c03683e30dae067403580ef012e00ec1b8819501d20d8c045c229043d01b636986d7004e06640aa83130172009c0cc806d032e1394196406d833a009c1db80e9029a1d9414181e90d4501ae2a5882f043a1daa034c02707c606740348609008e048404c80890992087405782670fd207c2034c02707c601a4216875b00ed01a600c883b118501961f98063800e04aa010c8e502a2037c1f4400582b20a040dc807b00760064010821710e22224093808b1176123c24480050e7e0d140fb85ab0b02188c06d885680ab0df40da803a8073086c01887628043009c2ac80d50dc2085a005c02703321f643e5804300820c04031806b00de002c007803b13de1a0401c8021066d012e0418938804f012c0348026806b119c0a44027804e066c10a816b013a039a013c04b007601940ce82550206))) (q (ReplayFast.packedGroup 5 0x1b4c141814d001e017c003400f84520082006c001000e0a0c004819d001a0cfc0ff8285024a1a8c36b854b04f603c41448040801b0674136883b000206740038283001202cc19f81ff050a1a8c13d80f1006e0baa003c0010012001c18986d30d8e0f3c1d980cd0ec9001e0078001037a00240ce826d02b2003400286870d8e07fc14b83e7003216fc2de8b950bc22a3c27280110aca1b6c35d8423085a001c09084530d46059c18888ae800b0004002864a801f00043638001001202cc00785630aca0cfc51a842d05021eac12f8121034e00ec14480e2801f0efc00486410bc2003c0ce826d0d76004620e8032801f000432081bd067e17cc2f0804f0489003600083b701ae06f40e740098002002436381ff001a1a8c0078019018600440a2814d0cae1b4c0de807d0a9e107420882450d7500462cb8718801f07fc0ce826d01d21b4a006c001033a1b1c006800f04da1664369400f800200340ff86c70032030c00780dd0afa170a007c001001209e42a581ff0d8e05140a686570da606f406382890d761b5c1218389035e052a006c00904f2067414180f100020a0c0078229001224043f6827903fe00dc01c800d038e1e3c39d8295101d0036000800f04520024480819d0d8e215436b879d0022083c1388013001a06ec3694013800207fc202865704ba0402008c00103fe002400880bd110a195a008c0010fda1b1c07a86e7001a0e2c35d86d3024a052a007c0010452002448081a904f206740ff86c7043609f4078803902ee21540f186d70b3e155c26f86570ce6073c35d8145076e01e2004c047000200240ac800f12aa05f401a89fa801f0024007800106261a1c0ff86d7008a1b4a007c009033a049436b40098002002436986c703fe05342fe40098002003c0ce82290d0e0024002828316dd003e0ff86a3050a002600081ff0d0e06740ac8213172a00242728b930b6e024c36d400d845205442ef8108800f09ec37084f7002a079a000c01b0002005c0088221003e0d4c1f982d30bee01dc03981f28003005c0088221003e027c00880170002066c006855b001e09e4110801f04de01bc3fe8b0104ea001a006c017000200440cd826f04420034007854b002608c407b871306fa008c03787fd000d008e00b80110442007c04f4013803e005c0088221017600a41a985e7000f005c0088221003e00040cd835304de0fcc2fb80070025007e00782290022066c007800d0a960172008c00f0a96007c00880270115007e0008199002e007a00dc00d075500460b2800d802e000428381cf033200440ee8011001a0264000850704de182400b81cf03320e4c28a800f0a96) (q (ReplayFast.packedGroup 4 0x400a80050da611fc009800b000e1b5c36380470006006400488e9005e03044644015835611fc00984e5003200541398b0311d10056524839f00cd0016000801508fe004c0ff84e5029a0f3434b86c70d46002400283e7172d00160008007003a004c11481510d8e02f400480051279005600a847f096e001a00ac00f0021004e00380110002055406186c680231b5c005c01100160564235817903fe0f9c0038031003a00d44fc801301f6030a009c007003a07fc00583e702b211ac0bc803513f20044119849d01420e6c4fa400b8002001c01886c70016139436d8013002a09742088244802b00043638007003a00c407d81cd093a2262009c0010d8e001c00e803109ca1b6c07d81cd093a1aec20e88988017001c018801d0026030400580fb00021b1c0e68007003a127400a86d30056108c2b386410c0a01fa00ac00101e61b1a005c00100261a8c36381ff000e127423584b70db6057c34b86bb04ca002a009c0010d8e001c018849d00261b6c0af80c70d75004e00082790d8e001c018801d093a03ec0e6889904ba000436380070062082435d82c7093a05a4268830d0612068c10280f5169a076a008c0010d8d003e0aa8006801b0074003400984f2001c00e815509ba0064061804d09d623a2003c00100120cfc0ff8007001a) (ReplayFast.packedGroup 0 0x2001c008816f0db50006006800b0002003c36b400189ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20472 : (runProg 6 (evenMask 217) (s20472,get4 s20472 0) p20472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20472 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6410 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),(R Z7528 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2332,Z3762⟩,⟨⟨(R u7 Z338 7),Z6777,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1546 126),Z7847,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2620,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R Z649 u69 69),Z6895,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1862,(R u121 Z2952 121),(R (R Z5629 u56 56) u120 120)⟩,⟨⟨Z917,(R Z7252 u28 28),Z917,Z917⟩,(R Z2080 u120 120),Z3372,Z6040⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6516,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7594 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u62 Z2368 62),Z3860⟩,⟨⟨(R u65 Z415 65),Z6803,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1643,(R u20 Z2675 20),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z6982 u28 28),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,(R (R Z1923 u69 69) u117 117),(R u126 (R u121 Z2996 121) 126),Z5725⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z7354 u28 28) u98 98),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,Z2161,Z3446,(R Z6132 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z6628 u98 98),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1378 91),(R Z7707 u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2454,Z3882⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6844 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1723,(R u53 Z2729 53),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R u71 Z749 71),Z7083,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1981 7),Z3119,Z5821⟩,⟨⟨Z1088,(R Z7440 u80 80),Z1088,Z1088⟩,(R u43 Z2248 43),Z3616,Z6240⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6737,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7761 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2541 121),Z4983⟩,⟨⟨Z606,Z6876,Z606,Z606⟩,Z1830,(R (R Z2821 u117 117) u120 120),Z5511⟩,⟨⟨(R u65 Z849 65),Z7165,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2030,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z5972 u80 80)⟩,⟨⟨Z1127,(R Z7486 u80 80),Z1127,Z1127⟩,Z2285,Z3708,(R Z6316 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6436,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1172 71),Z7559,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2344 u110 110),Z3782⟩,⟨⟨(R u7 Z342 7),(R (R Z6783 u28 28) u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 Z1584 91),(R u99 Z2645 99),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z653,Z6899,Z653,Z653⟩,Z1871,(R u121 Z2957 121),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),Z7263,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u57 (R u43 Z2086 43) 57),Z3380,Z6060⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6536 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7623,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u63 (R u43 Z2407 43) 63),Z3864⟩,⟨⟨(R u65 Z424 65),Z6813,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1656 u80 80),(R u20 Z2682 20),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z6996 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1931,(R u121 (R u91 Z3059 91) 121),(R (R Z5740 u56 56) u120 120)⟩,⟨⟨Z1051,Z7390,Z1051,Z1051⟩,(R Z2186 u98 98),Z3469,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6672,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u91 Z1388 91),Z7729,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2475 u64 64),Z3886⟩,⟨⟨(R u91 Z531 91),Z6852,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1732,(R (R u53 Z2740 53) u61 61),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z774,(R Z7097 u28 28),Z774,Z774⟩,(R u7 Z1993 7),(R u126 (R u121 Z3156 121) 126),(R (R Z5840 u56 56) u120 120)⟩,⟨⟨Z1105,(R (R Z7451 u28 28) u80 80),Z1105,Z1105⟩,(R u43 (R u12 Z2252 12) 43),Z3633,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6746,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1487,(R Z7768 u28 28),Z1487,Z1487⟩,(R Z2556 u117 117),Z5005⟩,⟨⟨(R Z623 u5 5),Z6880,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1834,(R u63 (R u53 Z2840 53) 63),Z5534⟩,⟨⟨(R u65 Z856 65),(R Z7198 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2054 u56 56),(R u126 Z3302 126),Z5988⟩,⟨⟨(R u7 Z1135 7),Z7496,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2293 u76 76) u107 107),Z3715,(R Z6348 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6456 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,Z7583,Z1184,Z1184⟩,(R u62 Z2354 62),Z3805⟩,⟨⟨(R u71 Z363 71),(R Z6789 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1603 u127 127),(R u99 Z2651 99),Z5239⟩,⟨⟨(R Z675 u30 30),Z6912,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u53 Z1888 53),(R u121 Z2961 121),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),Z7283,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u121 Z2117 121),Z3386,Z6100⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6564 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1280 121),Z7639,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2429,Z3874⟩,⟨⟨(R u65 Z431 65),Z6824,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1666 1),Z2700,(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z720 7),Z7049,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1960,(R (R (R Z3094 u28 28) u59 59) u64 64),Z5762⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7405 u80 80),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R (R u43 (R Z2210 u35 35) 43) u59 59),Z3519,Z6192⟩⟩,⟨⟨⟨Z287,Z6700,Z287,Z287⟩,⟨(R u91 Z1392 91),(R (R Z7744 u28 28) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2503 u80 80) u110 110),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R u12 Z551 12),(R Z6859 u98 98),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u99 Z1803 99),(R u62 (R u53 Z2777 53) 62),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z811,Z7123,Z811,Z811⟩,(R u71 Z2012 71),(R u126 Z3195 126),(R (R Z5866 u56 56) u120 120)⟩,⟨⟨Z1115,(R (R Z7465 u80 80) u98 98),Z1115,Z1115⟩,Z2256,Z3666,Z6284⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6754 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1497,(R Z7809 u98 98),Z1497,Z1497⟩,Z2582,Z5016⟩,⟨⟨Z631,(R Z6886 u80 80),Z631,Z631⟩,Z1838,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5563 u56 56) u120 120)⟩,⟨⟨(R u20 Z877 20),Z7210,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2058,Z3318,Z6012⟩,⟨⟨(R u7 Z1143 7),Z7508,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2304,Z3733,Z6368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6484,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1222,(R (R Z7589 u28 28) u98 98),Z1222,Z1222⟩,(R u62 Z2362 62),Z3833⟩,⟨⟨(R u71 Z370 71),Z6795,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u99 Z2659 99),Z5286⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6955,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,Z1908,(R u62 (R u57 Z2966 57) 62),Z5710⟩,⟨⟨(R u20 Z982 20),(R Z7293 u80 80),(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2131 u107 107),Z3437,Z6116⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6584,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u91 Z1372 91),(R Z7692 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2450 u107 107) u127 127),Z3878⟩,⟨⟨Z484,Z6837,Z484,Z484⟩,(R u65 Z1703 65),(R (R Z2717 u84 84) u120 120),(R (R Z5368 u26 26) u90 90)⟩,⟨⟨(R u71 Z742 71),(R (R Z7072 u28 28) u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1974 u110 110),Z3115,Z5772⟩,⟨⟨Z1076,(R Z7412 u80 80),Z1076,Z1076⟩,(R u43 Z2243 43),Z3591,Z6216⟩⟩,⟨⟨⟨Z291,(R Z6723 u98 98),Z291,Z291⟩,⟨Z1447,(R Z7755 u28 28),Z1447,Z1447⟩,(R u57 Z2509 57),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u12 Z559 12),Z6870,(R u12 Z559 12),(R u12 Z559 12)⟩,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R u62 Z2790 62),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),Z7143,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2019 71),(R u126 Z3203 126),Z5956⟩,⟨⟨Z1123,(R Z7480 u80 80),Z1123,Z1123⟩,(R u12 Z2261 12),Z3690,(R Z6300 u80 80)⟩⟩,⟨⟨⟨Z334,Z6763,Z334,Z334⟩,⟨(R u126 Z1535 126),Z7834,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2610 u98 98),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z641,Z6890,Z641,Z641⟩,(R u99 Z1852 99),(R u57 Z2946 57),Z5601⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7243,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2071,Z3326,Z6028⟩,⟨⟨(R u7 Z1149 7),Z7518,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2316 u61 61),Z3756,Z6392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6412 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1167 71),(R Z7530 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2334,Z3763⟩,⟨⟨(R u7 Z339 7),(R Z6779 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,Z7849,Z1553,Z1553⟩,(R (R Z2634 u35 35) u59 59),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R Z650 u69 69),Z6896,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1863,(R u121 Z2954 121),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z7254 u28 28),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R Z2081 u120 120),Z3373,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7595 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2401,Z3861⟩,⟨⟨(R u65 Z418 65),Z6804,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1650,(R u20 Z2676 20),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z705,Z6988,Z705,Z705⟩,Z1924,(R u126 (R u121 Z2997 121) 126),(R (R Z5729 u56 56) u120 120)⟩,⟨⟨Z1023,(R Z7357 u28 28),Z1023,Z1023⟩,Z2162,Z3449,Z6148⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6656,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1379 91),(R Z7708 u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2459,Z3883⟩,⟨⟨Z493,(R Z6845 u28 28),Z493,Z493⟩,Z1724,(R u53 Z2731 53),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨(R u71 Z751 71),Z7084,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1986 7),Z3120,Z5823⟩,⟨⟨(R Z1100 u30 30),(R (R (R Z7445 u28 28) u80 80) u98 98),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u43 (R u12 Z2249 12) 43),Z3618,Z6244⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6738 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7763 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2542 121),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z609,Z6877,Z609,Z609⟩,Z1831,Z2825,Z5513⟩,⟨⟨(R u65 Z851 65),(R Z7188 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2041,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5976⟩,⟨⟨Z1128,(R Z7487 u80 80),Z1128,Z1128⟩,(R (R Z2290 u76 76) u107 107),Z3710,(R Z6328 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6440,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),Z7561,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2345 u110 110),Z3784⟩,⟨⟨(R u7 Z343 7),(R (R Z6785 u80 80) u98 98),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1585 91),Z2646,Z5222⟩,⟨⟨Z654,Z6900,Z654,Z654⟩,Z1876,(R u121 Z2958 121),Z5657⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7266 u98 98),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u57 Z2089 57),Z3382,Z6068⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6548 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7625,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u63 Z2409 63),Z3866⟩,⟨⟨(R u65 Z427 65),Z6814,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1657 u80 80),(R u20 Z2686 20),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z7012 u98 98),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1937,Z3071,(R (R Z5744 u56 56) u120 120)⟩,⟨⟨Z1054,(R Z7398 u80 80),Z1054,Z1054⟩,(R (R Z2187 u98 98) u110 110),Z3472,Z6180⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6680,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u91 Z1389 91),(R Z7737 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2477 u64 64),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6854,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1735,(R (R u53 Z2741 53) u61 61),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R u12 Z776 12),Z7102,(R u12 Z776 12),(R u12 Z776 12)⟩,(R u7 Z1997 7),(R u126 (R u121 Z3157 121) 126),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨Z1106,(R (R Z7452 u28 28) u80 80),Z1106,Z1106⟩,Z2253,Z3661,Z6260⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6750,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1490,(R Z7803 u98 98),Z1490,Z1490⟩,Z2560,Z5007⟩,⟨⟨(R Z625 u5 5),Z6881,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1835,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5539 u56 56) u120 120)⟩,⟨⟨Z859,(R Z7200 u80 80),Z859,Z859⟩,(R Z2055 u56 56),(R u126 Z3303 126),(R Z5992 u28 28)⟩,⟨⟨(R u7 Z1137 7),Z7497,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2294 u76 76),Z3716,Z6356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1193 20),Z7584,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u62 Z2356 62),Z3806⟩,⟨⟨(R u71 Z364 71),(R Z6791 u80 80),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1606,(R u99 Z2655 99),Z5260⟩,⟨⟨(R Z677 u30 30),(R Z6922 u28 28),(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1893 u5 5),(R u121 Z2962 121),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),Z7285,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u121 Z2119 121),Z3388,Z6104⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z6568 u28 28),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u91 Z1368 91),(R Z7648 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2431,Z3875⟩,⟨⟨Z440,(R Z6829 u28 28),Z440,Z440⟩,(R u99 (R u65 Z1698 65) 99),Z2706,(R (R Z5363 u26 26) u90 90)⟩,⟨⟨(R u7 Z722 7),Z7051,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1966,Z3106,(R (R Z5765 u56 56) u120 120)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z7406 u80 80),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R (R u43 Z2212 43) u59 59),Z3524,(R Z6196 u28 28)⟩⟩,⟨⟨⟨Z288,Z6708,Z288,Z288⟩,⟨(R u91 Z1393 91),(R (R Z7745 u28 28) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2504 u80 80) u110 110),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u12 Z553 12),(R Z6860 u98 98),(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z817 1),Z7124,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2013 71),(R u126 Z3197 126),Z5874⟩,⟨⟨Z1118,(R Z7474 u80 80),Z1118,Z1118⟩,(R u12 Z2257 12),Z3670,Z6288⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6759,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1498,(R Z7810 u98 98),Z1498,Z1498⟩,Z2585,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z632,Z6887,Z632,Z632⟩,(R u99 Z1849 99),(R (R Z2876 u120 120) u127 127),(R (R Z5574 u56 56) u120 120)⟩,⟨⟨Z897,Z7211,Z897,Z897⟩,Z2061,Z3319,Z6016⟩,⟨⟨(R u7 Z1145 7),(R Z7512 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2306,Z3735,Z6380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6492,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1229 u84 84),(R Z7591 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 Z2364 62),Z3854⟩,⟨⟨(R Z386 u80 80),(R Z6796 u28 28),(R Z386 u80 80),(R Z386 u80 80)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2661,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6961 u28 28),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R Z1919 u69 69),(R u62 (R u57 Z2970 57) 62),Z5712⟩,⟨⟨(R u20 Z983 20),(R (R Z7297 u28 28) u80 80),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2147,Z3439,Z6120⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6592,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1373 91),(R Z7693 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2451 u127 127),Z3879⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z6840 u28 28) u98 98),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1704 65),(R (R Z2718 u84 84) u120 120),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z7077 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1975 u98 98) u110 110),Z3116,(R (R Z5780 u56 56) u120 120)⟩,⟨⟨Z1077,(R (R Z7413 u28 28) u80 80),Z1077,Z1077⟩,(R u43 Z2244 43),Z3613,Z6224⟩⟩,⟨⟨⟨Z292,Z6725,Z292,Z292⟩,⟨Z1458,(R Z7757 u28 28),Z1458,Z1458⟩,(R u57 (R u53 Z2512 53) 57),Z4966⟩,⟨⟨(R u12 Z564 12),Z6872,(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R u126 Z2815 126),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z7147 u98 98),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u99 (R u71 Z2021 71) 99),(R u126 Z3208 126),Z5960⟩,⟨⟨Z1124,(R Z7481 u80 80),Z1124,Z1124⟩,Z2279,Z3692,(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6769 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1536 126),Z7835,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2611 u98 98),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z644,(R Z6891 u28 28),Z644,Z644⟩,(R u99 Z1853 99),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7244,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2074,Z3328,Z6030⟩,⟨⟨(R u71 Z1158 71),Z7520,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2318 u61 61),Z3758,Z6400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6416,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1169 71),(R Z7541 u98 98),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2336,Z3776⟩,⟨⟨(R u7 Z340 7),(R Z6780 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1557 63),Z7850,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u99 Z2642 99),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z651 u69 69),Z6897,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1864,(R u121 Z2955 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u91 Z954 91),(R Z7255 u28 28),(R u91 Z954 91),(R u91 Z954 91)⟩,(R Z2082 u120 120),Z3376,Z6048⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,(R Z7596 u28 28),Z1235,Z1235⟩,(R u43 Z2402 43),Z3862⟩,⟨⟨(R u65 Z421 65),Z6807,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1653 u80 80),Z2680,(R (R Z5338 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z6993 u28 28) u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1925,(R u121 Z3046 121),Z5730⟩,⟨⟨(R u53 Z1032 53),(R Z7372 u98 98),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2166,Z3452,Z6168⟩⟩,⟨⟨⟨Z247,Z6664,Z247,Z247⟩,⟨(R u91 Z1384 91),Z7723,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2463,Z3884⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R Z6846 u28 28),(R u43 (R u12 Z497 12) 43),(R u43 (R u12 Z497 12) 43)⟩,Z1726,(R u53 Z2735 53),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R u12 Z770 12),Z7090,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u7 Z1987 7),Z3121,(R (R Z5829 u56 56) u120 120)⟩,⟨⟨(R Z1101 u30 30),(R (R Z7448 u28 28) u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u43 Z2250 43),Z3619,Z6248⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6743,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7764 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2547 121),Z5002⟩,⟨⟨(R Z620 u5 5),Z6878,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1832,(R u63 (R u53 Z2836 53) 63),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z7191 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2052,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5980⟩,⟨⟨Z1129,Z7490,Z1129,Z1129⟩,(R (R Z2291 u76 76) u107 107),Z3712,(R Z6332 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),(R Z7568 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2346 u110 110),Z3789⟩,⟨⟨(R u7 Z344 7),(R Z6787 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1590 91),(R u99 Z2647 99),Z5227⟩,⟨⟨Z657,(R Z6909 u98 98),Z657,Z657⟩,(R u53 Z1879 53),(R u121 Z2959 121),(R (R Z5660 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7267 u98 98),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u57 (R u43 Z2095 43) 57),Z3384,Z6080⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6552 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7627,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u63 (R u43 Z2413 43) 63),Z3868⟩,⟨⟨(R u65 Z428 65),Z6816,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1658 u80 80),Z2694,(R (R Z5352 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),Z7042,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1945,(R (R Z3092 u59 59) u64 64),(R (R Z5750 u56 56) u120 120)⟩,⟨⟨Z1060,(R Z7400 u80 80),Z1060,Z1060⟩,(R (R Z2188 u98 98) u110 110),Z3501,Z6184⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6684,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z7742 u28 28) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2501 u110 110),Z4929⟩,⟨⟨(R u12 Z547 12),(R Z6857 u98 98),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u99 Z1794 99),(R (R u53 Z2744 53) u61 61),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u12 Z777 12),Z7107,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u71 Z2007 71),(R u62 Z3191 62),(R (R Z5850 u56 56) u120 120)⟩,⟨⟨Z1108,(R Z7459 u80 80),Z1108,Z1108⟩,Z2254,Z3663,Z6272⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6751,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1495,(R Z7806 u98 98),Z1495,Z1495⟩,Z2576,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z628,Z6884,Z628,Z628⟩,Z1836,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨Z864,(R Z7201 u80 80),Z864,Z864⟩,(R Z2056 u56 56),(R u126 Z3306 126),Z5996⟩,⟨⟨(R u7 Z1139 7),Z7499,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2295,Z3719,Z6360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1206 u56 56),Z7586,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2358 62),Z3823⟩,⟨⟨(R u71 Z366 71),(R Z6792 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1614,(R u99 Z2656 99),Z5262⟩,⟨⟨(R Z678 u30 30),(R (R Z6936 u28 28) u80 80),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1899,(R u121 Z2963 121),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z7289,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u121 Z2126 121),Z3390,Z6108⟩⟩,⟨⟨⟨Z141,(R Z6572 u98 98),Z141,Z141⟩,⟨(R u91 Z1369 91),(R Z7650 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R (R Z2448 u107 107) u127 127),Z3876⟩,⟨⟨(R u12 Z453 12),Z6834,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u99 (R u65 Z1700 65) 99),(R Z2713 u120 120),(R (R Z5365 u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z7058 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1971 u98 98) u110 110),Z3107,Z5766⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7407 u80 80),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R (R u43 (R Z2214 u35 35) 43) u59 59),Z3528,Z6200⟩⟩,⟨⟨⟨Z289,Z6713,Z289,Z289⟩,⟨(R u91 Z1427 91),(R (R Z7746 u28 28) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2506 u80 80) u110 110),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u12 Z555 12),(R Z6861 u98 98),(R u12 Z555 12),(R u12 Z555 12)⟩,(R u99 (R Z1814 u67 67) 99),(R u62 (R u53 Z2781 53) 62),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u1 Z819 1),Z7126,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3199 126),Z5906⟩,⟨⟨Z1119,(R Z7475 u80 80),Z1119,Z1119⟩,(R u12 Z2258 12),Z3675,Z6292⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6760,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1499,(R Z7813 u98 98),Z1499,Z1499⟩,(R Z2607 u98 98),Z5029⟩,⟨⟨Z635,Z6888,Z635,Z635⟩,(R u99 Z1850 99),(R (R Z2877 u117 117) u127 127),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨Z909,(R Z7217 u28 28),Z909,Z909⟩,Z2067,Z3321,Z6020⟩,⟨⟨(R u7 Z1146 7),(R Z7514 u98 98),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z3737,Z6384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7592 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u62 Z2365 62),Z3858⟩,⟨⟨Z387,Z6801,Z387,Z387⟩,Z1634,Z2666,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z6972 u28 28),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,(R (R Z1920 u69 69) u117 117),(R u62 (R u57 Z2971 57) 62),(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),(R Z7302 u80 80),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2157,Z3441,Z6124⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6596,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u91 Z1374 91),(R Z7695 u28 28),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R (R Z2452 u107 107) u127 127),Z3880⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6842 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1718,(R u53 Z2722 53),(R (R Z5371 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z7078 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1976 u98 98) u110 110),Z3117,(R (R Z5786 u56 56) u120 120)⟩,⟨⟨Z1079,(R Z7418 u80 80),Z1079,Z1079⟩,(R u43 Z2245 43),Z3614,Z6232⟩⟩,⟨⟨⟨Z293,Z6726,Z293,Z293⟩,⟨Z1459,(R Z7759 u28 28),Z1459,Z1459⟩,(R u57 (R u53 Z2518 53) 57),Z4968⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z6874,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1818,(R u126 Z2816 126),(R (R Z5410 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),Z7158,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u99 (R u71 Z2022 71) 99),(R u126 (R Z3210 u110 110) 126),Z5964⟩,⟨⟨Z1125,(R Z7483 u80 80),Z1125,Z1125⟩,Z2280,Z3696,(R Z6308 u80 80)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6771 u98 98),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1541 126),Z7844,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2612 u98 98),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R Z646 u69 69),Z6892,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u99 Z1854 99),(R u121 Z2950 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),Z7246,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2077 u120 120),Z3337,Z6032⟩,⟨⟨(R u71 Z1161 71),(R Z7526 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2319 u61 61),Z3759,Z6404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6428,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1171 71),Z7557,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2342 u110 110),Z3778⟩,⟨⟨(R u7 Z341 7),(R Z6782 u80 80),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 Z1580 91),Z2643,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z652,Z6898,Z652,Z652⟩,(R Z1870 u98 98),(R u121 Z2956 121),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z7256 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2083,Z3378,Z6056⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6532,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1254 57),(R Z7607 u98 98),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u63 Z2404 63),Z3863⟩,⟨⟨(R u65 Z422 65),(R Z6808 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1655 u80 80),(R u20 Z2681 20),(R (R Z5341 u26 26) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z6995 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1928,(R u121 (R u91 Z3048 91) 121),(R (R Z5735 u56 56) u120 120)⟩,⟨⟨(R Z1044 u5 5),(R Z7375 u98 98),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2183 u98 98) u110 110),Z3454,Z6172⟩⟩,⟨⟨⟨Z267,Z6668,Z267,Z267⟩,⟨(R u91 Z1386 91),Z7725,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2472,Z3885⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z6847 u28 28),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,Z1729,(R u53 Z2738 53),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u12 Z771 12),Z7091,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u7 Z1992 7),Z3123,(R (R Z5835 u56 56) u120 120)⟩,⟨⟨Z1103,(R (R Z7450 u28 28) u80 80),Z1103,Z1103⟩,(R u43 (R u12 Z2251 12) 43),Z3620,Z6252⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6744,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1485,(R Z7765 u28 28),Z1485,Z1485⟩,(R u121 Z2548 121),Z5004⟩,⟨⟨(R Z621 u5 5),Z6879,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1833,(R u63 (R u53 Z2839 53) 63),(R (R Z5529 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z7192 u28 28) u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2053 u56 56),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5984⟩,⟨⟨(R u7 Z1132 7),(R Z7491 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2292 u76 76) u107 107),Z3713,(R Z6340 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z7578 u28 28),Z1182,Z1182⟩,(R u62 Z2351 62),Z3803⟩,⟨⟨(R u71 Z361 71),(R Z6788 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 Z1591 91),(R u99 Z2649 99),Z5237⟩,⟨⟨Z663,Z6911,Z663,Z663⟩,(R u53 Z1885 53),(R u121 Z2960 121),(R (R Z5684 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),Z7278,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u121 Z2115 121),Z3385,Z6092⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6560 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1279 121),(R Z7633 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u63 (R u43 Z2418 43) 63),Z3873⟩,⟨⟨(R u65 Z430 65),Z6818,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1659,Z2695,(R (R Z5355 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z7043 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1954,(R (R (R Z3093 u28 28) u59 59) u64 64),Z5761⟩,⟨⟨(R Z1070 u69 69),(R (R Z7401 u28 28) u80 80),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u43 Z2196 43),Z3512,Z6188⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6688,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u91 Z1391 91),(R (R Z7743 u28 28) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2502 u80 80) u110 110),Z4930⟩,⟨⟨(R u12 Z548 12),(R Z6858 u98 98),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u99 Z1797 99),Z2772,(R (R Z5395 u26 26) u90 90)⟩,⟨⟨Z782,(R Z7118 u28 28),Z782,Z782⟩,(R u99 (R u71 Z2010 71) 99),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5860 u56 56) u120 120)⟩,⟨⟨Z1114,(R (R Z7464 u80 80) u98 98),Z1114,Z1114⟩,(R u12 Z2255 12),Z3665,Z6276⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6753,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1496,(R Z7808 u98 98),Z1496,Z1496⟩,Z2581,Z5014⟩,⟨⟨Z629,Z6885,Z629,Z629⟩,Z1837,(R (R Z2874 u117 117) u120 120),Z5559⟩,⟨⟨(R u20 Z868 20),(R Z7205 u28 28),(R u20 Z868 20),(R u20 Z868 20)⟩,Z2057,(R (R Z3315 u120 120) u127 127),Z6008⟩,⟨⟨(R u7 Z1141 7),(R Z7502 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2297,Z3722,(R Z6364 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6476,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1210,(R Z7588 u28 28),Z1210,Z1210⟩,(R u62 Z2360 62),Z3830⟩,⟨⟨(R u71 Z367 71),Z6793,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u99 Z2658 99),Z5271⟩,⟨⟨Z683,(R Z6949 u28 28),Z683,Z683⟩,Z1902,(R u121 Z2964 121),Z5709⟩,⟨⟨(R u20 Z980 20),Z7290,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u121 Z2128 121),Z3434,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z6580,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u91 Z1370 91),(R Z7691 u28 28),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2449 u107 107),Z3877⟩,⟨⟨Z473,Z6835,Z473,Z473⟩,(R u99 (R u65 Z1701 65) 99),(R (R Z2715 u84 84) u120 120),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z7071 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1972 u98 98) u110 110),Z3114,(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z7408 u80 80),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2242,Z3550,Z6212⟩⟩,⟨⟨⟨Z290,(R Z6721 u28 28),Z290,Z290⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7754 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2507,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u12 Z557 12),Z6869,(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R u62 Z2789 62),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z7132 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2018 71),(R u126 Z3201 126),Z5942⟩,⟨⟨Z1121,(R Z7479 u80 80),Z1121,Z1121⟩,(R u12 Z2260 12),Z3689,(R Z6296 u80 80)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6762,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u126 Z1530 126),(R Z7815 u98 98),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2608,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z637,Z6889,Z637,Z637⟩,(R u99 Z1851 99),(R u57 Z2945 57),Z5587⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7238 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2069,Z3324,Z6024⟩,⟨⟨(R u7 Z1148 7),Z7517,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2313,Z3739,Z6388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7593 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u62 Z2367 62),Z3859⟩,⟨⟨(R u1 Z398 1),Z6802,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1637,Z2674,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R Z703 u110 110),Z6978,(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R Z1921 u69 69) u117 117),(R u126 (R u121 Z2992 121) 126),Z5715⟩,⟨⟨(R u20 Z989 20),(R Z7322 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2159,Z3443,Z6128⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6600,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u91 Z1375 91),(R Z7696 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R Z2453 u107 107) u127 127),Z3881⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z6843 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1720,(R u53 Z2723 53),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z7080 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1977,Z3118,(R (R Z5820 u56 56) u120 120)⟩,⟨⟨Z1082,(R Z7439 u80 80),Z1082,Z1082⟩,(R u43 (R u12 Z2246 12) 43),Z3615,(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6733 u80 80),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1461,(R Z7760 u28 28),Z1461,Z1461⟩,(R u121 Z2535 121),Z4971⟩,⟨⟨Z599,Z6875,Z599,Z599⟩,Z1829,(R u126 Z2818 126),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z847 65),Z7163,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2023 71),(R u63 Z3231 63),Z5968⟩,⟨⟨Z1126,(R Z7485 u80 80),Z1126,Z1126⟩,Z2282,Z3707,(R (R Z6312 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6774,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1542 126),Z7846,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2613,(R (R Z5197 u26 26) u90 90)⟩,⟨⟨(R Z647 u69 69),(R Z6893 u98 98),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1861,(R u121 Z2951 121),Z5625⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7249 u28 28) u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2079 u120 120),Z3341,Z6036⟩,⟨⟨(R u71 Z1163 71),(R Z7527 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2320 u61 61),Z3760,Z6408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20472 ok20472)
