import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s34660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 10625612834976808763408) (lf 8265123224305089069100) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13758931139) (lf 7305604282303086018568) (lf 13758931139) (lf 13758931139)) (node (lf 860263) (lf 891813892027105312) (lf 860263) (lf 860263))) (node (node (lf 7379382255801213173892) (lf 5771804683) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994466657705893576714) (lf 1008908577555300406) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 7010429357724455305228) (lf 14698537163) (lf 14698537163)) (node (lf 206716307161192) (lf 8191291208715307974694) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456905) (lf 1008926169741606923) (lf 11879456905) (lf 11879456905)) (node (lf 401453) (lf 1008908577958264890) (lf 401453) (lf 401453)) (node (lf 8265082710607389065360) (lf 8781541968785162420236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211535) (lf 8191291221909447508030) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635278484) (lf 1008889885857857560) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738356211743) (lf 1117012562409111638) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 828753600967917590) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 136347495350324) (lf 15100813457) (lf 15100813457)) (node (lf 109964519030918) (lf 6494001586253917896712) (lf 109964519030918) (lf 109964519030918)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 981886979388424203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 109958008471606) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8781325796003048243212) (lf 112713566560397) (lf 112713566560397)) (node (lf 1810621) (lf 936849889374634032) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 139646433280011) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 9371864829330008408128) (lf 3959873587) (lf 3959873587)) (node (lf 6376054807) (lf 7674539170375017906196) (lf 6376054807) (lf 6376054807)) (node (lf 3293467) (lf 8781695136252470034526) (lf 3293467) (lf 3293467))) (node (node (lf 120409073868947) (lf 918828887084269612) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689374) (lf 9372063005305799114848) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123710025195679) (lf 7305766419586253045782) (lf 123710025195679) (lf 123710025195679)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 1143997877296545816) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 1144019866924613684) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 8781442887394336833544) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657385143260479568) (lf 1071957877390688292) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123788) (lf 123152148201526) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731147) (lf 828753600296828940) (lf 7449731147) (lf 7449731147)) (node (lf 1153061708850118846) (lf 8781695110963702595632) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84023517438318590189256710) (lf 837753097467379736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513944) (lf 918844281992085576) (lf 16644513944) (lf 16644513944)) (node (lf 991329) (lf 8191102047635353419796) (lf 991329) (lf 991329)) (lf 3309867)) (node (node (lf 14832279693) (lf 1144008871808253996) (lf 14832279693) (lf 14832279693)) (node (lf 141300197744817) (lf 1044931878828441648) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212113) (lf 7010528444612839030810) (lf 123710025212113) (lf 123710025212113)) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 102258474123275) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95668720124038) (lf 139646433148980) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595131529) (lf 7453376393276635529224) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1117004865827602443) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8043681238323460374586) (lf 12819243183) (lf 12819243183)) (node (lf 5436465225) (lf 7674638245168773726220) (lf 5436465225) (lf 5436465225)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 864774697110732824) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844221098) (lf 9372062992111659581512) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825607806998102042) (lf 8560181044298291658772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3359035)) (node (node (lf 6375596055) (lf 900814489246040108) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 7231790284410349322248) (lf 4765294659) (lf 4765294659)) (node (lf 1900740) (lf 8560226083593100328986) (lf 1900740) (lf 1900740)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 87046201075363972919787536) (lf 9150593961442522431532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 918844288368394372) (lf 828750301493461000) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 991337) (lf 7305766425083811184672) (lf 991337) (lf 991337))) (node (node (lf 1138699) (lf 9060532278) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 900825483422728246) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 7674512144379207122956) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303956185273) (lf 8781695105466144456742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 1144034160575987723) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 1144016568390041658) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 8191291194421656813580) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326223) (lf 8191246189211708604484) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 8265123213309972791320) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 1144037459110920278) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001951) (lf 6494019608349008805910) (lf 53332690001951) (lf 53332690001951)) (lf 3162439))) (node (node (node (lf 1597575) (lf 774702701744422923) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 102260353220660) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453701) (lf 7305658325498614562824) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735087) (lf 8560036937906308562980) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758472325) (lf 1144016568389681163) (lf 13758472325) (lf 13758472325)) (node (lf 11068532859376786292748) (lf 981896874993221686) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990906280989769924) (lf 6493947545257412608012) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 14093884496544902529118) (lf 7305766433879904206896) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 7379472332187444281368) (lf 1220629) (lf 1220629)) (node (lf 169328347856932) (lf 1116998268757917760) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 8191075026037589147668) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 12684894363) (lf 94564845518892) (lf 12684894363) (lf 12684894363)) (node (lf 1581121) (lf 1071933685383413772) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479630) (lf 7674737329858134196246) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 864785690750451723) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1008916274136809524) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 936849886690279432) (lf 7047094345) (lf 7047094345)) (node (lf 1657384043480219696) (lf 8560226089090658467876) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1433745) (lf 109960223178824) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 139646433280054) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8191102043237306908684) (lf 14027448523) (lf 14027448523)) (node (lf 17249067257) (lf 999903583229689918) (lf 17249067257) (lf 17249067257))) (node (node (lf 711652314142883974) (lf 83568655515672) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576050203) (lf 109958008586312) (lf 34638576050203) (lf 34638576050203)) (node (lf 991257) (lf 7305703368091958116372) (lf 991257) (lf 991257)) (lf 3506477)) (node (node (lf 990895282853200012) (lf 837764094462738476) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115557105825) (lf 6051162634893771505672) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 8191120065332397817882) (lf 141302345490593) (lf 141302345490593)) (lf 3539291))) (node (node (node (lf 581639) (lf 119852807651339) (lf 581639) (lf 581639)) (node (lf 3288653833) (lf 1144034160575987764) (lf 3288653833) (lf 3288653833)) (node (lf 1044945627757707400) (lf 8191291192222633558024) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523817079) (lf 1044936279760633894) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 123154362794070) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8043699252721969889338) (lf 16040452267) (lf 16040452267)) (node (lf 5436448785) (lf 891813890684928012) (lf 5436448785) (lf 5436448785)) (node (lf 3383707) (lf 999913478834339920) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929301) (lf 9371810764144247308312) (lf 88520954929301) (lf 88520954929301)) (node (lf 855786745484361882) (lf 1144026463994560588) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 8781587009179482718228) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 12819112095) (lf 9150485875051465343020) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 8559955857719852957704) (lf 6644359235) (lf 6644359235)) (node (lf 15570862244) (lf 7674584212968361459744) (lf 15570862244) (lf 15570862244)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 9372062976718496792620) (lf 15100813471) (lf 15100813471)) (node (lf 98530627489893313900199942) (lf 6125057697579801018376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 7674728328156437577760) (lf 16040681643) (lf 16040681643))) (node (node (lf 614411) (lf 139647037456438) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 1008911876090232886) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928820162573) (lf 6051207673089068548108) (lf 59928820162573) (lf 59928820162573)) (node (lf 140754200363192) (lf 1044936280029069354) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 8043681241621995257920) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 8781695091172493295628) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 8781695121958818873412) (lf 3227927) (lf 3227927))) (node (node (lf 10671579283) (lf 1008889886260592664) (lf 10671579283) (lf 10671579283)) (node (lf 106115691405471) (lf 1008926170144309338) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 8191147084731138834454) (lf 69825364451407) (lf 69825364451407)) (lf 3293511))) (node (node (node (lf 1335443) (lf 900803497418096664) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1144016568389681204) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 6494019600652427411464) (lf 5436416071) (lf 5436416071)) (node (lf 17114718383) (lf 8560081973902582349860) (lf 17114718383) (lf 17114718383))) (node (node (lf 253969) (lf 105562176667712) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 119852807929910) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989720716) (lf 7674539165976971395084) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141304358953199) (lf 7305793455477668479024) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10182836929063844724740) (lf 9150359763266782461976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307680279) (lf 9150566950839874437184) (lf 34638307680279) (lf 34638307680279)) (node (lf 712729) (lf 6493992585651732906004) (lf 712729) (lf 712729)) (lf 3260711)) (node (node (lf 12684845197) (lf 864785690750533676) (lf 12684845197) (lf 12684845197)) (node (lf 1441187619047604256) (lf 792723702625468452) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621381278) (lf 8781695096670051434518) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 981879282806915083) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 981896874993221684) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 7231979435594699227144) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 7010555472807673069606) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 1008916276754251848) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 864793388808405050) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 7305676342096147333132) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 936856486981271620) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 1143997876691976216) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104749883086422042) (lf 981894676775387208) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120770585) (lf 999900282278887444) (lf 8120770585) (lf 8120770585)) (lf 3424565)) (node (node (lf 2214846491) (lf 7379562415175108132908) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 7305541231908302716936) (lf 141300197630113) (lf 141300197630113)) (node (lf 1013431976714698912) (lf 8191147086930162090010) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277151))) (node (node (node (lf 1630343) (lf 139646432870411) (lf 1630343) (lf 1630343)) (node (lf 7046832165) (lf 136347495743540) (lf 7046832165) (lf 7046832165)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 8191210143922015158310) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 6845808651) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 981886979388653626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 7453340366678639755276) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260681) (lf 1071978769453793374) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349911) (lf 900803495203504152) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559213) (lf 1008918473562914892) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 7305631311597431685142) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277119)) (node (node (lf 14966579355) (lf 918828888829296684) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 6493929528659879837704) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 7674593220167616217120) (lf 61029808365639) (lf 61029808365639)) (lf 3539313)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 10805780625) (lf 5771804724) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768159698950) (lf 7305649318299359805448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1654954) (lf 8560226086891635212320) (lf 1654954) (lf 1654954))) (node (node (lf 1663115) (lf 900822189384204346) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 918844280247222326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 7010438364923710062604) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007725) (lf 855785096081817648) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 1144037459110920203) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9371846814931498893376) (lf 1466419) (lf 1466419)) (node (lf 565269) (lf 828744804740546580) (lf 565269) (lf 565269)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 9372062965723380514840) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866543) (lf 1144034160576086106) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424395685918) (lf 936849887629803542) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244363))) (node (node (node (lf 1089541) (lf 1008889888475185176) (lf 1089541) (lf 1089541)) (node (lf 3422904355) (lf 981890277923356724) (lf 3422904355) (lf 3422904355)) (node (lf 4899528713) (lf 7305703361494888349704) (lf 4899528713) (lf 4899528713)) (node (lf 7449944145) (lf 891813892295540772) (lf 7449944145) (lf 7449944145))) (node (node (lf 253963) (lf 1008911876090232843) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 139646433148982) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 7305631306099873546252) (lf 6376005711) (lf 6376005711)) (node (lf 140204310388959) (lf 8560181059691454447664) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237015) (lf 1008889885857579032) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1144019866924924992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120885321) (lf 6494001592850987663380) (lf 8120885321) (lf 8120885321)) (lf 3457321)) (node (node (lf 14832378005) (lf 981879282806997036) (lf 14832378005) (lf 14832378005)) (node (lf 106115691421857) (lf 1044926381270302758) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510338081) (lf 7453223280784909303834) (lf 6510338081) (lf 6510338081)) (lf 3227993))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 119852807929908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 7305793433487435923464) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 8191147093527231856678) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 112155958018059) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 9150449853951027707962) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 8781415867995595816972) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 909835988728627270) (lf 3195139) (lf 3195139))) (node (node (lf 1677910037) (lf 837753100420202520) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 9150593976835685220424) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 7305793440084505690132) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3359031)) (node (node (lf 2080595991) (lf 8265006130714777223212) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 6051198663690790535176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214430625952) (lf 7674701303260138422298) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064118) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333122667527847944) (lf 900822184887795766) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 120410282221763) (lf 6124985642184786214924) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986667575) (lf 7674728331454972461094) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 136348770959446) (lf 10805715085) (lf 10805715085)) (node (lf 4362477615) (lf 1144016568389910586) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 7453376395475658784780) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244301) (lf 7674737351848366751806) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 918817893713018904) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244535) (lf 1144026463994691660) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810651) (lf 6125057705276382412822) (lf 1810651) (lf 1810651)) (lf 3408193)) (node (node (lf 1318945) (lf 1008900880974135340) (lf 1318945) (lf 1318945)) (node (lf 42336097181763) (lf 7674521149379438624776) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214782563847118569510) (lf 7674638256163890004000) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 981879283612598316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758963909) (lf 7453178234893030866952) (lf 13758963909) (lf 13758963909)) (node (lf 8121032807) (lf 909828290536620064) (lf 8121032807) (lf 8121032807))) (node (node (lf 900799099506311300) (lf 119852807667723) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994520702001000833034) (lf 102261426962486) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698504387) (lf 7231790286609372577804) (lf 14698504387) (lf 14698504387)) (node (lf 141303956300009) (lf 8560226090190170095654) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940553) (lf 119853613269003) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605713) (lf 9150593969139103825978) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 8191264172823892541452) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244303) (lf 8560226103384309628990) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 83569729519640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956087) (lf 1144034160575987798) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034775) (lf 7305658333195195957270) (lf 53332690034775) (lf 53332690034775)) (lf 3178821))) (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 15101075617) (lf 139646432886836) (lf 15101075617) (lf 15101075617)) (node (lf 113263121064070) (lf 828753600028393480) (lf 113263121064070) (lf 113263121064070)) (node (lf 8523735143) (lf 828753601907441700) (lf 8523735143) (lf 8523735143))) (node (node (lf 11611021453) (lf 1008908580172857402) (lf 11611021453) (lf 11611021453)) (node (lf 26941055082509) (lf 1117002666804314166) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 5903651734897633214476) (lf 121510062301381) (lf 121510062301381)) (node (lf 17181671612) (lf 999900284157935664) (lf 17181671612) (lf 17181671612))) (node (node (lf 12013756563) (lf 774702702281457688) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 981890277923536960) (lf 12550824099) (lf 12550824099)) (node (lf 7986667591) (lf 828750302298767380) (lf 7986667591) (lf 7986667591)) (lf 3326235)) (node (node (lf 8043618172539877081226) (lf 94563771777068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751483038) (lf 1144050653250650214) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862863) (lf 8191210135125922136086) (lf 140202833862863) (lf 140202833862863)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 94561490010123) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 918844280247222324) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 855785093397463048) (lf 7047028805) (lf 7047028805)) (node (lf 1657385143260479536) (lf 7674701308757696561188) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187979) (lf 1144019867529101376) (lf 1187979) (lf 1187979)) (node (lf 846771849111306380) (lf 1117015860944044086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989319) (lf 7305658327697637818380) (lf 6375989319) (lf 6375989319)) (node (lf 1153061708849987774) (lf 882809992917844030) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84023517546404981246148614) (lf 864774695634255896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136352328261784) (lf 9150503904843137646664) (lf 136352328261784) (lf 136352328261784)) (node (lf 794649) (lf 8560036929110215540756) (lf 794649) (lf 794649)) (lf 3391789)) (node (node (lf 846764701211852940) (lf 7084387488397454164012) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 141300197744801) (lf 114361558327376) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212065) (lf 7231889373497756303386) (lf 123710025212065) (lf 123710025212065)) (lf 3440987))) (node (node (node (lf 73735) (lf 105557411659787) (lf 73735) (lf 73735)) (node (lf 3288653861) (lf 1008926169741606964) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035209) (lf 7674737322161552801800) (lf 128107132035209) (lf 128107132035209)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 1144026463994478603) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8265042167208377647162) (lf 16040468655) (lf 16040468655)) (node (lf 6510223439) (lf 8191147079233580695564) (lf 6510223439) (lf 6510223439)) (node (lf 3449251) (lf 999910180299456586) (lf 3449251) (lf 3449251))) (node (node (lf 2214797333) (lf 8043645190834743672856) (lf 2214797333) (lf 2214797333)) (node (lf 855787295844221082) (lf 1008918473160179788) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 7674755343157132083220) (lf 122610379350219) (lf 122610379350219)) (lf 3391803)) (node (node (lf 6375858207) (lf 8043681230626878980140) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 7305577260705321746440) (lf 5033730115) (lf 5033730115)) (node (lf 1900708) (lf 8781587012478017601562) (lf 1900708) (lf 1900708)) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 10625756967207516176400) (lf 9371954890327439704108) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1630279) (lf 7305631303900850290696) (lf 1630279) (lf 1630279)) (node (lf 860233) (lf 7674701306558673305632) (lf 860233) (lf 860233))) (node (node (lf 106507) (lf 6845546507) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 918839882200645686) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 8191020978444014092300) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200477928) (lf 828759099868315690) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7674638256168252833928) (lf 123154362843232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 9372062984415078187066) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 8781587004781436207116) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157))) (node (node (lf 10404224882845061103626) (lf 981868288496320536) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251527134608588390430) (lf 136347495743574) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701855) (lf 828759098526138390) (lf 69825498701855) (lf 69825498701855)) (lf 3211591))) (node (node (node (lf 1204363) (lf 83571943850008) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 1008908577555300404) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899528773) (lf 7674593206973476683784) (lf 4899528773) (lf 4899528773)) (node (lf 69826438291535) (lf 828759099465662500) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758734477) (lf 900825487650652224) (lf 13758734477) (lf 13758734477)) (node (lf 11068532857727317475340) (lf 1008918473160097846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936861435992506508) (lf 7010456379322219577356) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 14093884496544902529086) (lf 7453340386469849055280) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3556941843) (lf 774702704563159064) (lf 3556941843) (lf 3556941843)) (node (lf 169328347856916) (lf 1144019866924793920) (lf 169328347856916) (lf 169328347856916)) (node (lf 794711) (lf 8560009907512451268628) (lf 794711) (lf 794711)) (lf 3277089)) (node (node (lf 14832378011) (lf 1116987273641361452) (lf 14832378011) (lf 14832378011)) (node (lf 35738356162593) (lf 792716006044074006) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 8191246163922941165590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260753))) (node (node (node (lf 4630814725) (lf 918828887084204043) (lf 4630814725) (lf 4630814725)) (node (lf 3557138469) (lf 109958008471604) (lf 3557138469) (lf 3557138469)) (node (lf 5436416009) (lf 999900281473581064) (lf 5436416009) (lf 5436416009)) (node (lf 1007735) (lf 8781695104366632828964) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 981894675969933319) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 1144050653250650166) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8560036924712169029644) (lf 14027448519) (lf 14027448519)) (node (lf 17249067233) (lf 1044939579503476798) (lf 17249067233) (lf 17249067233))) (node (node (lf 711652314142883974) (lf 981868287690719256) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 1117002666804428872) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120967241) (lf 7674638249566820237332) (lf 8120967241) (lf 8120967241)) (lf 3522861)) (node (node (lf 990895282450497676) (lf 8043618180232095678508) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115288670369) (lf 6124949611188743929864) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 828759098794573850) (lf 123709890896033) (lf 123709890896033)) (lf 3162463))) (node (node (node (lf 1122439) (lf 6845530123) (lf 1122439) (lf 1122439)) (node (lf 7046832167) (lf 123152148201524) (lf 7046832167) (lf 7046832167)) (node (lf 1044949476249747592) (lf 8560226073697495678984) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8121147495) (lf 1071957877524906022) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 123151745466379) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8265060181606887161914) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 999900281742016524) (lf 6510223433) (lf 6510223433)) (node (lf 3178761) (lf 1044949475108126800) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 7527172385566955733016) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559227) (lf 8265123241897275113548) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 8781695095570539806740) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 14966595743) (lf 9371846803936382615596) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 5903633718300100444168) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 6494001599448057430048) (lf 61029942616135) (lf 61029942616135)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 102258474139700) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217785703672605851654) (lf 6272631650169745866760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1949898) (lf 8191237162221244547104) (lf 1949898) (lf 1949898))) (node (node (lf 1155211) (lf 139646432886795) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 105559961894966) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386436) (lf 6272568601973985820684) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1040507) (lf 7453340383171314171946) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 1117015860944044043) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 8265042170506912530496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 5903633724897170210836) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 8191291226307494019142) (lf 3277079) (lf 3277079))) (node (node (lf 12550660251) (lf 9150593950447406153752) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 9150593986731289870426) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658228184424664186958) (lf 8781442895090918227990) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3342663))) (node (node (node (lf 1597587) (lf 900803497686532120) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 900825483422728244) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 828759097586614280) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017433774) (lf 8781442902787499622436) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 385041) (lf 105558888153099) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 123151745466422) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 8191048000041778364428) (lf 1695823) (lf 1695823)) (node (lf 141304358887647) (lf 7674728336952530599984) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268876947) (lf 900803493190074392) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 9150593972437638709312) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272585) (lf 7305649324896429572116) (lf 6510272585) (lf 6510272585)) (lf 3309863)) (node (node (lf 14832328845) (lf 900814488306368556) (lf 14832328845) (lf 14832328845)) (node (lf 175926222913568) (lf 792724802137096230) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144036915530023070) (lf 6272613645666841002010) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 1008900883591462956) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 1008918473160097844) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147973) (lf 7305766411889671651336) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007715) (lf 7231916401692590342182) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 1008916274136809483) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 8043645209526441345082) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7453250294686092181516) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 999906881764573252) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 7084387477402337886232) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 9150566955237920948296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900407449786056728) (lf 1044936278552674324) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3473717)) (node (node (lf 2214846487) (lf 7527136367765052981292) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 8559919828922833928200) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214564941984) (lf 891813891624452122) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3318163))) (node (node (node (lf 1122313) (lf 102258474139659) (lf 1122313) (lf 1122313)) (node (lf 7046733833) (lf 139646433280052) (lf 7046733833) (lf 7046733833)) (node (lf 12175202411205714526218) (lf 5682263784414951669772) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523800663) (lf 8560145025396877279270) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 136347495612423) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1008908577555529786) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7674701295563557027852) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326217) (lf 1071984267011932264) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 9150485864056349065240) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581245) (lf 9150593979034708475980) (lf 1581245) (lf 1581245)) (node (lf 990912328639266970) (lf 7674566193072293806102) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 12819095703) (lf 9150503889449974857772) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 8560036935707285307424) (lf 65428391780423) (lf 65428391780423)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 12953329817) (lf 119852807667764) (lf 12953329817) (lf 12953329817)) (node (lf 113812943986883) (lf 7674584199774221926408) (lf 113812943986883) (lf 113812943986883)) (node (lf 893005) (lf 8781587015776552484896) (lf 893005) (lf 893005))) (node (node (lf 1155085) (lf 918836583665713163) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 109956934729782) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 7305586270103599759372) (lf 121510062301387) (lf 121510062301387)) (node (lf 25502367852) (lf 882806693846089776) (lf 25502367852) (lf 25502367852))) (node (node (lf 14161191059) (lf 136347495743499) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 918839882871832640) (lf 3691421747) (lf 3691421747)) (node (lf 186922480205844) (lf 7305586274501646270484) (lf 186922480205844) (lf 186922480205844)) (node (lf 3195163) (lf 8781695123058330501190) (lf 3195163) (lf 3195163))) (node (node (lf 14698373275) (lf 94561624293420) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866527) (lf 9372063002007264231514) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658223678075989245982) (lf 999900282413105174) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342667))) (node (node (node (lf 872488965) (lf 83571944243224) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1008911876090232884) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 7674638242969750470664) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944113) (lf 936849888569327652) (lf 7449944113) (lf 7449944113))) (node (node (lf 385035) (lf 105562176798784) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 1008926169741606966) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 7674566187574735667212) (lf 7449747535) (lf 7449747535)) (node (lf 140204310388927) (lf 8781541988576371720240) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 83569729241112) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184537) (lf 9372062987713613070400) (lf 136902151184537) (lf 136902151184537)) (node (lf 5839069209) (lf 828753600833699860) (lf 5839069209) (lf 5839069209)) (lf 3162411)) (node (node (lf 12684894349) (lf 1008900880973873196) (lf 12684894349) (lf 12684894349)) (node (lf 106115691389105) (lf 101166881923120) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 828753601236353050) (lf 53332689952801) (lf 53332689952801)) (lf 3277145))) (node (node (node (lf 11074183301) (lf 1144008871808172039) (lf 11074183301) (lf 11074183301)) (node (lf 95668720124038) (lf 123151745466420) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595147913) (lf 7674728314962298044424) (lf 128106595147913) (lf 128106595147913)) (node (lf 679987) (lf 8560081975002093977638) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 981896874993221643) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 9371810782835944980538) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 828759097855049740) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 936857586492899398) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 9150422813661565763608) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 9371954905720602493000) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 7674728321559367811092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3408183)) (node (node (lf 4228112411) (lf 864785693300752428) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 6124985639985762959368) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913024067) (lf 7674728324857902694426) (lf 6913024067) (lf 6913024067)) (lf 3359079))) (node (node (node (lf 84122371432581) (lf 109960491499574) (lf 84122371432581) (lf 84122371432581)) (node (lf 1333122667527831560) (lf 918836583665713206) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 13758980291) (lf 6272559594774731063308) (lf 13758980291) (lf 13758980291)) (node (lf 17114800375) (lf 7674737338654227218470) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456909) (lf 139647037456470) (lf 11879456909) (lf 11879456909)) (node (lf 401455) (lf 981886980193992762) (lf 401455) (lf 401455)) (node (lf 123709085556881) (lf 7674737324360576057356) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260685) (lf 8191246185913173721150) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349897) (lf 9150503878454858579992) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244527) (lf 9372062994310682837068) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 6272631657866327261206) (lf 15101305037) (lf 15101305037)) (lf 3440961)) (node (node (lf 53328528793625) (lf 94564845797420) (lf 53328528793625) (lf 53328528793625)) (node (lf 5167980613) (lf 8191029983444245594120) (lf 5167980613) (lf 5167980613)) (node (lf 1908841) (lf 8560081971703559094304) (lf 1908841) (lf 1908841)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 10625756967207516225560) (lf 9150566939844758159404) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13490495621) (lf 6125039683181291503624) (lf 13490495621) (lf 13490495621)) (node (lf 7047274569) (lf 999900283084193824) (lf 7047274569) (lf 7047274569))) (node (node (lf 900803497552822404) (lf 123154362794038) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10994520702000933650442) (lf 1116994970222805046) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 7305577262904345001996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303956299961) (lf 8560289140584953397286) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879587985) (lf 1117012563684425818) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 9371954898024021098554) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 8560199054298754662412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260687) (lf 8781695118660283990078) (lf 3260687) (lf 3260687))) (node (node (lf 828750302635278472) (lf 1116976278525362200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638576148527) (lf 123152148201558) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 8191102048734865047574) (lf 69825498701915) (lf 69825498701915)) (lf 3195205))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 864793387331960884) (lf 106113677861009) (lf 106113677861009)) (node (lf 113263053914246) (lf 7010510420318724866056) (lf 113263053914246) (lf 113263053914246)) (node (lf 7449927759) (lf 7305658340891777351716) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758505101) (lf 102261426962443) (lf 13758505101) (lf 13758505101)) (node (lf 59926672416805) (lf 1144024264971190326) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 6125012663782550487052) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089087) (lf 1044936280431722544) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 6862963498122637312024) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1008911876090413120) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 7305631310497920057364) (lf 5839052823) (lf 5839052823)) (lf 3178785)) (node (node (lf 10805797013) (lf 981879282806980652) (lf 10805797013) (lf 10805797013)) (node (lf 1144019871287591070) (lf 792708309462679560) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862815) (lf 7305793441184017317910) (lf 140202833862815) (lf 140202833862815)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 94561624227851) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 109956934729780) (lf 12013887651) (lf 12013887651)) (node (lf 4899512329) (lf 882806691161735176) (lf 4899512329) (lf 4899512329)) (node (lf 1657385143260282928) (lf 7674737337554715590692) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1187975) (lf 1144019866924613643) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 1144037459110920246) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (node (lf 1153061708313116862) (lf 891817192172601406) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 84023517546408279848181766) (lf 900803493190090776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261784) (lf 981894675970048072) (lf 136352328261784) (lf 136352328261784)) (node (lf 991305) (lf 6494019607249497178132) (lf 991305) (lf 991305)) (lf 3440941)) (node (node (lf 990879889287708812) (lf 7379535393577343860780) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115557171377) (lf 936856482887630916) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 7453250302382673575962) (lf 141302345490641) (lf 141302345490641)) (lf 3473755))) (node (node (node (lf 188423) (lf 112155286732811) (lf 188423) (lf 188423)) (node (lf 2617548809) (lf 119853613269044) (lf 2617548809) (lf 2617548809)) (node (lf 1044949476249747652) (lf 8191246156226359771144) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16510501042) (lf 936849888703545382) (lf 16510501042) (lf 16510501042))) (node (node (lf 2214731789) (lf 119855827861590) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 9150485882748046737466) (lf 11745452199) (lf 11745452199)) (node (lf 5436448841) (lf 8560081960708442816524) (lf 5436448841) (lf 5436448841)) (node (lf 3482023) (lf 1044946176573243466) (lf 3482023) (lf 3482023))) (node (node (lf 1677893641) (lf 8265006119719660945432) (lf 1677893641) (lf 1677893641)) (node (lf 855787295844155546) (lf 112157031841868) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 8191291198819703324692) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 10805829787) (lf 8265042159511796252716) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 7674512142180183867400) (lf 5033746499) (lf 5033746499)) (node (lf 15570862244) (lf 8781650062872800903194) (lf 15570862244) (lf 15570862244)) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 1116987273641771052) (lf 10805829785) (lf 10805829785)) (node (lf 43435608825923) (lf 7674566185375712411656) (lf 43435608825923) (lf 43435608825923)) (node (lf 16712016073) (lf 8191210140623480274976) (lf 16712016073) (lf 16712016073))) (node (node (lf 221195) (lf 136347495350279) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 105558888153142) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 8559955859918876213260) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754200477880) (lf 891813892698193962) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1204243) (lf 123152148201483) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 7527172407557188288576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 745555) (lf 8560289126291302236172) (lf 745555) (lf 745555)) (node (lf 3162391) (lf 8191291225207982391364) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 9150566928849641881624) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 96114251522628260181950494) (lf 139646433280086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 7010555464011580047382) (lf 52232909938767) (lf 52232909938767)) (lf 3227975))) (node (node (node (lf 1335435) (lf 837753097467133963) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624741008) (lf 102261426962484) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 57729259987013) (lf 8191102041038283653128) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 7305703376888051138596) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046280383705464964) (lf 900825483422728203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532859376786243596) (lf 1117004865827602486) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990906280989769868) (lf 7305604284502109274124) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 14093884496544902398014) (lf 7674701315354766327856) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3556974613) (lf 8043555118842196099096) (lf 3556974613) (lf 3556974613)) (node (lf 1387137825643986964) (lf 8265123235300205346880) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 712777) (lf 6125057704176870785044) (lf 712777) (lf 712777)) (lf 3326241)) (node (node (lf 10403094669) (lf 1144008871808237612) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028272) (lf 882787998591647766) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621479582) (lf 8191291199919214952470) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 94567060389932) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 1117002666804314164) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 1044936277747367944) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 828755801064947750) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 981894675969933323) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 7379562422871689527354) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 8781397853597086302220) (lf 14966989007) (lf 14966989007)) (node (lf 17249067201) (lf 1071961177267748926) (lf 17249067201) (lf 17249067201))) (node (node (lf 83573018345606) (lf 1008889885857595416) (lf 83573018345606) (lf 83573018345606)) (node (lf 11585104751532957909018) (lf 1144024264971305032) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510157849) (lf 8560081965106489327636) (lf 6510157849) (lf 6510157849)) (lf 3375413)) (node (node (lf 990895282853150860) (lf 9150422824656682041388) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 141300197695665) (lf 6272523563778688778248) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 7453277323980437848090) (lf 141302345375905) (lf 141302345375905)) (lf 3211615))) (node (node (node (lf 1237127) (lf 136347495333899) (lf 1237127) (lf 1237127)) (node (lf 7046750217) (lf 1117015860944044084) (lf 7046750217) (lf 7046750217)) (node (lf 1044949476249731208) (lf 8560289124092278980616) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121147479) (lf 7305766428382346068006) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 123154631229526) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 9150503897146556252218) (lf 16040452263) (lf 16040452263)) (node (lf 6510223377) (lf 1044936278015803404) (lf 6510223377) (lf 6510223377)) (node (lf 3211529) (lf 1071971072872398928) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 900803494129762328) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685107373) (lf 981896875798642764) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 7305604289999667413014) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162431)) (node (node (lf 10671579287) (lf 918828887755554860) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 6051207670890045292552) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 828753601639006240) (lf 61029942616103) (lf 61029942616103)) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 105557411676212) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821732469624815622) (lf 6493992579054663139336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1949866) (lf 7674737335355692335136) (lf 1949866) (lf 1949866))) (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 12550791339) (lf 1116998268757737526) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 6493929530858903093260) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007707) (lf 8191210146121038413866) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 1117015862219309152) (lf 10134659219) (lf 10134659219)) (node (lf 105564995960976) (lf 900825485436059712) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569875) (lf 6124994653782087483412) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 8560226107782356140102) (lf 3293463) (lf 3293463))) (node (node (lf 14698143899) (lf 9371954879332323426328) (lf 14698143899) (lf 14698143899)) (node (lf 140200686117039) (lf 9371954915616207143002) (lf 140200686117039) (lf 140200686117039)) (node (lf 105784551419033653416149022) (lf 855785094336987158) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443))) (node (node (node (lf 1597603) (lf 83571944112152) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 918839882200645684) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 7010555456314998652936) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976937) (lf 855785095276511268) (lf 7449976937) (lf 7449976937))) (node (node (lf 647185) (lf 981890277923356683) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 6845808694) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8559982881516640485388) (lf 5436465227) (lf 5436465227)) (node (lf 141304358887615) (lf 7674737344151785357360) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10268876933) (lf 918817891967991832) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578662) (lf 9371954901322555981888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967255) (lf 7674584206371291693076) (lf 8120967255) (lf 8120967255)) (lf 3408169)) (node (node (lf 10805747853) (lf 918828887084285996) (lf 10805747853) (lf 10805747853)) (node (lf 106115691421881) (lf 101166210834470) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 828750302701420570) (lf 1843297) (lf 1843297)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 1008900880973791243) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 112157031759924) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 7674701293364533772296) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007699) (lf 7305703377987562766374) (lf 1007699) (lf 1007699))) (node (node (lf 1433735) (lf 109960223309896) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 8265006138411358617658) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8191120057635816423436) (lf 16040714443) (lf 16040714443)) (node (lf 1157564758855778496) (lf 1044942878038360132) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143619768341) (lf 7379535382582227583000) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559979) (lf 9371927884122838220872) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 1071957876316946452) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 4228128799) (lf 864785692227010604) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 5534689829625983565832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005126304) (lf 936849887898239002) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342687))) (node (node (node (lf 1677860873) (lf 105562176487478) (lf 1677860873) (lf 1677860873)) (node (lf 7046832137) (lf 1144050653250650164) (lf 7046832137) (lf 7046832137)) (node (lf 12175256455500754599946) (lf 5903624713299868942348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800631) (lf 8781505954281794551846) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 136348502523990) (lf 5436219409) (lf 5436219409)) (node (lf 3288719405) (lf 102261427191866) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573321) (lf 8191210129628363997196) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178765) (lf 7305793463174249873470) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 9371846792941266337816) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548461) (lf 9371954907919625748556) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 8191075027137100775446) (lf 15101305051) (lf 15101305051)) (lf 3350935)) (node (node (lf 14966579351) (lf 9371864818334892130348) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 7231799291609604079624) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 828759099197227040) (lf 61029808136231) (lf 61029808136231)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 15100813465) (lf 123151745204276) (lf 15100813465) (lf 15100813465)) (node (lf 927851487757353094) (lf 8560027915313891016712) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 892973) (lf 8560289137286418513952) (lf 892973) (lf 892973))) (node (node (lf 9887652990688889487364) (lf 102263641784378) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 981894675969933366) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 7453160222693544607756) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105565) (lf 891813893100847152) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 136348770959462) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8265060184905422045248) (lf 3959857203) (lf 3959857203)) (node (lf 5839151175) (lf 8559964871516177481748) (lf 5839151175) (lf 5839151175)) (node (lf 3244315) (lf 8781695125257353756746) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 864785690750517292) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299262110) (lf 1117015860944093280) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195727) (lf 1044936278686892054) (lf 123710025195727) (lf 123710025195727)) (lf 3375437))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 105559961894964) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 8191147077034557440008) (lf 5436416069) (lf 5436416069)) (node (lf 7449747505) (lf 999900283352629284) (lf 7449747505) (lf 7449747505))) (node (node (lf 647199) (lf 105559961894923) (lf 647199) (lf 647199)) (node (lf 846773498580123812) (lf 119853613269046) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 6272640659568023879692) (lf 5302214727) (lf 5302214727)) (node (lf 140203773386943) (lf 8191291214212866113584) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47832447049751) (lf 1116976278525083672) (lf 47832447049751) (lf 47832447049751)) (node (lf 12886417560) (lf 918844280918343752) (lf 12886417560) (lf 12886417560)) (node (lf 8120885273) (lf 7305658332095684329492) (lf 8120885273) (lf 8120885273)) (lf 3195179)) (node (node (lf 14832377997) (lf 94564845535276) (lf 14832377997) (lf 14832377997)) (node (lf 106115691389089) (lf 882802292242808880) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 7453232287984164061210) (lf 6510223393) (lf 6510223393)) (lf 3342681))) (node (node (node (lf 13221666949) (lf 1144008871808172043) (lf 13221666949) (lf 13221666949)) (node (lf 11208507526) (lf 6845808692) (lf 11208507526) (lf 11208507526)) (node (lf 128107132035269) (lf 8191237149027105013768) (lf 128107132035269) (lf 128107132035269)) (node (lf 13651140118577370775602) (lf 855785095410728998) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695919) (lf 1008918473160097803) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 7527172404258653405242) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7305703363693911605260) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 999907981276201030) (lf 3260675) (lf 3260675))) (node (node (lf 2214797335) (lf 9371783742546483036184) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 1117002666804559944) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844702937114) (lf 7674737328758622568468) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3424567)) (node (node (lf 6375596059) (lf 9150449846254446313516) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 6493920521460625080328) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913024035) (lf 7674755346455666966554) (lf 6913024035) (lf 6913024035)) (lf 3424615))) (node (node (node (lf 110511187435657) (lf 112155286749195) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 102260353220662) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 6493920523659648335884) (lf 14698520779) (lf 14698520779)) (node (lf 17047683319) (lf 8191246172719034187814) (lf 17047683319) (lf 17047683319))) (node (node (lf 14026940557) (lf 139646433148939) (lf 14026940557) (lf 14026940557)) (node (lf 4362477615) (lf 9150566947541339553850) (lf 4362477615) (lf 4362477615)) (node (lf 123709085524113) (lf 8191246158425383026700) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326221) (lf 8560181067388035842110) (lf 3326221) (lf 3326221))) (node (node (lf 6789122479188201341064) (lf 9371864807339775852568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244511) (lf 1008926169741606998) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 6493992586751244533782) (lf 1843421) (lf 1843421)) (lf 3473729)) (node (node (lf 53330676293657) (lf 1116987273641639980) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953832472922519257092) (lf 8559964864919107715080) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032807) (lf 8781442900588476366880) (lf 8121032807) (lf 8121032807)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 10625756967207516225552) (lf 1008900881376870444) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758931077) (lf 6493974564656153624584) (lf 13758931077) (lf 13758931077)) (node (lf 8121032777) (lf 1044936279357980704) (lf 8121032777) (lf 8121032777))) (node (node (lf 900803498022609030) (lf 123151745204235) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 102816082665643) (lf 1144016568389681206) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (node (lf 136905775456441) (lf 8781650069469870669862) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027071633) (lf 1144034161180262490) (lf 14027071633) (lf 14027071633)) (node (lf 532529) (lf 1116994970223165498) (lf 532529) (lf 532529)) (node (lf 1008921229322158224) (lf 8781559983183671934988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293455) (lf 7674737355146901635140) (lf 3293455) (lf 3293455))) (node (node (lf 828750302635262088) (lf 1143997876692238360) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823216705591) (lf 1117015860944044118) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 8560036930209727168534) (lf 69825498701911) (lf 69825498701911)) (lf 3227973))) (node (node (node (lf 1335431) (lf 9060532235) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 900822184887795764) (lf 123705863905425) (lf 123705863905425)) (node (lf 1646665) (lf 7231871349203642138632) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 7674593222366639472676) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988677) (lf 1116994970222805003) (lf 11610988677) (lf 11610988677)) (node (lf 11068532859376786292772) (lf 112155958018102) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 6272586616372495335436) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438225983) (lf 1071957878195994672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 7084324427007554584600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266595197074) (lf 105559962075200) (lf 102266595197074) (lf 102266595197074)) (node (lf 47834326425623) (lf 7674566191972782178324) (lf 47834326425623) (lf 47834326425623)) (lf 3211553)) (node (node (lf 10805797005) (lf 1008900880973856812) (lf 10805797005) (lf 10805797005)) (node (lf 1144019321196232862) (lf 666609718919331852) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612367) (lf 7674728322658879438870) (lf 140202699612367) (lf 140202699612367)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 837764092583575563) (lf 4630618117) (lf 4630618117)) (node (lf 801734203301724323) (lf 981894675969933364) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 57729259970569) (lf 891813890416492552) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657385142991847472) (lf 8560181053094384680996) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1302673) (lf 918844280247222279) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 136347495743542) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7674593209172499939340) (lf 7449862223) (lf 7449862223)) (node (lf 1148553160883421374) (lf 936853188446388286) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 84023517546408279781031942) (lf 918817891968008216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1008916274136924232) (lf 1531963) (lf 1531963)) (node (lf 598041) (lf 828759098391920660) (lf 598041) (lf 598041)) (lf 3457325)) (node (node (lf 990895282853200020) (lf 7527109346167288709164) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115557171361) (lf 5460866824533992112136) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 7674611231267590848538) (lf 123710025113761) (lf 123710025113761)) (lf 3490139))) (node (node (node (lf 319495) (lf 9060401204) (lf 319495) (lf 319495)) (node (lf 7046750245) (lf 1117012562409111604) (lf 7046750245) (lf 7046750245)) (node (lf 936859236700815496) (lf 8560181037701221892104) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023543) (lf 999900283486847014) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 119852807929867) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 9371846811632964010042) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 855785093665898508) (lf 6510223437) (lf 6510223437)) (node (lf 3547567) (lf 1071967774337515594) (lf 3547567) (lf 3547567))) (node (node (lf 2214797321) (lf 9150449835259330035736) (lf 2214797321) (lf 2214797321)) (node (lf 846779546229620890) (lf 1117004865827684428) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 8560226080294565445652) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 10805829783) (lf 900814490319781932) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 8191020976244990836744) (lf 5570617411) (lf 5570617411)) (node (lf 1605796) (lf 7305649331493499338784) (lf 1605796) (lf 1605796)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 12953329823) (lf 1144008871808647212) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 8560009900915381501960) (lf 56630687899719) (lf 56630687899719)) (node (lf 16644907208) (lf 7305793446681575456800) (lf 16644907208) (lf 16644907208))) (node (node (lf 352267) (lf 136347495350283) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 981890277923356726) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 8781316788803793485836) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905708339384) (lf 999900283755282474) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1543675923) (lf 1117015860944044039) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 900825484362317888) (lf 105564995961004) (lf 105564995961004)) (node (lf 680003) (lf 8781650055176219508748) (lf 680003) (lf 680003)) (node (lf 3211543) (lf 8560226106682844512324) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 9371927857734559154200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405487) (lf 1144050653250650198) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 7305703369191469744150) (lf 69825364451415) (lf 69825364451415)) (lf 3260743))) (node (node (node (lf 1597579) (lf 864774695634010123) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 1116994970222805044) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 8560036922513145774088) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718415) (lf 7674638258362913259556) (lf 17114718415) (lf 17114718415))) (node (node (lf 139275) (lf 918839882200645643) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 1144026463994478646) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 7453178237092054122508) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 14093884496544365527102) (lf 8560145030894435418160) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3556941829) (lf 8264916047727113371672) (lf 3556941829) (lf 3556941829)) (node (lf 169328347742228) (lf 981890278728876096) (lf 169328347742228) (lf 169328347742228)) (node (lf 991319) (lf 6272631656766815633428) (lf 991319) (lf 991319)) (lf 3227943)) (node (node (lf 12684845205) (lf 837764092583657516) (lf 12684845205) (lf 12684845205)) (node (lf 175926223028256) (lf 765696607303057434) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918371161129118) (lf 8560226081394077073430) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 94563771711499) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 1144024264971190324) (lf 11611185315) (lf 11611185315)) (node (lf 7047028745) (lf 1071957875511640072) (lf 7047028745) (lf 7047028745)) (node (lf 974931) (lf 828759099599880230) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 981894679258415176) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 7527136375461634375738) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 7010528436916257636364) (lf 16040730831) (lf 16040730831)) (node (lf 17249018081) (lf 891820490707484740) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871620378758) (lf 1116976278525100056) (lf 86871620378758) (lf 86871620378758)) (node (lf 11585104751532957843482) (lf 8265123239698251857992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967193) (lf 855785094202769428) (lf 8120967193) (lf 8120967193)) (lf 3391797)) (node (node (lf 1302559) (lf 9371783753541599313964) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 6493884492663606050824) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564942032) (lf 7674638252865355120666) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244383))) (node (node (node (lf 1368199) (lf 136348770959412) (lf 1368199) (lf 1368199)) (node (lf 3288637449) (lf 1144037459110920244) (lf 3288637449) (lf 3288637449)) (node (lf 1663051) (lf 8781695088973470040072) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 7674701309857208188966) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 9060532310) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 9371864826031473524794) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 7305766414088694906892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 1044957171689521246) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 8265042148516679974936) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548475) (lf 9150566957436944203852) (lf 1548475) (lf 1548475)) (node (lf 999920078253867162) (lf 828750302432985110) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244351)) (node (node (lf 12819095707) (lf 8265060173910305767468) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 6124994647185017716744) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7305658338692754096160) (lf 57731273252903) (lf 57731273252903)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 109955995058228) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768226848774) (lf 828752500516749320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973564586) (lf 8560181050895361425440) (lf 15973564586) (lf 15973564586))) (node (node (lf 1400971) (lf 900822184887795723) (lf 1400971) (lf 1400971)) (node (lf 12550758563) (lf 1144019866924613686) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 828744804203675660) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1007675) (lf 8191291210914331230250) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 1144037459715145824) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944592) (lf 9150485886046581620800) (lf 105564995944592) (lf 105564995944592)) (node (lf 119860928987282) (lf 6493929535256949604372) (lf 119860928987282) (lf 119860928987282)) (node (lf 3326231) (lf 8560289158177139441734) (lf 3326231) (lf 3326231))) (node (node (lf 12550627475) (lf 1116976278525493272) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117023) (lf 1117012562409209946) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658228184424664121374) (lf 891813891356016662) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 981868287690473479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 105558888153140) (lf 3422871587) (lf 3422871587)) (node (lf 7047028807) (lf 7231916385199915925512) (lf 7047028807) (lf 7047028807)) (node (lf 7449976881) (lf 882806693040783396) (lf 7449976881) (lf 7449976881))) (node (node (lf 90119) (lf 1008911878707740736) (lf 90119) (lf 90119)) (node (lf 103915728511141) (lf 136347495612470) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (node (lf 141304358756543) (lf 8191246178216592326704) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 83572884127876) (lf 83568655499288) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512784544503578646) (lf 1116998268758048832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510272537) (lf 8191093040436098662420) (lf 6510272537) (lf 6510272537)) (lf 3424553)) (node (node (lf 12684894357) (lf 94563771793452) (lf 12684894357) (lf 12684894357)) (node (lf 106115691421873) (lf 936839990213214246) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338129) (lf 7674566195271317061658) (lf 6510338129) (lf 6510338129)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 94564845453323) (lf 11074117765) (lf 11074117765)) (node (lf 6912663591) (lf 1117004865827602484) (lf 6912663591) (lf 6912663591)) (node (lf 128107132035271) (lf 8560145008904202862600) (lf 128107132035271) (lf 128107132035271)) (node (lf 1007667) (lf 7674638259462424887334) (lf 1007667) (lf 1007667))) (node (node (lf 1695879) (lf 109958008471563) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 864793389882146874) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8560054939110678544396) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 1071964475802632260) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 837753099346460696) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559963) (lf 1008916274539659336) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 7674701299961603538964) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 6375612447) (lf 8043645201829859950636) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 5903624711100845686792) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564843680) (lf 999900282681540634) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408225))) (node (node (node (lf 4899151881) (lf 105557411676171) (lf 4899151881) (lf 4899151881)) (node (lf 1333122667527847972) (lf 864793387331960886) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13893214411) (lf 6051198665889813790732) (lf 13893214411) (lf 13893214411)) (node (lf 7986798647) (lf 7305793449980110340134) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 136347495612427) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 1116994970223034426) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 7674728317161321299980) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349909) (lf 8265060162915189489688) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 1117004865827815500) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8560009908611962896406) (lf 14832853197) (lf 14832853197)) (lf 3375425)) (node (node (lf 14966841503) (lf 981879282807259180) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7305586267904576503816) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 7305703374689027883040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 6845546548) (lf 12953329809) (lf 12953329809)) (node (lf 927851487757353094) (lf 8781388844198808289288) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315497005) (lf 8781695102167609573408) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797105876965343236) (lf 102260353220619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 1008916274136809526) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 7674521151578461880332) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105533) (lf 909828291610361904) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 139647037456486) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 9150503900445091135552) (lf 3557187619) (lf 3557187619)) (node (lf 6376054855) (lf 6272586620770541846548) (lf 6376054855) (lf 6376054855)) (node (lf 3277083) (lf 8560289163674697580624) (lf 3277083) (lf 3277083))) (node (node (lf 120409073901723) (lf 900814488306352172) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019871287689390) (lf 1144037459110969440) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 140202833862875) (lf 1071957876451164182) (lf 140202833862875) (lf 140202833862875)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 1116976279800709144) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1116998268757737524) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 8560081958509419560968) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047094321) (lf 1044936279626416164) (lf 7047094321) (lf 7047094321))) (node (node (lf 647215) (lf 1116998269764829248) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1117012562409111606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 6494001588452941152268) (lf 6375989323) (lf 6375989323)) (node (lf 1153061708850118878) (lf 8560226095687728234544) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84022336846697872777953286) (lf 1143997876691959832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 8043699260418551283784) (lf 16644571321) (lf 16644571321)) (node (lf 794697) (lf 7674593213570546450452) (lf 794697) (lf 794697)) (lf 3244331)) (node (node (lf 12684796045) (lf 1116987273641377836) (lf 12684796045) (lf 12684796045)) (node (lf 106115691323553) (lf 936845487771353136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 6494019610548032061466) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 3624304651) (lf 13221798021) (lf 13221798021)) (node (lf 11678310534) (lf 136347495612468) (lf 11678310534) (lf 11678310534)) (node (lf 114912455598217) (lf 8560172030501967134728) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 882806693175001126) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 112157031759883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 900822185827434554) (lf 11879702695) (lf 11879702695)) (node (lf 5436465229) (lf 7453277316283856453644) (lf 5436465229) (lf 5436465229)) (node (lf 3318163) (lf 1044943977549987910) (lf 3318163) (lf 3318163))) (node (node (lf 1677910025) (lf 7379562404179991855128) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 1144024264971436104) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388194831515674) (lf 8191246162823429537812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522871)) (node (node (lf 4228112407) (lf 9371810775139363586092) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 828743704423596040) (lf 1597507) (lf 1597507)) (node (lf 15637979301) (lf 8191291202118238208026) (lf 15637979301) (lf 15637979301)) (lf 3457383))) (node (node (node (lf 684626317392527492) (lf 9060401206) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90067113590792198824411146) (lf 981886979388424246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 828743704692031500) (lf 13893198019) (lf 13893198019)) (node (lf 2039929) (lf 8560181054193896308774) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 1008926169741606919) (lf 10805715081) (lf 10805715081)) (node (lf 4362477613) (lf 9371927876426256826426) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 8560181039900245147660) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162383) (lf 8781541996272953114686) (lf 3162383) (lf 3162383))) (node (node (lf 720660063086346376) (lf 981868287690981400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956091) (lf 119853613269078) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810637) (lf 6494001593950499291158) (lf 1810637) (lf 1810637)) (lf 3522881)) (node (node (lf 53330676293649) (lf 1144008871808516140) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490495683) (lf 6493947543058389352456) (lf 13490495683) (lf 13490495683)) (node (lf 7047274569) (lf 855785095008075808) (lf 7047274569) (lf 7047274569)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p34660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42be22d8082a15b042426580dea1570424854c4cd01bd429e018802702a1400680080a0a14b052c00e901880ff05ac03f50a385c60c52850c2e1074d427e1d58200a13b023c807509b8f121baa84cc06301221b8483b50978e361e2a84ac4870a05424e81e8208a1230f9423a508f821242323cbc8090f2d423604b82dd01bd422e353859a9fdb03047f68140a11301bc16f80dea10f1104277507f83b6023483f50858196420e06e8310a103136c2d9507f82260ccc807425d80de097212fc06f04bd41f601d80a0a0f7032c18a5077896a018c1f29076a0f3018c83bc43508251c2638480c0a0eb018c0ad8140a0e7031c06c8310a0e31bbc3d4503f82b640fa37fc6ff01811fd640787f50cb941be1d483148ee31f843b8506d85360c32835c11303b2023c1a483330316413c834c7110e391d063e98740a0cf0454832c06d03ea052a82dc1db011a416a3c3c7f90f0d418e11e82c0a0c304540a4414d80da05323c9c7750f25417e1dd8314a0bb045409b505b8712062c3b987d30e41400680080c0a0b3015c15a9057847a094a380c70101813d6e06084ef1eb61bfa82ac0fb0619414e03180e3013a01e4828c6ef0df1413e089813e84ff0d2413f504d8a22160c2ad502780de409a825c2e1074540ee06c903aa093023c13f504784ee1ce4401504585fe0eca821c37f0759410640e8763901e1d8a81fc06301d6074c100813f207b1c44394503b818e0c5281cc105062940de3d687750df9107e03884cb083d40d602d8136a0670b7c18a503185be096a817c681205b1a6c3fe880f101940ae3a987398fde1ce2814c06d022a0532813c2df1fad40963348680a04720743e0c80f0f811d863b0881b0eee408618383ac9f933f243b047ff90021ffa383c7070181407e18e832a9f9b0eb47e687608d5b19cc2c386aca03b0c74194501b86420e1c1a6501981fe05bc03f5017899e037a80ac4db0b5d40360f783a6829301b40f981488e630c74806462b80ce1c1439880c10c5609627f0c2810e7b03047f0873c8e77201c39d5013846a17d412c472f8ff21cba808c7290ddf1fe4377500f80ca03047f68146a01b0ca47df834ca017206c3b050098652401e7e886809f1b013c7c646f790121bda802c6e90d59400e404873ca0031bfc40386f49fff013402781ca8dc31e4c06086e10e111c0e38180c09ffb0f847fdc0c108261c0c3c6c7f90f193fe61f2852908313fde0f483a69feb01447b54ff381323fc626480de9fdf3fb40604feb9fd60302388c7f90e213fb638887f90e053fae3828f89027d1c36403870c9fb703047ed86ea9fd301bc12d471f8fc21c7a7f3c7890e493f960ec813e9fc701ac03f471b90121c6a3c4c8070f113f8640487009fbf1c941014fdd822a0522389c7130fc21cc2399c70d100e1baa385c8090e151b7e36f87328347025408e81a29fb7201c37f4fd9818e03241d34fd78476096a042c06b01091fb632186e58dca1fb27eac07107d610827a9c021006a094a799c0531ea5206635586e990321ba4405c80b0d351d7e04a81a2874319a4799439f874203641cf46e78dce1d7a7dfcfbf0ec1090e12186649fa702942584fd18ffa1d3e407874e8dc71ffc371877b07591f5e06e85b08b7f1a6c2df87d710193f3e7c080369f9b1ba43bb4fcb8cea1ab20fec1fd075d3f263748777075d3f1e3bb875990361d627e2c3071e8d1f5e40787d69f871a4c35647518ea20ebc371877a9f8320647dfc81b0e993ef61958f838d363e0c3a84fbb82760cda7dcc31b04ae0cd23fbc7f70cb91ec640087b09f6f19ec3604fb58f8e1f643b447bf90361efa7d9c7bf10361fea7d8c2230bb13ebe40087509f5b15fc052822103913eae17382988a131a4c35486411032206c3f344ff89fe032c2844fa98cea0e0c19a4fa7803a00cc2044fa5847e08f41b34fa3847a0acc14c4fa187260d8a7cfc06b020201fa7abc3f11ead3e7636786909f373e3c635843718c53e661b683669f2f031c06585aa9f2b3df4347476d900e1db27c9c6cd1f230dc43514f8f889210c4633441d80e210727c6c06b01fe05d40404001800e001400084b70862149420881411f171e3c7c4c7e10e253e1e0fa81509f0b034406b80369f0720044084f81847e19927bfc07109a210727bec67b0b51109603884249ef7136c06f4f798236145a7bbc57b09593dd62668f7383d616aa7b8c6d10d213dbe07f806b02f601fa3e5c8070f953db62bd84b09ed701ac23180829ed319ec3464f678b8e3d9626685069ec701ac08080829ec301ac23080829ebf04141e583149ebb13bc3c48f5b900e1e927acc2e30c653d5e04c84d1090917362e685cb0d453d562e285c10d453d3604c83ed1e9916b6265807108a2107e1f5841e8b5316b406d85a89e93132c7a44f5380d6040c22f80829ea307ac2e384cd0b5d3d2e0358f4a9e9f01ac081845f01013d3624c84c909093d2e265845908393d2622c85069e8f1a6c1d6880d101e1de27a2c57f1e870dd43514f418afe1a8a79fc5591e7b1a6c3df881b10153cee12082989e730a9c79bc69b0e8e1fbc4094f358af61a8a27ec4f509fa037a799c6810d561fec798c81b10313cbe30e83050c913cb634b832106f20d2a130c24105ca0982795c6950b0614442ac4f298c36124a793c3050c3a0a9a792c25704ed3c8e27284eb16e5) (ReplayFast.packedGroup 6 0x4666405831d20160d428cbc08d011e0dbc1a788a4a32b023404885790afe240c46f91892316464e3d087c4a3230dac8c7c8a510d6463618e8350a317024404584e709290d4e190838706a54626286855ea01b0b9c1ae900ca30f024426086fea30b024c07c80dea307007412951818aee15ca8bfc6f70f1545f60328529102e3e2c0a3517b81ce123402380a0a2f315f40e65177808210bc2099175a13601e28b9c439088a3ac22ebc5d70d3a174288dc09d2236080a8b8c1011ec3014c7b0516f83be0ccc09f516d80aa04da8b5c109062145a62aa85aaa2cf13342d85165806610928b1c1bb0d45458636786a2a2bf0fcc332473d811e0b4c1a4873ca2bb0b841dd9152a2b706f48ad83c987a20f24351515b8376173418a831701ba02ac28251598a4205028abc04d057202b42bf81c706e60c5a8aac50d0ab1454e0848314a2a312e437f514f80da07cc06f514d878a1a8a8a5c03b0882123c8a4c079228f414404f51459f8e0eb28a1c62f0d7d450608090e8829305cc0a4913f803a3f8a7efc70d1fbd44f61ba81caa1d3013c874513b82e63e7a89cc2e3061944de1718310a16f01b485b51358212140a899c2e1207144c616a8702a25f07dc1ce512d86920b4c38c873b225a0044142512d8692076c0c5512b877644a6170831487230e4406f512785c207dc855512583ee3dea891c5bd09dd44861f08410a23f04540a8511d8406027c88dc6f70e4d446626d910ea22f135c2124f7b85de3dea88ac4d70845444e1f5911189ae1072887c6bd21d944360dc86a2a1171bbc388908b00f1442e18e834aa21340747df834aa20f123c04f51058192031c1ce4f6b82063daa682ccf90bde3412881c4cb08394406194874f0ef20eb287fc5bd040543f6229841c802f05047c48016a1f7132c28050f983d205c40a750f785761a8a87ac321069a1cc6805880a82631cc409850f38b721484101903d028143c62948146a1df1bfc7ef50ed85de18ca875cfa504a543a60bc8fe2a1cf0504834818ca1b7436c1ce50e587d61092871c02704a543861a3839ca1bf0fac20e50dd80a23f8a86dc2ef0d7d43661f08412a1af132c21250d581ba0e72869c77f0d35434626c80dea15f1af417783a4a15b1d343df8558a13307cc0a7509181fa1294056508b8a5a0502843c69b0efe0eba83fc3ef0cc941f60ee86fea0f30bbc35a83a49ed31b247b446e98dd21aa283ac0ff02ea414e0278fe2a0371e8c4085013822a052a802c6ef0edd400604590009ff31a4c802462b85b218aa7e5c4bd213109fe047827e9f3703bc8434f8f812242427c3c4c721153ca616b907e903701a48094817897e3fe240ac08b20a50e8634983a0902717ec7cd480f80e242ba406c071215920260e99074900f12dc83c4801811641f2398c6970e611fe634b901a8fef016c12947ef8d263f2a3f2c44b1f1d1f8e0368f8680f3018c03c45618d2a15822aec6950ab9156634a8558831702340c540a181160282140c08f05010636046818c831f02340c7441580d21052209c06908250276045809c88e70244239441180d2104220cc0690831105e034841684b3019c12c414780ca051a0a0c0650281050e0328142828b01940a2413f80ca04fa238c09108e1027e045809e8fc3139c7944285811e0a1223ac09108e91aa634986a886971a5c1a5455f8d2a157a2adc6950ab50d4e34b835286a31a5c1a8434f8d2e0d3a1a6c69706991aae34986aa8d5f1a4c3574283811e0a0a03fc06d00fd1f7640087f68fb320043ee475d90021d7239bc8010e6d1ee6407880c8f3f203c3cf4743901e1d0a36dc7f90db51e563fc87b88dff201c37f46d7900e1b5a3c0c8070f291dfe3c0877e8ed71e043b547578f021d5a3a5c7810e951f1e3ec87c68f671f643d947a38fb21e8a3efc7ef0fbd1e863f787a08cbb206c32e47db90361f6a3bac7750fc91f563ba87d48f7b1dd43de47ad8eea1eb23e9c7d30fc51f463f087d08f771f843dd472b8fc21caa36cc8090db11e1640487848d37205c34d4811902a1a6a406c80d0d351fce409869a8dbb204434d465d8fe6197200bc6dd002d1b6e36d80168db31b6400b46d78dae005a1c4c34903b60b4c1c44fe5822601947f250c983a24322830c0f7009a3f8a818c06f2061413634a904c8d5b1a4c356501980d640627d5c0971f553e8e04b8fa29e93040c7a44f67820e3d9a242c099090902b604980ac8533025c14c4f3b812e3cea0a8c06d02a102060358080810f01ac043414b80da052a041c06b010510860388420884701c4211416d82da41827bfc3f11efd3d8e0288f629feb040c7fa426180de0982867c6cb0d454336036804d2031432e0b38202a053054c8144fdd83ce01b40b48fdca1930234088818a85e318c417850c78ea61d1e3f787469e6b079c0a7c06d029d07163698f348387071435081c2a14b01b40f3816f2149431636983711e69430e30690c188061782827c1db00ce0ccc8274f758b8e3dd285fc1eb0b651dce0f585b087b71f4c3b943d387b61a7c1e9479b8eea1e6a7cfc0511f3d01fe027807e8e33201c38c425b80de00c412d50bd81f60c5285dc09503e242aa7ebc06f1fad42e61768fe8a16f079c06f50b5818e032c2d9473d8e7a0a127a7c0531e9d42ce035805101051c162ff850881831c1406050b180a23dba835c06720d5)) (q (ReplayFast.packedGroup 6 0x4640e352b786da0d8a95ac57903994ace1f0842b08214ac63c38798a55f136420e52ad9bf609a46f952ab89424aa61f68484a54f0b3c07387028acf159c3af52a586de3d02951c557031d4a860ec8113028d4a7e03281e10e0d4a7606280c307da017401b529b8ad23d5a94cc2d104b14a5e0908150a52b03dc041529386ea07248bc81170ebd4a468d19284a51f01b4035822902fd4a36037928b9fd200b406f52898da63e4286bc46921ae11b2943c04f01094a162be85d4a50707a48dc52818392071c02a80ac9f9318647e48612a4ff178c2f0805f239549f61448614892f1fcc3d08496a4f71a7423b84aca03716142ac47e1a0361f8293cc37501560b0293bc3ff080a00da93ac383075d49ce1ea82f30c8549c636e8faf065149be6c58e4f06663a62748ce9119da0a7c752526d89ca1902935c3270cc949a627b85d8a4cf3cc435552658afe12b2931c5ab0d89493e2ba924ea4c3024c04b82c0a4bf0c6c195524b86e6024c04a924aa4bb092c18d925506510e861c383a0a4b73e0c80e52598ffa495e3a7901ca4ab1d5c402924ca4a719bc81652518ffe4932927c099012a167c2b8502da05a49363048680a49715f411181c89f7717ec2f149158cf23eea47cc9150a5623e23dac7570f69492610d8340a48f006c0168252a48b1fcc3728640a4871fb43f95241858248fe06780c3062948f63f986e50c8948ee34b87b8a4731d8c3ad46e78dce201291bc099012e186291ac31d1f7948ce2c2855aa0a300ec03c9051100148c610d83d6a45f1b943f9522d8d420f72915c059015948a61228664a44f0dd48e752258b62488e0638504a443042428250fd87d643f290fc4c107ca17d420c521d8bea105a90dc1131fd9486604884bf0dfd485e13a8e68a42b0b5c0f18702a427057c0a252118b6e1662709c5b70b7a384a907c0fb056202b2906c6710d55482e082920983d2037a903c105240b07ac06f520389b2108a900c2dd062147fe2658502a3fb0b7415791fb847a0a628fcc1e905c20efc1ce51f781fe43728facced0086354a8f9c50d0ab547c68dc80df012a0d9a8f7c48b0912320a8f6c3051e8d47ae32191e98dca200a8bad1750821479e0af8c70a3cb408c2ad51e3867a1a328f0c03b0916027a8edc55708e147160ec8113031546e604b82e701bd4686087811318e5465e091875e9fdb01947f6506983b2062c8348140a3171b2c35f510d859208cc14e82809fdf13142f58412975f03740658fe9003e020a490c1ed123704740a8490d83a63fbc0a2490383de0d74173839c91e30d747d548df86ee09f41b0431781f602b2187c31701920c3a46bcfaf0ef522f688683d6914b15fc05581cc904f209c1ee488b8c461804321485789ce1422413d1270bb11f263118e6a8ac315f42e944958da21a8a1a8cbaf121a15f48dc891b0d9e0d4448188271242023404888f10a22163c44585610f921dac8cb86a286a346e448d857906a21a8c36888bd0d9e2434045808f092a215c30e830505521d243d188d70c1a462c2f0840311bd12562bc83510d46468424a88a4a34346e448d86d1117a1b3c486882712420234047837f069e1dac41286ad11e112560cd91b9123615e41a886a30d9e243424a808d0116023c8ed828f194d21ae17383a486a30234047837506de215c43588a5063a0d443b387470c3a46827e4c2e91f4512562bc91b91236209c490808d011e1a8c3688495117a072c0e6819b03f222941bf8fc9069d12562bc91b91236209c490808d011e1b3c368890d117a478442b80ab11be186c8c5879d201612540cd91c4a3c346e448d86d1117a209c490869323bf022c04791dd8c3a0c1479bcf370551476e2bc81ad092b209c0468091011e125423e85711b8a184c17491d989b618ca24ac82712421a4c048808b11be186c273901b0929475e07e8504a3ab1b448e9c33b0d1947463f986e50c91473e07e80aca39b016425091cb87da10228e4c31b0eae0ca28e3c7b31021469e0fc85d291af469c46b51c5914a470e1bf834ea383186c8c551bf8336072a8dec6210d5146ee18d8383066d46e629788f0a36f1d947d7901ea36b088c1eb51a58aee46928d9c579033615ba8d8c5850ab946be32d8350a35b0b9c1d1519589ce463e30d8494904f209c365890d175f14ac4784827a32a24345d789030aea209a5d7d18f0d2a2ebc3e39195121a15ec46f91918c3620428c7cbaf0f8a1f243b587472322187442b918f0d454646046808b011e1a8c8c7885705520c148c888bca31f0234047836d231d46ae045808f06020aa28d4c36d0d45469e29688f0a347088410880dea32f0dcc1b79197117a0de445251a18116023c1b98375117a215c8cdc30505512ebe8ca890d2336468448188278b3e209c46f8baf0ada197c36183770c3618643518355114a1a5c8d44baf904e237c30d9195121a167c8d386c30d7e0ddc30886a323520234047869723462eba8d4c69b0ed6465a8d3c67b11e214bc48d4827a32a24342cf8827234b11f42b6482788fa4654486859f104e02242b8865f0d8607bc35f82ef0c5e037c27d82210ba9468e1ab88a4a34302340489188a33702340488575234546568cd91950afe46828d1d1891205468630d88dea33f0a3c30a519ba32a1a8c1ba861d10ad46568ca919b114a46761b786a2a3371a5c046808f10d6) (q (ReplayFast.packedGroup 6 0x1ac5fb8c670d4614843678e44a62310dc2218c58a613160497f807100da01ac9888c3917ee14849845311818a109c06b85030b024bfc035851f0856213461b93098d461b4c973484d89ba177c25282c5109a1a8c2fd86890da61b2c47a88b111f63cbc8f49024a5ff1a7c0db85d297c70f1429c8581084e01c4036806b17ba2f8c5ef8bd50a524b9c06b80c50a0e4bd636986a3078e174a723c0711c8e10e42258d5c9c8f01c403592ff17c50f1629c8e4725ea0f1496453058b7230321e2c3c5259d4bd634f8581084e035c06a80c50a0e174c1e491529c8f14e421380d7018a01c4036806b1c8e4b2497a8c4717e6141c2e69316a5eb4b2421380d7018a01c4036806b0a0e10e46cb852102be20d42e68184a59301c498c8f0b8872112c76d4f0980e201ac21c8813086231aa723c6a3079a4b3a722c60711e92f86222844f1e151fde29488e88a731fdc21c87f700e214e46998d5f088a112c78385df04ca391229cd2f517c21fdc78485c7260a035c06a807100da01ac7238185259220d429c883d0d1a19ec319883b1082188c7704e478fee113c97a8be11e12170498293090d4601c40378e7f04ca4c4472353098fee111497a8be11e12170498280d500e24c249919173229a454a991c07100de4c861348e76a6134bd45f087f71e12170498285df26124c7e179826925c94c26351807100de4c7c1e29308a63f01c403792cf26133954983c2651c593c26982842700e211142258f091e264c249835305887201c49828edd0896171476d53058d9e1b4c19f47f7a5ea2f84213807100d61fdc409931f1abe318c633843d18b2177c60c93050da64b3c989531f80e201ac409842700de10c42158c2b18d6316c2ef8c1b260a1b4c967931d84c630ea982d31b260a176298dc029003215ec204531980e201ac623843118914c5e604818526051fde21380d7018a1fdc2814c3d98ce10ac62f4bfb885630e23fbd2f517c22fec61e87f70bcd4c561e29152a627098c61c47f7804e1fdc1ba8f54a623009c1ba87f6a61b01c4035930ca61f19ec345530d987e10dc61c530b82ba074c1044c3d97c24bd45fd8f5506de30f262ecc190a4a2fb261ecbe125ea2fec24c8f5501aa009c1ba82990c312fee21380d701aa0314038806b18ca2fec2188437085631a46368c5d0bbe4c24983869f0da6454c4588503187a129418282c510994c26014801909461022983c5d3260b06dc35152fd81aa031418852f5a5ea30b42a289109b231ff43a7925e9ac30ccc77c4d5f80e201bc6c88e7a9a67112c2278f1497c34bf4038806b17c6357c6ae844d1ac22f840378d3d0bbe09946994d5f80d601c497e8be31abe01b468d93010b8e05fc0af852d10694c0621392bea5fb10e40358be7084e4bf429d806b00da2f549808bd7260705742928834a603171c97fc43117c94bf60358be700da2f5497a92fd17ae10c42928be50b8e23a297ec06b00da07e40bf52fb8f1e1e347c487030016050297ac5b525e94b4e9698c2ea5eb30b497a52f98e9e0cba692c07100da35c40ab8d24a5ef11f4309490d86660b5c48652f58a9614cc47a52f3815612c2978c3bd0459486e0ec921aa5df1d3c19452ed808201e43c2c3fd0f0a1bb25f0c07117c210d42208d5897c301c40358be308522f828bfd17f013d440618d9100a5d30c1c1d94c2d985a1374038806b25d24b82975c5251af145de1f09176a5d3183423552e580e201bc0358c2925bf38941378e549b2301c4037806b0862112c6144c2d985a36146c892dea5c34b84468852d11d14b86295853f11914b7e75b86c90d164b1406a80c500e201bc03592e50c1a30ac73d83150872395c18388aaa58b4b14603853325c54b1630692c490eb0c1c43a4eb781ae034c2d84e7d84d205946984e7197e205645ee4d91985a361497086d1067636443454e5980de01b40358e5917de059468a4e5980de01ac0af815917b53646306853b9b2214ec474854d119114ee29b853b11a1364641c88310a6620d26c2c0d701a64b7a616cc2d00da39646d68e7117f601b40378d8501aa09a48a98d909ce301bc0368e591b0a30b4970833b105614dc603c88504ae242a415cc07105539666168bfb25c2057c72c833b0a5620e272cc071185a14947898bfb00de01c473e80d504d2454c75b4bfb80e201b40358bfb0a4a3192616d2e11cb24b8c03688fb01aa034c037806b185a36140af8835067622c41d2887f070639c272cc06d25c201bc035867b0d921b0c9718e81185a36148ae815f1cb220d419d92e7860e22c2972c60d257d4b86970806d00e201bc76e8d9b1cce1494971c8ef04ae21fa970c0d701a64b8436485b0a5c3035c069868d25bf19ec2d852dd82ba2fca691cd2302b6058468c4d239a46055c6b74f1984b21c4c0a34f17804a006409b4e879e2e3a1473e85eb1d0d3c5e96e8f170bda3c6296ec5ef0bea3c8296dc6230d514b661c187ef25af0eb496ac77f10494b4e1318c3e914b0dd445252d18e9e0caa603c25710753016602826b180d4b3e06a80c5062937ae13682751bd54b361c9836b07b14b2e2bc86a29a9b35345ee826d1a714b26038806d00d6365c623815b1c014b1e13482651c554b1643c825711a94b0e038806b188e4b061348e9ca57f035c0628506a57b3f8c00f8fe8a5771bc43c784350822001c03c52b98246) (ReplayFast.packedGroup 6 0x13349125211897248428bec1e122f93f2e0778fca9ef7024c7bd4c0180ce300295ec2df25792f8621c8be0a54707749514561843a158290ec4c52439441e0749106a3ff04248ff520b85c2482a834c11320d14cbe021809ca29703a48a5532d82f20cf213fc2d304fd3e1e0f18f8690370b5440d481780d2205a40ac03b10293e567ce8f94a65315e499452c5896a4b12871c1f121c52fde0218bf6a5e715fc979532b85c63d7a987c3830fdd42be0fb90ae829304040a4480f8202203a400c0e310013e861b58fa08acf07c42b34d2585ce349294ac6c9261d3ede02692949e771b247db42e585ca3cea994c19b0ae14c9e0cd93258ade198c1b35323811a023c8c6532189b64c7e17480dea6371a4c3f953198d261a5448453178d2e1fca986c66106c14c2617983d8a60f17f4340530585be097a981c23b04b94c062428618a5ff1bac03c441587c2105297ec14f223e061a972c4db03ee1af42d75299846a4a62970c6cb0d85348e6918bf31a4605746044d33821204142eb4b5d8c1218045ae48139a66204a96fc10106291f9669987e518d534ce21c8d328acf04942b34f7b80d603dc7bd52c9809a118c94a52c587c6122423852bf874e0e941b58366a51f04942b5875ea2df07bc48d514da5be09a4983511d809610fc1fe50e389a615a42d7508b88f6184a599c52b0a5e2cca81fc1f307493e8e14782bc9e17188c355881f0eba1f6419a86590bed3c2610d83730d9a0f5a370c08d00d2147c0ee86e125652fe6029846101012fd604380850196008420e48398a82154629788e8894720e4295883482fb05f42a8843900da01ac213806f17de10c4215843717f22fd45fe84a317e2177c5f6c26317d9385e2bf81cc9c13010c88e4dab860e0822692c3551f450f160e980f11fd905f62a884390aa201bc03584310a4a34947848c2b02fa23a42a592c511e905f62a8842b086201ac6928c5b078a0564292817d0252109c06a931b0a8a23d436785d9106a4a3c45883071ebe30ea692c3c502b215442928d25106a08749804d2582b21494094806d00d64c120bec3c502fa05642a8806d00d610e45f9417da592109c06b80c50a0e05f46928551078a04a4036806b0b8e060c625851f106905f6035806d1a4a2fcc2a883c5025205f49818c089ac3129c2044d2588721542251c0d701aa03148a985030a0e0c44251928898c312642814be383c22f4629481408aa32f441e2806d00e22f8c6cb81570aa201ac09484271e16060c95f85c718c23b725f1c55117a201c45f18d251ac2113c75c807100de395413285df1c593586692855117a201c40378d61089e360e1348e7e9adb12642044d6197c6177c8454d2597a215445f1807122e601c40378445264132e615b90e297c70f2c967455197a20f14038806f0aa238046f78be31bee32e497e82b91ac132e6038806f1bde00f465c80e31a4a1be404e829b21c635861328de69a4b01c40368d71021e01bc6f781291a4a1c44132916f04da379c7048e170bbe457470784411c292f8e5e8855100de01c41348dee8aa315446b08bd100e22f8a6b0cd6d0aa22f441e2807100de01b476d8e7b1b52043c96783a90776358481f4d6d88962f422a8c42701ae035406980c500e201b46c181d303a207540eb8d971ada36846d5914d0aa20ed41ab83a30b3e141a8a6cd8303a601b403881d71b563d549804d83884e035c0628d830a0d422e98f807125c9360e5e883c525c21ca48a6816101d600f4038806f00da4bfc6c1810f21154bfe094842701ae0314134850301aa031403888a5094a0c448b9514d878a04a48bc8bd1078a03ac01e87270dee109c06b80c5229a425404f52e5a60e4b92871c01921c54536350807101aa01bc6748cc304d2453466e52e18b6a2f441e2816101d6080a630c52110692f46038806b078a311c2968bd09803023c11a86d897ef039404f4bd1884e00a400c807100d6146462c84090a7e01b45fb8159021e15fc6008c6100d601c45e881291816073407292fe98c320d410e92e09803109c0148019081215fc037807100d630a40368bf7239a12946308c63012212d42e88c39059603d47f681d303b2302c0d38c00a60b05fc41a52ff80d601c40368bf703a6043c0378c2901aa034c10187290e4e1c4438d916f18a60ed41ce834706ae432460052f5891a027a8a6c3cd22a53ad63c58e478f2e11ca722cc791abf09a463e4d2d84d209bc696484d84ca34c22e8d2cf079b0f348a6455181a600941b7875e8a771d5c19745398a72311c2228ece8a7310e42158c44878b0f142be842725c10f1629c83c5109a4b247238d5f0ba23c242c0842700d610c428f85510a7623a40bb93048ba301c403588130b0201b46318bf718ce16dc29088e90aa3173c2e8868902ee23d42a888349abf01c421c8be39abe112c1348eb4909b2f8c21c8539078a2f8c72293010b02109c06b80c500e201bc03692f51a7a360c222844f0a424bfc73b884d1cfd4bd61e28be300e201b497a82691b1d4bd629c83c517c639149808581084e035c062807125ea35248b992ff089e148475c884d909a140a97ac26917c54b0e3408fd1065539165f183c500e201bc21c92c31cc12f8e038806d00d62f8c7228c4717e64c0498b81b70b99391698085390b022f8c97f83c526124c34722851f25ea4b9a722c07100da)))) (q (q (ReplayFast.packedGroup 6 0x519ca379195174151bea2693af0d51519e5b3851116f5215e5c98b8116de2e6c2c386730c36215a1c8c28f0c32185426a857f24f23e4c7ac438f871e0e42a31d465051e186430a84d528be518c04c8eb728ce354423d883927a93adea2f8375033615e499283651f263adc8925467a8ca0a3c30c861509aa517c1ba809908de121401483ed0bc217eca33946928db18c41c980df28d7064c1b25469a7c643b41b281890d021ff43e09188a8cf15042978b7ca8cb15f4944546381320dd47cc83610326066c1c780df0052121495283c124f1517e1ba80a306160b02a2ed45d0a8e14b44c34961a8be151c2968960a8c314bc2a4896092ff14bc2a4897ea8bf257c2988b0ea8bb2d342988974a8af515c2a385311695516e594853112cd51662a2852f1689515e4b9852d130951560cd8572a8a7032406383a4a8a30b841d2544f87060eb2a26c6730cea2ada8f2c7970f4d1446339858f0a224794354544b8d9e49a28e9c6cf23a551263398818a88f2074355544586de0e6c0c98362a88713ec27980dea883066c1b1453d8a7a2652a1fc383133550f6336866f15610d0e0a983428fbb0c6c33a87dca8771d0c3bc52338b0a48cc81187eea87340dc27753a5a74a1b72933c5490a5e26023dac7b50a351f9e93387e6a86f03043e88594a86b2aec1c18b949c2f02a470b536986364da2a19c189038d50c69878fc19f824e32a17c6730cea2862a16c30523da50ae3dc83770fd24edc79d41fd83fa235c195542984ae17da9b5c4d30b5513c6278936aa1a301c486854278bf64a52a12c4e723a1508e7d793b8a3c719ec8f1449389ca124a8b6c1c722da0722a10c5e100be094aa09d413168e14c44b7541f8c1a4a52a0ec0dd05d2498e3669262a837041c11680db0a09506618389d0a7cb18742fe862327c947a68f48648a82f0c043215415860a490a91ec3052479504e296854713013dc619d8f70a8234fd4a07c0590395503693b85e0a8174f54435c36710d60d8aa04c6711691501e01880350a2d501632f8572a80717dc181c7db0fcd0bde18182f70181500617f8642a7ff0bfc96c53fd819616c29fdc31b1f794fe62978b62a7ef0c6c36e8faf278147ce79e91f2a7eb071c0e580f901594fce00f8035081148ce2869232a7e32dd41fd8b5aa7df0c1437153ed8802179a9a3c57f01524d1a9f5c6750d554f9618093c2854f0c041534f0b8cea3c2a9f0c2ff07594cc69988a4d27c229b2998d3310a8a2922418c17d1061008e04a802327ad4e4e9ea8360a5774aec9c993e4a7d324840c053e7820e3f4a9f2cb590a5a2e1a9f1c6692759290e27384eb14854f862998a5ea7bf134c26a938ea7bb134c2d84a69a7ba29a42c18a60a7bb161c2c28a58a7b74f6c49c853d14b54f6e2a78535126d4f660f481c6a7af0d8c1b2809727a93c0604a809706c938369eb8f010b7a38329ebc5b90b6e382a9eac323064a00da9e9c0950126072a9e8c39307ad4f3e0e381cb01f208b28f1c6c923c54f3606e85aaa7971b341c986c2a7930c8c33253c7843e0f629e2d2d70d554f0e8f59024a783092c19453bf8c4617f432053bd8eaa179a9ddcf8104a54e062889380a773092c9c653b78c42190a9cec3771e8d4e3e364938ea1a70dac86986cd27394ed62888558a7670e0c35653b1957e2cc41c18b9aa75f163c2c28b86a75b19ac3368b8ca7570e0c7a346e38dc61a029d4c38322013f4e2bf8fd2a74f06cc16153a38eae4e8a9d2cfaf2747194419453a18a5e2e229cfc0211fc54af608092bca73b0e4c986539b84c631e29ccc01f20614e5e2c386a8a72b14ac5a653938a5e15145a353918ad619929c7c67b0d7d4e3618d8328a64f15e41b79326a7170fd4332453b8a761a6a8e4d1c90d354e2618d8754a70f0bcc15e53858992173a599cb3316494e0e2978a5a8f6714ac5b3475584920ca232ac7550eae1ecc34d86550a354c3698686c2a703163c2ac537f81b60e929bec64f1f853ece7d9855ea6f70dc424a53798d924cd2455c17d11554dde173937583de0e8a9b9c10301054dc60c4918ca6df00cc0108136a6db00c43af536b89f2037a9b4c12d06554d9e33a83830d554d9610680dea6c71b3435f4fbf9f7e442a91ac69724694d8680f8fd120494d7e79e9188a69717f496d934b103d4d767e086aaa6b7041c28350d38726434a9a2c6932689471e8e3851aa5b719c496d53599d4237d42dd8ea2a6a7084c19d83d6a333150c8cc501b8a1a406a409c50d203619a49a947e590261f929abc58f17094d562c78ec8a6a73ecc3405351a5fa061299bc30b0589434e36693368763434c1d8534f81b208b29a6d18d1f7e40726aac4030bcd354620382510bcd353e6a78d550d4e35429a5c7ff20494836311920ca693079406f5347880e12c29a2c7b90ffa40929a1c693268319a4816533f860e474299ec2dd06294cee29f852b161d4ce629f852b14894cde30886c4a66b19ec36152bb8a7e15042958b4aa33314fc295896c9e1b19c412b8f0a9c271a5c8cc4d299e1a16dc2de8e130a3234a2786d2bb1e1a16e470853338a8214ac52f53318a7e150452652bb8a3235942dc8d26a52715f4949511b81ca446a879c1d721e51cf60ed873ca2af03ec8ab46e189861b82704c0e51c114ab607792ba9bd737ac95652a781164a9a90ac0672429432e07590caa44b) (ReplayFast.packedGroup 6 0x3b5aa46c099291952860fb8362a93f0e0c1bf89aea93b0dfc1a6549ba2ce15c2a4cc37914453c960cc8f24a92f16c42b8549585ba0b8c30a54758bc651d4a10c05f0bc1441e0239106847f08fca10549383da524608e814aa91f07bc3af51838062460aa46c3ed006d522e08781408ea31d441945489834e06b40c351bb8cea46eaa43c5292435521658583791595520e1bf83aea8d706542b75293a52651aaa40c37f14f151fe01e8078a64b092c9a652c7a64a305c9638e22a8fb092c13b547b82421992a3cc0c9018e0e8aa3bc54113c951d630c90570bc5424602c9090a8e727a429f8a08a8bf07d40c25325a8be4c922aec55d0c2951c6266850098af3abc62b82691ce551ae56c8387152951a676385bd1bfd519e1bf8fc320820d3aa30ce671d4609a4625545f84de098c6114907922e241c2c188fa913b228c295889ca8b714ac47d420da8c2516a0c8c191026608340e1545d989a3a941348e68a89b07340e5820d0ebd4ec60559264a75b0dfc1c18a7ca6cb08742eb535986fe0d2a4aec37912b94c9672792c718654c36193907ea573017409b529387060dfc542525986fe0d2c82086aea1ef1d7440f4fc18afa458208cc119023619926a3c6930c364722691c66928992dc606580db0459086610c9364967f2cfc727826d1865290e2bf84ae92ff15e42b64961a4b2409242bcfc126cd157642b86190aba17842f1805f049e25fc2bc83ed1486135404c863301aa036401b819912c125fe1f684d501320dd424292ab0afe49e41718315018a041401b88a5022e07222aecd470c3213543198251049e215c30c84d50132035406480d905c60bb4177855d0af2120c01b81990a2a25862d8856e8abb0dd416092790a0a18642378029090a16bc01983f50ab9208e11a873c90270dfc90646a989ca3ada2aec75f0bbe094412785fb064e1994333855d0c1a1a0c343808321ee05440de81c10d52208c0c2896112fe163c7518ec9075638122aed27904921b5419f90f7037a15744098d23060e4d647278b711b97095c5ce48138d021ff43a7901d271a2a0453f8813150d157619f855d28de0c1c51d8a41102628e242bc6190052351c6e588569e4b14542b74f0da5f21fa275bc61b23a13a2e34090252759372e055927908fa0b8c18a80c704424a4a6a3c37505860af405190a290af00a41ba857d0d46458430c824f04a2215a694c37922012dc65658aad16e22a12691cb1f16762b6430d869324b52dc634b837f0c363d1a521c4d50132290a59fc26b04ea308a516ca15070e289242bc4d50132215c2418a2d1487145401b80d50c6528b6241857d09aa026431980d5006e06642b785c90cfa4ae4332485789aa121401983f5064e19f4332455d9d16393c74c8dcb06921446516825714250e4630d902c80530dd41478615072200a40cd8579264a42bc1b240298aba0a3c30a861909aa3adc24283f507da17842fd85e7005200d47ab839101320dd4288863128be519c7f480a305820bcc96f9221020a215c34e946b0c1a2cfc18c824907da11bc310837516e2290c32387e90fd61d3c3e08737261a3cac0e18129065a29747928a18948713ac52184e71532351c5a04b718d2a0c646918d2915562dc46a3cf2520560ca2694c61b2485348e5358a49143a348c5294b3f8c1a17ec1f68d290a7e2a7459f8b5109ce186c12b8bb723a134a65c88b4f15762dac691c25707f6139473c48578d461b24a354511851e185430c84d51d6e121401480990a220dd431990ed0192215c1b245118aba0e4414786150c32135475b848507da1784010862106ea1a8c36a860d0d1218cc7ac90ed09fe032406c82c106ca020c2d78189034e06b40c389210d52208c288897f9a4625b429f89809047061ca2e46a9830e348c69489888abb0a3c30a861909aa3adc24283ed0bc217ec2f38249005225fc1c8809908de18841ba857d22c21a8ca3486cb0632351c15c82e3062a468c8bc81c90252062478686951a6616049d8855d0f861f1c7d78823065a1aa433a8a209a8f0e4475b897f051e186430a84d5090a0fb42f083750afa458435186cb08de351c16053b196f62cec30d8f3d860e490a786d3b11662299c55f83072201351e19f85fb0c4243b41b281891e1a3cf4a388365035a3a6c28c8d46a8e314441838b28a8df0c1c51f4f3d8d2a2dec8c4861b1e793c369d88b97157e3c345cd4eb787220a3c30c80990c2a0dd4055857f1aa249e423d82c305c6093c18a80c5020a00dc0cb81c892ff0a3c30a861909aa0dd475b857d0d461b2c7ac897ea8db28dc1c18a1892ff0a3c30a83910c32135424283ed0bc20dd475b857d0d4619fc19f846f12fe0b02a34c3751f320d840c9907892ff1b2c2fd946912fd4fa639d872492ff1b2c8768365034e06b49f4897e9d6f0a3c30c861509aa12141f683910cfe17840148f5706ea3adc06480a30582488496f946b88ce183aa33c36128c71aec332530d83120d6c2ae858126193ade1c8828f0c2a186426a809906ea3adca2fc63101be0e6ca354eb78cfe0dd436a91a910ae43b41b2485786ea064c0d980df0f8b0b8c1604391851e185430c809928ca3adc1c89465051e186430a84d528be0dd404c846f0c42518c242802907da51b41c785e106ca17ec0c4819301be0c24160809b03664dec42b850d0abe1f143e387a11046)) (q (ReplayFast.packedGroup 6 0x16d428247838f121e0a8bfc0e921e2122c8bf553b83be522aa9cc105058954de0779174aa6b15042a48990aa6704e40c15531844e1762a14c677285151f6815947c8fb70c6c33b8257278217dc3ed874ca70f0de479683ad04fa4e1aa97c379299f1a5c7a35109863a4422a50c39307a94ca634a86dca5a7136ca674e3188fa4ca2714c1f12941239612b88e4983b38a49698c1c9c5338a413482651c6138a6714826f1cb554b603180ed05920302a95c035005a009c00f836f272554a69c791271e75549e35082c0a5630f8c23992b107f9530602694c086970e1c190834aa7234e441b355258cde4932284c6230ce2142256bcb3915ae0e1c549552383aa03cc38445518cee095c2a852d58996108a7e6cf2d06f23f32715ce2b1c7e3a941318e689c5738ac13882671c9d38ae715826b1c4549d696a9274aa43173c08385d2aa3f440ca8ec0210105546e0198150aa3301449dd55178c3a4742a8ac269199500fe01f8078a5bb059c96e4d8f97e210e46c7551380760272a88c1130281543e089818caa1b0dcc0e4550ba4520a62a84c4d30ad24aa2a83c4d3255122de0e9815b116d09061208fe8aa0b48a47d5550386660512a80c3e5097a104aa7fc03b00f153f606380db0a050d36190834ca97f07d40a748a3914652fc5ee54fb811e0234653530d806a00cc986509383a6424c09f54f982aa31faa7bcf330bb10116022809ea9eb0dd47e054f38d9e176287fc0f321fd53c60809032a79f4f3c0f381c6a9df013c09b54ed89a253ae1f88424a9d3483496bc30725ad539e171907b1eb1448e2189122a9cb131c31654e38aea167c2b754e185da097a968c12d25a14e162ce93850ad9537e2698484925f15242a0892ea9bb28242a189308f9b16540c6871b0f990e8631185fd074149ce1bb87e924e51f7e3ef8820a97b120c2b6548d80be52328ebc49d23ad520e367868aa8b717d42f68ede9fe3079404a81071fe1458e0de9162a78700f408880eb031a52f403c52f1884a00d412e52e783c21484a4551d589864aca8a4c4b70a4a4aca854c10300d607dc85450f1897a0f942084ecd88a2444a6c2c11103a206326b8c445091a452268bc5b903ae432a616c3c307721a8a485c1e121e1228e0b0815b1a2d227648587788ea30cc43a88835113a153c47a489d89461d440be941f11911d462518853066201c40368751185a1b247b485810d86228c06980c525e11d4619885350a6e20f2251c839066214ac198889d10a6035406980c500d6219c47a8c2d0b72150c25191d51ae222c418a887f074a3b343bd831b0ea24b9c3ae8fa904ca30d26b8d1d511623b341d747e18c361f82451c5210a3e16e46b8489da8b60cc2442c66306c5214ea6e867b185a228c32f8d850af215bc0c491b30662214c2dc88850cfe4f0ca2d889d0ff21d8c3bc9482a9bb20e446853c3866222fc616867b1186161c4584ecd91620e0c43f4c079d9a17d47624917833624461b78362910b20e4442490b8ec623a2483d0d30ad923a618e834c91cb0c8419a4885910a2346a6d88f4916f03ac100901100f1221619888851859228e19889070b0e161447248858cf6221445185431069228e069806b0676086c9a848858b0e516a429c87f0b0e22423fbd36721ee3ea232cc15702aa303a2f8cc230bea311a2a8c32106f20cd2293c24904fa0af2198c33101ae03543198551122205f4a0f88d086630cc4488890b0c0230b42c0938f122e05f4468890b0c4601c4036860d1b621fdc78d4331916e035c0698609121619ac92687fd10061fec3ef87592786245c3668885180e1964198833506320c8445183931f42498c36285690c250cc645b88850d9a035c069837724c61b1447483311f26158c309433181aa0314038806f00da0c4442983011caa35fc5d985f10a4e0cc43fa4659980e2214366890b01ae035406980270bee196419a83770c261b0493186c50c2a19842b485631f423e4c14c53c38cd649343fd8f310c4648349e194dd070e2212a6ec853233e228a9e1c609060218749e148b7916e031406a83151216537441c8910a9bb0c1c038806d185a16049c789170c463aec3fb8d92a9b720e42958910a6a71b449a952ad896e4ab2a6cc15529b14f4636693d0948702ac521544b8af6512aa2ac57928a93dee0fb8f7a9f470db47d145618d9e15828ffc45723fd4cbe072932ea66b1b2499a4f258af23c9257fc69315fd2436033890c9fd701947f548bd86e622f28adc0fd22b54bee03292fa9cfb099473e54d983a6522a8bac441008201e2404c15b255a10d47c48809002600148ba521b811a486aa6bc30b0612037aa65c6cb0aea532a99ac67b0d7e0bbc99a51e9a3d24932a6ac05d0811534e2d285d4a9a308aca6654cf85c6481aa66c397072a037aa65c59f0ba94f461b593d0a99316143f7533781464cdaa63c05301095316a4a8310a987024c04c84ae824f197c330812680470dbc06680cf074a008aa60c0f7015952fe0b0815517e152f638d86eca9770dcc1119178a973143428d54b786fe2502a5ac1f7074552ce8d681e903de0722a58c24f0bc552be0f2875ea95b07340e4811720695216a428b3aa95739741328c42a95300dc0cb93d6a6bb0dfc9ae901ca34f16048d383ae95ff1a5434b8afea94f09f488554a58d3e07329b6d36d0531528e7618ed30d4e) (q (ReplayFast.packedGroup 6 0x3f8c00f86e12b973fa463c46e1ab8e2f1c80c8c7502ba31c40f68c7302a6031c7f1805118ee0b5c37082671919572628f91d50b322fe63e8878e8dc3059c5e3815317f2320c043845b08c6321464480f30dc1571e8f3816703ce31d2ae2c529082d570e06c825eab830abc18855bf8a4a31c2adec1f302a156ee2698c8aab73409c63b50b7820a42daaccc4b507c611ca95ec00b027d406663f9587203232340bd90b118ee09c495e8c7cab271164a8f55918c723222ac3cc7920323234ac88c8f2b0e31f4ac98f9f2b2b099c63b5587a032561aac8cc792b22566463e559185c603fcad08314a03356546429019191e5644adc559588b65652adccc7f265631f2acac0ff2b293c660ef806506660034381900f0e5e004412c400d8016003478c52a1858e0b7c1708c79190208d419982590e264a82adbd597191151ee08f947aab6b18e464655b3990e53b46425583877642baaa9c15302b6052c63855038a5256a27adc1f70d7a1844aa985b29e973ccc6418103010642cc7a58c77190a098cab78c7f18fa1e3c8ae8f892a0632027a5c05118ee098c63e8c7f0202021c0bd8c7504ce32340108f5b1e9632227add583096a0244079845b1ec2021c0418c8323de00849578c8f2b6631e403382d918fe05cc63885bd087a074c7ad55b388b62ebc20e55b180d6040406f55af855e0c3aac5c1d5059a1bfa972c08f05a61c0a847c2cb05a231f48478c7aa2f30fc47a547ab886203cc0fc83e500d212d404887ab18fa0904ad787990e06073c0ea81d703a607446408c8b18e231cc25a863d191e11d42aa81a325ca41be1b791788f57562cad8815322e247bc08080f300d212d404885bd22461e943d586ff0e560b1c8378208ab6356c4645917123de320c08080f3096a3f8c00e91230f521e348a4906518e156c68b891ef01e612d42dd84ef0f521e3428f90f0ab5f56bc0e981d118e231ccab89492ab5f09040348091096a03cc37f87a50f1a43c407984b5224614948f7863d18e21184a6395650c1e323c0b980c901963da43194241858e0b241658c7b048231e2abbc1e103ba55daad6c3bb18fd56ae0e995a982a231c2ad3c4bb191d569663b827118f9567e01a841ca153130c8548c8aab23564463c959998fe42c41318c76ab23406464782ed1fd2007cac850198c424064638959918fa564cacf5599ab2645c464184c52b324acc3c886df1f3e31dcad282df2b45569663c82d90bea08c412c8c7f06660f2c8998c80ab3f03fc04384632b35406607f816f20323224acec463010d406664780ff03ce567463e90190036567c06e95a3a07256861e58c7eab3f01ac844908d18f2052463d559d8c7a323aacdc63d1911566629290a518e1565e31f8c7cab2b021cac9c17b18fd56467b78c7ea7334e64041558f88aa5592ac6cc7b120631caac5c1d303a255deabb8c70ab133fd4ac3c63b19195616135826304d2323463b8bc70c7a3fd464450a9897a12dc6438c89013242a2ac1cf7f190d560631f8c88aaff55d463f557d84de31daabdc1732af310e45e35575aaea05c463a81d12aef24846395575839e053a0a4c149191a099c63b913b18fd0526ab9845b02923212ab9c1012a4755c40434149a2e2320c080808f05b2019c2fa84c507c2429463a8c7f029205cc6408087084e118c2099523191155c60b98c7eaadf17d41f084c5083155b615c9090aab3114c95754dd86ea028c0e6549fa7c2235c9e04ad795ae2c241bc8ac89aeb2b5c1c1837f1505270e4b489b113860e1c4ef4969a93e27041bc89ce92bb250c4ae896892a335cc2db8d749287250c4a854859812057c6b75293a5265212689ca91070e2b5264ac15f02ca059c6894c9199220a8414e8c949923324414f8d7c925f24bca6e546b8af251aaa8ac57f0951358ea8a8d63091a3222a8ac48f0912321aa5bc4d9217200d4212545d83a614940a2505181c641426f5ce470f4d339626c8424997f3fb497d8c4d80261042607cbd31c7e39a41328c4c97a72f4c1368267182d2f4e711827318452f3e10a85d297972f4c6078bcf04d62f2a607c26d04ea32fa5e9cce52a2a2f4a59fcb3f28b9250ea5b8942980b37ac6028c0ea92f19941ac86189a9b0dfc1c18a809a8716bca4b80de983b353460e8be904d2350a60ed55904d62f6a5e6cc1d2ade2f34ab68c1d2ade2f3460a54818706520257ccaf915720de4595556f983a09c41398267184155b61358c10aad7187c15555698d261a5c57354098ce65022ab3c1012acb014c04155638202021a24fc49f0ac6541a82ec05d20b9533e1bf94ceaac311442f048ed8a5e1504476555f8132025c04a836506d21a843318572aabb15f48675275a4ea4c3aa4bc0d1019a026404a9496aab7024c04b869f0585556613682751a7134c6150829f1a61555e0178424aaab18748f64bcd84da09d41398e2097932f34aaa8bc9053a2f3aaaac29f05423052aa9c5b10aea15caaa8c3871ff1553e391879b08e955363c68412aa471e4ca915097812e0254609c36b06c9205e40b909725452f365e68c13054630c2aa5c03500660c9a0d0c033051e0c948cf86191f3213540d08484aa9317f4921554785de1852876c4d521d9551623b8612aa8715a47b94143821e050a11bc231046e0ca2803c66f200e4e32aa0c7110e5243fa84dd09b21e154fe11185d2aa7b) (ReplayFast.packedGroup 6 0x1054308911918f6320404781d505a61c0c38086ef22ea054c0ad8c71260a419463c810d1801486620a84dd190e358c25a84eea42313640a282e3246e56c28d0c2ef20bf040482f4f4b88c60424043814500d648dc80b8c8f010600848d08c791e96440c6424f4ba03231d40a987871916075cab98c710a523d2a8d0c10908c64e6280bc2e3202d4566131826b18ee3fd46465133ab0a31f2890c0eb223b059c03c4ffd9ffa078c0eb8c8118ea56b48994ffd9ffa424e2fa87709ffb023c16a84c500d2105438487930dfe1bac21a8145100e57140038c7100f2054c0a74ba7882a01a480c917118ea320c0eb84291ff9231e16a82808edf1dbc3b8d30518f11dbe4638bc7096e105403481450bea323c26d82e31eb244643528c810ede423406f8c7b012a08d439e8c728edf0b5c0368c7103be0ccc63f932b259e31d41d4815b07161dbc3b88711257a0302463c145203231d491b87ab190e134c84495b118f20b8c2fa8c8e8f0f040c266806b028a1e1c646923701be2e9c84982ed118d424e63e8c8d0c76323a5d3c4cd0206051464692372112231e12a8c788f0f040c26683df190a406463a806b028a1e1c63e908d18f648dc06f9089224e0b8c63c8c81191e07540a48c710a4a3d2a3c3cf331fea040c26683df190a01ac0a28c8307c210ac3c38c870132037c63f8241203231d40788c7722b231c40e985250f7a131464782ed27351ef697d84108f0f0f7c6428c830856090480c8c7501e2040c04884bd18fe456463881d30a4a32fa1efd11100420f7c6468f6b087f00844078c7d0482406463a80f107e2321c04883eb190600cc0a28c890956358c25a85bd087a13bc46387a52b561bfa1efd11107e2321c1f58c8307be1ef46448d63096a322421f8415203231d42de84ef0f521e1c88e8c771ec6565a3ded11102065472370c145058e0b3cad88c7c84ab099c1358c771ec631f20e7c6df2531051612a8bc7039e109c0a28c89018e559421e8c8284ab073c0a2844b1911073eae18c79028a32240e784b9191607dc64081f518e20ccc0f58c7503e2468420a85bd02ba4c5484941cf828a322420a95c318f2073c5d38255224231d490c86e1190207cc0f781f718e2468464585bb02ba14847f6814105b21c5c3d687bd0faa13bc2a992110c361ee433494468dc30514644841504aa48648908c752b8631e403381cf05ae0304395921d18e207d464585bb262a1b841045315818e03641d483ab062a31f2370c1f50dc2322a90ed5c318f2019c0a28c89082a48640e782d70e061cbc1998259002205747f55219828a322420a95c318f2023405d8c7303da07bc0f88c711902322c2908f18a243051464484152b8631e40e7958703ce07940f48bc718e231cc8d08c81011a0b5c19995c71fd5105607780f32ba1095620a8c85028a322412a8bc7203231d48908455190616f420a8c8529da05146448c871ac60f8c89dcdeb09dd448620a8c8501b6108a12ad1212b86095463c5121882a3214ae18c7901b644ec64190fd224144eeae381451912570c63c8067039e45d437582570e1a1bfc046800b18e604fc0f68c70a24309b4646462b80f2001c20944158c5610525e8c429224110560a28c89082a31c40f38c7503ea322c2dd85d70862147c5a3462b828a322425b841518e207b4639808d039e570c63c806703ce31d407981f319020b5c06087d10e061e340fa8c8b01b60364213851f242248743528633191d10560a28c89096e570c63c8525082a31d4ac381e503d22f1c6398c8101de3ca220ac525028a322421884b72b8631e403381cf174e03cc2de815d17a21c5c38887930f5a1ef42088417243a13bc2a9800f0c361c0c1659548828b570c63c80c7028a2f1c80c8c750c56323490c8c7d04ce31fc63b90b32276116420a8c71190a1e3c7c48bd182ba570c63c945d17a2575220ac62b191a05145e395c318f2109c22c845f190a320c2f784150a3e149498a8c8aa43318ac64695c3209f09ac63c462b828a2f1c80c8c752b8631e48278c7d059603c4315504f88c6036c06380d90622454c28390c529f918ae0a28bc708c6031c315890d82a6021a315c145178e118c90c8c8b0c5624340468c7303de413a98ac1f518e148660fb904e8c57130c3158c84a09f570c63c8145178e3fd463b8463018e03641318c7f010e31f498a915326a6183a486c145178e118cae18c7900ce073c0608f89243231c44868c8b03ee07c4640904f18e548660639522a2b305cc043490d828a2f1c80c8c752b8631e48ac91a103de3204290890ca2b3073c8ac4145ab8631e40a28c8118fe45746af462b898e12fc64795e1190d0516aeb8c8d2b8631e40e780d905ae051463881ed03ea079c6398c8b18ea023407595c72bba31f4aef92190e4a18aa90cd5c318f2019c0e792190dfe321c26384c3191e321422b95e187e24abaaefc3a922a55776ae195db84d231e2315c5b904110516ae395c318f20ccc0e7862b209e051463981f12bb31484645462bab8631e419982d7039e036c06c87151f120f6c132826918ee31f463f916b22a63d7c15783a918ea31ec1c580eb011e08d4352862b1eb2323aaebd5c304da31e2aeac3331901574e07880ed2ba331d480c8bc697a3073c0f981ef03ee31c48d08bd11915573eab88fe2ab9b3ccc2f246e1818e03640a995c7178e))))) (q (q (q (ReplayFast.packedGroup 6 0x31c413f8c85031e1494794418f84fe3214012802b028a12cc25b80df1912040c9a94121aba60054647862b18f201d463881d904fe3214086814501ba0bbc1748c8118f60ccc1a481211abe063c2618555191618c42d940158c5631e403a8c710fa6205c63e95d308ea00545e383330e26320240bc7d304fe32143158c790bea01d463882dd18f6149495047d384fe32143158c790bea01d4638810d004a00ac0a287d301c21054ae9916501be322463e8333099a13246408c7f1916321c1dd90e1102d1f4e3158c79226601d4638862b18f2005463f8333190209fc64284c503b202fc04680650e0e1f4c2fa814507763e3c1d24231a0ee321a00ac27f190a131403a8c7103b202fc04680650e121e4c38386df0c5631e42fa810d1fd60964ac28015046231f42098c77084e01dc7b18bc6a2cb09fc642807518e20434012802b028a038420a80df191213342648c8b22fa321a6afc27f190a01d4638808d03b2043405f8525201d1c8613086148e270b846af4389819610721b4c07518e20094015814506d109fe019827f08490da68938109190242241998c7884ff01d463880bf021a12cc26b84d10996322c6438c8903c2024420a83691fda09fc638436980ea31c426b95d884ff09fc8f38bc684ff40640ae8c7484b71c4c94c41218e420f6c3a08235066609fc17f838880eb007409080c900ea323c1718c7d05da31e413495cf178d01d695e812122ba31f416f8c7900ce047463982e119020b7463d8349023e0da412d808d017e4a8c3809165190a17d40a48c7f178e03ac03a8c7502e225628b2c12101ba459295ec11d18e604848ae8c7d05c2320416e8c7b06920b7c63c8235017e400c142515dab0a391663c862b8062097223ac26318ee18f4ac48c8884b7048406e811d18e6009401581d103b631d4640901924160bac7228bc6824300ac01281450c56037c07084751902096c63c8067023a31cc04680bf0066208c6468121190a1074213845308ae116c6418c89178e01041348c7f18fa0eec905945318ea074489092190dd6322c37f86bd2b4d04860158025028a18ac06f80e108ea320412d8c7900ce0474639808d017e048464785f52b0a131463e920b18ea074463f870707761f4ca298f8f8d4a18b2090c62b08ea3204319811f0242518a315c62b08ea320412d8c79082a2fe46448c8f2b0a31f43cdd15d18fd18aeabf84b3019611d4640825b18f2019c08e8c73011a02fc384879b0c56323cac28c7d2b5a0c52315c4b309b2136c26a8c8519163e3c643447584b631e4033811d18e6023405f81db0c562fe423a84b309b2136c26a8709190a322c643879b1f1f155c7c74823828a09ac1368c7d2b622f1a23ac62b17f20474639825b18f2048408f8033257a11d44118c8688eb00cc315939b19ca32145fc811d18e6023405f81db04b631e4033811f02424af4384879b07ca051423a85550cca1ae42d9539b8c562fe408e8c73011a02fc0ed825b18f2019c019811f02424af4384879b1916511c643855708ea0f949cd544798e6208e0338611104631ea95ed2bd1916130c9cdcce519094e6663e935384d22f1a95ec6331f0f1ae43324bf9804a00ac0a280e1082a037c2678c888c570474639825b18f200940158145191e18ac070841501be322426584cd099232146458c870aae147c90f8bf91f0d18ae647811d18e6023405f81db04b631e403392a30e121e6c38387d3006618ac64593530bea17b46428c8d29da108495e8c8708a632242ab92c519054d4e35380bf29c918ae9518033222e321463f825b18f217d4033811d18e6023405f81db0e061bbc3c694bf02a605ccabd862b178d4a8e26284c12b6502fe16380311fd202fa7add2a3190d1c8e1328c76817f31e41688c7b05ae32049cc835d26a60b646478145017e322c38ec6bd1eb614542d940bf98f20b4463d82d9191e184464382d719024e641ae8c73068e0b2c63e814500560b1c9a995b1178e00949058c75017e0434019855725461c7439186ef0f3611d400383e5190a4abc2139120a73331e41658c7d028a00ac163935305ae320401280df05a231ec0188fab06160e729a9cc7905ae3204163814526a60e9c16c8c8f09aa321c26c8c8507ca136c64582d118f60b5c64080bf021a0d1c1ae8c730aae553c951535385b218bc647508f85b2323c0a284cf211d486603184b9082a051438186ef22ea054c0a791e69bd712ec26e8c871ac648641f18deaa62b00d421294ed19ca10846438c8f09ae322c25995b508b6114c5e38c8323de16dc1f18deb1f354af622b9102a43b12ec16d8702a2ef019c63d808f0dd61bfc63f90939902077c63881db18e604740ea8c75028a05c40a54f5f8dd61e24213845708ba321464183e11ebe0b8c64784c50bea104a7afd15d19021bc439591531ebe0ea463a816703aa08025d3c5bb03ae321425b8ba70c4657225d3c5bb03ae07e42c08c85096e137431c8c8d0bae147cae4862911d62e9a600cc83190a0f8425b80690132109c20a814509a63004647921d18ea424c03581012b62422484682e118f231ec64085f503aa5534972509381323004647921d18ea32146418bc7212612dc20a9176a43b137480c84669803321464182e31802568c63a4c01828a134c17195b118022f1a8bbd17702a6056ca5f8c70980301041f084b700d2) (ReplayFast.packedGroup 6 0x1744081958918fa10fc63d814918fe31c41998c8105c2417a2e8c1030482323494c826b04ce31ec2cccc7d18ee10fe16e95c087bf09046469305260656921dac3110536231a1b4d5bb190d095612a84cb1912096612095b484ab0904646923700d6003412a8c7d04d609c463c8c7700a208ec01b83eb0bc109561208c8d246e1b8480c8c7500d60514080908d2b62422463d82e118f2023c11a81491902019c12a8c7103aa11641998c8904b21054397921c848316642e88c8f0482321422d843f255d09061ef8c7d048216646448415203231d41da8c71001f12dc0e9815d086214941b4800f197d17461ef8c7d0b32566a1b4c15d08620da22cdc45b175e108a1efd2370b360f7c647459b8b32322480c8c75028a484423a8c850f56321a1efd23707be45c464185991912406463a845b190a2e9c3d58c8b1802321a1efd171190604041da8c71121a166c2928521190a0f7c645459b8b32322421e901918ea16f425d8415076a31c40e98b470bae0f7c64287ab07c21ef464384d30dc116662cc8f4b18f916662cc84630206547a2ccc2412ba617ec0c78c8f08c60ed4638901918ea040c48687871916131c0e98c851ed614a400f805325f6320cab7825d18f111d626a82e32b610ed600681452ae2052a1b4c1d30a4a1ef21a4c4b70852436212dcc7b03aa4b920c7c25b02062f1c0c78c7d2bb609fe064825e84b7063c12d8c7c817f075405f425b899e051412d8c7904d245645e3425b85da4a320e7c3eb2ab1063e1718109191a133c0a28f59251a31e463f932b22a631d41888f93028e109c231845d178e320c075816700823d7c03c41478a0615ec2834121ab4231d205fc3ab041101d60849016802b2f1c00a807518fa01c464284bd190e01bc63c8c7f018a12cc1328c77197217447aa849b0a09005691b8145002a0b8c855407580de576a00acbc718fa09a463c8bc7002a3f5cabe401585da576a006c14500560094019807518e209fc642801518e6048c092800d0966131426184bd096e323c6458c87191215a424286650d723d448718c75288613dc17682e302ba31e463e878726a500360e78c8f0c5631e40068c8b004a00ac05f8c7520324b4c9cc40bf828e073c6478121001a322c12d834900ea31c405f810d03a6063a0e7c00d1916051c12d8349002a31cc13f8c8500ea31c405f810d003a0094015814522ba31f485d8c89039e31d40e98809178e56c408084d31fc6321c0a980911fd9073e0a3800d1916457463e834900ea31c43158c7904b602fc13f8c850bea11d20a3c3490c5631e413f8c8500ea31c405f8147076a323c2fa8f1919020b84899414781ba0d243158c79001a322c13f8c8500ea31c408680b1082a574c6448c7d06d20b8c16e8147191e31ec38a85f5039d0ed61a4862b18f201d463880bf021a0bbc1748c8118f6077c199909c869309fc64280752b7d0d0e269954284b70094015814501c2105406f84cd19110036722807518e200341998343190100361a48c7d04fe32141da8c8f0bea096c03a8c7103c214a405f810d22ca003480743438b3231d41a48c7d04fe32141da8c8f0bea096c2c0801518e601d463880bf021a051463f83bb12060e9463d938f011e0d0c07592df178d0d0e0f0852906863fb22ccc34918fa09fc64283b5191e17d42cc825b84fe321403a8c71021a0b741708c7b19020ccc12d890a8b3301d46388599082a459464483330f3632022ccc27f190a0ed464785f5069231f403a8c710a5202fc23acf19190231fc1dd9038876b0d2463e807518e2078413f8c850a52005463980bf021a05141718bf90242403c1da833318ea32041df819707390ed61a48c7d05c62fe403a8c7103c209fc6428529017e04347f6900f02b653e41998bc7234232021a4c07518e2078413f8c850a5202fc08695d304d22f1c80c8c752b0a323c090818f82ba3fb2090c08f01221f4c63d401582420054647862b18f201d463881d9011a09fc64280bf021a0094015814505c62fe40c780df2b6204140848bc718ea32240ad84b718fe521c7f58c8b0666560c640418f802a323c03a8c7103b2023413f8c8500ca02fc25984d509b6133c3848c87191632243c9818e82430054647807518e20764046827f190a019405f8c7d2ba611d438487930242135426d84cf190e322c644818f87ca14a42188410824331f4ae9807518e2076405f808d00ca11d438487d50e02400c3158c79031e31fc1998c8102420054647818900660074012802b028a1c4c645871d18f60d243158c79046a09fc642807518e214a400a8c8f03b202fc01981450d4a1ad42cd85990aaa155c6438485050a0d1c1ce83bd076a31d435185bb0936322238ec27f190a01d46388145031200546478c7d0242063c3158c790666320463f8713191614a4ae981d9017e023403284750e121f54380871b021a1c74352859b0aae1f4e3088c868e3b05141d38611068e3d6a389c02b004a00cc00e86bd215e0e9c1da93d50e3a0d9a23ac07518e218ac63c818f0666320463e8121002a323c0c4827f190a00cc00e80250056051426184bd1916321c35e861106930e9c9ea92be831f31f4090862b18f209fc642818f19020d248549352869331f40c78c812ba60054647807518e20764046827f190a02fc086900f0a524464645418f8242574c3158c7900ea)) (q (ReplayFast.packedGroup 6 0x1bfc38186eb0f1a45d40c78c83000e00147f58257100e04fa11dc08f011a56320c7c06101c205245e3844b00f1002e0068c7100c203840658149178e018c64081df031e31f40848105191231d40ad823118f20ccc1368265191a002c63b4231831e4c1463e418f82922f1c1378269031e31dc11d8c78831f01840648149178e09a4ae5400b80161bfc7f586eb000a45d403c8c83086a04fe87e8c84801701840848c89001a31c40708149178e002c09f85df1f12320c3789174828b109c7bf400d801a05140a8414789920f32030c061028e31e40a4935282e3171c1a1414782922f1c0308121a60655f2030cc7d0ee2051c6448c7d024201c40a2823100c212ec25a8c8f190e0b8c04c80de80c308c463e812100e205140308c8f05c648dc06f406198fa01840b88c7b05a2051c644841502922f1c0318241011e1c0c39792990e0e1d043848775046a063c170862d050a0e1c640424198fe31f48959092846305c463d823505a205245e38c7f028e322420a8c7d0242018c06e84b309ae13646458c8f031e55d40f08c70831f023c3838741076905c60a48bc704ca16620a3cc7d028a0964646812109961b8463c817108ae141c0a3830f02922f1c1328c77056e31fc8b0833e82e3096464681210996115c12d412180c209646468c85046209040c78c8f02e2048412dc1470715048622e8c8307c205245e3845d1906010421384c508261e4c379812082e31b7c12c8c8d048208c46428149178e0da464383cd190610bc6428259191a08c41208369190e0f3464183e1031e323c262806102922f1c03184130f1a1e6c0b88315190231d416e80eb04b50f3622e8c6082e3321412c8241031e323c2628c8d046201840a48bc7028a09943cd830f18ee31fc64082b70b9a141c116845d02e2320c638852507c20ccc0ef84191f16484a1b4cc8504b209040c78c8f098a01841f2836908261e2c8018315061e0b7414d8c7b046a231a1b4c1492af109061188c8500c205146448369190e0f3463d8097211a422463c842d00da31c40a48bc704823f2c16b862a8483074c0ef8240879b32140308149178e32241b48c8708661c4c63c82d1079a3f2cabf8c708e2708c40a286e180de0b7c945443386d2321c6428c8908661b7e8198c78886701840a48bc720ee1e2c801823505a23f2c8518c7f191e424c46382e120d90da66428c89096e05245e384150462018c00681450132422463c8369085a31ec18a90a318fe0b846478c8121264b94397881b066656a2216c145259e42321b4c231028a02648448c79190a01841b48c8f05c6037c0368c71079a184463d43cd896e05245e3841500c631fc1dd8c8121260ccc972872f25310da625b8149178e10d420a806100c600340a282d904ca31dc63f83cb077631d464081d5087e31ec8bb92e50f1a104c003955300f108c664280dd079a0c5484184b300c209640a48bc7085a31e4ad08c7501d610cc6448369191e136c26a82311916321c3c68091242a18aead68c8086d305245e382d904ca31dc63f82af077631ec8498ffd1f960da2219c149178e568463a80eb0966037406b80d100c600340a2818f215613248478c8f1916321c0eb80910e061e34a81921e846305245e3818f09aa08c4644442da1061a84130902705850f3606e831507170f3463f424184823202030d30518f2096464680612146323c2fa8c8507163dfc2168c8923fe16b42658147095d10b603090a3191e4c1463c85f5190a0e2c7bf8c8702922f1c2168fd5190510b626e84c1008211046b192b08717109c12c8c8d00c2428c647845708a6320ca768c89097610540a48bc7028a321c6b18deb07c616d42de847318ea1e6411686ef02a645d2030d30518f209646468149178e018489b8311191e037416382e105ba17d464290fd190601041c58f7f0c310e2e12c8c8d02922f1c21384571912105425d9177024344840904061a60a31e412c8c8d028a0c242198c89071610b4642807100c231ec04782d10c56322c26b955701bd18ae2298c8302922f1cabb921880c30964646845300e205240068145055e4234030841b262a3e12216c259260a31e4184843319120a6c6468149178e12dc3b7842d18f60abc391442d991610540a48bc700c6023c16882352b5a32040f18fe0871709649828c79061210cc6448c8d02922f1c307838b190a17d43b78c8f04ca31dc15795ad26f23d641edc4d50c310e2e12c930518f210cc64481451efe10b426b838b09b2323a1c5cc8b190e12d40488415075205245e3806305b256b464086a703c61c1c1ed8257071510b6038842d01bd10ce6468145031e323c2fa8c850996203422b842d805e10721efc2e321a109660a48bc704da09ccadc8c7884830efc63a4149848232342168259190a090464683df18f217bc0a4826b18f9052612c8c850292323c1208c8d246e406463a806b028a01d41718475062a322406f8c870752105425b843309b60f94645841303ae16ec3c7878d0e561ea410484ef02a647bc2e8c0531fc510b608081032b6d09661208c8d0292323c9088c7d04b2040cac042598292323c9088c7d09b20904646923700d6051406f82ed209d05261208c8d029217ac642959104ab040cac94149848232341ef8c792b2a09646448255190a13141208c8d1e66320c21683e108261e4436f83df18f2) (q (ReplayFast.packedGroup 6 0x485c53152cf8aea145a70ece1d0b7a3c7a961c4551fa90e9e1ce9363074d0e261f5845507111e0e34b861b24b50ff6247804708520f841a4878307f9382e0e981df1c1532be0458091195d321e3048c86a06f131420b4ea986da0d82050c4b5091613bc81b80a08e47149475446df8e461b7a77dc5210a4a3bea7fdc069098a3fea951d2a30b554af633292b18a2a144c01b52a38b661b2c36052a1a2a603748eb52998c36139ca138648a51b17640f585ce9c8b1b2c97085d31c8a173a945c28509aa467a934c6930d2e2c2a933c6b30b6148f61468614a4470db414782c0a43f025c990507d811a41f290ec5211fd5486606380db0a0d485e537858f14b548562c285831699484e1c9921186d60d82904c54528ed481634991c8a3ff16e42db8e18a3e704cc0e14ef39de6516c73451efa3de253c2978948a3df14c42a48ab69a6334c400551eb8a862e828f3d40b073d47960e192b50345476e04782c90e05475e084850699a3023c0458cd0a05740ac13d4da18a3e14846d051d5849240728dac4d5255146ce30d880a913b062444e51458bc6100c3074c8399060eba2a8c379228a15427dacfb523614686a4a9152a33b19bc961519989ce19228bed48115cd45de07f90b2a2eb19ac983489d913a0eba8b2c33f0301457626a848497ab07a4546415d82ba2f528acc2ef074545467f4826105be0afa89cd4b1281944de22b9560a26719fc19f512b82065672509c38306fe284a87ed499146135de1bf869310163fe48058651293934ae69586591aed37f66fe8df90c76386a6fec63f0c7237f2879c5e708a6178a851c2d705a639326c4d0a31b11439e08f95bca1c30e1c35650db870e1fba5b5c4eb09ca2daa7fec1d11ff9436630e94009c8b041c7224bf983a22fe24a9c04112a5434626195c4801f03cc00750c78ce64e5a85dc373278d42ae047952ca153039402250a38aea4e1284ec373266d1f7634987dc80470364011509384d2485a847c4892b31358e0848d629e331b4c78c4bd1896e2f4223ac09908e942260849138a107038ca7f50778992475a836c15925cd00be28f91d4803700bc00d505f811653ea0d1c1ed0345413e1b794a8a08f187491e4023872a507200dc01b004525b64b69456a06715ec93450198af2467280bcb4516aa161c5a7500f9efe107c25650018c26186426c931e8e0f15a43834fcf80b63f3a7fec0e504053fae0ec95109fc312fc24485bb258a47947cd4fd78af612a2783c29f2a2531862648c60878307bc8dc43b7876e0f043514c6382ba43ca62ccc59087210c42158c5a98b33164222843d18c53166783844b18b13f2e175825e87631a5c1d84fb18c4649127c7c67711c93e2e2c395509ecb11b4872846a904f3d9426680c70b611e6e30d879a83f707ec80045998da615f41b988270b313db62bd90ce9ebf47ac3404f5b8afa3ec27a8c12928653ade334924d1d6e20127a5c61d26893c662be953e9d6f1dfca274e45899e08ea6f5c59f271d0a9e30e82a69b13548428185ce9af71764799817e88f315dc23c8401095d358e26785069abf0dbc2bc819b27e934662a48986997f18643098cb985d218ca4b6c5450a9214bc4b64c91a332504a647c08f1fc12ebe5d78c9119253236082822c8fbf552c8af45f78c4648343ef85f6865b0c741964c8b8afa1762644cded1b02056c6114c87860e3a92642c6e5276d320e7e38334990326a44cd8c7f870653a25e3c393178e4f2a63ec4e71d6d31ee12b8e4e8e6b0c6c977873504ed31de29f8c770a8214ac4fe4c798d9a0daca504c778a5618344f04c758c921b943a94c7386fe1ab2404c4b7101131c60e982029803058c87f4bf982c24f0a5efc4030bd12f1e36683d707aa4b4c3604baf813632446bd82a31b112e9e175912e951b436c36149859eae2574233497786f20e1c58c495d899212124a9c4451287345c8089120921b12fc8ed490b81b6488a411c1c900aa071a40dc05b00ae072a40bd3ad1519203630c82c309aa4aaa2d0c5a128d5201e01a829905d2422a3e9c35d0acd1ef602880848f570a3c1b682c28f37139c32047918c12493418390468f0f0dd40e347718c3649123b7ca0909ce27ca391c5490e451cbe04c84d324091c8e2988543170d1c7627b8f6c8e2b2dfc2c38b908e271a841eb46df8dbe264c29589848e0f07c49b546e18dc234640b28bf28dc3057c0ac8bde8dbf1504933462b92ee15044bd45998da60dcc8da44b3a5ba5212219d0c7065110b63108614883309f430a441588de1884309436986de0da2209c29728190f6e19b85210fdd0f3608990e6876b04cc452438b8a5e2aca1b4d1b328aa38a49ee41ab841e06ac0a78126868707dc2d84285851e186212dc47d0c31096634a91f2848312e40f186fe84770bbc9044231928625741c1838712a5063e1b983d882931a74a52413f81e64542090c3db0c65018607d82b124010056250922a801b05fc19e400b801605245e3823118f20b2c16b82d104ca31f46408c7b18ee31fc1dd95ae8017002c63e8149178e09a463c800b18fa05240908bc68017002c0068c8500c2032c0848c89096a53ac643400d829212dc26284c31912323c00a8c8a8017002c1188c788017002c0068c7100c2038406580c9018605245e3806304d2208c63e8c8d18fe042408283bb191231d40ad81d30476) (ReplayFast.packedGroup 6 0x1b2433d868b008a138c2fd938f26f2188415487510eeb14ac54d830316911d465ab8303153d1aee02284e32575035e35b86bd0c2618542b180d68c4b006495894bd006d138e2ba86cb0b3e138c32f91a51b1113b61b791be89c700642cf924f1c8a082a251c52f14890aa606a8a3301aa01b454483770cae192c15483290e9a1d6419a825716290aa6125802913a1082e2cf918a81af0d543514045808a082c312938f00da3cec1cd861327be16aa022c4a30c4a1a541058b4f01aa2c4446688cb00da192c34c8b5301ae1a043fe8803100a1d0c372877f233e278c1828f2f208a0eb427384e309da075416d87010c2a1bdc13e8f27008a0aa2251c695284e128a312c69516a2180434a8b510c421dd2105c695041619ec5a986250c421ae435d875101ad18960368625052a1852312c0190d2a01b4105919f13c60354588867b16a62a745a88b450d9616d446688cb119e192c34c883110561b142d280df01c217f418287db01ae1a048f482db070218943fe88050e121bfc3a1877f0f5a1c941d984ef090e1a6430986152552121413e8033055205442478bad0276080a415c69500da082c8cf89e301aa2c4433d8b5310562d42418c69500da082c8cf89e301aa2c4433d8b5316a21b2c2d186c510570ddc3edc64b0bfa4fba105c6cb00da18b410585a3228518b61cc86310d81082e34a820b16a618b494a869516a218842fd86950eeb03545888a9d06071a643298307060650a22d3c6010b4d18b600c869504162d4c467938f1e76169406f80e1252a17ec34a8a9d06ee2d1406a8b11060e1a5406a8b11119a232c32b864b0d321a4c1d6877b0efa1d743728337066a190c324813d05b212ec384877504ae18b2105c6cb0d2a082c34a80d5162201b43258681100a1dfc06b86210d820ddc1d68305233e278a06bc64b0d2a03545888699060e3d7a06ac01900da192c34c86950d9a0dac1c9909701aa035c2cf85a50b461f6c5a9882b0d8218843188b5101be17f47af822b261120ae06a80d70b3e1f6c34a806d0cc2484c54e8b5104c22d7430785a784ae2ee206bc6950b4e035c3edc69500da0e4c3298f3b148e2d443108a9d0c021f6c3e4c02913c5169e06a806d0b4e1f2495d833b19211f2600c8393212e2f1c63c93d10cc2481c14a9212885b09f42164751a6f21a54251cb53041717f45a840d580da03541c993792575035e5a78b450a6a2d4a06ac06d07264de434a80c528b22d4a062d3cb0cbe15d448340718b3e1b2c2e9406f84fa0aa2036c69700da2b8c2958ade80db1a5c037806d15c901be34b852f15bd01b600c86950d2e2b842ba95690b3e226433d8e451bd501aea5781cc804f1a5479f4025820a4cf200cc02704160314037806d00d6035419d8019106a20c441580250a4a35e45f782730c1a361a012c027041601c4037806b1c4a30a4139860d1cfd0066062820b01aa0cec0128019026e213206acbfb041603547b480d70c66128c45f806f108220ec41587c88947031410586d10ea2214c346442f885e39e2013c20b004e1d447b484a28ea3082c062833b0ea1009e1058019004e53d4129484d9cb214c4971483d89ce1dc241ccc2b263a306a198c2570c023c2a105c20b06622342105c3311071081669c884d17b902c610580b104090cc6062830d8afa0dcc36986a282fb2fb45f740c582fa0314198883d0c1a0d12069c2651afd0316013801901a601bc03580c501aa0c3443340d380de01ac06a80c5062a230c198883d115601b4183834501a6301478b88a281a70cc406980c529ea08b2461c331107a20c44618841283e0d12461c8ab06620c1c06a80c5062a20ec461883491f712dc20848f58aaa121246ac555031923267828e750bde3bfa444c375057921e62fe902e86630cc40bec17d10f205f4464817d11560354062807100de01b418a830711122352477cefb1b4521fe18d919c90eb0dd443a433190fe0cc243ac0ab0589219e1298bcc8663219c43a883d01aa0314038806f00da0c5419f83310ac21604444941f123d219e720887511560354062806f00d623d418a88670c1a4a545e688fb049223bc3118856923f22ac96c891e912302c403c488984ae35fc2928e5490ff0c1c45547338e663faa43ac875067e20f243ac88910fe0354062831510ea230ca0f88909187035c06a807100da1a94311863311853906899883c866314ac1984d9383ae080a41ecbfb107a150419888bf0a5e20d245fc06d00d6364a41ec8bf17f601b403588f5107a061410e94da9b2708740c24bfb82a601b40358025003204dc37048b1916238e245fcf6901aa031418a88ab01a601bc03683a517f6035406b8633018a0c5445f88890c4621d475348bf9156035406983a5018a0c541c188be97f72244183926e9187364c2928eba917f0c1c74c48bb97f630da458c5f51c8122ae45588b1117e22eca0f88c2917722c445d88be916314bc45848bb91621a9445580d701aa22ec31986010c4601c4036860d1e3614946d853078cc64ac497dc29706cd4bbe02e940ea5cf0a3c1b281f70d4641e48cf51c78cca0d7ca854bc786d60e4c7808bc68cb7184c30c82e92a15195632a832b0cae196c8e343038606190a936c60d0bc9239630d926c8dcf0de447286e722e927e62a0852f13f14b76892872f0c25485e027808294d302549a44a6394d2)))) (q (q (ReplayFast.packedGroup 6 0x2f2232cd55512cd056e0ad865917d15036a4a8312959f517c9a84a8b95160e1c1c18ace951729ec1bf8a8aa817066c2bc8513090615ca9d6c52b12994dfe06e937e9cdb17b42f58e6c900f201c6954f0f960a2cd41bc8ac495f303240658632902f2be440b8387275a2b42374c6930dd11c5638a8f0ea8030fc420d8cbea7fb151494953ef8c320ba43094f239e464fba9fcc5b30bad4c465d18b9d0b0e2e2a8f5c62f0d8923e634a869715f923b647688f8a3af188c40c495d92ba3d5c2324b99a3d6266238ac7151732160c5c64f0f8e2a2e7a6cccebf1d06098c7244d2b88f6186268ed08523ad317e6cc8ec70666399262dc4cd0a05056e695816102b6347261ecc5f089e110c2248c5a97c32f849888c3c97b74aa465f4bd997b2098c5ed4c5f98be111421e8c6a98bf317c2258f0ea7df2d0c2738b588cb319645fe53dd9efe480c30953d984c2538430a4435886a308a9ebc2ef07a94f560af8d80a7a34f442f685ef1dc14f4673085eb1cd54f3e7758ed5091e33b29e6c021084110d673084351cc9485608294c485d30ba414c501782421852800ce39086a38ea150ce2319820a847264e7b9cf630ac2188c289cf710e42258e7a885f3b246cd83331ccd10a621784289cef4b9c1eb4429885230aa613d001202e48545ad4429984e10a4614442f885e110421a8e76885f10bc73d4c3d97c230f29e3d11524064e3a9e1c1070a094ede4558822a743407453f539b87ee125a920c097012649029ccc575219d01c62ba8070a72f3edc611539586f24082251c54509450e060778078866f3edc8b882c4827b0e0409e8336a72753b42335385923e179a9b9c27d069525e64c884e712f14d8e18089d4a6af21d40128830a6a7095c51e53498cbe4b829a2c2691be94cf61348e989ae3028c06f419d81c635c2015c02b03394b8eaaf92e28dcf19ac3734f0781c63c1a891c0f32245202607588089eb71b4c7ad48418afa2102276c57909d932be0468cae87b719cc1ed480d901a18520d5c1b9035535c60238d708f9b07743e64413812e104a99bc0f12b1504fe0eb813ea24712dc891525b8d2e496a995d20928e52fee7808bfaa6433b5476f84291dd54c7e297854912ad4c76267850297ab2f549705315844615f4a5d81172a1942860fb90a0862f0ae418b52e7830a4b9cade53098da608a4819438b8a820e2a983c54127054b9e0c38115030938a60f790789aeb07d40f986c2850f15049d0419f833e0a1c2b886631c510a1e0cf8572833b0db4019801d17f62d14143819d01bd2b5e6ba8ad6a5bb19ac96e47158e2a16149ab4b218a822b02577cb2106f22bba971c36f169e510296ec66d0cde2ad2969d30d08114af63a687591f514ad606c93cca563339488b86bea52310042f052838c2a186431784848577100c7b682bb0e3949de02b805b039949be10c81cca27b02ac89e4e41979e168c72049f18c3a186c4f8411b82364ae290fc0c901ba1412905c54127f1481e2a0852f0c062e1285ccfe9217249f28f8c5410a5e2c928acc1ef22b1479e3de94c70bd108fe11f85e2a37f152429789828a9f153c29a8982a37315d435151a3803a02b28cec823015a54328c5c181030a013c9b951858302061409a8082a2fb0dcc95a514f818e4ff28a1c3eb255d44e62978549126d34662978d18a267453c0c2453d8a7a2e242a789868a7b14d429e512783ee037a78dc4db05c6037a5e7c6cb179e13f478d48d7a03a235c8214e418d963902892c61b265142be2ce84810ad9425e349881890a715fc42947b58a1a1ed480f508d8af61762827c4830c25400680b85850b1e2d1a7f9c3751fe302ac2bf81c89f9f16147fc4f3f825206243c34acd8af653f22ccc2232496166478c49779e7e2a2479f897715993cfe8be837929022a925e7c5a5179d3c6ea9880de9c83390435f4f1795ca2c5c1bc8aa297db064c5f64f0ba46e2f72035c06b03953c163af950c9dff19ec720938e9df70dd4055944c90630dd44184ebba9264f3a73fc1ef27b103162cf80c48033006496e4e7980324c1a73ac019243d29a600c8a689cb3006495e4e4580324ac25e3c019178d390600c8e449c4b00647e74deb8032479a6d1c0192001362600c9138878300641e0459980321662209c01908251cbe00c872e9aff00649484d7980323fca6a1c019291901d600c80748477006411d4d398032350a63cc0192a512fee00c939297db0064a6b4bdd803253325e6c01929a12ee600c92d2975b00648274219803208621c7c019071d2d7600c944289e300642784b4f80324f525a2c01927ad247e00c9276920f006494148d180324232467c019240d233600c91b8919700648f848c38032482a45fc019230922ae00c91a29147006489248998032449a06fc01901bd13f600c84fc806f006401b48678bf64912429c019015622949798a431fe2072a426c3ad04fa0bcc93c4841843a53ca41dc3730afe125241ac3772aa920c605582c29057026c0e147db83f216fa3bac37107b91d46317938e8d77155c5a242a9a01646ca06bc36d25cd01b68578614808b1a4c02282a90d26011434a8b5500da035c367901889c7525482a42a9a72a2d6a06bc693008a2d842978b4c81ab136c2d840458d761b2433d868b0bf6011406a806d09c60aa406b8f3b0c421d443ba933a8ea31d4458942a98d76) (ReplayFast.packedGroup 6 0x46b634e922c9c3339842618e6685a3019c1684dfda35a412c1604dfb9bfa386470f863d1bf53066672861285a308d41688c8e88f300cc055847918310ed694883b5296200dc12885e2a9ff093c2f354f78aee4dea646c1e5191917de33885f6a9a71b247a254cd89ba411a472c5ff11c9520612485e6a89b179c23e944ca80718744d545658aca16aa9dac46f2769194e5e091d08c83491432086530c96500a9e9c61d0c02188c9e9540b8c3a4f4e9179416a7331a4c34a8b828e0b188c382536189063c3c31243b185e60ec26a2c6930d2e273a698c00b1a620a8c6a24ebba0263aea998c6730b1e1ba298ac47b14851f9e3f390d89c2f0dcc10d8e169f631a4c7d8529da66629b2389c69d0e254a4e1468624a37346e40c1528b9e9212aa67fccff01bd475e34991d6a4df0a344184f779eee184c30c80a51ce93c3e7878612a49711ec01b524981560dd42bf9357106221d445281c905120a348a98117062a499494e84b0a3e33f4c06ac36f01a93f4e2bf836f0d46066ca4046258af23c9431244f989f23f4a8d1c1970266071a8cec57f03de07dc0e484a10ae1463623b84cf2a2942d626b84d90d8942be8458615052e00da70bc1351c2d413e30a8613052a533206ac57f08fa4bdc718819f01a93d4680f8f5111d13bf68278bac8c57524c0a583251221101631584050ebd33fea5795449997332c2fa8cfe9ce73bf42fa8e72a09f0a5c5fd43db9e621d641ed4fa984c63ea23edc5810fb53e2e34986dc9e7f120430943398636497c19c81292a653c1636594d290a70dd44294efb8ce63e2a73cd3d324dd30662bf8efa8357086c0d5406d86b201b2181c6010605189660c862497db037465f47ab9f461eac84e809317da4a2c1c74c13a49615f4857929297db0a3c1428c13233e13545f64deb851e405a6c8c621233d34ce32887e90e9e4f02472c62311c934661b9818f24920f5260cc095013215c25bcc37325952d1685a8d3295ff0dd4965481f8c3627d2050c0e90141204e30e861b13a5124e4728415092520368a6931318311b9e2f384610bc510168d184048c57088c2be8373233916862728b78880b088c2be93151e090a1e34a869714fd083620283ff1759052610681490715083633f820d050e1682106c5a106ea5574106881f0ffe4f8c92645a18cfe1b9a251c42d06950f46186857d06de066ca05939925de2d1473c85a11bd505260a4933106ea128c33786090cfe179c014880d04fa0a1c1e886810ffa1d8c6a68f2d23e10f461ba85e7101a09f4014866f0cfe49343fe874f0ec6204c3668d4d0d2e407c8c6910b205a04a40c483770c360f442a4821b0c55204e337924d0ffa1d8c57f8d4d069640b430d854116e90f461ba81c305620f62143c3750bce203414480290bc64f642be92892aba0cfc409846117b641ec9634149a6621824337837525961a043fd8f31041a20143bf955b094619fc9ec82870daa3644094814903f24ba48f841498af20dd43c3814929ba06640ca80a7295e48f482742878052179c2f186090cde0dd496586810ffa1d8c2bc909d1f263d841e882871a9a4d8479f87f887a30f441e792c6841b0dd4965955b0af219fc944955d067e34642f185e727b200a4409891f08c23c9410685c9159d4cc633f86e7094619bc92e89f88dcf178c9ec830d067e53dc30744a38cfe53fc19f93d9094615049988a3b29ee29ac01486e71455128e33f833f0bc64f642f3857d09460dd4014955d0aba204c22e8461258e539c01280610c26175ca8481c890270e7c19b88132955128e33f833f27b253dc25154ff861a4c1a4dac61d0c3626d2a7ec22907b153ee2978a58a9f3186c8cc4fd19fa245d28d2c61b0c3a27ba4d0c61b0c3a26828c0cb5b09ca2dd27c3c213044a539212dc47d25ee096c14680371c8a46048d281231f0d4ff640b8977081e2b5a8dfc6a1058938d671a8e5d04c63a620c3c1870306079c0a851b9aaca03fc0c04d19851a1572409d3fd12ed083633f931f237e08344098d188da71b4c8dc54f78bc6179c230830f258d52aea558e34938f187430d89c689e313c425854eba0ea11aaa72d237295d536e90f91529edf014c7b794f6a9af133c26686c4a9a31c1c86954a1a95e1b12989d14d262630a21ccc30729410bc61cc829505e1533623b80de9ebf18747af504f8af2413c96554bd960614ac57b54af8c6218bc06f504f8c4a1acc82754a98c022e7218bc057062d5296590902ea9430c044ee549984fa52362378618a90f27f4a42c52b1411176627e85d88f671ecc5b9548188fa15dc2b886b325ed51dea3b8ab6a28b45142f34fc586f23f12a3bc52b158551ce30785e29ebf0c047af545d8c3a186c4f9545b804647eaa0ac61d282951669c584ae97032e042958b92a8af101c2f3545598ee2822a27cb8b0a562e72a26c6190c2618c48fd5447a5060fb430c544383d21b0aa20c6a10d3e174aa1ac6b10c2550ce14c8fab01b2037431892a30d8d50a623f94278c5e184a697cd311a5d4e4e35c94df0c2547ae242950723d5413e30a8097209e00da787c4db197d12a69c984a89a9b14bc2a08af2964319ac3378b209a273c3c6a68d12a83b50d45965413880200daa07c7b90d361de43b59386a81b524c43581f306c54a4e2d080de97d30424a064bc9902e14bc9494baf81ba3fa20abcbaf02ae)) (q (ReplayFast.packedGroup 6 0x8420093e7045a036409b885290330ed45cc9356876b15fc7c980ab06ea1a8c91b88190bc60ed4a5683c9043e083c93c828901be11dc93d922d0c2520666a8923706ea20644528ff1022e21d441885e7051a504a43ad2370bbe4c545cc48198afe0f2410f820f10ea49e42ef8289148635e497943b584360ed206bc0d7264d0356a2788e901aa2cdc40c8ba307062b1a40cc819160e265e1b7955c91d3265c5cb88e910322c1c3498e311745265e34a88e990322c1c06a8b372aaa00a4506481990320dd406a8b37158e0de45388697109a2ddc30d925b0492503a0c7c6970c3646cc843869b201607e40c7464586ee1b0c36085810c4216fc1d58644913b1a741ba80a32a725372426c89d0252407c3a6874f20161de4426910a913b15fc0558375114a072c0fc889c90332834538834b8c3a3d720c7c7571ea1035606a818f00522c1a190c8190d3618843b593730c29063e53880d50d2e0dc41a58ba30d9a2d2caae8b77173a150c4cb821b06420ddc0c782f30c36139c92d8c9523a10c8656380d506962e8c1b8955d173a150c4cb821b16962ddc19086970c364644273869b1f7a1e8c3b5812911d2442c0c4827d0386026ca46918e869703541a58b9706e21b4c3528ac7070e19d45c58b770c364c447fc4b8b88fa4ec497b8bed24590d2e563838717162e74a64881d0ec61f041a5949920352e2ea3280d4923b19d41c38fce81ab0c345068a7101aa2ddc30f8ac7123a4ee2374c58520361054374491d8eae3ebc34d93290d262e5c9138ba281ab283430e8b4b173a0dcc563891d17461a4c33a8efb10162c1c79880d5172e53242c283770dd218848458efd1c2e265c29b8b8a9df73bec5c553ab8d264eaaa03c0eb21dd4e961309016a7470e0c4d9535d8d9e4d2e2be85cea5b7295c12589f2a3eb147c96d4ee59dd647d477280a119d9251e4a684e7128d25f64be84e713294b6e215802f0f1e1eec2a951278ad2537a698c4cd224d24e6298852b127134be51d8305134d055e0ab8d311a5d44c60479130a4af1c9c38d8113031a44a62aa85a8a1ef087c06f4fbf9e1e15b27afd27704a539469f68148969b4e948164b4b86e61b347a04b4983ee23325a3c61d282d2cf682c81ca961f4fb45d64adf8d364e8c8174a9b9f7e407a522cd5106da0a3c8cf82851a5643b45fd47ef8cea0cd487b87ee83fb0c6c1c181fc93c30bfc12593a89113095c41ed3b905fe51f241ac53112e11d865228a9b0ec222244f0476196921d845a585fd200e0924a3947618ec22c3c41e8b3d106a0e5c1bb837115be0c6c5a48f8f0eb61d3c3b183292216092413e8615057a0c2ca724835969220f479d86010c4220d259ec88900522782444cb4910af1804180825728fa4ee241ecb4d28121d845878b490c4620f442b89e10c3a222436883732596309c37448898ec22c3c43cc3731f81215e41e94f50ec22c3c41e86d115fe2d245a68c2725b6207441d8b3d0c3648ec0148ade907b2d343b08b0f16922d2c9a58581107a278430794b10bc2178ca32805f0c4a309a41ed3e516911d865a48761169617f430785e30492401c54d47618ec22d240228601107a502c4f0483d9692180442b8b4d0ec220d602294d329ea2cf441e8b468ec3215c5a68b49008a18843b089e110f22d2c41a8f3a90f3187433588788ec3467c56f861504fa215c5a68b490ec20ddc79d8b4b0c1e45d42f187fd0492495a3b0c7612215215e5a486231112215c54d488991122b7ca0482491ca24f1417983051f462782728c38315352226a04831d06fe39449ae86ab0492207441287630efe4d64821827d05e60a7444489e09ca3188c5a44d338c3a3d7c699941691bf555446f8f389c5b18247af4d838c12401a64bc3072751319ea299128982b305421c8e2c98af03fc7b04b9984a2093c01b453d8a7a2e6261ccc9706663302614cc3918ae319c1358c2898af09d46c14c399d7230e41368e54984b315c612827504da3942612cc3504d630929fcc069012212f4381534f9c864c0c73753138da2063a975c57527f144fe0a7814d018e44fa5d3d4e1174d4ac65cb8257157d2f8661e910317c1489e3668b789fa73f4c23e8a43289946362958ab6a2bf502c2168f389eef0c1c46b4e318d9640620cfc36f0af211f4718819f1eaa3dda7cdc61917da47ea797cf2f192a3c9a7aec24b24b539f62018cbf1b4346343094d8d84ca098c62391711d3935f6124925a9a2b187479c9415192b09247dd405780ae489c7aa4349891e3d741a44c5d896a12247cd4c4d86b6465a5f7c70d0f1214a42618c4d17c52fae02080792a6e03ac6f84bd7a80e3e0224dc49b0d45249e1808307124d034e0698bd718ba098c989852517dd2f5e8a6826f04d24baa0f4c1e903d64de25b8cb7115f24d3c319415f82ca39f40af8d1482bb32540ae815902c62faa0aecc9502ba2f5a4b2c995129a0e0c4b24bf1a2be4ac2069d5130a4a35f40698bf08e471c8c6c648ef9b4223baa91d3791e761694a57536385120b0a895c30726c52e9e79d8ba7271d41ee06e907a991b021c89580ff29e530760e68c8d03952ff660e8bfd02b205945f8826b17dd2ff60ac816517f90afe1309305057d547e9c58484aa3b0b8479d5513a62638b2a88cfcb29c23ceaa86c06300d2311aa85c4c7098a3b72a81d11524061afa916c4cf0c65) (q (ReplayFast.packedGroup 6 0x39a2248c34901fa399425c8b370922308c0808e4f059a0b2472e8e4d0f9e1ea43d3878d0f2e184473183e5091643c448684710a5236ec2aa8d8106ba068a3e7cb3701fa399407084ef0916165e3088e628923075c1a4862101fa399425c8b3701c2032c5da83890f521f3c2778487091612442478e631cbe4aa430885552146165ca248594871301cc0fc8b37018e1f521a4c0fd1cca12e459b80e10692398c1f2848b22750d2673583891c9e0404082806906921f423eac6ef172d0d261c48e4f020a37b40eb8101184603f473284b9166e038406586270c520d2472f87d50f521f3c2778597090e2c1e2aa92a88fab2cdc063878d0dde43448418d8102a62c1a3e8cded011603f47328b37018e04fc3758b9c871303f431e8e64839f00247308e67039e0e22384c63d1cd50e2673180f7184603f47328e670e120e2472f470998ba1e9c3cb908e8713398c1f280f91bda075c07d8e4f00d203f473284b9166e03841c48e4d23b61e3428f8410871303ec07b92c7056a177ca3a41cf81f237b40eb80fb1c9e01a407e8e65097203840e786ef23b618f41c441cf81f237b40eb80fb1c9e01a407e8e65097203840e7863d1cd6184472691db0fa21e3438447d181f237b407b8c23166e001c8904709966e03f473280fb1c9e18f473584b901c213bc24380f91bda075c07b8c230196031c20885291b02184457c8e4d0d4a42ac3e885970aaa546c24241cf81f237b407b8c2300d203f473284b9166e03843d2870901f61f52004ce67039e00223eace4f059e0b241c4cc951cd5073e0e794ed1cc5073e07e8e6509722cdc06387d50f521e9c37787970dee073c72780fb020a04046608ded1846122c5fb8b8b2105073e07e8e65059e39ac7188cc1220e397c0e790930712308a718c2f301ee2cfc73580fd1cca073c8478e5e8fab2cdc07e8e6501c213bc24584891982397c07d8e4f059e3d72004c0fd1cca399c0048cc101ee03ec07c8c231c9e1f5431e863f29da39ac7348e63039e317472f47d59846018c6f680fd1cca12e459b80e10f4a1c26384907d02a63224a498dba8e13018c3d487a50dde04fc0018078801303f47328e6709722cdc070808b0012360403281e10dfe1c243d287d509de121c2458e631eae15542908594801303f47328e670972038406580c9018600246f680ff216e308c72780631df641f47188dba9ebb18fc73581cf1cd138c6611803b1c9e2cdc07e8e6501c2424c7ae90830dda1bdc04f863d1c613d760a994929df72cdc07e8e6501c21e94277863d212638c62478e6b039e397a120cc230076018c727808b01fa399425c8b3701c2032424580a109de0a6c14f87a5258e393483e824123f636ec1ae8e5c8013022c07e8e651cce12e47188781027e002477d8e63091611ca77dc06318463dfc03e913e9c632cdc07e8e6501c21bac3d284ef091e122c72f8e631efe1154611803b22392cde07e8e650196109c21e84311cbe437c73047719fbe5362260c6111c9a177c8868e2284130bf410440fd81c203f40818cc1184600ec2608e6b166e1dc45d180788ee31304735810318461dc45d1c445089e10e472f8e69039e39823b8c1091c9e03f46608103184613047358b37174638c45da8b3f09ba17ec3b84e31a0a236ae14f8c958c2239325d1ce63192a2e8c7304c958dd61e242608e6b0206308c03180fd1982022c0838ded0212393c25e90f1266e147c72e91191ccd2e8e73186ed0dee13047358103184603f466081091c9e424c0e78ba31cbd2cde0818c23020e37b40638b3697470c048bd4b9d984637b45cbd083166f054c59b44c1972e397c0848e4f059e040c611806301fa330401d808b020e37b4070844522421bac2608e67098e075c37f44c18212040c07e8cc1020e37b45cb8e5f184600ec22291210dde059c0318e4f019613046dd81d1033a4a9c73184c51cc20fc489b841c89831bb437b86eb172e397c0848e4f059e040c611806301fa330401d808b020e37b407084c1266e1bfc72e81d31b02027c2468e630ad2068c783835d1c99130606380c9018613142608e611cc64a6c2b48b5d1f2d2e5e0848e4f059e040c611806301fa330401d808b020e37b407085ad1cc2131421c91210dd61bfc0e98d810206041c06392fc9717054c5638c8896ef24846c04b3799122c1e0b08ac7a02634ea538c6c90cf64e3c89786c094871c9407685bd1b55283636492a491d33d4c8c1851690eb19dc1c186232789214e23e8f9a9033072c13e937081af066c14780d68d630de44264685a9fe52c430693f28d070dd416282bd014e4a4a2e6c0a9080e12ba23cc30527510ed629785450ec1096e4668e752545048ea72863280d70dd403588a51fe2045c091406b876a15fc1ba86a300d6048c08c825b0aba1ac430a425b80d6048c2e68119026615fc1ba86a304b6178434186de84b701ac09183b5026621d419e82af23ee00c42ef825d167d048e0918d51246e2e6493780368247100498a406b8b9a00a4035847910a501ae1ba857f0156072c0f292370b9a35443518029076a048c36a825b00d6465c09286650d6250d493e847704321b7a2e6d2370afe0dd435183b5015655742e6855d24f60a24455412386ea15fc05581cb246e1a8c1da94f5218620649ab811d024a048c8bb86650d0a060c6484875876a4d5a429c3b50066) (ReplayFast.packedGroup 6 0x27c8f08ffd090e0d223d2c11502ea1f8c73341758b56397c732851b084e052c00185b7097205d46c0807f184603bc3d78ded1a2e1e94394872d0a3e1bbc3d68e61210600fc27784531982388c2438317167d1ebe0ba8d81022a16ac72f805d02d305a409b47a58b6e109c0a58d170e521cac3ca92ad0aa6398430488d282eb39942d58e5f0a36109c0a581e10a4205d461187a50e1a1f440a08ded000a250a0bac5211cca16dc2d58e5f0a36109c0a584551cc21ebc4c081751bd91e96290842702961edc3d28e6111a7114c73447d182961c3490e88008f4b16dc3d247b781de07840008bef25fd1e963db86090aa516ae732851b084e000c2d58e670f4a37b43e88d8100fe254c61147d181e612e42db87d11b76044c63147d1835a03f466047a5900216ac7338e650f4a360429085b7029648747c486f12a6e308c0ba89808f4b000c03f87a48b5716ac6f690750b5637b473287a58f4a308a2d5c5ab1b0207d488f45ab91a6308c3e881d31cca16f40a590ff0e521c9c3c687110e361bdc8a491071cc2330426b81ad1b76044c92b8fe50316543c7b485550b5607dc72e8f0906f22cca469ce650b7a03cc0a595370de21cac63847af81e616ec5f7872518e11e960a581b522963302314c31b257a497a28dd2bb0a36397c0018f690c5232445638e65242e16a42aa814b184654dc3758781258a398c269877328be16c2314ce671ed219fc28d8e5f0f4a18a46f647a59f1a3f746118d81088a14843b046298a36397c0a580030b7247d47308f7f1cc60f8c25f86291846010422280eb00f2309c37585550f023f842388e65090e43ea314cc910a36397c0b58f491b023994290843d0ec1146e001805d1faa398428d8e670a3e1e9228dd2bb1ed232447ea8e6107ee04a42c08ac71cca10c43b087d50a4a148c28e8c231b0203bc0b481f51bda16c42de84d309b6234c5ad8e631cd6146c1f287af1e62188c3148fc303aa3fea563cf69099a459c3b981f523151d060a584a5093233043a08e6294873f9c87847a58ec210e43d2490d80ba045c8c28136919f14848888e669013052c95680091f1237b47f58801834a36ea3eac5250faa05ac6c047d58a3e149473390671b011f4600190528f9f116461147a980061e9e26485048f4b020c611479782d63d3a3a0c4390b2d1cfe7f58dba8e1310e42928597a136420a1c4c5ad1cc10bf683a8dec85eb3d3c103c5191cbd059631c8e6a8297081c72f814b1bda054c00185d102ca308a103c2071846052c6f6816582ca34ec7ee93d4840f081c02782c98a3234ea103c153040d073e25d84b91cd62ee4733414b82a6000c0a58c23039e36040aa90531a75081e0018fe2839f073c0b18d3a810f000c04341cf8296308c001807e829701cc0fc81611a7640a464440fd891e50e488340fb823e052a05fc0691cc102860898d8080131494404400797f236ea001c1cf198203f473280fb1c9e1c2407e8e650142398425b81cf1982001c61180f91bda03ec7278009166e02fc89080030592081c72e42c982ce018c0ea9337148502fe07e8e65039e33040038c2301f237b40b385bd01f6393c00480e10de21cac10380bf1cb9081e065910e8143081c72f81cf198203f473280fb1c9e032c1f5841d08a60282103c0071846073c66080f91bda059c07e8e650b7a002459b82c917d61bcc3d68c5d1cc60fc488b41cf800e308c0638389039e397c17e80c30196002406482071bda233c727800718462cdc07e8e6521064144375829f0f02393431e8e6b0c22423c73141cf85fa030c06580090192081c6f688cf1c9e001c6118b3705ea41441518e230bbe073a260c4b51cc50e260a993d502ca2b1a17ac0071846054c9ea816505ea34ea17ec00901fa39942478e5f0186032c06482071bda233c72780071846424c2ef92c685eb031c8094207800e308c01d8009166e03f473285bd2242059c37686f10dee1cac7fe8dbb040e397c260848709160bd2103c007184600ec59b91210dda1bdc07e91071cc9001e07e8e65000e39840808e4f0c7a18fc7358e6908b6480a003c0f71982022c07f8ded0202393c00480fd1cca03841c48e5f000e121c2458e6307da541c89385551b7607441038d85031a34ec08681131b0205ac8324207896e01a42de871f0e32030439282fd040d001e07e8e65096e03fc6f680f719822cdc06391230f521e9c3c686f717ee34ec2cb8007082214946c0816b2025165e07b8cc10983038404f438981fe37b407b8cc101fa3994070848f008e448c3d386f7013d0d266dd82f5aa12398a164c0f91bda03ec72780f7184603f47328e61096e01a459b80e1008201e437586ef0f0218f473591191cba0754972908f0b2e3932120c63f1c9d002607e8e651cce16dc00441cf81fa3994050c63f1cd1002607e8e651cce2cdc0048e61039e33041c48ded01fe04146118e4f00760b24731824105ea0282164c0ff18460414727834901fa399425c8b3701c20b2427787a70dee36ac40042c9820a393c07f8c23011601a407e8e6509722cdc07080c7091e184472f8e4d0592130439f90030e821bbc380929f210607746c08153292236ea260d10d1c46177c84944919fba36021c4c349011601a407e8e6509722cdc07081d7092204fc38187010f4a0e2480184ef1846122c24781011cc6397c727863f0982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a205ac003016a563c61140b5800a33040da8ded035a36ec0e880090b6a052c73280f304061cb43d687290dde01cc05a803f1c4602f418b85df167d02f624384a1098213ba05ac44b1cc90016004857d0b6a026c05a8e5f000a308c05e8ded02ca39941048427086a0fac80794d48413038c0a5908306921bc4733872b1b2505960b28dbb017a37b40028c23016a397c004809501c616d40a580030b5a398421c90830dda1bc437b872b0406345c0ea8e671cba13341e08899034b39347838e4e82cb02f46f68005184600ec071809b001215f42da814b000606247fe81c90e521c9c34f86ef0dee420c04f8427090e322c62d85d2817b001405a8e5f0012069410882231b7612440a581d9017a171c733921d0e1e1c6ca8785550aae3d3473140bd9846038c031808b1cca02f4734820902ca12dc25a8e611cc6114c7bf42099cca308c071814b0dea1bac8f090831cc6109c7bf843482cb07640a5870d0e321bfc7f291c5058e0e141a3839d1cb902f60ec803b029611341209083090e122c3758e630e32543c2aa91b502c9001617e80051cca002405a8e5f017a000c2da814b03f2175c08a8e61086212dc0b4c139028301fc6c0413983a631c429280130e49045622a9112800b002405a8e5f017a000c2da814b08be1e5c7c68d811bda31c43948711000a39841f5890d119e1cfa002c0b51cbe1e5c6c0814b001216d405e845f1f1a37b463887270dee1ca4388872503a601940018599011614940a080052236027c14d848729aa0fb47318503097a037426786ff062639ac1678e4e817b03a40728e651bda08747a740b5816a038c07282fd184502d600180b51b0202f408a8dbb001216d40a5844521061bc43958ffd1fba37b208ac07f184502f65bb80b5808e00242da814b016a14942908e611cce02f40d28ded18e21c9c37b809f090e123494d8e62817b135c02380090b6a052c6dd81d9022602f4243809f0dea1bec38c872b031a31c42aa8ded217e06dc7b640bd9b76044c0ec84d70012011c2be85b5029602f404f86f50df61c64395818d18e215546f690bf036e433a05ec1390b32011c0a58bb5091e12347328e6322f2171c2e28f571efe308c6f68071030a40642138815116e08c4aaa40b580121664023814b017a1e3c37d80b5220e027c7308e65090e12347318f570aaa04546dd81d9079904562658003253606947338ded12a61f3c28140bd801216d40a58f890e563fac6388dbb034a37b205ac3e10856011c2da814b229200bc20890f11cca399c05e84c51cc6171c7358ded22360a6c8448dab1c9d00260a580030a36109c00481151cbe05a41048487093a330402382411846118c22c807f1cd239846c083e10a4a02d404f86f90dea1e343888bef1fde3fac7338e6b1b7606bc87186b3093502d628d80090296109c104848702d2127466081151cbe011c1208c2308b23984001807f1b02149405a80e5256637b43c781a51f121cfa120d08301c6451a104c0090f5205a20e7d30725390676392820882d3045472f800302d201fc61180410a36109c0e78cc1033a44840da8dec833b000c0b4807f18461bc4395819d03ea079c7338d171bd90676375819d246e000c004816900fe045428d84690996037c16381cf1982070461180631cc6397c0da81bf035a37b43518dbb01d6254c0e891871cce499c73541cf800605a403f81150a36308c72f8e6307c6109c0a580e3091a4bb20cec00302d201fc61181151cbe398c1f180090a36109c0a584571cc212f40ce8cc1210612342cb86eb0a3e1e047338471099a07d48b4419d9cc6146c00484571cc212f408a8e5f000605a403f8c230082018c0488427012606d40d68ded1b7603ac890895303a21bac73386ff099a07d40bac2c701bd05a673180090a3636040ba845708c63984611852502d105d66c080090a3605d429085251cce398422c8c231cc6045472f814b033a33040e081b5035a061436f8f95280a1a3a0bacd811cc6045472f80090a36109c0a5817508b23984878878b0f1e1bdc7c48feb1b7606940d68ded1982011c07292f482eb36047318c2302d3045472f80410a36109c0a5819d198206d40d68ded1b761ccc89041158012146c213814b08be11446118e61022a360429281691cc6165c8788cc10f1e3e240d6873e82d3308c7308d810a4a1d043d441158012000c08a84990f4d045628d800902d237b42288e611cc6117c611842720ba04545678e66822b147c5218d16801339942d58e5f00ba00242de8ded022a360473285ab1cbe146c0ba8e610a4a073c23088091845073e0ba851b1cca00242de94eb1bd905d62d58e5f02ea1ebc73340098b56397c732851b001205a46c08381096e12d47308e6308a6026473481cf048105a602e8115822a05a21c0c1751cce16ac72f83810a4a1eda1c0c0090f4a39841c081d910011e960ba8e6703d616ac72f8e650a36052c001845509ae308c91b80ef01be0b1c90d88008703399428d84270296000400986eb0f4a0e0461147a5a0ea00262d58e5f1cca146c213814b000637b4079800908aa118403f8e611cd2360429284b7001e074c16380130e4a4c2c31f83a925be393a009c7890e1a104400981408013308c7328ded02ea399c2d58e5f0f4a360400487b79cc21ebe1f59116869303cc0a5803b21061bb437886f70e56) (ReplayFast.packedGroup 6 0x2fc0a341718132000c0b880de834b12841034145984603bc0034081828a15ac001802f19820204a3580031af20514001802f19820204733849d013211bc0d38f251bda075c0b48171184603ac0034171858e0134a60803705360a24117923d1c9a0a049f4834882d3001469d83ed040d05160178cc10992038e0028d3b2556081a040c49d013215a40f89127006600840d8875f015a467c7aa94af202900be0028d3b01c637b4017829f1cce05146dd8569010105160718ded000a34ec14f811103a214641088e5f0e4e3d3438d88d481c702640028d3b029605a461181451cc210e484180e31b7614640d2829f03ca397a071c16908de038c0b88e66828b11bc0b480e31cce0514611417182e20a7a0a2c3f1028a0e02120c0032b1d05a60028d3b053e0bf4103408782de021a017c46f01c6052c07281d70b720a7c10182fd0e52397c3c6802f02d1038e61180e3000d02d624e8f7f08ae11647348c2301da393c18b8bd2800f398c0028d3b184600f4031814b016a399422580790dd61bc43c487bb028e001c72f802f29da39820a3c7cb0f1212e42db8e630296134426a8e611cd6147c31c90370be6188c47d85530c4e1a042c983e720fa3eca003c0b51cca16dc611844b0972052c0028d3b007a01e437987ad09de121c375870d20da360437887bb0132018c00192a90aaa001c06f82c720fa36ec08e80e727e63dfc6a18e610292147c2a940e79846399422580051a76052c01e80790dd61c348368d81000e1f2c3c485b70972039c730846b0a3e17ec47d84170b2a164c1f481e30bed039e03f88d2800f001469d81e703da001c6f640b59846000c26480b50a0a001469d803d0296121c24e84991982397c2228240816b001469d80b50932081a05ac003070a051c6308b3f181e114418b8e611982039c05a8dba879b001469d803d029613242658e631cc210e428f909b00f10a8614d8e230546393c04d82a105ba000c188429f829639941c283cd07be0f8461188150536104402f844d1c9e0a7c82b8e4c889b000ca6244118536026c00192c724020a821f0c3850006563c73283cd070a0fb41f0848700a610242308e69000a026c31c863f1cd6393c8da847505c6178c7cf92df042645f21f0ce651cc212dc1c283cd07be03a40028d3b0086000c04f86f90dfa1e343d684ef224616dc2958ded1cce105c397876108c239a431f93d105c6393a1efc431028a39821e6c3851cca001469d80430296000c731848b079a308c1ef84272ac90f7e1c2814b000a34ec0218e651cc6122c1e68c2301d2027c37e87ad096a000c277852b22fe563c73043cd889609021c2ce5f0593001416443818132001469d80430296420c12084871eae449c2aa8dbb034b001469d81110dd61bb438c86f7031a000c0ee81db1cce3974269890711860692108c0051a76084428c8c2305fa397a1a4c14b05c60bbc72781411cb90bf61f6805308be35b2108c0051a7607446008e651a2e14647338e5f1d9a3d34730855508722fe20f2c5551e9905a68bc8e60828303c484f40e7899216d404c8003028237b40f28a69058e039c0f18e5d05ce08ec30a40e78116132404c800302d2039c72780750413234430a41698a3e130c0348703286e1e342aa802f1e9a397a0a0c08b098601a40028d3b0296000c0eb80e521de080c16387291af21c440f68d810a52522a05ac5b50143001469d81110986147c3e6855501033d3410340579faa399461180ef000a34ec01e814b084e114c03c8e690dd61bc4386872b00ae01fe91b80030c7e18e472783df1cd5015e2da80051a76015473385d720da079c6c04055829607d40f58d8118e237b2025d53720e2317201fc0412241001600480051982015c0a5803f1cbe012c73281b51bda06b46dd81d10b6a03cc10187290dde54dc611872d0f5a1e34392843d0bae01fc02a8e610faa2f4202ac0551eae13bc2448e6280ff052c01f8e5f009639940028cc1036a37b40d68dbb03a200242da80f304061ca4377953718461c9c38d80030aaa543c0a04055897612d473580551cc5015e0a5803f1cbe012c7328005198206d46f681ad1b76074400485b501e6080c39486ef2a6e308c39687ad0e4a121c2eb8fd7087a13bc25d8e6b00ab3dec3088e5d225a3932025c03f1cbe001466081b51bda06b46dd81d1001216d40a5804b1846010407582030e521bbc22280788097001466081ad1b7606fc02a80090006012c2658459010205ac6c08503022616d424e8e631eaa399c2ab8521097e1f32025c03f1cbe001466081ad1b7606fc004857d1cc210ac025849d09ee398c7aa8e670ae2147c35d404b807e397c1f08069000a33040da8ded035a36ec0e8808d037e01540048003015a015c15c920f1eaa388c7268e67009608cc017878b0db201fc05040578b6a052c0018e4f01e2080c394878d005e399c02b84cd0a06118c715403f800a33040da8ded035a36ec0e88009016a16b401f81659e66308a01fce610b6a052c07582030e521cac37781651c4610e401f4165a1221294ab682b500ae393c7268e19215502d60028cc1036a37b40d68dbb03a2023400485b50296399407982030e521cb437787ad016a398403484b721de05946118435007e02f417d8e23062e393a0b2ce65016a398425b8005198206d46f680090b6a052c07980030862)) (q (ReplayFast.packedGroup 6 0x446f680910296000c7f5953b1b7639748598e23009211cc3cc86db045e08cc726890311e20efc1dc83c322c60b1202ac0071cc60f9425e8eb48097360473080071cc6001469d814b184600f402a8063009643c2031c0051a7600046c0810f000e398c73083e5097a052c213843500c6399c5f180759c8e1c3a031c0111ece37b202acd810a4a3982000c0010709012e3c787931f121bcc448948a800336040008e65090e39840088ded0006012c66080551846117c03a8e6703c2018a03ac5c728e1018e02a8c230a4a117c0028d3b000e398c25e80690296000ca4587170e221e4c87884371cd245c47278503254e133c7354055800e398c0a58708809736040008e65000e398c73084bd002237b40028d3b0296069c6dd81d922b6393c7998c23007a03b421c852500f2004c3754001890e001469d810f000e398c73083e500d200446f680910296000c24584891982397c91581a71b76076402580f51c9e0ac415c8e4d1c4614940008233002d012e0ec80051a76043c73080111bda001c731804b0e1e1c4438d93f9031a0b1c2ab8e6703d622fc26d8e6b059e0b5472782b11c99012e0ec80051a7639840a585252915004602a829f198202840088063272d004600880551cca16ec07980071cc612fc0eb8091029643bc0258e5f014202d403a91431cd60b3c0598e4e80eb01547328e610862001c73183e50f1a0154732807511f502d602a80111cca16ec07981d702961ca410140b3858e015414f8cc10096397c02c800305b60b5472e8e4d241e0ac425383b70625012e0508055053e33040088e650b76001c731814b00964e5a050c0051a76081c0508e61084e01540088e650b76075c0028d3b08aa013461140a1884e01540088e6503ae001c731814b07ca147c47d878f0e5643fa04ec48d1c110206265909480eb147c0084055870a00440eb80051a76052c0408d81013a5364388872900aa0b1c059807480ab00440408d81013a001469d810f00aa109c0038e63097e075c048814b1fda0f140758e4f2ace308a04ec529071102067998c23010236ec04a81ed01d6018c0038e63002212fc0eb80910296000c2dc83cd02ea501a040cc2301d6001469d8063000e398c00884bf03ae02440a585571b0a1c7c38c80c10e4a0b1c03ac20107520be48a98e4e80ab00440eb80051a7616e40b2804d807a448480890ca8023001c7318e67002212f425a8e61017a3992008ce67002201340508e64809b013473580111746308c02a8f331cbd01560268e6b0022109c21592031cc100460268e6b002239740ea8e67000e398c04880051a76000c03a8c23007a03ac890809d0dda1bc416690a30dee1cac7278e750102015466085bd0562399428c90911cbd01d60268e6b0022397473381f9000a34ec0018075017e02d48518e7503ea060417a80051a76399c0268e6b0006004472e8075017e02d48518e7503ea36040a58e650b7a146409c8e5f022a398205fce67000a34ec0348e61022a081a05ec0051a763b3410340759cce07e400280f301ca03c47328cc11c9e024c03a92c903e2455cae640b5809a39ac0088e5d03aa001c73180910dfe1c940a590ef028243fc2da8e4f1cca358c22f8384810307540028d3b02960a7c997814104020a6c72783a9211101360088e5d03aa001c7318091000a34ec16d82c91cbe0134660804301ca0a7c0408165013b018c05a40818592397c7338427013a308c21c8080813b0134660829f000a34ec07282c91cbe004472e82db03aa399c0038e6301223b347308069086e1c0473486f71fea0a84997404d8592397c7338003009a109c0508e65099a4244252809c809b004472e82db03aa001c7318091000a34ec0268c2300c600f407580b59fb64482026c2c91cbe004472e82db1cce000c08a8e6100d2013473284cd2122129422f809d86ea3d54280404d83aa001c7318091029603cc2de90ee807f018c22280eb1fb600fa008c0051a76081c0268165009a004421c8388802303ac0028d3b007a399c0fb8003009a13344668e4d22421bb437b801119820274783829b1c9e0b848b540118dda1c2c375873b0dde03ac0028d3b007a018c0fb8003099a233472683770296024c84888a31a62226414d8e6b058e393c46391310506443400881d10261013673380071cc6001469d814b0006399414f80f30b7a330404988a31cd60134611803d0096112c8908e5f0dd61bcc31e80590e761eb472780bd015a483c18b829b1c9a388c11988c6809b001469d82071cca000c733829f1982024c4518e6b0c7239a4230829f00990286213843d0862397c040d1131cc101367db8cc0805f48dc001863f0c72393c78d8e6a800f00bc6608007009a02041648e5f094211548e54081817e399c730851f1c32001c0028d3b010236ec088802f1982052c28c8e5f09420bf473283df0b6e1d843e684610aaa39a48da93d113064d945c24007817e399c0408dbb005e33042378003000e051473284c9093a02d4730953d014102fe0028d3b005e33040d2838509a602040178cc101320014001922b093e0dd43c386a30e5e07ac2e4927d295e16c2040c02f1982020473384d30ad2038a040c0811cca00bc660846f000a34ec0a585b7028a069c6f681d702d203cc10187290e4a1c443ca906d1b0207b408e82c91cbe12841ef817109a2) (q (ReplayFast.packedGroup 6 0xa0e4a285310ec10a06295876084470c6c7d4920483a30c1c0e842119b962b0a09dca6b044629b409d8a1d27b2095c000833b0421088e111880322e9088e111938314d9088e09d883b14a6088c524860b1492186c37287a107f6124a111c13b0c1a296c7b88938842324e452d413b94d6084451d830702762872108c02900ed04ee1088a3a80ef04ec03b8a492706507c536407780ee28ec53589a70bfe088c53786710c460a0c50e4223a70629b4364867b084e34bc5358a5b2a06103c1879511143a095c72a413b80ee28ec5358d2f14de21d450e407780ee29249ec8a1d0276038c535413b94d618049c18a6d0676287406082570c1a4f642f18a5b230604ec0a68d8680ef269c1808a6b270629b421382810bce3f54111833b143a4f6406094c704ae01dc6108d1d1cf5088e9ec800105020a8421385e71faa178c53582231b190a06535930305020a7c0004281884e0ae47b18d1d1ea61084535938314da0cec50e80c104ae0a042ef84288573109c4d3830114d64e0c53682b90676287406087bd04ae01dc61042b9934e0c045358c7b14390a8615c93d905410ae616484271a3a0ae416ad5670bcd0b262138a6b270629b419d8a1d260a0304ab1825700ee304215cc4270bce3f548008c168543269c1808a6b1c420a7e12b8a1c85070e0c3f34281884e181403b91e7185d09062fe82398d021ff440187430dca08ce793842d21b1088e2078a5a842315440f5420b8da248c2103c6950d361dac6bb949d2386164411c8c8e840718744084201a0f644d20f6c301049640ac9e041e595aa0c1c54081e51a9a2c0c5808875283e2c120f5cd4d16062a0451581e50c1a507c2f190c3160a09246a38aea83cf180475241e595c614b45794115867e0002062c6c90da2344a038c0c500e103f66658d1081af03a407e40c5818a167c365857501ae15c42b6865f0d86240c30c40d7818a167c36580d704161b1432f94e31206185206bc59f0d9615d426a86312a42493c2cf8a6904764d24a7140c5a49e167c36580c500e2085c5e6822b01be18c436240c581ae167c06286cb01ba032c06d8223299613cca6b84cf0229078630480d481af1b2c2ba8f90818344e449e80c101ae4a52001c33d2a22095c00140d7a27224f430680d683b31b349664175860e533a060c1e703c205d430681d90181078606081e5127e1a4c0f089231276188ca0541e79266182c0f341e183c20dc47e041e183c224d430d893f0d264d0449e41e79276078449a893309ca186c7d8893e83cb180449d41e182ea030406b857b289613dc3068bdf080612a48588f9c83b30cf47ce41d18d3647443bf84dd076607e4a79417582ea24f20d2c57b2351063612b864082eb14bc49b41719e6a42641ec416f8d9e19ec0b78a8d159a174a0b7c5c717a905a6a1085e282cb19c49e2414b9ea6415c98041478566415a0a2d33d188504e69e88ef282630994458411d880e10041b792a523e2066c5a792e3043a1b2c7d6836726fe46744664115874e101432f8c12822319fc8a2814881df35540a440e7850a093c12881a1090600da071c2570001035e49b852d1265030649c8936817f34dc6a0826517cd02f62bf83750156206441840b5ab7a0602059c57b22c1028662782691d4d02762f88c4e810f1fb498b4081a98e1ef42f3407f8c3a4fda03ac61d0496457a031c57901ad015e1c193c480ab114c7ea404f8cae4f02025c04b009e31bc1378e4a809f09d41388c1e80973b0462082731c6500be8ff8e1c802313642678464800f35ac78e8db11e223c8470f8d1102b207842dc809c800b013c0bc8136800300040178e6680030b2472f80010006114473280071cc600142458cc1002237b40d38dbb0096308c077855701cd00be0088ded0592397c000800308a239942298e6903d601fa002c14b0096308c0018427000a34ec01e80010592397c2288e6501de01e437987ad000e398c25a84531cd200446f684ef0b6e399c0f5802e8007000c02a8e5f00961114611400380ae39940028d3b0096308c0088ded0296000ca3f908301da018c6604003800e398c00180551cbe0f8c0028d3b0096308c01e87848007015c73280010006020202bc0071cc6015472f83e30096308c0a580ef0882122497640558096308c00080111bda052c1f585ad083a4abc73280dd09ae39ac7338057089616dc4b7863d043640e4727404b800209041c24001802237b40028d3b00020154025816f05e9012e7308c230872001469d80550096001c7318e61002237b40a5859721e233043c986f328fe03b4031d15b1c9d015602a80111bda00042138087086901560088ded053e3304732800100c603bc02a4063800e398c0258e6121e21e4c37980111bda0a7c6608001000a34ec0a5947f00ab4334611404b802237b400081e70096086c0a7404b8096398428f8e6700aa00446f6800103ce001c001822d252e0544490810d00c615e42b940638a3e399c28e8523184610e40028d3b007a001c73183e500d200446f6809102962ed42d48f751ed239940e780ef00f21bac3c486d72a02177418f865d0fea14ac297874d0eb60ce45614055802237b42e385c9053e458c660404b802237b485280019cc236042928001000e398c73083e5097a01d40038e631cc23604000805521e2109c1f284bd0096001469d810f00d2) (ReplayFast.packedGroup 6 0x49e86e80118ba21792003c37300120cec368812720c244fc30692951e8a0a04a5d8171057e082c1e581011f3e45f40e681c30ba23f8c2d483e30042257400886010c46001a008c0111971082e19d83730da242ec10542bf86e60ef41dd81cd03864034a934281a52a002419d913f20c20afc87490752282032c070810315f23d6c8a7817126de53bc212810d1d0e18046fd862318c636c2093c60d0da21a2c7a2929506e6002419d8b791f823df409383cb260a0c240b886010c460a044c08ab304ae37cc0b38c2e850300bc910922d09963a1c2dc8e1e82e3261c2a18b88824f1b4434583731f822de47be8495252a0a6c2138009067605c49308127057e2f2c6c481ab262630141bb83dd1712180414043dd8c020cc41408ab2824f06cc0e081271b110a062dc8c6d02ce2052105d06121ba0b1205ac0b5252a2984368868b0cc2286412b86010c460cc41bb838714524844488891704c2064c74490811e32298c74240b58c1a002419d80c10a8e1d82004c0090da21a44140820a80130a0436886910c1a166400480b51ed2110205ac76112921534559400980121b443488f69050202d430682830a5a118205ac6d10d2211641148317159e1a8422a400985021b447b4800915721134348400985021b443488f690c1a0a0c00483dd0a660dcc21a40098da21a4430680090c460a0405a85fb1ed20a0c21f8aa709ca0fec76b8ed115f24c7221fc5e7049210fc4db90c508c314fc559443f9e1a2d1a21ac0090c461b4434885fb0d1a199c21a861d136a1a8c2bd89ba87bb1b447b483710bce0f7493e949527ad0f761b88deb202e47f41ee8ff707a910d634990970f7249ca214c37107aa0abc908428188a2002205fc421084600d45d740098da21a442fd84290b32002430680bf15820c6c1408073030e07b407f81010eea281a140cb5727ba14e20c3d0b30bcd02fe05f86d10d22183414040bf8da23da434884290b32002430680bf0bf61a343308533156a0c6c0c393dd0bce14e40398fb722ee42cc7fa8f6303da51a47ec922313f5061e1bb838715ea0dac90883d507ae041421f85e6817f2e345cf853316bd002636886910c1a00242cc84290da21a442fd8fd50bbe061c5608b57017e281a0c3cfd5001210a405a8f69030e01144f382830c3a4fea0c3c6d10d22177c00484290bf614cc55a89fb017f0c6c12581ed087238e2004c6d10d220dc422a84530b3202d47b4860d0bbe00240c394f70b521c5405f41879f4e061c6484009886a16a438a8008886b1b4457f4009801238f41328c4a8853297421486d1086a08a422c82fd1ed215d438991ad168a0b848508deb0621116611486d10d22174c2eb86a11cee11547fa85e6886b14c406040b58252116421a8599016a24e221ac435025202d221ac4350b321164096845f8a56264222cc129086a297409680b5130511568b88c5707b9114e7e5930507a910d621a845184ae4f64000444d8c1a11062968282886b166409480b5086a04b49d68948886b1b44348820b8c1a28642968a16816b0dcc368868d0cc23da4105821b25ce0f740c080b505c2040449081f3003a47cc1888ff3241e4afa214c52b027502d636880b507ad081680f81ea82fb1b2c2d294431e09057e102815f085205640be4205840a34b45ec442982be39c220bce2f1cae099c6cc441185c65472202c30128310fa618d943107064b6413187ee87cf04b432a43e589ce186c3f98f470dca19121f1c375274d0f868b988ba87bf34ac9528bfb1c5218521e6c957079a14ac0f543cd80b225044ac80c110ae53d449243c589ce509432591e8877f19bc92843b9860e53e2185cfaf2711016698f895a8007000c4b980578a5e1d82001c9450006030402b897512e2215c494802912aa0164124925b0c362d2c4b540598006030402b89750cf625c442b892900524dec1b8951104ae000441985e7261a0164162830b0776548c648405980b2358202bc0c1008a015c03f892880af015c1c3802912a9015e19889708007257c06089450636000c4ba8383060e527c49483830cea015c1d686210ef2467c30a876326e62552001c945000625c21dbcf4724b61a6c17982490ed6529c15e43b3870e4faa111c6930dba1d7411193aa874f15f47a140c58d9e03120a0c1d502810e262bf85cc857f4c0c15f438586de468a0cfc19f23e10e060f78c4c86931a5c7e24339a98613c219bc461066d0c7e30e919a827b19e409e43178d9e0bf67ce94f30ba62b3c2318f6b231600743f1420b8676082a17cc61504fa3c9a17ac61b15bd0b2658b830513d10ae630e925a8543187430d89e900d62d0a14fc36f06c10a0e55282830bf60a7c54c82b91546052481287fd0ffe1d3c15042b98c3617ec55082b9153e139c7d842b98afa1b3c55086230bf60114a058f4313650a7e2fd806b13660c04022807485072a94022828305720a7c03589b30c3a092c41d8b4d15450a7e552828305722a2414f830700d626cc1258f7714f20dbc0358a8910f64a4402281690bc62d3c82b939d06c10ae654c861b26862a8c15c860115410ae654c861b008a1ee43f482b91f3a210419d84dd267e2a2215cca990c362a7c27f84e723323bac183833b15110a86124901d14f20dbc892832f06522a740948319033613b482c8366853f2a9430e89b30bc629141248f7714f1)))) (q (q (ReplayFast.packedGroup 6 0x23c46e891903ca186c34981b680b702ac8a780cb019215e40cc80a7011206544bf8483037e07041468037040e016c02e85e6840f120c04485791e862e6444e41c186ea0b0c1609035183906fe2bc83751cf204d431283dd1eb248f20cac375014e06546fe857901120244045808f0ad6334c6788d03051a391405781bf1d7604d473c41bf8122022c2908c9c815f22cc47e837f113d02ae1ba80a7032a37f4055856b011602446788d130a56205a055c089014e15e40578375015604d40df86150c260a242408e78837f3efc24086111eb20b02057c19906ea02bc01b83dd051a525480b40af806a4d82055c199032a15e40538375045a073481a82c526c60c52053c375015e1b2496580af0d92029c0558375011a02443428f43038242e40df82b50bce178c3068337239a300c6de82651b7106fe046808f288e347c28c8dc2817711048e040b98f424c6a05bc8952646218a057c0ab053602bc05b80b9017602340df8409005211a445c820711b911a604680910116023c238879d232a126c45744099232102447141bf814e02ac2bc81bf08d202ac046808f00c6115424e84a51b8e376415a82b105ce52d434144a5811a023c27388e31136470c3b5882518e6236224ec0ab093a139c250c8e306fe226a24ec375011a02440478ddd1b8e0ac430892cb1b9e378c31d8dd50d123782234d0771216526a22ac08d011e22bc44a861b1c26218a0dfc0ab11ba186c03189190d2622e4046808f03ca06de39891c2814f06fc0db81950146029c3098619051a39d431241b7836e1b24055829b011a0244045808f08aa11a4238879d232a22bc471849b9136236c7da91c288e30234047900b08e222d448491c3114111c680587bf011a024404791b10abe46bc4544469815e02dc05c80bb011a22e446e8919040f24040f2861b040d11560df828488130234048808b121223f48ca9193209906fe0db86c9037e0ad42ae41bf814e02ac2f385e307da183420441b783663d0a00ed4f5003906a66648d0f0bea33f200ec3e3036e11542be86cf1f820dbc23884f50352174c00e81af03e2246c2348463252a16cc2b48cbe803b15f436785d306de12540df94c1239e00743f1846982fe057423480c0892b0d44046808b011e329c65782e50c22329465b85f50bda32b422b8cb4835313d4044857d1f821b3c046808b011e171c8b181a911563bfc6598ca7195e0b9c16e8611195632a465b84918d4e217418288c488e33f041b783510afa1b3c046808b011e53cc2e7928d0442458c0d48ca7195e39d41728cb7194a17d4a768cac836f11c43678455206613dc420808b1f824a948b181b708d204b400544718d9e218c42192a508e1115622a886310863f041b7847188e2218222ac4551f81123e045808f063d11561b784550ac216042478491112e14b444f4491892222cc29688ac8923022c0478464891f0234048808f1092213c4238845264619e43b494670f8e21748c4807110a111d6422867528cd11ce44a887327fe22a222ac36f08d204b422a8547112d11c634b91de88d3022c047882f105220b4232d32308c31d9c22fc747063d116618f943b20890f8e18683e288ab46dc99140fd86a2022c04780fd08b232f466186110bd6333207ec35108aa022c0478cd70c2203f222cc08b0bda17bc680861119a11156048808b1a0a3312220c7a323210f8e1f180070a5623da21fc84b141a211a1f1c00712250a062bf9515096202a41404205840a04ea1eed06305890cee01a828d02bd0a0604c924a82bf18548ae8618826304c404e40b5925e34cc9ed40118d3a1a7c40d400980be01442334007800e14c443c883b00120cec14080110c0225e2008c009067602d494a883b10f20a044be894709ba00440af83dd019203fc8a78af904be00bc4c882570c463a221eec5d107b90a0605a92950022002419d800702be44fc43c828107c636bc29085251e3e3c5488b914f273d0f8e799810307b90a06300845e82bf21e4004833b05024a5443c883b000e002419d85e3260610fc0af921f245a14ac4a689951322095c31183e282bf057c2f083ff08d653b460c415f90f220ec004833b09fe012c001815f260617847d392b9029a11020afc009067620ec43c84ff0096000c2f28fa727e64ae40a6825d02bd11366348e8104d23af2220c00902ba0f2c5fe443f8a62001a21ac38f06c50f8e3008e8887bb4374936436984be037497842bf9e6a52fc2e942818c1a3242105c261260a0af20b8d0351e8a460a0afc15d0796057a0adc3870661001e0038a5d02b6001c004833b130653d42a18b8482b7001c05a9295171a2ad44fd81278d2601fa05ac60d0021012e3f28fd51879001e003801180120cec1868c90800f183400380b500120cec368868b252a1984105801120c2012c4ff89b70c020cc41bb8387139224440c9862b034e06b40ad404b8136092c30088570602187455c82ad0c461d2c3f88b468023002419d804b024e087c858801082af1a4c9e9404b800e05c4004833b016a082c94a828107963cd45fe94e104c24c0c02581570c4627fa140c1c312420572105c94910ae24aa0b8c0090676001c2f191832069049e004833b0da21a2c330865f252a049c87491410196040c9898f5b1fb24a941b4936f090a32fa093d29500120cec0e1812702022be4989900d0c29) (ReplayFast.packedGroup 6 0x3f48ee885c80c70234048889300c6211207ec383011a02448d89023299103e64418383121102ee09681fc815700bc1b780ab005e016c0cf80b90176246442a8887234a0c149d540bb81f221744258693017503e6048808b011e03e430e831f0e921e8c8ca931b11c503e6045808f08bd02e602d802f109222e407c88b5033e22bc30f90190d92231405c91c081f321dc02d8849011a0244431918928461f0a053c6950405018e10187c7236100be017806300b60244045808f073e029c07c8847115221cc1c18e9319e20c1475582dd20a903e602d8063014e0234045808f01f22174449837908c20d3207cc05b00c6029c046808f23861dac41280f9110e31cc44040f9811a023c8e1876b104a1d9c3a3848f10aa4ecc42740a7811a225446288b910ee1fe43b5882521c222ca017c08d005e160405380f9112a21dc3fc904121b503e602d802f0b02029c07c806301fa11ca07cc08d011e11d442340af811e1d0c18f40a780b6018c053402f80c6016c053808f005e02bc03180f9112a0e7c43983831d2903e602d8063015e023c07c808d022e19cca3381b6822f22cc031805b015e03e407ec37f01f903e6046808f1092211c23a885c815f018c02d80af01f2045c42a8587109d045e02d8063015e03e408b81eb0b0e227a08bc06300b6045c02d8063015e03e42c2808d011e0d3c3b387a101fa22d423e91c1115d03f6046808f069e1d9c3a3808b063d03e6046808b011e231442e80f9115102be031805b015e03f42c3811681fb2174454808d011e4c9443840f988c20d3a053c08b011e231442e88a908ca21c2017c063014e016c30882e5005e03e408b80fd024a0d44a768e86824b06c40d986a3034e1a2470285bd1dd103f602d8611005e03e40458d0f1a1218f41878ce281f300bc30880a7099241dc0458d0f00b60b940c08be919c618ec68680f909fe049428340f98116115c0d48350805f016c053806301f200bc0ac818117d203f20c0c90b2186486207ed3770c2203f497b81a3032a53b40cc40fd86a24a3c9bb82e50116487c14c91c700620544a76862301fa231442e88fd11261a1c1828c390e45056601780f900b6029c187805b00c6045c9bb85b7011633842488cf2805f03e402d8611014e018c0d881b3034e41dc351811709c616e40ac85b71bf20604344863b005d06060d381ad29120604a6092f7034505660d381ad0b6e349c6fc81bf02b2524c4a841bf90520c1441740f981f2029a092c0c925ee4db207cc08b00b6018c08b861101f22ea409284dd037e161c4279047116506fe462904710b90496308808b0b6e342a07cc05b00c6045c30881a720ee16e42db8e1a814f029c308805b011a022c07c8cb31bca41dc6ef84e30c7a374207cc0f9011a022c0929077194616e40df412580b6132483b849526b503e602d808d0116049465881bf0b7236dc07c81b5002a348428c8dda837f018c02d8116824b016c03181170b76139c0df8125118a22bc2c292f7116906fe425885d25ee161442841258116023c22c40a780c6016c046808b011e417c6e490771b8e16dc0534117811a022c04780a7917224640f2885508c2470a031c05b01120234047806327be029c08b9379271e18446e49105047636cc82f808d011e41dc2718dc71b7e16ec45c830510a9045e053806300b61b2408b8125011e02346e0905f22c6138c6d98dbf0756212444a81b7a64a218a092c06300b6045c35e8614822f4f7c33d86111e7607dc2b29504814f018c3839379266a07bc1ce40638d92016c03180a7012202340478dc500b6045c7d5823d1b720b946de806309c6049208bc05b00c60234048808f1e76045c6e282e505d236f411e84e31b7204961318dcc822f016c03186c9014f06c40d986a280c719ec657806326f2159c32d40638d9219ec0458091011e334c6578fab2a0a09143e98d0317e245bc67c830f193a14a48958cde80b7029c02d802900c6045c65781b726f24e3ca478381024a518a0dbc1b7014e045c657808b0122023c6698029037e33c4a3c83c0837f024408b808b014e06fc683805b0052018c0ca8d02837f029c0458091022e00a4657915919e2016c0d18c9d00c6340c29080ae836f016c01480a7022e018c3a8808b0122037465781a3193a340c9ba8cf1036e13641468cf8836f02440458d03032a341a08bc0630052016c053808b022e037406d93df09aa13441d182070382068c0cc835104c206dc0d4411780c600a402d80a7037e417c10381170cf6534c9bc83812a3d045e1ba905f0f8a022c0479159199e0b0c93c903b022d0b0e047808b20be068c6498cd51eae3344146c529015d045e3af8033022e40e44528484840f018c014938f073e022c053808f19b2018c9c78cd50052016c0ca8cce837f018c014805b014e022c308938f073e0d44a768261038206a40d181be8383018c9c7802900b6029c046808b196632dc0ca8caa837f06640dbc0af011606546808529194106660458cf519de326429488eb11fa161447341958d4e02bc48c85831211018e02d80a7011a022c047806303e207dc6578ca70c223cec2d4406380b600a4053936b1efa32bc8cb85670cc9016e031806b06ea016c055c6c92595016e2bc80a706ea0234045808f08aa02ac02d81c9194e52cc65584a1195e023404584e709024f0c65840ab811a)) (q (ReplayFast.packedGroup 6 0x16f460081d71dde444c7bf8ed5087a3b9201ccbf50027068c07f8e0702023a940818eeb01c23edc6768edf00d212dc00980850f7a531c01c8e3f1daa4f3c99082a30006035c17d81fa8027068c0818eeb096e03fc70381011d4a03847db815300f616f421880b102d63674292800f03a6004c0ce40b19c0e16f47528ced1aa606b499786fb0e560c1c05841ad9d4a33b40d4c29b05463a4482b8e3e834742ccab285e8832b0b9c04b8907226506062f193850c1d056633d8159250503e60c0867b01aa095c07c8601032a0dc436686a30d8a184c24f85e6832b0bcc124873481f31b341b880f90cf601641a086c5032a0f6411482250426498c39794268333183c2ef8466832b0dc418494fd2569060633d80d5067e11420accd550c1d049655b885713f9047655f88571409045e4e68857150903f63c18b6e81f31b3496540e784924c1c9039007071502f6a5289b5200e2682047c6c50c26158c351405980b21b34229800107ae0f5435180710cf6023c1c580b8811f485433d808f04ae0782047c5770d9a19ec330825701aa05241248429200e15dc03886cd0276144452a8697011d02e68c68210815f038c05740598d9a01641ea923707ae085c08292152512170ca5040af845247ba02cc6cd00b2160436283d707aa041491b80af042652ba057c67b0dbd016633d86cd08a6000402c82110a5602ba02cc6cd07ae0f5422980590cf602bc05c800104ae0e2a05cc67b01aa02f405c853500ed02f629a8ac0817319ec06a86670a6a497450340af88a602bc05bc0d50a822e12057c0010156095c2a08ab28157038c55b4059820a0c2405780b70d9a02ac5c280590d8a3e1c2a740ab80021b3433d86670cc202ac2fd860f0d0203bc3fe824908521d3c05c8257143102e680e80e314f902de05780b70a6a2aec0718b90816f02bc29a813b0d9a19ec33080b70bc602ac1248d83158102de30780ef049210a415781eb203a1d343df93b50c3102be366867b01aa02ac307821b041e22f4017814f0dc247dc37340ab8002178405590b502721ae404840ab9ee64394048ceef0bde3b72047c61b09ce4914a12862105e61b143ed83d280b31cbc7b9804d89b6184a017c059079a1a5c0178967061a264c047897b00d62d2c49889990c3a080c3e380910bc635542fd800309d64914310804c8123030402c83cd011e25ec03589310c3a00bc4b38b4b13323e2c7d791d4811f00bc4b3830d1326030402c83cd011b0c7434b861b0dba3ebc3aa808b89ce186c2f385e307ee17ec3f0841524890166060894f005224c442b80d4809b4bdc309898d08de406a017c02f131a1a5406083a9011625ec02680590c36449434d8faf0e9602342f1824906520c6401489310cb23c9c1bb827d053d02362fd802f011603044c6869512f6186c3dc87e9009a016418380750c863644498408786320a7a026c02f011625ec4c6869501820ea404682490bce178c1fb85fb0f6a186c3f9869b0f421b943bf849312e60ffc37390f3068a03540af830720420ee49748261010e0df402685f0811b022c4bd87830181022e03589310c3a022c1e680c124b609246aa896c81170dbc017898d011602340358930811b1a54aaa820306ee1f1c1b28189291a4622045c02f131a0dbc34a883f04fa0a3c498861d060a3ce4aaa824906ee179ca2b84011df900be017899900e21b7a044c129017900be01780590d4a0ea404486d520310226183802f00b2030441f894f07a252049d4402f86fe030418e949f126200bc426897a805f186c0ba401d803a00bc3fe80aa80c72d3c97d803680b711dc6d0402f80c600bc3b1806b10ca4c8c02d402f805e212c4218091011a1f048c488510ec64c8c0cf8846805f022c057802e80c70074243806302921d3c3a18249016e02e2031c48701120924031408982920072031c4870ec61d3c031938d264600a443940638f821d8c0178089011e217c0318f2d01ce218205bc08b011e55aa017c01d005e02ae926801d0cde19b44404063811a0244031402f8ffa1f043cf8763005e023404880b701f21b3401480ab15fe4c8c03140f9816e1fec79880f90c4203f442f8871076600a443040fd816e1ff43cf8763264600a405540f9816e1ff43b180fd0ffa1d8c991879f01f103f6046808f10be21c48cf835310c103e68cf80aa817302e442240b7811a00743fe87c10ec6024405b884501f2052442193232312211c0cf885081f31ff43a7824901734e3442140b78c3a1ff43a191aa815701ac186889b238207aa017c86310ee0074044808d0122022c047802f109218741df87450eca1f0c15580b70492052430485e710fe04b48c4882f023a22d2017c01d011a023c014806b112a00bc0a44063a31221a202dc029113500be124934c803b0074447801d10da00740178859003a016c01488a680b700741f188c1011a1a5c3588379069a0aa4470402f803a0f8c460808b011e4ee422f8752803b0f8c00e805b015600bc428888310d2215c1a8402f805e018c506805b011a024434a80f90172211407e887c81f31a540468091108603f443240b9805e018c02d8695068e023404891890f861f1c7d788112772186c21f40638172016c031891910aa221c4f0813a80c7016c05c80ab01f24c6403140fd8c3e4d7a07cc851110621a407c831b293d018e045808f00c6) (q (ReplayFast.packedGroup 6 0xc4400c94e51f0e07a401780d527b20d0405580010a6e084200cd23700b2008c79d938f072a006202cc613246e1b341b88f93005249f439786bf0d8a01645ee9429037a06ac5cc82c480470c4406a93d9015e1b340118f3f1e16023c1e3800101c602e2011c6130c2a0c4436680230e5e1b148698397185a0ef47d5945b00621b9c0a881b904361b8401740af862208a49ec8217283e03541a080ae842f085c11594e50c2648dc03886cd069a3e4c61686c10d8a548c9c9860f06150d362e1927f271e183a188c31101ce1b341d340e781ce044202cc37123f20162188c311069a04421c0c67f1c5a4caa1a6c381069a460c5eb88e924d50c463668381061a18b433f839327960d3468c8f9706210e061868381169605241a6945b1ea64a0a1c0c609169605241248661069a19fc3528fa129a251d405ec60f084e00f434a80bc80b30f2c02c437d8d86136c3604353a7261b121a7d07f28b10d361a6867f069e0d46077860e869f01c41a682490bbe3f4c2fd93072416186c00e434d80e219fc98392bb0bc6178420182492416186c304801c868b3e1c1ec431fa71a407453d42dd91de06a416e88c886173d4c2f14303a4b62b4217dc58707d10be69a28c0885ef04ec80e81e485eb095c51042838506285a174c779272906a60d48a5d05d203540a482491b062ad20d0c1a1051e18646c4927e85d306a45b280b705d2092452e861b24b600a457a42e98bc60bd41748b2703522d942fd860d0ec2139418386a9177608045e142f58bc602dc1ba82e9164e06a45b285fb0c1a1a243b092cb060e2dfc34a86a8835301ac05bc2e9164e27ec18280b7156a0c3c52e824b08f22e34a0f93c7252a06a43b040b7816e0352174c00701aa297405b89fb06e20ba45c286d316fe1a5430490c50292092417a8b6485d3150406a42e58afa2e14172941f0ec2182c18384eb23a21a542bc8b7e85cb035405b89fb0c120c1c1e2806b16c902de33f861d156a02dc1df8f8b171902de30e80d5077e02dc038932916fd0b767368e7285870dbc77e42bb8cc621aa0e0c33f03810aae9a98a1485530004151c0d50422095c8c6429f9ec6559c2f4429982d2415a146c36f0336357c2bc881a850f187440f425184a235440a4401d95be192c32b9008802f007400b403f803a00fa12dc01d21dd091600e9336827f007409f423b803a50da11cc01d05ed089600e8fec84270074380420b803a1bfa103c01d0e05080e76885df1c7507f6180830713bd07ee57c84cf18c232fa0f6c13b221207aa0f0c5a304b5070605580d4837f4c0c10540f393fa03cc30e869b0efe41140fc87f30e8e0c140df85fb2182178c5b38249036e496c29d82ad170e2bdc094809b20dd06fe182807481e7007430e83051e8e1a6c3bf904503aa1fcc372874711e61d840df8649282a1aa407984e10c420b6c38086150dee09f479390a91e6d06fe3058760836f139c30e90470fe6022c310874704920be20d9c6dd0616022a0d8c6e529f106b69bf8342834711ec73e416b8c1613ac180951682c3001c01c867b007a109ca4193c72a2205ac0b081a2835317ec18d824b03da01cc8b985df1829068e01e8a5916462ac45bf80fd060e095c4fb85511caa2bc42158fa30bbe394a0b5c0390d92001c1d3830e82c314b401e40fd8c0a2222027c00723c500f601c803d009e00a4035816b02920924a1e9255271a4e82058c6cb074d013e01e803902d602c45a9804f06e203f48a2816081fb03f415d8b8081fb00a457e824901f9013e01c80b1007a05ac0d1824900d62dbc30d925b009d068e1ba924902c32dbc014955d11f2022c5c9404f80522bf201ec03902d602c40d1803d16a62cc40278a05060a187430a827d035205842fd807482c3178c1248f38809f2814598861d0c42058430c804f0fd243642fd85e1218246d2027c74f009e1ee20b0ca0504fa05840d4c657049610cc7934161940a09f431080eb860a345201ec039007a05ac304824b287a187434087fd0e9e013c56f403d8072068c0d4834702d6278c4eb860900f6280c33591750dc61ff440188050e9e1ce43bf80ef25d209240ea90070f220cbc13d82d702c200f4075838d200a01e20d4c0b102d606a40d680ef140a0d2c57e41ad849206b45028afd166240743a987470dca3c9c13e86150c42035430090d8835b09240d6861d139640747e88a02835b09240d6925b139506b61248d7d15a6182411c866d15e1068e01c816b0162068a0d4c9e30c3a02c45a9804524a62a720d1c039023a18240d18b4b029209240d490070eae26d4143869a835340748038a7e83470474304836b034650f47b6868102921ff4124874f200e0ca44da86572059068e1c9811d0c121b345a58d19029241cc8429263029618840b48d3318ee28020cec601168d047608e80d482d702c4a7d8a6681af095c183830317662edc3108c788163507c0588a9d16a2291c183855110ae1f2457040b1800e2c4203dc301060e275a01cc07b173600e45aa860d016243045c18531131e17845ed84f5108102c65ca852b170501ee2978b82808f0dbc7e040398a5a2e0a009cfb719da068c0658103020203fc7758ea5002600e40a9807b016205ac0d48e071b3a16f467681d32236011c86f8ed48163068c01c807b002603fc703810102063edc0d68ced1aa64cbc37d872b1dd6) (ReplayFast.packedGroup 6 0x299a0e2c22b15fa0dbc0e085e10bf6000c0358a050c3a07145c98abf14ce13ac1808c75277108ae0e085e10bf6179c124800300d628141158373038a2e4c2758a670c3a0c0463a901c845701ac0e085e70492281412082288383000c0358a050452070457e822b061a299c12582418482299a0e0c407120a1004161837701aa01ac502861d038208a2120cb31060a235a114c03d045208ae29f8b9284532afc01c86cb254a2bf47a28a0514ce08a459883731ed908a630e830506f23f3469483ad04fa09243be86151f76321210fc4e50005085e1c1874d0e9e3cc43bc91a7261d06ee0dd8aa883cb14fc00141c18ce2475a0ddcae90aa22db20dcc0a92a6a188c29e4057887a000a022c5192469000e0dd81c11542070458a8217008a015c001812d03721d8202bc217008a079402b85610b020fa20dcc38306360cac1ed874c808b07940e0805716be19ec0dc8b15290617ec02b81c103ca011410a94f513cd06e60f281c116be015c33d91d30371085e0e08a4a83cb06ec0e08a4b03ca07045af876115422d5c17d8b1483cb07040dd8b1515420c1c0e08b570382292c02b804500fe06444f394d3168107060dd8217038207940148ae716320c1c2a88aa4842f07940dd8029038225dc19881c10505079610b815703ca085c18281c1008a180403a8a4e842f07940e089eb274653a20f2c1bb13a207040ab8b1883b350ac7a341c18376015c02281c103b22a244d9861d2aaa1ee41bb87e91e7618840ce41d98376070402b804503b25444202830f0c02095c72d81e5133e085630e942c83cb06ec0ec860104ae154441e89c518ee265c4f241d9808a28cc03f89d0838300a402b86c9074e01ac0dd867b008a07045448a99153e0c1c1f241c1837601140ec83070aa207040f2808f15b907660dd804514662c340478b1283830c1c2a88029144d06f618c93c08377001c02b41b9906a1d820d9d0032091029e5a3842d054d015e02b80a68357128c1d940a7949a0a840538b17008a06ac1ba81b315ca3c5c1db41b3805206ae05382c913d2092c15080a7162e011434d925b2aaa3ce43ab8ae506ee09f404383288117186c6be808a814f06ac572830d16b20a84526804500522a8c4f4808f1686067c5a58b5316c2029c33a87c70dd106ae526830d03562d640dc81b3203906e6022824900d6022c5a141b3854201147c141ab869627a20cbc5a116bd064630d87f30dca4a620c0c67720423f1c7dc417184ae266a0acc67f0222183c14c41258afe02949f381c8817b0c8c97d40958afe064c04a836f00be49dc9f394af209d02de2bf8197012a0dbc1ef829706be0d3c01b40a9816e0494014836f06220074187923727b20bc405e92a502b2064c05483df052e0d7482b8b0e815315fc1c4840728ae02a49a3927708ee0ce49ad4159862205641b781710022515a0b8c67f21d60d4205ec125005248dc1b781491ea6460c05e857903363e9440d8036817b0c4405b8125005219fc0a48249003a05642fd86a5017905661b785e10bc605a411f947520ae18541b393910c5e0f7c9544125824a007405b815913f235341a5930682b348dc2bc837515fe01ac1288149049e189472c86b3064e1854309870702322cf2092c0b70622049403581490492481c59081590d01049618880b70d4a151401e8695024a17ec0b88681205e056412480ef0c3a48220b8c0b7164105663fe874f0a820bda092c0b7024a00742f085e3261a47ec5908615250618848608380824b0074318927d0c2a0a4ca1941158276442c0f540b7816201c4352805925ba1a5429786cb016e40bc30d861d024a27b205bc5fd016d03e65ae8d7f250a13548b1926480b3151401e401d80b21b2c1d380f906220164038801d022a199c0a489a1049205c42fe902f0d2a056451c41718a5e06a208ac01d00b205c433d8a5f022a14c401793090a5a293208ac0d527b20bd408a417180b21b2c092415994ca09044d2401d80b21b2c07c801d024b3db41da9033080606ec38e401d81f2016436583a7029209243049007136a007207cc67b00b201c407c86cb024a183c2f085e302d2511c1d39056824b4f6407c80590cf601c409285e70bc61b9c1ff944708ba4e4c2eb8019067e0094963412580b203e4aae86cb00e2049430a82b31a4a3d4c1a941258d424f6491b867b0d7218bc3189441179e00640178531038103e602c8f6d01f2100c6aa871d03764164a2086b90c2903e602c857b0cf61b2c07c802f057e4514040834102e21b8207cc0590af63db491b86cb00e219ec8a2860f0bc205a40a386150c321ae431880f91e9a175207cc215044e33fa05cc60f190d02be00c81d8815709248a2408f8c3606ca02cc67b039e016406a808f28ee049442b9484811f016433d92bb0dbe023c05582a30bce0ffc6aa85e30d9a073ca3b831b11da199c5bc909d02b209f43d5833b297a06040578377066a48e488540af8d9a2de433d8d1923d60c2415894270c26064409140ab81560abc33d8249011e0dc4366805928ee03540e786df0cce4e343a687591f720ddc1a280f8815719ec02c80d50c020a8c124808f0d9a51dc0e786670cc2484ca5e901d0ea61d3439c875904ee3ee417983771a31023e02c867b067e4f6415440598cf6073c95d838b01de092490390068047482c3d94019800e02bc95d821f015e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4c8c18191032606640a58297052a415c7af891f09fa01441108009130a368a0ccc57d00520644186836f080613dc38e934720b20f7a05ac1590cfe00a491b920703324a940d1840300b613e436a838f0586385c0dc80b4833307fc0ac80ef0cfe00a491b814b052e0a547a9918320ae247c2098051130a184c65f922d09b206620ffc15901de00a40cf41bf84c209747e5952a82b30dbc33f8029037e056430790170c2a05a41778bfa83db4e3480e89ae83d326d41d089c683c30c0418389da83830c1c4d841bf9ea639420ddcbe10005067e2bc819b03230dbc40d90ea82df2a2c577416b8c16000a0b0c3fb0005048e296800281fb1de43bb87c11e624df42ad40718c020ee2036c09507bd00360b5800d0cf6011c986400d809e2104036804f099e00340f482270b8e048a006c67b001a169407e806d001a1af40b594f5009e3ccca0f800329c2001c187816102a601c433d817f29aa3db427d81af02562034069912b0872363c6108c3117fe41ac61a400d82d63ccca0f8f69000e19ec36792e102de174c1cd857b1f4e5354006406d800e01b20b5c0710bcd05760bc928680e34a547b494f50cf6460c7a985df00e205840af90b12a324b3ca7940719f824a547fa94f5000e0c3ca0f80030bbe3d4c88183e12306491c038867b0d423bfc2d28f7502a205747bc8e2482bb05fc0ae892682474cd40914161a83e4f1a0afcc5908ce000a006c151001904ae03885a503c103f6a3d815080db4e3c2d18f3b03ee01c433d86130c2a2334882835500da02cca8f40f181e203f4861800300d627540958047033e2c94506939902d504ae51b80fd00d627541258ad101fa01ac15c89d481fb03c458d861b01fa1fa451b812b0492057c59280470605057e58d80fd0fd228dc095824902be2cac0b086930c36022c8c88f8b0a762b443e38faf02520ca4328828d0dd200e20b0c61b02c1057e07e87e90256092451b8b1b0c36057c0b0c0290605057e078867b01fa1fa40958161164a01c40238bd728663d4c0af4161963603f43f480f122564a62095c0f1163604ac59585e30c1a179c9f981610cf653d403880472866511a0b0d33b164904ae2f181a90c1a239400140fd81e22c6c30d923b0f722b443498695165600e436490188113407480f8249011103c659480f101522caa078c0f113aa2ca4334869300d60e4458d40f196524f940d440d780e200e205dcc4b02ce381203dc195048d01666af80388093344c0f6403d8aee00e6024803900f6012401c8059151e00f400180bb165a158442081c10b02137433a8b2f29ea1c1430e89d6817700f40f2407b92c600f42a380028093001c02c403d80b2001c01c8b23007a14ac596403d80720164213803d0d2653d454789d7007201fc51c40398092299405d807b007102ee0248c7f143501ee0248a5900f6000c35281c10a6604ea03dc0491436109c01e838329d22992024c04901760e0c34982232aaa186c03d806b03022db203dc3a9140601ec43a40bb8092070401e805900720ea405d837529a62dac92081bf01ae14b45be40d7807a016401c94d30d923d0c18380f10c36064406b852d05c903c601481ba817700f40e0853f007a280407e8b9080930164024803d02c214fc55d40498092016407889b929ea02ea078c0590c3a02ec420856109ba160455e86010a1102ee0ff8aba809303c4352812b053601242da822880930124095824b017604b419780590d9e15f405d80f1042e14c4558412b825608ac024c0f100922aea115c12b01e201240ffc52b156104ae09589f701e204ac4dc8383063602ec48a92d10eb504aea7a805881e3016401c83a923c502ee05d892d1296215c4c540bb80b253d405d8059007200f436483a70a7e262205dc94b00930e0c07880bb00921de440e83af0b724c3a024c3830d261d3c3b187b9271a497c0248249025607fc1d682f3054a24b41ba82bd270e0a3c1e641ff83fe1dec3bb875d1e6246ec631930e8093497c095938d009220dc1c18675063649d4641852b075e162c11b877b0eba46ec00b850f0fba176c4c540f1870623fc4c4853126d204b43a6874f0c523cc43bc9367261e0eb41d782d903ae131c078823a84530ea401c869304521874aaa8223283a150c4a54229937224b405d8a00838b0dfc1db41c182c2016208ec24b05fe237a02cc11d0382016454795250ffa1d3c0e0811d14724ee44eb806b0052052412481c480b3047402c8307023a182481287fd100620143a186e50efe410c1148a7f005226e4119824b143508a61838eb7023907160e08a39203a2b4a0e0c1c1023a0c342a08b908383047418880390c4607140e086691c5a26920e2c1c50c3a047418893430071071608e81c501de07041248d831371071618681c1023a000c0e2854b1401071608e8311000600e43038f4a83830474035814904920c4401c8029061a070481288030dca07144b08ae903d61e6c3118afa84271bdc10941c590061b94035803902762944273861b277e29920e0c609023b047401481c116de186c5338afd11f204741ba81c116de022c5c9857d28ca433c59881750071047608e8a66829718640af83ed08fe00840a585e6838301ac502861d045207046aa90c1049203542fd83010c46190c3f58737256209da0e0c06b140a08a40e085e7049207145988abf08f2) (ReplayFast.packedGroup 6 0x1de1b782952a8e0d92036c31100220dbc05e806d10462eb45a7803706ce01dc8a78b4880db1b54030c20f21ed00261b7800903360c4405e86a30022018404c83e307c10186188819b06de0d3c1a686b71109004619583390699002600e8029001248dc15492a500221ad435b86150c260a5c478811880232d2c1b78011288a0d8c1b08295052e018402d85e701be025405280b680230c8c00880618802101c5d6401186460c945a5836f0bce0a04008835f00d900461b7955d0bce016c2bf8365024a206c086850680131a5400880eb00c21a6c3ab802908de18641308097003a198ca4b83230632035419f823f0002183c004820d2779018623786190d9a4a94057802906de006400e8bc706be0c9403040eb823603ac36692a5015d03ae014836f2aba062c13e801108de1a5406a87f30dca03cc1b186130c421ad495281b701d606741ef80a881e7062c014836f2aba007414b88f10a1a1a5440887c70312156c2c086c70c4209f407980eb83fe03ac59940f3805214340c5801d052e23c434a88110f8e06242ad85810d8e18843f986e501aa4134079819d03d103ce01480f2836f039c1ee81a283175234008411b80520c3ca22836f003a5574366839307b64f2a030c23f0682018430781c3026a0432008c0110052143434a836f2aba0074013869b102216043ab87c72796157c0c4836506ce0c6430c86150c5e1ad495288f5023602a409d8229036e08ea08dc3ed27790046014850d0d2a0dbcaae8027102216043e3855f0312046400880330042184c310810d1ea64fb42f182b110cd043614b8097123e43ac2f340118a1a0dbc01385810d2a20443e3855f0312007404b810d06b22d3c36180110d3a072a086c50d06de009c2c0869510221f1c2af8189023200749e5944506c6043408d92a4821b0dbcaae80290a1a1a5440887c70abe06241b19445004e160408c81dd003a4f2c14b809704fa0d1c1cd869d0d7e18841ea8037021a062c38f83e901e6160c2c6828f03fe08e468a40f381e60a0a1f4cb331e5603c21eac6950fe61b940b485fb07d250541ea43e9854649121cdc6a3023741e43094119803a00a41b78297052a025c30886c70d7e0e6c1ac869d0cca4e2c08d88f502320f8e40d81cba5de179a08dc47701be049405281c90396086408d41199f0a04649fa43e1858600dc35b807687bf023c12043dd842e06dc12843db86fa45a2049c0931ae10f5e1838232869f066c188834e87ab2ccc3cd823287a7007436043d1854e067c5e49554879b18740dc43cb97e60ecc6cb42d59ec60b521e3c19b06de50421e2d45326fe141a14dc29b02e2160c0c843c1876645321dfc03d068a0d3a03cc42700f1000e2068002877b0fe400143b58862000a1d9c43900050e8e21d80028743111400143998892000a1cbc43700050e562238002872313ac001438f8856000a1c5c44300050e2622580028703113c001436b881e000a1aec53300050d562aa85b286a7155428b43518aaa16ba01cc56f00710d3e2b88038869b15cc01c434588fa00e219dc48100710ce62418038866b167401c419b833600e2195c51300710c9e28a8038862315e401c430b8aea00e20aac36b086901960728154802f019400b415582aa1dc2181d237215d0bee34b90f482eb00a417d822701de0ae40e78575251205d217dc03901de1a4c15c88110f8e0bec310861308de4e04141417582ea08a217dc03905724cc414142b98572186c035823a85eb139c11d42f18a5608da025c04b00050b9618e831b022106ee86b81ba834348dc0d042d98ef218dc821400980120bd2164c009290d045e0048116857f0024a2a40f3801203ca017c009005d0846004821081ab002406a42bd80124b6a15cc00928050ad600494a885670024a5e42b180123c8a154c00928b90a9e0049268854b00241cc42a380121dba150c00928dd0a6e00493ae85330024437429380122232147c009121d0a360048af68507002452f427b80122b62128c0091559090600489f28477002452b423780122d9a119c009163d08ae0048b728453002451f4227801228ba110c0091441085e0048a9483ff002450441e9801227720dcc0091421068e0048ac2833f002459d419980122dea0c9c009161506460048b8e82e300245d0415980122b2a0a5c00915d9052600489cc8223002454240ef801229d2073c009137d02e600489fc815300244d540a786ba4dda03bcf2500710026004830d01cd002603b806b029202a433f855d067e0abc00480b9084e00240538603015201dc03581490cfe0cfc74588030e72157415a82af04920a6c183827b19b6152440a400980ee01ac0a493030cfe0cfc00080a704ae180c12480a900120aac54b896114ed02d61838a96814f01dc0358149260619fc19f80010152157415a82af00120e7c56b81451d32339c1358ecb0c1e177c231845b1d863b1c1fe8ec480ef02a405a830d014e182474587fd0f821d3c088800910a600e42bf8f9b08de09241b993e32312062440d90570c2a188471680ef203a01dc80d89ac81df07ac80d89ce814f02d418680a90c123a2c40186e50ffa1d0c08882490012029c6a294a5050e07a44f840b58c1202a433f8e8b10061b943fe874f0e86044412493d900120cfc00080a703da05c44d440098152056407780b506de15f40149237033e)) (q (ReplayFast.packedGroup 6 0xec2046c22904421a5c1bc9555015101860fb8350804f018403580270b6a02b2030c0270b6a1874154932b057e4302013c61d004e0aa40ff830d03d20c1c0558009061a0ae430e81e9029234a407340278012186c03580a3013206640309465046615741bf827d004e442c15c402784661d8c3bc83d72085008e5a58019804e00642da802300320234047404d8a5603c2013d33300330064013804d00223d0a026c027003201340478697166604ec11591b32016028c92d824924761de434f93870345013636583a7004d00660139465004e006404780d50c02035405786cd1f2248dc1b881a327b20844071834101620f641798309016e1d4c39c804d04ed02de80e804d84920132058c371068e0ddc1dd8f8f0eb61d3c3b1901d0a4e0452057d4650275009e01380b1061a02ba058c30d0275009e04780a3004e02a411483052a5e0882013c027015f07fc125808f0146496a013c08f0696023c34b80a303d2009c92d82490bc617ec79e408f8012023c0a5822702920c0412580d50c0202bc300830100e902be34a865701ae0ca40f581b10ea5023e014808f016207aa047c227015e052c34a808f022102be014822701ae07ac0a584e7022202bc13d833f011e0c1c5e194db177502be1888f92815b186c01140a38c360aa41ba955d05e2026630d822a812f45a41be9128812b155c6e94093981a0ed460540778a560642038c0fb281901be0cd803880db2f946b383a31ab9016e12580e6808b0e246234027861a18841a386150d960f4c00e910502561afa00ac0a9039e1b2c2bd8697053200542c0801d0d7e1b0c31082ef061a03e411494cd02f900560e780d70a1a00741a38807002a11bc9f7865b00620d4a00ac0d70572009a008c3110afe002400a8011008a0ae4030806d00b6185430c862f08de2c1c2f38249203a1434856406d8c3608ca02dc045002215fc34e801d0afa005415c82a904fa0024030805b06ee1b0406a8621051248dc30d822b0a8600bc0268249203a0f5c3a9874f0c021b943bc86470b7a4ba2026c01d0d3a0df410c800906221a842f185e707ee1ed4094804d058a47948b8817e809b007434e837d04321a84026809280c3186c0a5405b803a0c443508a9b22161d943b487631f5e1f1c3bc901d075a0ebc12482f303f20b1405185e70bc604a4350869d025a4554017846f0c265394026cd75066e05fa022c0110c3615fc00880150012052c15c831d033208cc1bf82a90aba09f488592590ec60b62008c57d06221a544058009008a1434008819f045209ec599831d009a348c32e4011862215f400a805b008a002400882b30d2a0dfc0b8808b01dd004634a869b0efe1a8400883ad032603bc17f83b70371011634e857d06221a5402d806d00c2005400480d5008a2ccc15a933e808b09640c486950fe61b942df81f9008a01c413d4045a46a0114094882b092d01b600e813b04520a841f2406180b615f4188869510161efc00a857f22aa1224030806d07ce00ba036c57f0afa0c4434a87f30e8e202c3df801500b64554237848b00da122430992370c6218bc36e87b1297204a412c8189003a1a7410c81c3012635d48b2406d854a0a8c037861880c30bd409d405b86221a5434d877f1016402c004857f0d421a7411d814b0466016c0cc801d00c20edc1bb86c10c423cf430080d480c315fc11d800902960af492d405ba4b60c7435093592086071414e824080231a544058f311ff2193c0084015802a15f4188857f00b608ac2c1823680b7186c34e8581003a1b0c1bb857d06221a5400486a100b601842c18b3303d60edc09d406186221a5400486a105060a341db80f080b71a5434d87571016402c02d85831666045417b81ff053a3d1a02dc0f123da02e200ac57d05360c42008c027082a1aba004c05b0c3a01b418680610afe0054004801103120a6c12c406180221a5402d806100ee094403f823a80c300a491b80110bf6178c0b4806104a501de01482a900221a54917805b060201b418680110d2a53e40d1807f027501b6008869500b601b430e821727ee08a2036c05b0c3a004434a805b06de1a6c3ab806d044206f408e406d80520a949d5800900b6056401483cd00221a549fb80ee809b1a5440887c7009901860188035006e0a5c30a861909aa23d202dc02900da09041b7805b00c23db40dc81e9054a035443a80e680db00a403081e900b6186c07380a90446265c0dc4061861a016e01482c8809b193437440118336004200ac02906de02f400a80cb009a208c9408061001248dc33e805b070a1b7a02dc0370cca0fbc02d4061a46e2d3c200805a809b002491b836f0d46013406d83a900ee02f400883470786086c1e483cf0c56184c26d8fe90536366c7518ec91bae10bc08982cd20b50136065802906de11dc23f84c909a24a041e182c325de3ffc0af401586de00a491b807700c20724411804d20ee005407b8011014a23d41f683f102bd00561b780bd002a02b40aa8325050101360048cbe8023002418880110132030c06680cf01a2006c1a7830d1a7100461b783110d460024026830d00da02f400880950cc60c9c1b18367006e0b9c9db409586de0c4400880bd005200e41a685c9068a072441180ad28a62eb2036c30d06de0c4400480db066a0aec01c404d86de0c44351800900ee01b419d804d069d) (q (ReplayFast.packedGroup 6 0x1c40318d4b000e0172038c3971ab9018e031806f8716356a031d1430c7635a2030c00700c60184036d07b1ec9018e004800700c2359c91b92df29e20404187907b08220b8c1708d3f296235a46ab85ed0bc2247c0158ad680c30a7c0038d6717ca01b41ca8d5b00bb41ec86f401b817e006c003852b28d9006e00480bf0036037c06093390c1a001c05785b50d4a3c0c074807d02f6383400883151d5a09ac138934e809b001c026401b800e02bc02e86a528a643e481f82eb26fe07cc4669451073e006c05f85b506de01c40b9806106ce071c331831100de03ca030c5b50d4a03e202ec0bf0036017400381ef0d4a029c0c483770b6a14ac0318153073e4dfc1d2834703360b1c175858500c248cc07e8d651b5a3a0474b8a1502864f8411a81b30e1d017605f805d00c7150c060405d800e006c05f85b50d4a054c1cf937f068e043400386a5073e0dbc2da83111cfe21ac33180d48037001c05f85b50d4a017406f80c1073e03ec0888133026a0dbc00d831102260d3c01c83f500c5044e00381ac8223001c07d805d0d4a02bc06f839f068e4dfc0b680bf0b6a04362c2852b00c236b48348dde81f7001c352805d015e037c060937f28a60e7c0bc80bf0b6a0d5c1ad81ef1196514417580f983361614079c3510899037e00380de81e3001c078405d800e017406fc153067a02ba02ec009015e030405f81e501be05e4352860d000e11b4235805d07d6006c16140ef83ca03ae306800881bf02bc0bb80bf016e38340bc80e91e06037c00486870bbe057c3ef911681d3315413a826d01be3ab48138e6e81bf037c62a40e7800e56ba071c0af01c63a0c1398271185603968a0841681c702bc133826504c631ac8a08ebe81bf390c13782651d5a4c1473740bf817e04ea06bc331000e2854a748a1e817f001c00480af10820cf205bc007142628b2057c009017e18347758007015e38ec138827304ce3a8462494f1000102be0048f69001202fc057860d1dd502be00480070bf63e7405b8921260600041358ea129ce40ec83d8eed28a216c42f68c5f015e3ba205bc0d71dd602dc981800101be09ac75040df8012001c06b80b72606000434786611dd63da418794e7055e40ec7768f99209617b456b8ec6816f035c7758e3b04e2099c05b8ea081af002430680be81ab00e41a684d30685033e7b48008819b0dd4188916c817f033c05f80cd189102fe06780bf0002035c06a8e3a81af033c21180cb2165035606a810104c63a8206ac0cf279a020a067cedb00120e5c1d98c49071e3da476895651dd63b448b88ea10192080c13193a5000103361d08fd51da1030e00383c528a6020c02540bd876600241c08eb90bbe1a1c121914c811f00243098bed1e1e48b49ae408d827602f404783f727e205840358a0b0186001c59a83050d3655543bf904529020232047c007017a2cd409d86550252023c27f918116ea00bc34a8697178a0c440f58029078d023e04780c38d2a1a5c0f5819b00b5023e0038b3500d6282c1828487017a1a6caaa877f011d02f630e861b141601ac5ba402f82d6186c01740b9876a2032003c007001102de982800080df16042c2831100dd02c60d48ab306622e22057c1a91582161c564403f807e3802056c52b035102ae3538ea281532fcc623809d014714940d4409f813e0e3c1d08c52813f31441d98ef48137310c1d983a11d8a3f5476140998012011c95284fe812f30cc1d08e9a811750046724077951a025c86a9168805f087c99f402780123da40038e0d06ba205a011cf13076631a200cc0110e5d005602585df02bd004606c87d680130044004801501de02a40ab80d4802b00440048014802300240ba8011003215fc7c940098022008c008800928ca00bc013807702e100be008800928ca00a415940278022027c004946500520a9c013925b00d604b4017821b06e6092434d87571016402c094808b062207347a8809b070e068c12885e709ce4e6a045c0271016402c91d881d0132009c48e808b04a1027e008800928ca00a40139235056500260048011061a0a9c04f814900fe044204fc34b059102660b881ab0345023e822824b011b1a6c3ab901d2392023200ac019003a00541138283039e006414c86cb0af614c4091862d1c8200ba046c1d50fe61d1c29d8f39055a04bc16980e5013e0e343b686f481130d1425640118012004202dc3451e1e0efa008c027011a0b9404c805b17920044044808f293e039a047cbc90112088c1e881b88113085c047819e8023016c5e480990d2e02340138011042e067c33a869b212e1dac31084192215004602d8bc90132023400880890146213412840a386ea00440c7408986ea009c3588223031e066202dc08d0032026434b802710161a6c805875700b6028c04481e8814702641a5808c80b7026404680270d2e1a6c3ab87f30e8e202c80587b90fd20064243801106920a4c02d827d1c26442c0c481db06f6028c05580e7060a093479b8f2f1a2a03a404f84bb042502ae01386970d361d5c405900b01120062051c32d1e4e04a489e80e680b7006492d82491062016a04cc08d004e0264051811701a9028e00c83751eda0aca04cc27b0222088c0c9408d811a0024113408f8cea1a5c190408d845208841bc8697004e202c17d900b03123cb413e808d02ea00647f9927903f2) (ReplayFast.packedGroup 6 0x35640e98064802f01b40028101016a015c1da8e0f014e005a021c57d033500761bb800d806a00b400f82c2800701b400280f7020202d406380c9006a007c096801d0012033c02781f3255e5384042815302e60034001801703aa015c1da85bd0246010c0478d491a7a0eac19980e4811f0754032953b19ba40f40a040439b4a326c68d93f3090e382200bc057076a383c6fb8def0bbe098c6f34003800a007c042815301ee040c05a80e1045e01740188d731be232ec70a81231c16043c16b8043044a000c00b4031800a03dc08081030062331c6708c9f06660eac0f280e480630014081805d003e02140a98123008607540028101020608bc018848727e600f4a9d810f002e1c441de872902823aca01ecda9071e369a018c1d503ca3822006c005003a00d406481f3255e031c09680f7020600c49f9800d0079016e09181bc8063024c77c838f1ded0076002801f010a00740b9805b020602d40658035083a00c4846819b061623d4047409380ae0ed477a40318196031c2d881e500c10076002801f010a040c05a80cb018e00d4018841d02a206dc2d8801c80b7001403681770202031c064812d019618cc12f805b0bbe02e471a405b80b6179a036c0630196032431985e300b708f430a404f82ba033a00ec0cf1fb2009c0304005800a00740658035083a057c04c801f0062032c064817102ea13fc3198302803b032c9f9801d0932013c0ba8cbe809f0014011d2a527e500769f980b501490016002806301960324319804b02123f6401a841d018e00c40a8825f013e16c416e82191851001601a80cb018e0324096841d016a097c002801d02ea002402781910b02008c27f90a702fe04a47a0805b1f023f24285846f068a15643e18faf03ca081202dc00902ea04a402d81e500d9016e2f383f7001207940f587b50275008e0658035083a001405a801f014a057c00e92d2800b031c064812d019600d420e80b50062027c02d81510b62034c0bf8061004604a400285bb0125029603580a50226042a02dc09f09fe00c406380c9025a02d40a880d3030a05fc0b681771e8206bc02d8031019200d41a99229202d027e0b880cb006a107405a81ab018e032409680cb006a107408484fb03f24fcc04f81a302de058418080c482df05bc0dc8aae835742349f9815e81a7030404d84b30355031661b83b31d61024e1c480928173079406240b5806a032c20e80b5020e03fc02540b5820e03fc0af81050192177c12f80888047008c1c483b518c902c6065959e811302e4058403d807a0222006c00902ea007401a8031001a0d4c9e4407782e2440c03b40b1901a0ecc41c4077a222173a036c3110d463d0c1b78113040a07ac069874f01e20ba455940618292070c47780b0800b0794030806d0009001e00380b4801b001c03b4009801a002210dc4110011070600381c083c3001c0f0416f800e05ba024c007009107460e880088433001c9fe4215842a0022023c047001107660ec8008842f001c1554213800e44aa0fec00703f90846a418008841f0c5c004420d85fa0022062c0c50011080600382008407001c49341ff800e5142059c0b3001107e6342800883ef00240038ba683e7001c538800883df001ca0d41e9800e41ea0edc00716e1073e0038964839b001c81d41cb991a00220e4c0072541071e0038812838b001c9bf41c3800e344a0dec007102d06e60038a8a804b001c01241b7908200220d9d0c3001106c600391a0835b001c56b41ab800e08c20d1c0071385067e00394e6833b53d4004419ba9e600220ccc00728a5064e7e08008809f013c0044191a6f200220c7c0072071062e003890283131584004417d800e454a0bdcf9d001105e6348800882ef1a2400441758d9200220b8c6cf001105b6343800882b3001c56d4155800e2c720a5c00714690526003839e8287001c18a412f800e0c4a096c007073904ae00383a4824b001c116411d800e28f208dc007148104660038a92822f001c4d84115800e2852089c007061d04463478008821b1a3400440fd800e267207dc00713bd03e600389da81e7001c4ec40e9800e274a072c0071521038e0038a9681bf001c59c40d5800e2cd203ec00714ed01ce0038a24800b002430680052606001c0398c6b183609c461d82df061e42f4a58915080e702bc003932c800b002430680af000a038c7138e49183609ac07240058012001c30680af00e60c3c8c1800500f901ce0038009015e1834039932d00fb31ac615826b187501ce057914101a901b6003807301d601b403e40d5800e02bc91f824f018204cc48f846c8183001c19e40bf800e319a03ec0bf01d601f475f826d1cad02fe075807304c211aca5b861480fb09a403e800904ea09bc3068e4880fb09d403e93030bbe3a0a03ec07301d611b2030c00900ba1834030406faa220022031d295001101866b3806300c2352a031c26b04e234fc9818d3480bb01746b3807d1aba0ecc5f2806322e2352c0538d3f0bbe01ba053c27f1ec101f67ea806280e33d8406590de80c70024057805d1ace356c1c78d5d0d0e018c03887df07e60fc414293bb0bcd01c66ad83a117ca020c065838f083a3572031c0631a9601746b38d5b07422f941c78d5d0b3634fc028806f84c634d2031c0071ab601746b383a117ca0e3c6ae880f004241ec20e405d80de)))) (q (q (ReplayFast.packedGroup 6 0xac006801d099a03ac235402b801a00ac020c0eb02f500ae01a801f001a0104000803f003a033c0548045229e44a42d88773005607c40c280cc808b00640508269015500d600f800d00820db47808001007e00740e681e9006a2344022403583d2073406780c9020a04249a884b3015e00d40b892eb0bb100d606785b1006a073a022cea90017198400540418002033c01f81ad01d604e201fcd95180e028c762403d8032033c0bc81390d3a06a40d693550071007600e80cf033e07340f4810104110046067801106aa05c418586a2803b0034075801c806b16f42db8e04803b007400f8e2a803b007401a8f330bc100d600e800d0bc2100c00e85e1258605ec007846f015e092400f8001019e00d413e81a1029201242db8f0f012206b4764403582f65234007401d81d60036067800d1f6e0b54002817102f6020400e820d061646fc8598ff5018e032c1aa8014801b00ec05780cf006a05c400681cd040207fc0d2805b0135003601d80af25aa003401e85df003e4b1a01ec17b006900ee26e803c803f0974a70923c80330064067801f02f64c14000803b04ae009e55c852b1589007e0758019019e009c0b89305003e02bc0be81090402044c17080b31aa2069415b808300b652aa00fc02702f6006402b83b5003e0404ab38083279a3b3a013c0cf011a00640e48391015d0066067802701be00fc020830700863a747bf80191f6e095403884ab032e02ba021c3b5071e0ecc0578e9b1e6630ca020c0eb007f033c013817b007702b45cf4027819e00ec06e802702f600140d985e121ca003c2378bec804f03ac013803b05da1c8201dc25f019e000412b803b000e079a01dc0eb004f033c000825702462ae200cc043083e025a009c001014202742fa92c0801f004c0348005019e009c01f800f244a487c4858ee300a635e483b950b01c2040c0838ceb0176312c020803b00f21bac122812b1d91003e0678013004e00fc05780f5096e011402580010596013c029914f00463b9c00c84d3008216c400781f51b3d014e7788ee30c220482027c0cf007e012c00082cb00d200447788ee30c2243b47478ec9046a1cf46eb89211b36077c1808c8e8097033c12f801105da3bc2022c0af019e004c013863d007d01060678e051c06004426990e3068616c46da8dff03ea35bc12f85251e52000201fce9f1d46134c8a792250032008c1a185b1015e37d47538e9903ea0b6c0078d8a804f004c067851f0352009c5dd8e9f007e02bc90f84c9245a4f0c7538df50b72188c5c4403f81e216dc5b18b890c3618043118f3c804f004c28f8044802700140678e9d002602bc912921f12163b749168ee12a160b3c0138ed920ee35e467480e10206041ca868c471c0200ec0eb816700f21bbc1034027819e487c9168ee10082033c9128edd0096487c9168ee1059e542c231845d007e54346238ecf01da009c2c5858916d1012e025921f019e48b477082cf007e010631d8ede807f12fc231845d2a1a311c76780ed091a33a401381d703ba38040d38dd2804f0104105803f0dd607bc0a9807880273a7400280cf01ea18fc31e8edf1dc2538457c802300023b7403382cb097216dc0258301004e3b6424480131d9e38047b081d7027e311c39290ca804f18448768e8d1d8a078c168401388de122c67481a7012a0c4476c848b19d2069c1a6865f001703ac0884005806a002c27f80af07320ed4009802718ae01c40028e9d0b7a087c025c30702a9009e00584ff015e0ed402b8ecf1d36480c31e8026801700d47db80cf0016014c02583b5009e209c05740539efe4a2a027cfb7076a0e3c1cb80af1daa3b4c74d81031fea147c2838213099246fc257404b9d3a048c022c30701e1002e0678f332aca453c0054035806a02bc01ec01f009500d606792d509fe003424c81fb0c2500c60459202805b16042c7830b02e2174a013c0571dad008e00891d8803f007c1da80550089007e02b8389188900360068c4707423b3a006c38f07663112005c0531f6e5594ab380ff001a177c06590df015e002c1ba8336801b032400a800d019e05e434f80c30bc6092412982c104fa37ac0138048803b03fc0bd8c57030d00560b8934a801b00d4210800d002a07dc001801f0106057c00e80630bbe022200ec21b0285005600680630006007c041815f0bbe01bc01a802d169e091c148828b025e0222006c035003e00b401e8b4f0006020c00e8031038a3f2c006817100960054648817700f5003600680230079007600e803c808702bc1c48c32807b000c00f80830292016c018c03107120ed4629403198aa0ecc77c4017816e43f408d400d8006007c041815e8017002c1da8e9c8017048c1094005876a3802001c06d000a040408180b5001602c40018e151bf20e3c70885df014e37a41318df08007005c002810300060034005805d016201b406390a7024600c401e81d303ca0192018c0af02ee008a00bc035019610740028103001603dc05a8cbb00060d1c006805d018e00d400f802d169e010c09190a7193e5364387871b219232c40368cfb071e33dc2ef80a7048e00c40c58cf28017031c00280f70006003485380b1010a002c00b83b50246058c64d81d32a825362006c005009e06640064085800a000c00f80170b7a048c1da805700da023c9f98085237205dc952408f9b4a) (ReplayFast.packedGroup 6 0x55c005861d05fe4eac50f400b8016004e07580008017002c006c00903ca04ea005c00b01fa1874180811d02d6046c44587eb0e6e003410b8278801b002c07e861d023a0c0408d888b0fd61cdc00682490fb2188c338811302d609942fc840b27b20f02006c00b01fa0c040b5821704ed002e005811b023a00a4039815b0229002e004804d0275001e34a800c800717ec10a83051762177c5de80eb0742000c5d24005809a0392000c013000e00042f182490d260014005807f192e0cc400c400b800a0004349800b0232555400d89bc8017001400980010c02188c90694e910421b945a38029022d0016000800b003a001400d801f82ae045a002c01d0016004c01480010c4600143008693282a3cf44dd89b50366079200ec00b06ee004c00380010bc609243498119060e006c4de861d1e7249c413e8086803700a4009400b8026001c0008693070601fc0058019805203e2005c5e32606004c00280070002018c300862304ae3a240cf80291cb6002c29582128027001c00085e304921a4c00c80130d36496c3bf8757271a408403e40138036186c00c80070bc609240358013063d006e00c80070002178c12486930036187400981ec80371a6c92d8757271a07b4aaa807c8033001400380010d26018c0e18019034601fc1a5852b14f9006603180050002070c035816f0c36139c0d686011f61004e3a68f31000248340318149000e178c12480130d5619d45418f770231004e00086930eae1a6c2f186210c6a18dc75780e70c2900160ce8005000e178c1088f530032415c8c18667000206243f185810492004c094832f0e9a3cc48de8614802708742be81711af61782003c00100c6001c009401980a2017c0dd40138002004c06b811c8027004c09d8001285e178c00c862125ae1aaa00cc5e100be18540a381928027004c00086930032006c3dc8779103a1ab40788a19272a28a200dc0130002186c00d81b3029653a452a401b8bc24f6403180190292004c0008391003606c47998c248033000400986930a5650bc0789555060e268c6c893c4802700040318007802e00a40038157287e03f2003ca1f07060472000c0630002001c2f085e300be004c82b89ad0c2a188408d8a730c02505200ac11b2a5e288a009c11b00230c1c51180291462154453940078002018c51193d90b4e29ca000c013000e000434b800500c6004408994b12062169c584819f233d00461838bc10bc64f641248bb3220209b41998ba500222eaa009c0010d2e1a6434a806302b217842f183f700be1954014812900320162000c001033a000400a80130c0202b200ac001002601ac031852b01e22da41838c7c8027001c03180d5173e060401481c28003018c00080150496004a00ac601141d004e031800102d606cc14391c9000d000603181fd022600740b882110cbe0054948857b036617842f1816900ee004c1298001187d0056031800703fa044c00a82870b6a0c6c40587b927ee194c92187590ef203ec42d89ff13ea283c27484df0c4e04f412d92e8803b018c003801d03660a1c3f993f70dca282c07d83b913e9007603181e50119001e031802700c6001c564860115720074557861b003d001e0318ac90c0205c400386950d2e2f041858a872352044a00fc0e30afa074200ec1b3024500661a29474802b054c0024001817a0002009cf6f000100460b98000801f05dc000400d86223d0a005c0e501e6049c06a400581820006006800b00020012005c00b0225000600092d5001605ec08980110b82003c0e594bf0796005402185250025005600080110b8e17040bd800f039652fc259800b02264b541018e9c8023002c08980110086004c1b581e08027002c10940118016000408992d50022084c74e401180024b5476e8171021a197c00c8521005a163c6cb85cb124200e2007c0010b8e17041074001801a002c000811300090006057800d001600ec0008003a166491c7a9918300a2000c01b4001815e003400783b500ae00047679115002900060bd800d015e00ec02a8d8d014e0002007c3b500ae38e47ea8e36801b0104006800b022603ac0d9800f08de51d2006c3690016044c07585e125862cfa005c01f001a007400581e9007d002e01180211242007400f80cf001605340a78033023e03640e68425256e18cc009400b8046008400e801f019e002c02281cd033e0544019842500220004a55813103590046010800d008a07340a88033084a00749a8818f252e033c0cf800b0046248400f82b7002203ac01e40138002051400981ac8017008c0108921001a0db4005836280470084490801d019e07140cc90e7213205240ca8f9880430074006801f019e008405f803e8043007400f8001019e00840cf8025004600ac0ed84b328c20be40a285b9039d00ae0678021004a008c018819f0c42007400f80010032060c0c28129005601849638145049202dc0de92f9103a431a015c1b524450096020800c80430034020802b006a1094010803321ca53b400e8019019e01140e685b1294601249a880250c2d012600c81370a32353a022c01d001a007c01fc0eb167d00d6015801d001a007c06880cb01b607a426584d7083602bc0208035024a060c0998135247a00da01ac001019e4d442599461028a16dc0e7402b803a007c000803f006a00ac02280a88057)) (q (ReplayFast.packedGroup 3 0x4a940f5400f801a044c00781fd002600544e080fb04ae15444e792a5037e27d45d9802e802b0034007800b002607f400085fb0226092c42b861d24b62a1c9528075155e026410f8bbe801f0054007801705fe070200bc00d0c4600540b280010bf6003c352869302ae25a479e92a51369005600f800f8016215c00680010bf6004c00583310c460c6c12b87f70d4a068c95280e9038e087c0c6400d801e0002005c013001a002a008cbb303b1002e005801100020c1c00b89ad01de187409d8015008e28c200bc0110016006464040118002002c008800b0036287ca748029002d006e075812300160e0c06b81a88033) (q (ReplayFast.packedGroup 2 0x3403583750026002435183110d2a00bc0f28aaa800b01ac3528693002653a4017802902dd000e009812301e10006005800f0022215c00580010226092c00480030009004600780090002004463b89ba8023003c03780090226000400880f300260792008c00d04ae00242fd83070aa2004430d8c7713de) (ReplayFast.packedGroup 1 0x130002048c0d4400180060004002819d00260c1c2a881e5005207aa002c001000a0034035801300122abc003802e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34660 : (runProg 6 (evenMask 217) (s34660,get4 s34660 0) p34660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h44 h46 h56 h64 h78 h84 h90 h91 h106 h107 h114 h115 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z779 u14 14),Z5285,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u114 Z1744 114),Z6772,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7446 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z189,(R (R Z4335 u91 91) u107 107),Z189,Z189⟩,⟨(R Z1046 u53 53),(R Z5424 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z6892,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7624,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4623,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5567 u115 115),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2078,Z7021,Z2078,Z2078⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩,⟨⟨(R Z595 u108 108),(R Z4869 u107 107),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1559,(R Z5794 u107 107),Z1559,Z1559⟩,⟨Z2401,(R Z7217 u28 28),Z2401,Z2401⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z799 78),(R (R Z5325 u90 90) u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6807,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2825,Z7490,Z2825,Z2825⟩⟩,⟨⟨Z270,Z4391,Z270,Z270⟩,⟨Z1082,(R (R Z5449 u91 91) u115 115),Z1082,Z1082⟩,⟨Z1957,Z6916,Z1957,Z1957⟩,⟨(R u126 Z3209 126),(R Z7692 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4707 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5607,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2196 44),Z7063,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3447,Z7852,Z3447,Z3447⟩⟩,⟨⟨Z644,(R Z5197 u90 90),Z644,Z644⟩,⟨(R Z1602 u91 91),Z5852,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2431,Z7258,Z2431,Z2431⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5351 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z6838,Z1831,Z1831⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7530 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4463,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u118 118),(R (R Z5489 u91 91) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1993 7),(R Z6961 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3259 u125 125),Z7732,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z515,(R Z4799 u91 91),Z515,Z515⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5658 u115 115),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z7104,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,Z3524⟩,⟨⟨(R u78 Z696 78),(R Z5221 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1641,Z6527,Z1641,Z1641⟩,⟨Z2482,Z7334,Z2482,Z2482⟩,Z3735⟩⟩,⟨⟨⟨Z87,(R Z4259 u90 90),Z87,Z87⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5389 u90 90) u107 107),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1860,Z6863,Z1860,Z1860⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,Z4547,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5524,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2036 56),Z6987,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3328,(R Z7753 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z557,(R Z4829 u107 107),Z557,Z557⟩,⟨(R Z1495 u125 125),Z5707,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2321,Z7156,Z2321,Z2321⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R Z5249 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7390,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,Z5296,Z783,Z783⟩,⟨(R Z1760 u106 106),(R Z6783 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7454,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z194,(R (R Z4350 u91 91) u115 115),Z194,Z194⟩,⟨(R u117 Z1053 117),(R Z5431 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,Z6896,Z1925,Z1925⟩,⟨Z3115,Z7632,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z370 71),Z4647,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R Z5580 u115 115),Z1210,Z1210⟩,⟨(R Z2082 u120 120),Z7028,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3390,Z7800,Z3390,Z3390⟩⟩,⟨⟨Z599,Z4876,Z599,Z599⟩,⟨Z1574,(R Z5801 u107 107),Z1574,Z1574⟩,⟨Z2408,Z7227,Z2408,Z2408⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z803,(R (R Z5331 u90 90) u107 107),Z803,Z803⟩,⟨Z1819,Z6811,Z1819,Z1819⟩,⟨(R u56 Z2834 56),Z7499,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u78 Z291 78),Z4419,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1100 u30 30),(R Z5456 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1971 u118 118),Z6921,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3232 u64 64),Z7698,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,Z4772,Z440,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5623 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z7079,Z2207,Z2207⟩,Z3471⟩,⟨⟨(R u78 Z681 78),(R (R Z5203 u90 90) u115 115),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1606,Z6099,Z1606,Z1606⟩,⟨(R Z2448 u107 107),Z7273,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4203,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R Z5356 u90 90),Z864,Z864⟩,⟨(R u44 Z1835 44),(R Z6843 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7559,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4478 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R (R Z5502 u91 91) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6968,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3291 126),(R Z7738 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4804 u91 91) u107 107),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1461,(R (R Z5675 u107 107) u115 115),Z1461,Z1461⟩,⟨(R u44 (R u42 Z2258 42) 44),Z7121,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,Z3533⟩,⟨⟨(R u78 Z702 78),(R Z5226 u107 107),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1646,Z6717,Z1646,Z1646⟩,⟨Z2490,Z7340,Z2490,Z2490⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z976 20),(R Z5396 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1868 u108 108),Z6875,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3019 57),(R Z7595 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4594 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5534,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2046 56),(R Z6994 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3341,(R Z7760 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z573,Z4837,Z573,Z573⟩,⟨(R Z1499 u125 125),(R Z5724 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z7166,Z2336,Z2336⟩,Z3595⟩,⟨⟨(R u71 Z739 71),Z5256,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),Z6746,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7406,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z788 78),Z5312,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1787,Z6793,Z1787,Z1787⟩,⟨(R u117 Z2761 117),Z7463,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4366 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z5436 u91 91),Z1060,Z1060⟩,⟨Z1940,Z6903,Z1940,Z1940⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7650 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5590,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z7036,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,Z7817,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z626 78),(R Z4884 u115 115),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1582,(R Z5818 u115 115),Z1582,Z1582⟩,⟨Z2415,Z7245,Z2415,Z2415⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5339 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1823 44),Z6818,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u117 Z2866 117),Z7520,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4434 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5473 u91 91) u107 107),Z1105,Z1105⟩,⟨(R Z1976 u118 118),Z6927,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3242,Z7705,Z3242,Z3242⟩⟩,⟨⟨(R Z461 u14 14),Z4782,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1353,Z5630,Z1353,Z1353⟩,⟨(R u44 (R u42 Z2246 42) 44),Z7084,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,Z3503⟩,⟨⟨(R u78 Z686 78),(R Z5209 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6359,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2452 u107 107),Z7292,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4223,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z909 114),(R Z5365 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1845,Z6848,Z1845,Z1845⟩,⟨(R u57 Z2941 57),Z7579,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4486,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5512 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6975,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),(R Z7743 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4812 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5682 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2262 44),(R Z7134 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3566⟩,⟨⟨(R u7 Z707 7),Z5235,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z6724,Z1652,Z1652⟩,⟨(R Z2502 u108 108),Z7350,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z983 20),(R (R Z5410 u90 90) u115 115),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,⟨(R u57 Z3029 57),Z7602,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4603 u107 107) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R Z5551 u107 107),Z1177,Z1177⟩,⟨Z2057,Z7003,Z2057,Z2057⟩,⟨Z3355,(R Z7767 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z578,(R Z4844 u115 115),Z578,Z578⟩,⟨(R u126 Z1541 126),(R Z5733 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),Z7195,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3610⟩,⟨⟨(R u71 Z746 71),(R Z5263 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z6753,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,Z7418,Z2625,Z2625⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z795 78),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1791,Z6799,Z1791,Z1791⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7481,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4376,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5443 u91 91),Z1070,Z1070⟩,⟨Z1951,Z6908,Z1951,Z1951⟩,⟨(R u62 Z3181 62),(R Z7688 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4671,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5597,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z7043 u28 28),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3441,Z7831,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z632 78),Z4903,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1594,(R Z5831 u115 115),Z1594,Z1594⟩,⟨Z2426,(R Z7252 u28 28),Z2426,Z2426⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z4022,Z35,Z35⟩,⟨(R u1 Z828 1),(R Z5344 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 Z1827 44),Z6832,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2884 56),(R Z7524 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4443,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R (R Z5480 u91 91) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6939,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3254,Z7716,Z3254,Z3254⟩⟩,⟨⟨Z493,(R Z4792 u90 90),Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5646 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2250 44),Z7096,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3512⟩,⟨⟨(R u78 Z691 78),(R Z5214 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1635,Z6443,Z1635,Z1635⟩,⟨(R u44 Z2461 44),Z7314,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5382 u90 90) u107 107),Z943,Z943⟩,⟨Z1851,Z6856,Z1851,Z1851⟩,⟨(R u57 Z2946 57),Z7585,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4519 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5519,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6981,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z7748 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z550 44),(R Z4821 u115 115),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1484,Z5691,Z1484,Z1484⟩,⟨(R Z2316 u46 46),Z7145,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3572⟩,⟨⟨(R u7 Z716 7),Z5240,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,Z6734,Z1656,Z1656⟩,⟨(R Z2506 u108 108),Z7365,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3763⟩⟩,⟨⟨⟨Z163,(R Z4322 u91 91),Z163,Z163⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5419 u91 91),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1902,Z6888,Z1902,Z1902⟩,⟨(R u57 Z3034 57),Z7607,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4616 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u20 Z1187 20),(R Z5558 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2069,Z7016,Z2069,Z2069⟩,⟨Z3375,Z7777,Z3375,Z3375⟩⟩,⟨⟨Z586,(R Z4854 u115 115),Z586,Z586⟩,⟨Z1554,(R Z5746 u115 115),Z1554,Z1554⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7202,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3615⟩,⟨⟨Z758,(R Z5278 u107 107),Z758,Z758⟩,⟨Z1713,Z6759,Z1713,Z1713⟩,⟨Z2638,Z7439,Z2638,Z2638⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u14 14),(R Z5287 u115 115),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u114 Z1750 114),Z6773,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u20 Z2675 20),(R Z7447 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4339 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1047 u53 53),(R (R Z5426 u91 91) u115 115),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1914 117),Z6893,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3102,Z7625,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z367 71),(R Z4631 u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1196,Z5570,Z1196,Z1196⟩,⟨(R Z2079 u120 120),Z7024,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3385,Z7789,Z3385,Z3385⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4871 u107 107) u115 115),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1560,(R Z5795 u107 107),Z1560,Z1560⟩,⟨Z2402,Z7220,Z2402,Z2402⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z800 78),(R (R Z5326 u90 90) u91 91),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z6808 u28 28),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u56 Z2830 56),(R Z7491 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u78 Z287 78),Z4394,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1088,(R Z5452 u91 91),Z1088,Z1088⟩,⟨Z1961,Z6917,Z1961,Z1961⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7694 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4768 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5617 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2197 44),(R Z7072 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3449⟩,⟨⟨Z651,(R (R Z5199 u90 90) u107 107),Z651,Z651⟩,⟨Z1603,(R Z5868 u115 115),Z1603,Z1603⟩,⟨Z2435,Z7262,Z2435,Z2435⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4191 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5352 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1832 44),(R Z6839 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7534,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4466,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u118 118),(R Z5492 u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1995 7),Z6964,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3260 u125 125),(R Z7733 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z517,(R Z4800 u91 91),Z517,Z517⟩,⟨(R (R Z1445 u84 84) u91 91),Z5661,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z7105,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,Z3528⟩,⟨⟨(R u78 Z699 78),Z5222,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1642,(R Z6551 u28 28),Z1642,Z1642⟩,⟨Z2484,Z7335,Z2484,Z2484⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z971 20),(R Z5390 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1863,Z6864,Z1863,Z1863⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4551,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5525,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2038 56),Z6989,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3333,(R Z7756 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u44 Z559 44),Z4830,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1496 u125 125),(R Z5718 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,Z7158,Z2323,Z2323⟩,Z3591⟩,⟨⟨(R u7 Z725 7),Z5250,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z6741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7391,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z784 u14 14),Z5297,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1765,Z6786,Z1765,Z1765⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7456,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4351 u91 91) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z5432 u91 91),Z1054,Z1054⟩,⟨Z1928,Z6898,Z1928,Z1928⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7633 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z386,(R Z4654 u115 115),Z386,Z386⟩,⟨Z1222,Z5586,Z1222,Z1222⟩,⟨Z2083,Z7030,Z2083,Z2083⟩,⟨Z3413,Z7801,Z3413,Z3413⟩⟩,⟨⟨(R Z620 u14 14),(R Z4878 u115 115),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1578,(R (R Z5809 u107 107) u115 115),Z1578,Z1578⟩,⟨Z2411,(R Z7238 u28 28),Z2411,Z2411⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3990 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,(R Z5333 u90 90),Z804,Z804⟩,⟨(R u44 Z1820 44),Z6813,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2842,(R Z7512 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z293 78),Z4422,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1101 u30 30),(R Z5457 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1973 u118 118),Z6923,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z3233 u64 64),Z7699,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4775 u107 107),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5624 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z7080,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,Z3472⟩,⟨⟨(R u78 Z682 78),(R Z5206 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1614,Z6191,Z1614,Z1614⟩,⟨(R Z2449 u107 107),Z7275,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z875 20),(R (R Z5358 u90 90) u115 115),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u44 Z1836 44),(R Z6845 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2938 57),Z7566,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4481,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),(R Z5508 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6969,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3293 126),(R Z7739 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4805 u91 91),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),(R Z5678 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2259 44),Z7123,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3534⟩,⟨⟨(R u78 Z703 78),Z5227,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1649,Z6718,Z1649,Z1649⟩,⟨Z2495,(R Z7343 u28 28),Z2495,Z2495⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4295 u90 90) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z977 20),(R (R Z5398 u90 90) u115 115),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1869 u108 108),Z6876,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3020 57),(R Z7596 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4595 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5535,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),(R Z6998 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3351,(R Z7761 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z574,Z4838,Z574,Z574⟩,⟨(R u126 Z1530 126),Z5725,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z7172,Z2339,Z2339⟩,Z3596⟩,⟨⟨(R u71 Z740 71),Z5257,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z6749,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7412,Z2619,Z2619⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,(R (R Z5313 u90 90) u91 91),Z790,Z790⟩,⟨Z1788,Z6794,Z1788,Z1788⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7465,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4367 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z5438 u91 91) u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1945 u46 46),Z6905,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7654,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4667,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),Z5591,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),Z7038,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7824,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z628 78),Z4887,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1583,Z5821,Z1583,Z1583⟩,⟨Z2422,Z7247,Z2422,Z2422⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z5340 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R Z6829 u28 28),Z1824,Z1824⟩,⟨(R (R Z2876 u115 115) u120 120),Z7521,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4435 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R (R Z5474 u91 91) u107 107),Z1107,Z1107⟩,⟨Z1977,Z6929,Z1977,Z1977⟩,⟨Z3245,Z7707,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z467 78),(R Z4787 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨(R u44 Z2247 44),Z7088,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3505⟩,⟨⟨(R u78 Z687 78),(R Z5210 u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6407,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),Z7295,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4226,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5366 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1847,Z6849,Z1847,Z1847⟩,⟨(R u57 Z2942 57),Z7580,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4487,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5513,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),(R Z7745 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,Z4813,Z546,Z546⟩,⟨Z1473,Z5685,Z1473,Z1473⟩,⟨(R u44 Z2267 44),(R Z7135 u28 28),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3568⟩,⟨⟨(R u7 Z710 7),Z5236,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,Z6729,Z1653,Z1653⟩,⟨(R Z2503 u108 108),(R Z7355 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4315 u91 91),Z141,Z141⟩,⟨(R u20 Z986 20),(R (R Z5411 u90 90) u115 115),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1894 u53 53),Z6885,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3030 57),Z7603,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4613 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z5552 u107 107),Z1182,Z1182⟩,⟨Z2058,Z7004,Z2058,Z2058⟩,⟨Z3359,(R Z7768 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z580,Z4847,Z580,Z580⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5736,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2346 u125 125),Z7197,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨(R u71 Z748 71),Z5266,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,Z7421,Z2630,Z2630⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z796 78),(R (R Z5319 u90 90) u91 91),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1792,Z6801,Z1792,Z1792⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7482,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z247,Z4379,Z247,Z247⟩,⟨Z1076,(R (R Z5445 u91 91) u107 107),Z1076,Z1076⟩,⟨Z1952,Z6910,Z1952,Z1952⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7689 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4703 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5599 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z7046,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3443,Z7832,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5193 u90 90) u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1595,Z5837,Z1595,Z1595⟩,⟨Z2427,(R Z7254 u28 28),Z2427,Z2427⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4030 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z5345 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z6834,Z1828,Z1828⟩,⟨(R u56 Z2885 56),(R Z7526 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4450 u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,(R Z5481 u91 91),Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z6941,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3255,Z7717,Z3255,Z3255⟩⟩,⟨⟨Z503,(R (R Z4794 u90 90) u115 115),Z503,Z503⟩,⟨Z1439,Z5652,Z1439,Z1439⟩,⟨(R u44 Z2251 44),(R Z7097 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3517⟩,⟨⟨(R u78 Z692 78),(R Z5215 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1637,(R Z6495 u28 28),Z1637,Z1637⟩,⟨Z2463,(R Z7322 u28 28),Z2463,Z2463⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4249,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5383 u90 90) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1854,Z6858,Z1854,Z1854⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4523,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5520,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z6982 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R Z7749 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z551,Z4824,Z551,Z551⟩,⟨Z1485,Z5692,Z1485,Z1485⟩,⟨(R Z2318 u46 46),Z7147,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3574⟩,⟨⟨(R u7 Z719 7),(R Z5242 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,Z6735,Z1657,Z1657⟩,⟨(R u57 Z2521 57),Z7372,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3784⟩⟩,⟨⟨⟨Z178,(R Z4324 u91 91),Z178,Z178⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5420 u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u117 Z1903 117),Z6889,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3045 121),Z7613,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4618 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5561 u115 115),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2071,Z7017,Z2071,Z2071⟩,⟨Z3376,Z7779,Z3376,Z3376⟩⟩,⟨⟨Z589,Z4857,Z589,Z589⟩,⟨Z1555,Z5752,Z1555,Z1555⟩,⟨(R u126 Z2388 126),Z7203,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3616⟩,⟨⟨Z765,(R (R Z5280 u107 107) u115 115),Z765,Z765⟩,⟨(R u42 Z1723 42),Z6761,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2666,Z7442,Z2666,Z2666⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z781 u14 14),Z5290,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u114 Z1754 114),Z6780,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u20 Z2676 20),(R Z7450 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4342 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1049 u53 53),(R Z5429 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1919,Z6894,Z1919,Z1919⟩,⟨Z3104,Z7630,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z368 71),Z4644,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),Z5571,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2080 u120 120),Z7025,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3386,Z7796,Z3386,Z3386⟩⟩,⟨⟨(R Z597 u108 108),(R Z4874 u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1564,(R (R Z5797 u107 107) u115 115),Z1564,Z1564⟩,⟨Z2404,Z7224,Z2404,Z2404⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z801,(R Z5327 u90 90),Z801,Z801⟩,⟨(R (R Z1817 u107 107) u115 115),Z6809,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u56 Z2831 56),Z7494,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4403 u115 115),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1089,(R Z5453 u91 91),Z1089,Z1089⟩,⟨Z1963,Z6919,Z1963,Z1963⟩,⟨Z3211,(R Z7695 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),Z4770,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5618 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2198 44),Z7075,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3469⟩,⟨⟨(R u78 Z679 78),(R Z5200 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1604 u91 91),Z5987,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2437,Z7265,Z2437,Z2437⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4195 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z5354 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1833 44),(R Z6840 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7547,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4467,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u118 118),(R Z5493 u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3261 u125 125),(R Z7734 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z518,(R Z4801 u91 91),Z518,Z518⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5672 u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z7107,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,Z3530⟩,⟨⟨(R u78 Z700 78),Z5223,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1643,Z6611,Z1643,Z1643⟩,⟨Z2488,Z7337,Z2488,Z2488⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z973 20),(R (R Z5392 u90 90) u115 115),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1865 u108 108),Z6866,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4590 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5530,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2042 56),Z6990,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3335,(R Z7757 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u44 Z561 44),Z4831,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1497 u125 125),(R (R Z5720 u107 107) u115 115),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z7164,Z2332,Z2332⟩,Z3593⟩,⟨⟨(R u71 Z733 71),Z5251,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z6743,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7396,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z785 78),(R Z5305 u115 115),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1766,Z6788,Z1766,Z1766⟩,⟨(R u114 Z2706 114),Z7458,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4361 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5434 u91 91) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6899,Z1931,Z1931⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7645 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z387,(R Z4655 u115 115),Z387,Z387⟩,⟨(R Z1229 u84 84),Z5587,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7034,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z3422,Z7809,Z3422,Z3422⟩⟩,⟨⟨(R Z621 u14 14),Z4881,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1579,(R (R Z5810 u107 107) u115 115),Z1579,Z1579⟩,⟨Z2412,Z7239,Z2412,Z2412⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3995,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,(R (R Z5335 u90 90) u115 115),Z809,Z809⟩,⟨Z1821,Z6815,Z1821,Z1821⟩,⟨(R Z2851 u53 53),Z7515,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z296,Z4423,Z296,Z296⟩,⟨(R Z1102 u30 30),(R Z5462 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1974 u118 118),Z6925,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3234 u64 64),Z7700,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u42 Z456 42),Z4776,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5625,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z7082,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,Z3475⟩,⟨⟨(R u78 Z683 78),(R Z5207 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6203,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),Z7284,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4218 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z881,(R Z5361 u90 90),Z881,Z881⟩,⟨Z1837,(R Z6846 u28 28),Z1837,Z1837⟩,⟨(R u57 Z2939 57),(R Z7568 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4483,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5509,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z6970,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3294 126),(R Z7740 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4806 u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1470 u30 30),(R Z5679 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2260 44),Z7126,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3563⟩,⟨⟨(R u78 Z704 78),Z5233,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1650,Z6719,Z1650,Z1650⟩,⟨Z2500,Z7347,Z2500,Z2500⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z980 20),(R Z5401 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1870 u108 108),Z6881,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3021 57),Z7598,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4596 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5540,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2050 56),(R Z6999 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3352,(R Z7762 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z575,(R Z4840 u107 107),Z575,Z575⟩,⟨(R u126 Z1535 126),(R Z5727 u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z7181,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3606⟩,⟨⟨(R u71 Z742 71),(R Z5259 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z6750,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7413 u28 28),Z2620,Z2620⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,(R (R Z5314 u90 90) u91 91),Z791,Z791⟩,⟨Z1789,Z6795,Z1789,Z1789⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7469,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5441 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z6906,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7657,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4668,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5593 u115 115),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z7040,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7825,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z629 78),Z4888,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1588,Z5822,Z1588,Z1588⟩,⟨Z2423,(R Z7248 u28 28),Z2423,Z2423⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4014 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5341 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z6830,Z1825,Z1825⟩,⟨(R u56 Z2879 56),(R Z7522 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4439,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R (R (R Z5476 u91 91) u107 107) u115 115),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z6930,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3246,Z7713,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z477 78),(R Z4788 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1363 u28 28),Z5637,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2248 44),Z7090,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3509⟩,⟨⟨(R u78 Z689 78),(R Z5211 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1633,(R Z6411 u28 28),Z1633,Z1633⟩,⟨Z2454,(R Z7297 u28 28),Z2454,Z2454⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4227,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z924 20),(R (R Z5368 u90 90) u115 115),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1848,Z6851,Z1848,Z1848⟩,⟨(R u57 Z2943 57),Z7581,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4494 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5514,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6979,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3315 u120 120),(R Z7746 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z547,Z4814,Z547,Z547⟩,⟨Z1475,Z5686,Z1475,Z1475⟩,⟨Z2295,(R Z7136 u28 28),Z2295,Z2295⟩,Z3569⟩,⟨⟨(R u7 Z713 7),(R Z5238 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,Z6731,Z1654,Z1654⟩,⟨Z2504,(R Z7357 u28 28),Z2504,Z2504⟩,Z3757⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4318 u91 91),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z989 20),(R Z5417 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1897 u53 53),Z6886,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3031 57),Z7604,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4614 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1183 20),(R (R Z5554 u107 107) u115 115),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2061,Z7006,Z2061,Z2061⟩,⟨Z3372,Z7769,Z3372,Z3372⟩⟩,⟨⟨Z583,Z4848,Z583,Z583⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5737,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2377 126),Z7199,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩,⟨⟨(R u71 Z749 71),Z5267,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z6756,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7434 u28 28),Z2632,Z2632⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z797 78),(R (R Z5320 u90 90) u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1813 u107 107),Z6804,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7486,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4386 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,(R Z5446 u91 91),Z1077,Z1077⟩,⟨Z1954,Z6911,Z1954,Z1954⟩,⟨(R u126 Z3202 126),(R Z7690 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4704 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5601,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2191 44),Z7051,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3445,Z7842,Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z5195 u90 90),Z637,Z637⟩,⟨(R Z1600 u91 91),(R Z5845 u115 115),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2429,(R Z7255 u28 28),Z2429,Z2429⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R Z5347 u90 90) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1829 44),Z6836,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2888 56),(R Z7528 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4451 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),(R (R Z5483 u91 91) u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),Z6959,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3257,Z7724,Z3257,Z3257⟩⟩,⟨⟨Z512,(R Z4797 u90 90),Z512,Z512⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5654 u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2252 44),Z7100,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3519⟩,⟨⟨(R u78 Z693 78),(R (R Z5217 u91 91) u115 115),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1638,Z6503,Z1638,Z1638⟩,⟨(R u44 Z2472 44),Z7326,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4251,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z5385 u90 90) u107 107) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1856,Z6860,Z1856,Z1856⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7588 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z4527,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5521,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6985,Z2030,Z2030⟩,⟨Z3323,(R Z7751 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z553 44),Z4825,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1487,(R Z5700 u115 115),Z1487,Z1487⟩,⟨(R Z2319 u46 46),Z7153,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3575⟩,⟨⟨(R u7 Z720 7),Z5245,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,Z6737,Z1658,Z1658⟩,⟨(R u57 Z2522 57),Z7383,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3787⟩⟩,⟨⟨⟨Z185,(R Z4327 u91 91),Z185,Z185⟩,⟨Z1023,(R (R Z5422 u91 91) u107 107),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6890,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),Z7615,(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4619 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1191 56),Z5564,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2074,Z7019,Z2074,Z2074⟩,⟨Z3380,Z7780,Z3380,Z3380⟩⟩,⟨⟨Z593,Z4858,Z593,Z593⟩,⟨Z1556,(R Z5789 u107 107),Z1556,Z1556⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7204,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3617⟩,⟨⟨Z777,(R Z5283 u107 107),Z777,Z777⟩,⟨(R Z1735 u50 50),Z6762,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 Z2671 56),Z7443,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z782 u14 14),(R Z5293 u115 115),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u114 Z1757 114),Z6782,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u56 Z2683 56),(R Z7451 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4343 u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1051,(R Z5430 u91 91),Z1051,Z1051⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,⟨Z3106,Z7631,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z369 71),Z4646,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5579 u115 115),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2081 u120 120),Z7026,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3388,Z7798,Z3388,Z3388⟩⟩,⟨⟨(R Z598 u108 108),(R Z4875 u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1566,(R Z5800 u107 107),Z1566,Z1566⟩,⟨Z2407,Z7225,Z2407,Z2407⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3955 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R Z5328 u90 90),Z802,Z802⟩,⟨Z1818,Z6810,Z1818,Z1818⟩,⟨(R u56 Z2832 56),Z7496,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u78 Z290 78),Z4415,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1098 u30 30),(R (R Z5455 u91 91) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,Z6920,Z1968,Z1968⟩,⟨Z3231,(R Z7696 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z436,Z4771,Z436,Z436⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5620 u107 107) u115 115),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2204,Z7077,Z2204,Z2204⟩,Z3470⟩,⟨⟨(R u78 Z680 78),(R Z5201 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1605 u91 91),Z6031,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2441,Z7267,Z2441,Z2441⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4199,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z859 u113 113),(R Z5355 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1834,(R Z6841 u28 28),Z1834,Z1834⟩,⟨(R (R u56 Z2903 56) u64 64),Z7550,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4469,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5501 u91 91) u115 115),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6966,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3263 u125 125),(R Z7736 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z519,(R Z4802 u91 91),Z519,Z519⟩,⟨Z1447,(R Z5673 u107 107),Z1447,Z1447⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z7118 u28 28),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,Z3531⟩,⟨⟨(R u78 Z701 78),Z5224,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1644,Z6713,Z1644,Z1644⟩,⟨Z2489,Z7338,Z2489,Z2489⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z974 20),(R Z5395 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1866 u108 108),Z6867,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3018,(R Z7594 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4591 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5531,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2044 56),(R Z6992 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3339,(R Z7758 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u44 Z564 44),Z4836,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1498 u125 125),(R Z5723 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z7165,Z2334,Z2334⟩,Z3594⟩,⟨⟨(R u71 Z736 71),(R Z5253 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),Z6745,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7404,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z787 78),(R Z5306 u115 115),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1773,Z6791,Z1773,Z1773⟩,⟨(R (R (R Z2717 u84 84) u115 115) u120 120),Z7461,(R (R (R Z2717 u84 84) u115 115) u120 120),(R (R (R Z2717 u84 84) u115 115) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4363 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5435 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6900,Z1937,Z1937⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7649 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4665,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5589 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z7035,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3424,Z7810,Z3424,Z3424⟩⟩,⟨⟨Z625,Z4882,Z625,Z625⟩,⟨Z1581,(R Z5816 u107 107),Z1581,Z1581⟩,⟨Z2413,Z7241,Z2413,Z2413⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3999,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z5338 u90 90),Z811,Z811⟩,⟨Z1822,Z6816,Z1822,Z1822⟩,⟨(R u117 Z2865 117),Z7517,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4427,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R Z5463 u91 91),Z1103,Z1103⟩,⟨(R Z1975 u118 118),Z6926,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3235 u64 64),Z7703,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u42 Z460 42),Z4777,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5627 u115 115),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z7083,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,Z3501⟩,⟨⟨(R u78 Z684 78),(R Z5208 u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6247,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z7285,Z2451,Z2451⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4219 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z897 114),(R Z5362 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u44 Z1838 44),(R Z6847 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2940 57),(R Z7578 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4484,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5510,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6973,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3302 126),(R Z7741 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4811 u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1471 u30 30),Z5680,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2261 44),(R Z7128 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3564⟩,⟨⟨Z705,Z5234,Z705,Z705⟩,⟨Z1651,Z6720,Z1651,Z1651⟩,⟨(R Z2501 u108 108),Z7348,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z982 20),(R Z5402 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1871,Z6883,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z7600,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4602 u107 107) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5541,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z7002,Z2052,Z2052⟩,⟨Z3353,(R Z7766 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z577,Z4842,Z577,Z577⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5730,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2344 u125 125),(R Z7192 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3609⟩,⟨⟨(R u71 Z745 71),Z5261,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z6751,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7416,Z2623,Z2623⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z794,(R (R Z5315 u90 90) u91 91),Z794,Z794⟩,⟨Z1790,(R Z6796 u28 28),Z1790,Z1790⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7472,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4375,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5442 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),(R Z6907 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7679,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4670,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5596,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7042,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3430,Z7830,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z631 78),(R Z4896 u115 115),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1589,(R Z5830 u115 115),Z1589,Z1589⟩,⟨Z2425,(R Z7250 u28 28),Z2425,Z2425⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4017,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R Z5343 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u44 Z1826 44),Z6831,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2882 56),(R Z7523 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z307 7),Z4442,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1113,(R (R Z5479 u91 91) u107 107),Z1113,Z1113⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3247,Z7715,Z3247,Z3247⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4790 u90 90) u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1364 u28 28),(R Z5645 u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2249 44),Z7092,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3510⟩,⟨⟨(R u78 Z690 78),(R (R Z5213 u91 91) u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1634,Z6431,Z1634,Z1634⟩,⟨(R u44 Z2459 44),Z7302,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4235 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z926 20),(R Z5371 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1850,Z6854,Z1850,Z1850⟩,⟨(R u57 Z2944 57),Z7583,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4495 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5516 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6980,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z7747 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z548,(R Z4817 u107 107),Z548,Z548⟩,⟨Z1476,(R Z5688 u115 115),Z1476,Z1476⟩,⟨Z2310,Z7140,Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u7 Z714 7),Z5239,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,Z6733,Z1655,Z1655⟩,⟨(R Z2505 u108 108),(R Z7359 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3759⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4319 u91 91),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5418 u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u117 Z1900 117),Z6887,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3033 57),Z7605,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4615 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z5557 u107 107),Z1184,Z1184⟩,⟨Z2067,Z7011,Z2067,Z2067⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩,⟨⟨Z584,Z4852,Z584,Z584⟩,⟨Z1553,(R Z5745 u115 115),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z7200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3614⟩,⟨⟨(R u71 Z751 71),(R Z5277 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z6757,Z1712,Z1712⟩,⟨Z2635,Z7437,Z2635,Z2635⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z798 78),(R (R (R Z5322 u90 90) u91 91) u115 115),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1814 u115 115),Z6805,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u62 Z2792 62),Z7488,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4387 u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1079,(R Z5447 u91 91),Z1079,Z1079⟩,⟨Z1955,Z6912,Z1955,Z1955⟩,⟨(R u126 Z3203 126),(R Z7691 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4706 u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z5606,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2194 44),Z7056,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3446,Z7846,Z3446,Z3446⟩⟩,⟨⟨Z641,(R Z5196 u90 90),Z641,Z641⟩,⟨(R Z1601 u91 91),(R Z5846 u115 115),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2430,(R Z7256 u28 28),Z2430,Z2430⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5350 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z6837,Z1830,Z1830⟩,⟨(R u56 Z2897 56),(R Z7529 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4462,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R Z5486 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),Z6960,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3258 u125 125),Z7725,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z514,(R Z4798 u90 90),Z514,Z514⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5655,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 (R u42 Z2253 42) 44),Z7102,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,Z3521⟩,⟨⟨(R u78 Z695 78),(R Z5220 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1640,Z6515,Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),Z7332,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4255 u90 90) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R Z5388 u90 90) u107 107),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1857,Z6861,Z1857,Z1857⟩,⟨(R u121 Z2956 121),(R Z7589 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4535 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5523 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2033 56),Z6986,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3326,(R Z7752 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u44 Z555 44),Z4826,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1490,(R Z5701 u115 115),Z1490,Z1490⟩,⟨(R Z2320 u46 46),Z7155,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3579⟩,⟨⟨(R u7 Z722 7),Z5246,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z6738 u28 28),Z1659,Z1659⟩,⟨(R u114 Z2602 114),Z7389,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3789⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4334 u91 91) u107 107),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1044,(R Z5423 u91 91),Z1044,Z1044⟩,⟨(R u117 Z1909 117),(R Z6891 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3071,Z7616,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),Z4621,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u20 Z1193 20),Z5565,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2077 u120 120),Z7020,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3382,Z7781,Z3382,Z3382⟩⟩,⟨⟨(R Z594 u108 108),(R Z4868 u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1557,(R (R Z5791 u107 107) u115 115),Z1557,Z1557⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7216,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3619⟩,⟨⟨Z778,(R Z5284 u107 107),Z778,Z778⟩,⟨(R u114 Z1741 114),Z6768,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 Z2672 56),(R Z7444 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34660 ok34660)
