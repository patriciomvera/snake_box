import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s22026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870489130188828) (lf 90117) (lf 90117)) (node (lf 1450155) (lf 16644882518) (lf 1450155) (lf 1450155)) (node (lf 189122443157528) (lf 936849888300892192) (lf 189122443157528) (lf 189122443157528)) (lf 3211591)) (node (node (lf 112161729912964) (lf 981884780365135924) (lf 112161729912964) (lf 112161729912964)) (node (lf 11585104751532957909018) (lf 1130514566540247052) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 125909249589412) (lf 8455913483)) (node (node (lf 85232590957989897477251082) (lf 1026940574022451254) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 1130514568553513002) (lf 15235375299) (lf 15235375299)) (lf 1126035161941164210) (lf 16643702795)) (node (node (lf 12013838499) (lf 136354878455872) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 7969849198544423469064) (lf 42336231399437) (lf 42336231399437)) (lf 3195157) (lf 13422805016))) (node (node (node (lf 872488965) (lf 900819992575393836) (lf 872488965) (lf 872488965)) (node (lf 532529) (lf 136354072445018) (lf 532529) (lf 532529)) (node (lf 1126020317460381850) (lf 882806693175001126) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342673)) (node (node (lf 82209907429036952849055752) (lf 16644636724) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564735) (lf 1130493676490096662) (lf 1564735) (lf 1564735)) (lf 61030076604459) (lf 1008900880973791243)) (node (node (lf 18143888187405) (lf 1035933479894253626) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369576645) (lf 1130534361105285182) (lf 15369576645) (lf 15369576645)) (lf 1040507) (lf 16644866059)) (node (node (lf 126456052375714) (lf 16644636758) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062963875027697860) (lf 7305631306099873546252) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3440925) (lf 125359358738456))) (node (node (node (lf 13221798021) (lf 918844286689706028) (lf 13221798021) (lf 13221798021)) (node (lf 1387172460461588500) (lf 16644882538) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12913288357932333383710) (lf 972891881070067792) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3391851)) (node (node (lf 29139004465171) (lf 123153758814260) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356162593) (lf 1130514567479771162) (lf 35738356162593) (lf 35738356162593)) (lf 130307430383788) (lf 918836583665713163)) (node (node (lf 846764701413228684) (lf 981886980462428218) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15436669122) (lf 828743704423596040) (lf 15436669122) (lf 15436669122)) (lf 8523800639) (lf 136350984929304)) (node (node (lf 10994736881380117200906) (lf 16644636778) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556937) (lf 6493974571253223391252) (lf 123709085556937) (lf 123709085556937)) (lf 3522861) (lf 8264916049926136627228))) (node (node (node (lf 352267) (lf 1035947772606103596) (lf 352267) (lf 352267)) (node (lf 9076653869361651925158) (lf 1130500272620437512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589619360) (lf 3441021)) (node (node (lf 12215050386) (lf 7527136373262611120182) (lf 12215050386) (lf 12215050386)) (node (lf 9445602263833815416992) (lf 1130507971080994852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 974899) (lf 112163608428555)) (node (node (lf 53330676293661) (lf 126457260539968) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 102261695397912)) (node (node (lf 97318390292621) (lf 136353133084748) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564352149) (lf 7969732112650693017622) (lf 14564352149) (lf 14564352149)) (lf 3211583) (lf 1116998271173656604)))) (node (node (node (node (lf 155659) (lf 136354743943196) (lf 155659) (lf 155659)) (node (lf 1400999) (lf 16644030550) (lf 1400999) (lf 1400999)) (node (lf 136904298930377) (lf 7969741127546529169444) (lf 136904298930377) (lf 136904298930377)) (lf 3162443)) (node (node (lf 647199) (lf 109963645501492) (lf 647199) (lf 647199)) (node (lf 9224227824150620029098) (lf 1130488178797658132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 127008828350631) (lf 918820090991050763)) (node (node (lf 120409073885339) (lf 1035951071812124726) (lf 120409073885339) (lf 120409073885339)) (node (lf 1459208065340948484) (lf 1130507971886301232) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 8523800631) (lf 126458467663883)) (node (node (lf 8338730055520019054755) (lf 136352327778368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 8781316788803793485836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3211543) (lf 119852807929880))) (node (node (node (lf 1409392645) (lf 7084387488397454164012) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 136354744500320) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 972878685722574886) (lf 6510321741) (lf 6510321741)) (lf 3342681)) (node (node (lf 1812127763) (lf 123151745466420) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956063) (lf 138001058545686) (lf 69823350956063) (lf 69823350956063)) (lf 109412288176133265261412394) (lf 105557411659787)) (node (node (lf 10478164982626875818004) (lf 918844287629230138) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13758931077) (lf 1130522267282505802) (lf 13758931077) (lf 13758931077)) (lf 2056411) (lf 15436070923)) (node (node (lf 3288653833) (lf 136354073215066) (lf 3288653833) (lf 3288653833)) (node (lf 5436465227) (lf 828755799320117260) (lf 5436465227) (lf 5436465227)) (lf 3178785) (lf 15301689368))) (node (node (node (lf 319495) (lf 125357748748332) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 137997837049864) (lf 34638307581975) (lf 34638307581975)) (lf 6510321697) (lf 3285391)) (node (node (lf 10182836929063844724740) (lf 16644882484) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115691421857) (lf 1130494776672829472) (lf 106115691421857) (lf 106115691421857)) (lf 7449976913) (lf 126456319918091)) (node (node (lf 2214846487) (lf 1117015865373229114) (lf 2214846487) (lf 2214846487)) (node (lf 119311039013063) (lf 6051207670890045292552) (lf 119311039013063) (lf 119311039013063)) (lf 17249018049) (lf 16643424280)) (node (node (lf 1417261) (lf 1008918473160179788) (lf 1417261) (lf 1417261)) (node (lf 15034097868) (lf 6494001592850987663380) (lf 15034097868) (lf 15034097868)) (lf 3473717) (lf 900819991501651996))) (node (node (node (lf 42333143932933) (lf 1026943871886295084) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076653868811560468630) (lf 1130514566271811592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7181459523) (lf 3359103)) (node (node (lf 18143619768329) (lf 918844287360794678) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 1130500274633703462) (lf 5033746499) (lf 5033746499)) (lf 679987) (lf 15436677131)) (node (node (lf 87046201075363972919820304) (lf 1117004870659440704) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291233317385855918090) (lf 8781388844198808289288) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3326217) (lf 981890277923356696)) (node (node (lf 97318390243469) (lf 119853881704534) (lf 97318390243469) (lf 97318390243469)) (node (lf 14497235092) (lf 855785094336987158) (lf 14497235092) (lf 14497235092)) (lf 3375425) (lf 1008916278163537948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349911695388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958055) (lf 1117015867520712794) (lf 1958055) (lf 1958055)) (node (lf 6241869851) (lf 7969786163542802956324) (lf 6241869851) (lf 6241869851)) (lf 3342667)) (node (node (lf 3288473613) (lf 105560230330420) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 1130496974890811412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1108016365720846502) (lf 125354794778635)) (node (node (lf 119859250954395) (lf 136354878373942) (lf 119859250954395) (lf 119859250954395)) (node (lf 13490495683) (lf 1130534360165761072) (lf 13490495683) (lf 13490495683)) (lf 16577781943) (lf 119855223881735)) (node (node (lf 125905692565637) (lf 112163608674380) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 6272568601973985820684) (lf 130306155323595) (lf 130306155323595)) (lf 3408153) (lf 16643702808))) (node (node (node (lf 10000343173) (lf 1116994973712465964) (lf 10000343173) (lf 10000343173)) (node (lf 12550856883) (lf 136354475098208) (lf 12550856883) (lf 12550856883)) (node (lf 8523620443) (lf 882806693846089776) (lf 8523620443) (lf 8523620443)) (lf 3490139)) (node (node (lf 10403094675) (lf 8456421428) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719620923899934) (lf 1130491477735243802) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 7315742797) (lf 15435464715)) (node (node (lf 88521223397517) (lf 136352865140794) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 6051162634893771505672) (lf 1630279) (lf 1630279)) (lf 2105595) (lf 16644030475)) (node (node (lf 401445) (lf 123158724952160) (lf 401445) (lf 401445)) (node (lf 647243) (lf 7969786150348663422988) (lf 647243) (lf 647243)) (lf 3326241) (lf 16644882456))) (node (node (node (lf 9739988966106397196292) (lf 109962706534444) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512784544503578646) (lf 1130480481410842632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332287299617) (lf 3359091)) (node (node (lf 47832447000599) (lf 900822192269770806) (lf 47832447000599) (lf 47832447000599)) (node (lf 141300197744801) (lf 1130514567882424352) (lf 141300197744801) (lf 141300197744801)) (lf 7449747505) (lf 918839882200645643)) (node (node (lf 4228112411) (lf 126456320475194) (lf 4228112411) (lf 4228112411)) (node (lf 114912455598217) (lf 7010438362724686807048) (lf 114912455598217) (lf 114912455598217)) (lf 3195139) (lf 981884780365135896)) (node (node (lf 59926403964965) (lf 1117012568046256204) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107586627) (lf 7969849205141493235732) (lf 6107586627) (lf 6107586627)) (lf 3408183) (lf 900822190524940316))) (node (node (node (lf 81000834017446539126980612) (lf 125355869159468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16644513974) (lf 1130484879725854732) (lf 16644513974) (lf 16644513974)) (lf 15369789603) (lf 3473791)) (node (node (lf 48930482233365) (lf 126457260458038) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 1130514568285077542) (lf 13356277955) (lf 13356277955)) (lf 2023635) (lf 1008918473160097803)) (node (node (lf 15033704604) (lf 105561572687936) (lf 15033704604) (lf 15033704604)) (node (lf 13691871426) (lf 8781397851398063046664) (lf 13691871426) (lf 13691871426)) (lf 3260685) (lf 105561572507672)) (node (node (lf 103915460010125) (lf 126458870366294) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973401623) (lf 828753601236353050) (lf 5973401623) (lf 5973401623)) (lf 3506497) (lf 1026932875696111644)))) (node (node (node (node (lf 1335443) (lf 109962705928236) (lf 1335443) (lf 1335443)) (node (lf 3288702993) (lf 125358956331098) (lf 3288702993) (lf 3288702993)) (node (lf 104576584816600607743361050) (lf 828755801064947750) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3539277)) (node (node (lf 5435957257) (lf 123158724870196) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 1130514567077117972) (lf 12953559213) (lf 12953559213)) (lf 9076870067985174806694) (lf 85770362912779)) (node (node (lf 18143888236565) (lf 136351656689718) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543875) (lf 1130511271360757822) (lf 15369543875) (lf 15369543875)) (lf 1153058410315055288) (lf 136354475016203)) (node (node (lf 125355869642884) (lf 123158724870230) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323589) (lf 7010456379322219577356) (lf 130306155323589) (lf 130306155323589)) (lf 3277083) (lf 126458467663896))) (node (node (node (lf 11074117765) (lf 1035933478954729516) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 15436906622) (lf 12550824083) (lf 12550824083)) (node (lf 8523571287) (lf 1071957878195994672) (lf 8523571287) (lf 8523571287)) (lf 3342687)) (node (node (lf 14161207443) (lf 119855223881780) (lf 14161207443) (lf 14161207443)) (node (lf 12953575607) (lf 1130500273828397082) (lf 12953575607) (lf 12953575607)) (lf 7315497005) (lf 1008906378532012043)) (node (node (lf 103914386186381) (lf 102261695627322) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007083520195) (lf 5534689829625983565832) (lf 127007083520195) (lf 127007083520195)) (lf 2105533) (lf 864785690750451736)) (node (node (lf 58827831877675) (lf 15302459518) (lf 58827831877675) (lf 58827831877675)) (node (lf 909391) (lf 6493929535256949604372) (lf 909391) (lf 909391)) (lf 3375405) (lf 16644030488))) (node (node (node (lf 13422895236) (lf 136350985273388) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091735) (lf 1130491476527284232) (lf 105015777091735) (lf 105015777091735)) (lf 141302345441441) (lf 3219847)) (node (node (lf 12215050386) (lf 837769593363054646) (lf 12215050386) (lf 12215050386)) (node (lf 141300197630113) (lf 1130494776941264932) (lf 141300197630113) (lf 141300197630113)) (lf 958563) (lf 105560230330379)) (node (node (lf 516127) (lf 918844288031883328) (lf 516127) (lf 516127)) (node (lf 7969930299079227113608) (lf 6493974564656153624584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3350935) (lf 864793387331960856)) (node (node (lf 11068532859376786292748) (lf 1008918475173527628) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728659) (lf 828750302432985110) (lf 1728659) (lf 1728659)) (lf 3440955) (lf 900825489059872796))) (node (node (node (lf 112711552835717) (lf 136350985437228) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638576115739) (lf 1130494775330652172) (lf 34638576115739) (lf 34638576115739)) (lf 125909316706469) (lf 112155286503435)) (node (node (lf 1269787) (lf 918834387998048310) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 138001058709546) (lf 13624729795) (lf 13624729795)) (lf 2056371) (lf 112158642372619)) (node (node (lf 1335331) (lf 1117012567240949824) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 8781442887394336833544) (lf 1679437) (lf 1679437)) (lf 3244303) (lf 15302459416)) (node (node (lf 8707655931444491223180) (lf 15436906582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 8781587012478017601562) (lf 1777753) (lf 1777753)) (lf 3195205) (lf 8265123215508996046876))))) (node (node (node (node (node (lf 548869) (lf 1026943870812553244) (lf 548869) (lf 548869)) (node (lf 1450151) (lf 15436070998) (lf 1450151) (lf 1450151)) (node (lf 15101272265) (lf 972878685319921696) (lf 15101272265) (lf 15101272265)) (lf 3227975)) (node (node (lf 112161730035853) (lf 125356539822132) (lf 112161730035853) (lf 112161730035853)) (node (lf 11585104751532957843482) (lf 1130517865075179532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1062975421309026468) (lf 774704900767711243)) (node (node (lf 85232590957989897410068490) (lf 981884781439172662) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 1130517867088445482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 958517) (lf 8456421387)) (node (node (lf 15235063971) (lf 126456723128384) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 6051198665889813790732) (lf 44535388872717) (lf 44535388872717)) (lf 3227925) (lf 981896874993221656))) (node (node (node (lf 1409359877) (lf 1026920782141767724) (lf 1409359877) (lf 1409359877)) (node (lf 4362477585) (lf 119855224012890) (lf 4362477585) (lf 4362477585)) (node (lf 6510321755) (lf 891813892429758502) (lf 6510321755) (lf 6510321755)) (lf 3178841)) (node (node (lf 1204243) (lf 13422805044) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 1130494776001740822) (lf 35738356244535) (lf 35738356244535)) (lf 58830516477995) (lf 136350984929291)) (node (node (lf 51129505521685) (lf 864793390150582330) (lf 51129505521685) (lf 51129505521685)) (node (lf 13490495621) (lf 1130514570432561222) (lf 13490495621) (lf 13490495621)) (lf 1007723) (lf 15301853195)) (node (node (lf 3288653861) (lf 13422805078) (lf 3288653861) (lf 3288653861)) (node (lf 1062963875027697804) (lf 7969732107153134878732) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3473693) (lf 136354475016216))) (node (node (node (lf 7231862348606289805445) (lf 109962706206764) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1499191) (lf 15436071018) (lf 1499191) (lf 1499191)) (node (lf 12913288354633530064926) (lf 1071975470918910040) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3457387)) (node (node (lf 29139004497941) (lf 16644866100) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028272) (lf 1130517866014703642) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 102260353220619)) (node (node (lf 846763051944411276) (lf 1117012566838296634) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 114912455614661) (lf 7010429355525432049672) (lf 114912455614661) (lf 114912455614661)) (lf 8523735103) (lf 13422198808)) (node (node (lf 12550774955) (lf 13422805098) (lf 12550774955) (lf 12550774955)) (node (lf 123159329734856) (lf 828750302298767380) (lf 123159329734856) (lf 123159329734856)) (lf 3375413) (lf 1116987276057215004))) (node (node (node (lf 614411) (lf 981879283881033772) (lf 614411) (lf 614411)) (node (lf 9076653869361651925142) (lf 138001058430984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140752589553824) (lf 3473789)) (node (node (lf 18143619768341) (lf 8043645207327418089526) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 1130514568150859812) (lf 1597507) (lf 1597507)) (lf 1007667) (lf 13422477319)) (node (node (lf 35736342700049) (lf 109964048547904) (lf 35736342700049) (lf 35736342700049)) (node (lf 58829979623499) (lf 6493992579054663139336) (lf 58829979623499) (lf 58829979623499)) (lf 3211529) (lf 136351924568088)) (node (node (lf 130304007577771) (lf 1008926169741606998) (lf 130304007577771) (lf 130304007577771)) (node (lf 14161584277) (lf 828753600967917590) (lf 14161584277) (lf 14161584277)) (lf 3277119) (lf 864776898818342940)))) (node (node (node (node (lf 548875) (lf 126454307045404) (lf 548875) (lf 548875)) (node (lf 1564843) (lf 1026943874973302874) (lf 1564843) (lf 1564843)) (node (lf 136354476007624) (lf 8781397866791225835556) (lf 136354476007624) (lf 136354476007624)) (lf 3195211)) (node (node (lf 9961593097067841011718) (lf 102261695397940) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9224227824150620029082) (lf 1130491477332590612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 135805726941383) (lf 85767678558219)) (node (node (lf 120409073868947) (lf 1008906379203444790) (lf 120409073868947) (lf 120409073868947)) (node (lf 178125514752004) (lf 1130512369932877872) (lf 178125514752004) (lf 178125514752004)) (lf 7986667575) (lf 119853881704459)) (node (node (lf 1351717) (lf 112163608510540) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 5682272791614206427148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3227927) (lf 123151745466392))) (node (node (node (lf 4630618117) (lf 900822191598682156) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 125359358984288) (lf 3691421747) (lf 3691421747)) (node (lf 6510321693) (lf 1071957877524906022) (lf 6510321693) (lf 6510321693)) (lf 3359067)) (node (node (lf 3422773267) (lf 15301525556) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705591) (lf 1130514567211335702) (lf 69823216705591) (lf 69823216705591)) (lf 109412288167125515646877738) (lf 5771788299)) (node (node (lf 10478164982626875817996) (lf 109963645730874) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125907840311429) (lf 1130534361910591562) (lf 125907840311429) (lf 125907840311429)) (lf 2056379) (lf 16643866635)) (node (node (lf 401447) (lf 119860190232666) (lf 401447) (lf 401447)) (node (lf 5436465223) (lf 7453250294686092181516) (lf 5436465223) (lf 5436465223)) (lf 3211553) (lf 16644866072))) (node (node (node (lf 581639) (lf 126457260376108) (lf 581639) (lf 581639)) (node (lf 65425170161703) (lf 138000118751274) (lf 65425170161703) (lf 65425170161703)) (lf 6510288977) (lf 3457393)) (node (node (lf 10537312403) (lf 16643866676) (lf 10537312403) (lf 10537312403)) (node (lf 106115691389105) (lf 1130496975696117792) (lf 106115691389105) (lf 106115691389105)) (lf 7449976881) (lf 102261695397899)) (node (node (lf 4228128799) (lf 136354744188986) (lf 4228128799) (lf 4228128799)) (node (lf 114912455614601) (lf 6124994647185017716744) (lf 114912455614601) (lf 114912455614601)) (lf 17248821441) (lf 837769590141796376)) (node (node (lf 26941055131685) (lf 125358016479308) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034097864) (lf 828753600833699860) (lf 15034097864) (lf 15034097864)) (lf 3506485) (lf 8043600157037493141532))) (node (node (node (lf 42334217805837) (lf 1035951071141036076) (lf 42334217805837) (lf 42334217805837)) (node (lf 136902151184567) (lf 1130517864806744072) (lf 136902151184567) (lf 136902151184567)) (lf 7181459491) (lf 3383707)) (node (node (lf 48930482233367) (lf 109963377295414) (lf 48930482233367) (lf 48930482233367)) (node (lf 6644359235) (lf 138001058676774) (lf 6644359235) (lf 6644359235)) (lf 111830139851395718072385586) (lf 13422641163)) (node (node (lf 87046201075363972919787536) (lf 981890277923536960) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291233317385788735498) (lf 6494001586253917896712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178765) (lf 125357210992664)) (node (node (lf 130304007577765) (lf 136354072313942) (lf 130304007577765) (lf 130304007577765)) (node (lf 14094467220) (lf 936849887629803542) (lf 14094467220) (lf 14094467220)) (lf 3408193) (lf 125357748617244)))) (node (node (node (node (lf 1204357) (lf 136349911859228) (lf 1204357) (lf 1204357)) (node (lf 1958079) (lf 1008926171754922074) (lf 1958079) (lf 1958079)) (node (lf 6107586635) (lf 8781442902787499622436) (lf 6107586635) (lf 6107586635)) (lf 3375437)) (node (node (lf 5435957261) (lf 136352327270452) (lf 5435957261) (lf 5435957261)) (node (lf 12953559227) (lf 1130500273425743892) (lf 12953559227) (lf 12953559227)) (lf 1071983720075411622) (lf 126454306406411)) (node (node (lf 981886983818403986) (lf 126456052039734) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907571876035) (lf 138001461477438) (lf 125907571876035) (lf 125907571876035)) (lf 141303956054201) (lf 119855223881739)) (node (node (lf 94569074278532) (lf 136353133690956) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 6493929530858903093260) (lf 114912724082829) (lf 114912724082829)) (lf 3162395) (lf 8456421400))) (node (node (node (lf 11074084997) (lf 837764097147093036) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 123153758896224) (lf 12282388643) (lf 12282388643)) (node (lf 8523620439) (lf 891813893100847152) (lf 8523620439) (lf 8523620439)) (lf 3211615)) (node (node (lf 14161191059) (lf 1008926169741606964) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070832541726) (lf 1130493676758532122) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 7315742765) (lf 7113965579)) (node (node (lf 103914654638235) (lf 109963646058554) (lf 103914654638235) (lf 103914654638235)) (node (lf 12027664488512300269574) (lf 6124949611188743929864) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056429) (lf 109961631989784)) (node (node (lf 303113) (lf 136354475868256) (lf 303113) (lf 303113)) (node (lf 7449731147) (lf 7453340366678639755276) (lf 7449731147) (lf 7449731147)) (lf 3260711) (lf 15436070936))) (node (node (node (lf 1122436) (lf 8043699245025388494892) (lf 1122436) (lf 1122436)) (node (lf 11437512780695877238806) (lf 1130484879457419272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12986944727638820388896) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 7527109351664846848054) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115557171361) (lf 1130517866417356832) (lf 106115557171361) (lf 106115557171361)) (lf 663601) (lf 105558888153099)) (node (node (lf 253979) (lf 136351924961338) (lf 253979) (lf 253979)) (node (lf 119310502109321) (lf 7969669054559328321544) (lf 119310502109321) (lf 119310502109321)) (lf 3219847) (lf 100062672109592)) (node (node (lf 26941055082509) (lf 981896877409255500) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 6272586621870053474326) (lf 6107586579) (lf 6107586579)) (lf 3424567) (lf 7527109337371195686940))) (node (node (node (lf 81000834017453136398098442) (lf 136354744074284) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16644571321) (lf 1130488178260787212) (lf 16644571321) (lf 16644571321)) (lf 15504007363) (lf 3539327)) (node (node (lf 48929945329673) (lf 109963377459254) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 1130517866820010022) (lf 13624713411) (lf 13624713411)) (lf 2023603) (lf 126457528025099)) (node (node (lf 123158188531868) (lf 8265123235300205346880) (lf 123158188531868) (lf 123158188531868)) (node (lf 14631403723) (lf 6494019600652427411464) (lf 14631403723) (lf 14631403723)) (lf 3326221) (lf 112163608428568)) (node (node (lf 130303739076749) (lf 123152416637014) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 7674611231267590848538) (lf 48934106488855) (lf 48934106488855)) (lf 3522881) (lf 1117004868243521564)))) (node (node (node (node (lf 1597587) (lf 126455380344876) (lf 1597587) (lf 1597587)) (node (lf 401453) (lf 126458467795034) (lf 401453) (lf 401453)) (node (lf 137453652033738) (lf 828759099599880230) (lf 137453652033738) (lf 137453652033738)) (lf 3178833)) (node (node (lf 3288604689) (lf 15302459444) (lf 3288604689) (lf 3288604689)) (node (lf 12953559197) (lf 1130534358286712852) (lf 12953559197) (lf 12953559197)) (lf 61030211084331) (lf 94561490010123)) (node (node (lf 18143888236557) (lf 900825491073138746) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758963909) (lf 1130512370872401982) (lf 13758963909) (lf 13758963909)) (lf 136905708208312) (lf 123153758814219)) (node (node (lf 1368103) (lf 15302459478) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 7453178237092054122508) (lf 114912724033677) (lf 114912724033677)) (lf 3293467) (lf 119853881704472))) (node (node (node (lf 13221601413) (lf 864785693569187884) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461703204) (lf 16644866154) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8523571279) (lf 891817192172601406) (lf 8523571279) (lf 8523571279)) (lf 3490145)) (node (node (lf 12013756563) (lf 125359358738484) (lf 12013756563) (lf 12013756563)) (node (lf 12819325111) (lf 138001058578458) (lf 12819325111) (lf 12819325111)) (lf 15906676941) (lf 136351656099851)) (node (node (lf 88521223348365) (lf 136351924797498) (lf 88521223348365) (lf 88521223348365)) (node (lf 13423403202) (lf 5903624711100845686792) (lf 13423403202) (lf 13423403202)) (lf 1941693) (lf 109962705862680)) (node (node (lf 58827831861283) (lf 15436677226) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 3391789) (lf 6862963500321660567580))) (node (node (node (lf 1638537) (lf 94566456410156) (lf 1638537) (lf 1638537)) (node (lf 101717107859607) (lf 1130493675550572552) (lf 101717107859607) (lf 101717107859607)) (lf 141302345375905) (lf 3375485)) (node (node (lf 1237138) (lf 1116994974383554614) (lf 1237138) (lf 1237138)) (node (lf 9445602264933595545776) (lf 1130496975964553252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 958547) (lf 136352327270411)) (node (node (lf 1318945) (lf 109964048384064) (lf 1318945) (lf 1318945)) (node (lf 936859236700815496) (lf 828750301493461000) (lf 936859236700815496) (lf 936859236700815496)) (lf 3449251) (lf 109963645501464)) (node (node (lf 11068532857727317475340) (lf 136354744336460) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 7969714098252183502870) (lf 14698569923) (lf 14698569923)) (lf 3473723) (lf 8043645193033766928412))) (node (node (node (lf 112711552966797) (lf 94566456573996) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 1130496974353940492) (lf 34638576050203) (lf 34638576050203)) (lf 130307497435301) (lf 123151744958475)) (node (node (lf 50031738724379) (lf 100062672371766) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1130507971483648042) (lf 14161600707) (lf 14161600707)) (lf 1859795) (lf 123151745466379)) (node (node (lf 2886000675) (lf 981890280339488832) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 936849886690279432) (lf 44535388921925) (lf 44535388921925)) (lf 3260687) (lf 15436677144)) (node (node (lf 8707709976289488486540) (lf 15301689430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348761) (lf 7969732118148251156512) (lf 53332287348761) (lf 53332287348761)) (lf 3227973) (lf 1026940572277620764))))) (node (node (node (node (node (lf 155655) (lf 1117015863359963164) (lf 155655) (lf 155655)) (node (lf 1564849) (lf 16643866710) (lf 1564849) (lf 1564849)) (node (lf 16711950553) (lf 6494001601647080685604) (lf 16711950553) (lf 16711950553)) (lf 3260743)) (node (node (lf 139275) (lf 100062672109620) (lf 139275) (lf 139275)) (node (lf 11585104749883086422042) (lf 1130534357749841932) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 129757741613220) (lf 837755296490422283)) (node (node (lf 102814874558611) (lf 1117012566569861174) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 1130522265135022122) (lf 1613893) (lf 1613893)) (lf 2023543) (lf 1008926169741606923)) (node (node (lf 12013887651) (lf 136352327614528) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140365) (lf 6124985642184786214924) (lf 51132727140365) (lf 51132727140365)) (lf 3326229) (lf 1008918473160097816))) (node (node (node (lf 2483101701) (lf 819749697295401004) (lf 2483101701) (lf 2483101701)) (node (lf 12953460909) (lf 136354072608858) (lf 12953460909) (lf 12953460909)) (node (lf 6241869901) (lf 909828290939273254) (lf 6241869901) (lf 6241869901)) (lf 3227993)) (node (node (lf 1543675923) (lf 136353132675124) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 1130496975025029142) (lf 69823350956091) (lf 69823350956091)) (lf 109412288176133265261609034) (lf 94566456066059)) (node (node (lf 51129505521677) (lf 1116998273186922554) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907571875973) (lf 1130534361642156102) (lf 125907571875973) (lf 125907571875973)) (lf 1007707) (lf 15435907083)) (node (node (lf 2617548809) (lf 1008926176720978010) (lf 2617548809) (lf 2617548809)) (node (lf 1062962225558880396) (lf 6494001588452941152268) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3490077) (lf 123153758814232))) (node (node (node (lf 73735) (lf 981894681473007660) (lf 73735) (lf 73735)) (node (lf 34638307680295) (lf 16644882558) (lf 34638307680295) (lf 34638307680295)) (lf 1843297) (lf 3506539)) (node (node (lf 29139004465157) (lf 15301853236) (lf 29139004465157) (lf 29139004465157)) (node (lf 175926223028256) (lf 1130534358689366042) (lf 175926223028256) (lf 175926223028256)) (lf 8523735147) (lf 981886979388424203)) (node (node (lf 846764701413179532) (lf 981886981804605498) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 119310502125765) (lf 7969660047360073564168) (lf 119310502125765) (lf 119310502125765)) (lf 14093884496544902529086) (lf 15301247000)) (node (node (lf 102815948431523) (lf 16644636798) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159329734856) (lf 7969714097152671875092) (lf 123159329734856) (lf 123159329734856)) (lf 3391797) (lf 109961632186396))) (node (node (node (lf 1155085) (lf 1117012565898772524) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 1130507969201946632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1153045214162190496) (lf 3506557)) (node (node (lf 13745439023113) (lf 1035933479625818166) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 1130534359360454692) (lf 4765294659) (lf 4765294659)) (lf 811091) (lf 13422477323)) (node (node (lf 53330676293657) (lf 136352865189952) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979607107) (lf 828752500516749320) (lf 58829979607107) (lf 58829979607107)) (lf 3227913) (lf 102263037575192)) (node (node (lf 95119232770189) (lf 125358956036182) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564237461) (lf 6494019608349008805910) (lf 14564237461) (lf 14564237461)) (lf 3309887) (lf 918844285615964188)))) (node (node (node (node (lf 548883) (lf 136354878160924) (lf 548883) (lf 548883)) (node (lf 1958059) (lf 1035951074228043866) (lf 1958059) (lf 1958059)) (node (lf 1794139) (lf 7969759141945038684196) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 1140957193) (lf 136351924568116) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150619963546) (lf 1130493676355878932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 135805189808295) (lf 981870486713761803)) (node (node (lf 102265051635858) (lf 1117015865104793654) (lf 102265051635858) (lf 102265051635858)) (node (lf 178125984538628) (lf 1130514568956166192) (lf 178125984538628) (lf 178125984538628)) (lf 16712130791) (lf 136354072313863)) (node (node (lf 3557138469) (lf 1008918480139583564) (lf 3557138469) (lf 3557138469)) (node (lf 100344827939107644646129676) (lf 5903633720499123699724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3277079) (lf 15301525528))) (node (node (node (lf 4630683653) (lf 8043618180232095678508) (lf 4630683653) (lf 4630683653)) (node (lf 3959857203) (lf 136354878718048) (lf 3959857203) (lf 3959857203)) (node (lf 6241755165) (lf 828759099868315690) (lf 6241755165) (lf 6241755165)) (lf 3440987)) (node (node (lf 5570256915) (lf 7114244148) (lf 5570256915) (lf 5570256915)) (node (lf 11732417495893935570974) (lf 1130522263792844822) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 1941613) (lf 119852807651339)) (node (node (lf 10478164980977407000588) (lf 1008916280176803898) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369543813) (lf 1130534362313244752) (lf 15369543813) (lf 15369543813)) (lf 893021) (lf 8456585227)) (node (node (lf 319497) (lf 125359359590496) (lf 319497) (lf 319497)) (node (lf 663631) (lf 7969759128750899150860) (lf 663631) (lf 663631)) (lf 3244321) (lf 15301853208))) (node (node (node (lf 1122313) (lf 109962706370604) (lf 1122313) (lf 1122313)) (node (lf 65425170161687) (lf 138001460928574) (lf 65425170161687) (lf 65425170161687)) (lf 6510288929) (lf 3482023)) (node (node (lf 10537312389) (lf 8456585268) (lf 10537312389) (lf 10537312389)) (node (lf 106115691389089) (lf 1130500274231050272) (lf 106115691389089) (lf 106115691389089)) (lf 909393) (lf 136351924568075)) (node (node (lf 270367) (lf 126456320311354) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 6493929528659879837704) (lf 119310502125705) (lf 119310502125705)) (lf 141303889002688) (lf 864791188308672536)) (node (node (lf 26941055131661) (lf 136353132757068) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 936849887495585812) (lf 1728595) (lf 1728595)) (lf 3522869) (lf 8264961085922410414108))) (node (node (node (lf 80999653353768227677749252) (lf 1117015864433705004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886417590) (lf 1130522262853320712) (lf 12886417590) (lf 12886417590)) (lf 15504023779) (lf 3408255)) (node (node (lf 48929945346057) (lf 1008916279908368438) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570650179) (lf 1130507971215212582) (lf 5570650179) (lf 5570650179)) (lf 2056439) (lf 112155958018059)) (node (node (lf 123708011454621) (lf 125357211172928) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410282221763) (lf 828753600028393480) (lf 120410282221763) (lf 120410282221763)) (lf 3195149) (lf 105560230330392)) (node (node (lf 103915728511117) (lf 119855223881814) (lf 103915728511117) (lf 103915728511117)) (node (lf 14497120404) (lf 972878684648833046) (lf 14497120404) (lf 14497120404)) (lf 3440961) (lf 136352864895004)))) (node (node (node (node (lf 1335429) (lf 819749693805723692) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 125358956167258) (lf 1450033) (lf 1450033)) (node (lf 6107586587) (lf 936849888569327652) (lf 6107586587) (lf 6107586587)) (lf 3457357)) (node (node (lf 2214731785) (lf 112163608428596) (lf 2214731785) (lf 2214731785)) (node (lf 12685107373) (lf 138001058529300) (lf 12685107373) (lf 12685107373)) (lf 1108012517094375590) (lf 85769020735499)) (node (node (lf 119859250946194) (lf 136351656525878) (lf 119859250946194) (lf 119859250946194)) (node (lf 13758931139) (lf 138002266783818) (lf 13758931139) (lf 13758931139)) (lf 140754200477912) (lf 126458870366219)) (node (node (lf 125355869642914) (lf 112163608838220) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 828744804203675660) (lf 112713566560397) (lf 112713566560397)) (lf 3195163) (lf 1008926169741606936))) (node (node (node (lf 13221568645) (lf 900825490133614636) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 136354475262048) (lf 12282388627) (lf 12282388627)) (node (lf 8523620431) (lf 936849889374634032) (lf 8523620431) (lf 8523620431)) (lf 3277151)) (node (node (lf 10403111059) (lf 125358956036148) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405495) (lf 1130494776270176282) (lf 106115691405495) (lf 106115691405495)) (lf 893005) (lf 16643424267)) (node (node (lf 86322065875085) (lf 8043699252721969889338) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468216364241534982) (lf 6272523563778688778248) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 2056381) (lf 125354794778648)) (node (node (lf 401417) (lf 123158725116000) (lf 401417) (lf 401417)) (node (lf 647239) (lf 8781559983183671934988) (lf 647239) (lf 647239)) (lf 3195179) (lf 16643866648))) (node (node (node (lf 13422895236) (lf 1117004869317263404) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957927) (lf 1130485978969063432) (lf 101717107957927) (lf 101717107957927)) (lf 141302345441489) (lf 3449251)) (node (node (lf 84023517438318590189256710) (lf 8043618185729653817398) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115557105825) (lf 1130522264463933472) (lf 106115557105825) (lf 106115557105825)) (lf 1657385143260282928) (lf 981890277923356683)) (node (node (lf 4228112407) (lf 102263037968442) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013001) (lf 6051252706886319079432) (lf 119311039013001) (lf 119311039013001)) (lf 3252619) (lf 136351656099864)) (node (node (lf 11068262641749675245580) (lf 1026943874033778764) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1794259) (lf 6051252714582900473878) (lf 1794259) (lf 1794259)) (lf 3359035) (lf 8043618171436002656284))) (node (node (node (lf 95118293049477) (lf 125355869323308) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 1130491476795719692) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 94560952975371)) (node (node (lf 48930482233353) (lf 136352865108022) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 1130534359494672422) (lf 14161584323) (lf 14161584323)) (lf 2056419) (lf 112157300195339)) (node (node (lf 15033958561) (lf 1026940574693539904) (lf 15033958561) (lf 15033958561)) (node (lf 119860459299010) (lf 828759097586614280) (lf 119860459299010) (lf 119860459299010)) (lf 3162383) (lf 119860189937688)) (node (node (lf 6936768500368374268044) (lf 136354475016278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7986667591) (lf 7674638252865355120666) (lf 7986667591) (lf 7986667591)) (lf 3547567) (lf 981870486714236956)))) (node (node (node (node (lf 1597603) (lf 136350984994860) (lf 1597603) (lf 1597603)) (node (lf 4362477613) (lf 136354878668890) (lf 4362477613) (lf 4362477613)) (node (lf 137453652033690) (lf 7969786164642314584102) (lf 137453652033690) (lf 137453652033690)) (lf 3211601)) (node (node (lf 5436088337) (lf 15436677172) (lf 5436088337) (lf 5436088337)) (node (lf 12684992669) (lf 1130488178931875862) (lf 12684992669) (lf 12684992669)) (lf 59930564976683) (lf 837764092583575563)) (node (node (lf 51129505521691) (lf 864793388808405050) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907840344261) (lf 1130514569895690302) (lf 125907840344261) (lf 125907840344261)) (lf 140754200232120) (lf 15436906507)) (node (node (lf 1324087979878400006) (lf 15436677206) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 130306155323533) (lf 8781343810401557757964) (lf 130306155323533) (lf 130306155323533)) (lf 3326235) (lf 136354072313880))) (node (node (node (lf 11074183301) (lf 1116998272247398444) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461703188) (lf 15301853290) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8523538511) (lf 936853188446388286) (lf 8523538511) (lf 8523538511)) (lf 3514795)) (node (node (lf 14161240211) (lf 123152416636980) (lf 14161240211) (lf 14161240211)) (node (lf 105565935583414) (lf 1130507970409906202) (lf 105565935583414) (lf 105565935583414)) (lf 15906676909) (lf 864793387331960843)) (node (node (lf 103914654638221) (lf 8265123232001670463546) (lf 103914654638221) (lf 103914654638221)) (node (lf 126457260597442) (lf 6124985639985762959368) (lf 126457260597442) (lf 126457260597442)) (lf 140754267504828) (lf 981879282806915096)) (node (node (lf 10994520700901422022666) (lf 16644882632) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6510223437) (lf 7010438369321756573716) (lf 6510223437) (lf 6510223437)) (lf 3440941) (lf 900814493943431196))) (node (node (node (lf 106507) (lf 8265123224305089069100) (lf 106507) (lf 106507)) (node (lf 135802505322647) (lf 1130494775062216712) (lf 135802505322647) (lf 135802505322647)) (lf 140752589619408) (lf 3391869)) (node (node (lf 12215050386) (lf 837769594705231926) (lf 12215050386) (lf 12215050386)) (node (lf 9445602264933595545760) (lf 1130500274499485732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 958515) (lf 105561572507655)) (node (node (lf 35736342732825) (lf 981894682815184960) (lf 35736342732825) (lf 35736342732825)) (node (lf 972891882211819656) (lf 7969714090555602108424) (lf 972891882211819656) (lf 972891882211819656)) (lf 3482023) (lf 981886979388424216)) (node (node (lf 11068532859376786243596) (lf 136354878554188) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 6272631657866327261206) (lf 14698569875) (lf 14698569875)) (lf 3522875) (lf 8265006121918684200988))) (node (node (node (lf 94568470126724) (lf 136350985601068) (lf 94568470126724) (lf 94568470126724)) (node (lf 32439015923739) (lf 1130500272888872972) (lf 32439015923739) (lf 32439015923739)) (lf 129757741859012) (lf 15435235339)) (node (node (lf 85231410240267290920763402) (lf 136351656362038) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1130511270018580522) (lf 15235342531) (lf 15235342531)) (lf 1859763) (lf 15435743243)) (node (node (lf 11208532131) (lf 1026943873228472384) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140427) (lf 972878683709308936) (lf 51132727140427) (lf 51132727140427)) (lf 3326223) (lf 13422641176)) (node (node (lf 8707709974640019669132) (lf 16644866134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549291054346977304) (lf 6494001599448057430048) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3342661) (lf 981870487788011548))))) (node (node (node (node (node (lf 548871) (lf 125354795417628) (lf 548871) (lf 548871)) (node (lf 1958065) (lf 8456585302) (lf 1958065) (lf 1958065)) (node (lf 16711885001) (lf 828753601907441700) (lf 16711885001) (lf 16711885001)) (lf 3342663)) (node (node (lf 647185) (lf 136351656099892) (lf 647185) (lf 647185)) (node (lf 105015911211163) (lf 1130485979774369812) (lf 105015911211163) (lf 105015911211163)) (lf 131407143526599) (lf 864776894657298443)) (node (node (lf 120407060603027) (lf 981884782781349942) (lf 120407060603027) (lf 120407060603027)) (node (lf 1459208065340948484) (lf 1130534359763107882) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 8523800663) (lf 125358956036107)) (node (node (lf 15235113123) (lf 105561572851776) (lf 15235113123) (lf 15235113123)) (node (lf 51132458639373) (lf 6493920523659648335884) (lf 51132458639373) (lf 51132458639373)) (lf 3162391) (lf 136353132675096))) (node (node (node (lf 4630585349) (lf 1116992774689177644) (lf 4630585349) (lf 4630585349)) (node (lf 12886352044) (lf 125359358820448) (lf 12886352044) (lf 12886352044)) (node (lf 6241869853) (lf 936849888703545382) (lf 6241869853) (lf 6241869853)) (lf 3277145)) (node (node (lf 1812111379) (lf 119852807929908) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 1130500273559961622) (lf 69823350956087) (lf 69823350956087)) (lf 109412288176133265261609002) (lf 102258474123275)) (node (node (lf 10477894764999764770828) (lf 864793391492759610) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369609413) (lf 1130517869235929162) (lf 15369609413) (lf 15369609413)) (lf 1007675) (lf 16644882443)) (node (node (lf 319525) (lf 125358956937306) (lf 319525) (lf 319525)) (node (lf 1062963875027648652) (lf 828753600296828940) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3522845) (lf 15436906520))) (node (node (node (lf 188423) (lf 1008916279237279788) (lf 188423) (lf 188423)) (node (lf 34638307680279) (lf 16644030570) (lf 34638307680279) (lf 34638307680279)) (lf 6510321745) (lf 3539307)) (node (node (lf 10182728842672787832836) (lf 15435907124) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175926222913568) (lf 1130493677161185312) (lf 175926222913568) (lf 175926222913568)) (lf 1958118) (lf 125356808290315)) (node (node (lf 2214846491) (lf 1026943872825819194) (lf 2214846491) (lf 2214846491)) (node (lf 110514274869385) (lf 5903633718300100444168) (lf 110514274869385) (lf 110514274869385)) (lf 17249018081) (lf 7113965592)) (node (node (lf 102266125508770) (lf 981896874993303628) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027423944) (lf 7969732111551181389844) (lf 14027423944) (lf 14027423944)) (lf 3424565) (lf 136349911253020))) (node (node (node (lf 42333143965709) (lf 981879285223211052) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 1130512367248523272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1859683) (lf 3539325)) (node (node (lf 48929945346069) (lf 864791191127326774) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033730115) (lf 1130496976098770982) (lf 5033730115) (lf 5033730115)) (lf 811059) (lf 119860189937675)) (node (node (lf 87046200935750735069642768) (lf 109964048711744) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99739700883462732043010058) (lf 7969732104954111623176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260681) (lf 109964048203800)) (node (node (lf 130303739125901) (lf 126458467663958) (lf 130303739125901) (lf 130303739125901)) (node (lf 14497235140) (lf 7969786155846221561878) (lf 14497235140) (lf 14497235140)) (lf 3350935) (lf 109961632464924)))) (node (node (node (node (lf 548899) (lf 126454307209244) (lf 548899) (lf 548899)) (node (lf 1564839) (lf 1008926170412744794) (lf 1564839) (lf 1564839)) (node (lf 6241869899) (lf 828759099465662500) (lf 6241869899) (lf 6241869899)) (lf 3260747)) (node (node (lf 2214731789) (lf 109964048203828) (lf 2214731789) (lf 2214731789)) (node (lf 9224218816401005428890) (lf 1130494775867523092) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1108016365720846534) (lf 1008892084880637963)) (node (node (lf 119857237680274) (lf 136354744156214) (lf 119857237680274) (lf 119857237680274)) (node (lf 112713432342723) (lf 1130517867491098672) (lf 112713432342723) (lf 112713432342723)) (lf 16712130743) (lf 136354072313867)) (node (node (lf 125905692565667) (lf 126457529040972) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 6051207673089068548108) (lf 114912724082885) (lf 114912724082885)) (lf 3326231) (lf 7114244120))) (node (node (node (lf 9463472261) (lf 837764095804915756) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 126458870612064) (lf 3959873587) (lf 3959873587)) (node (lf 6510305367) (lf 7969786166841337839658) (lf 6510305367) (lf 6510305367)) (lf 3473755)) (node (node (lf 10134659219) (lf 16643702836) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719620923932702) (lf 1130534358420930582) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 893035) (lf 15301246987)) (node (node (lf 88521223397525) (lf 125357748863034) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412634141899923931268) (lf 5460866824533992112136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1711434936395595868) (lf 16644030471)) (node (node (lf 3288637449) (lf 126458871218272) (lf 3288637449) (lf 3288637449)) (node (lf 5302214727) (lf 828759097855049740) (lf 5302214727) (lf 5302214727)) (lf 3277089) (lf 15435907096))) (node (node (node (lf 1677860873) (lf 136352865026092) (lf 1677860873) (lf 1677860873)) (node (lf 11437512784544503578662) (lf 138002266234954) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510223393) (lf 3506545)) (node (node (lf 85771907383428) (lf 16644030516) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691323553) (lf 1130507970812559392) (lf 106115691323553) (lf 106115691323553)) (lf 909361) (lf 102263037575179)) (node (node (lf 2080595991) (lf 136354878406714) (lf 2080595991) (lf 2080595991)) (node (lf 119311039013061) (lf 828744803935240200) (lf 119311039013061) (lf 119311039013061)) (lf 3187075) (lf 109963377033240)) (node (node (lf 24741897609229) (lf 112158642454604) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 972878684514615316) (lf 6107619411) (lf 6107619411)) (lf 3359031) (lf 1116992773615435804))) (node (node (node (lf 81000833945388945089052676) (lf 1008900882987483180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136352328261814) (lf 1130534357481406472) (lf 136352328261814) (lf 136352328261814)) (lf 15369789635) (lf 3441023)) (node (node (lf 18143619751945) (lf 125357748830262) (lf 18143619751945) (lf 18143619751945)) (node (lf 6644392003) (lf 1130512369261789222) (lf 6644392003) (lf 6644392003)) (lf 2023651) (lf 981896874993221643)) (node (node (lf 12886220956) (lf 136352327450688) (lf 12886220956) (lf 12886220956)) (node (lf 119860459299010) (lf 7969741112153366380552) (lf 119860459299010) (lf 119860459299010)) (lf 3244301) (lf 136352327270424)) (node (node (lf 130304007577741) (lf 125359358738518) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973401671) (lf 7969849206241004863510) (lf 5973401671) (lf 5973401671)) (lf 3473729) (lf 109961632792604)))) (node (node (node (node (lf 1597573) (lf 837764092583641132) (lf 1597573) (lf 1597573)) (node (lf 4362477613) (lf 136354744451162) (lf 4362477613) (lf 4362477613)) (node (lf 6107521051) (lf 1071957877390688292) (lf 6107521051) (lf 6107521051)) (lf 3490125)) (node (node (lf 3288473609) (lf 13422477364) (lf 3288473609) (lf 3288473609)) (node (lf 12685107357) (lf 1130507970007253012) (lf 12685107357) (lf 12685107357)) (lf 1108016365720617126) (lf 136349911056395)) (node (node (lf 1286173) (lf 100064014712886) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 138004682702958) (lf 125907840311491) (lf 125907840311491)) (lf 140754200477880) (lf 123152416636939)) (node (node (lf 125355399856260) (lf 119860189937750) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 6272586616372495335436) (lf 130305886871693) (lf 130305886871693)) (lf 3244315) (lf 125358956036120))) (node (node (node (lf 10000375941) (lf 8043645201829859950636) (lf 10000375941) (lf 10000375941)) (node (lf 12550824099) (lf 16644882660) (lf 12550824099) (lf 12550824099)) (node (lf 6107619407) (lf 972878686393663536) (lf 6107619407) (lf 6107619407)) (lf 3318163)) (node (node (lf 12013723795) (lf 136354072313908) (lf 12013723795) (lf 12013723795)) (node (lf 12953575611) (lf 1130496975293464602) (lf 12953575611) (lf 12953575611)) (lf 892973) (lf 8456142859)) (node (node (lf 103914386186389) (lf 1117004870256787514) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468220762757849094) (lf 6493884492663606050824) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 2105581) (lf 136349911056408)) (node (node (lf 1400875) (lf 16644866248) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 5903633724897170210836) (lf 7449731143) (lf 7449731143)) (lf 3260715) (lf 8456585240))) (node (node (node (lf 13422895236) (lf 981879282807259180) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 1130488177992351752) (lf 105015777091751) (lf 105015777091751)) (lf 123709622460577) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 1035930181090885686) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288670369) (lf 1130534359092019232) (lf 106115288670369) (lf 106115288670369)) (lf 974965) (lf 1008911876090232843)) (node (node (lf 253975) (lf 136351925125178) (lf 253975) (lf 253975)) (node (lf 972891882211819716) (lf 6125039683181291503624) (lf 972891882211819716) (lf 972891882211819716)) (lf 3285391) (lf 100064014286872)) (node (node (lf 11068532859376786292772) (lf 1117015866581188684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 6493974572352735019030) (lf 1728707) (lf 1728707)) (lf 3391803) (lf 837755299711893532))) (node (node (node (lf 112710479093893) (lf 136354878292012) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638576115755) (lf 1130493675819008012) (lf 34638576115755) (lf 34638576115755)) (lf 130307497681061) (lf 13421969419)) (node (node (lf 10330573015638421454868) (lf 1117004869988352054) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235326147) (lf 1130500274902138922) (lf 15235326147) (lf 15235326147)) (lf 2056403) (lf 136353132675083)) (node (node (lf 123158188531868) (lf 981890278997311552) (lf 123158188531868) (lf 123158188531868)) (node (lf 14631395522) (lf 7969786148149640167432) (lf 14631395522) (lf 14631395522)) (lf 3211535) (lf 123158724870168)) (node (node (lf 8707709976289488486564) (lf 123153758814294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839052823) (lf 7674701303260138422298) (lf 5839052823) (lf 5839052823)) (lf 3178821) (lf 136349911531548)))) (node (node (node (node (lf 106663500726404) (lf 94566456131628) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362477585) (lf 126458467958874) (lf 4362477585) (lf 4362477585)) (node (lf 137453651968154) (lf 855785095410728998) (lf 137453651968154) (lf 137453651968154)) (lf 3244369)) (node (node (lf 5436219409) (lf 13422641204) (lf 5436219409) (lf 5436219409)) (node (lf 864795044787617948) (lf 1130491477466808342) (lf 864795044787617948) (lf 864795044787617948)) (lf 61030076801067) (lf 864785690750451723)) (node (node (lf 15944730714125) (lf 8043645209526441345082) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 1130517868430622782) (lf 112713432342661) (lf 112713432342661)) (lf 2056315) (lf 15301689355)) (node (node (lf 127005875298467) (lf 13422641238) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 6272613637970259607564) (lf 130305886822541) (lf 130305886822541)) (lf 3375389) (lf 119855223881752))) (node (node (node (lf 13221666949) (lf 864785694911365164) (lf 13221666949) (lf 13221666949)) (node (lf 11363716796102272647188) (lf 16644866174) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12913153246644708950046) (lf 972881985465417790) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3359083)) (node (node (lf 1220629) (lf 136354475016244) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1130512368456482842) (lf 1581121) (lf 1581121)) (lf 15906480301) (lf 109963645501451)) (node (node (lf 846764701413228692) (lf 1035947773545627706) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15436677319) (lf 6493920521460625080328) (lf 15436677319) (lf 15436677319)) (lf 8523800687) (lf 94565113888792)) (node (node (lf 10994736873683535806474) (lf 15436677246) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12396644407632502292496) (lf 7969669061156398088212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3457325) (lf 7527046286976412385308))) (node (node (node (lf 221195) (lf 1026940573351362604) (lf 221195) (lf 221195)) (node (lf 7010591510958326464662) (lf 1130496974085505032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709555343520) (lf 3416479)) (node (node (lf 1491095) (lf 900825490804703286) (lf 1491095) (lf 1491095)) (node (lf 9445602264933595480224) (lf 138001058660388) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 974947) (lf 105561572507659)) (node (node (lf 53328528777241) (lf 1008916280579457088) (lf 53328528777241) (lf 53328528777241)) (node (lf 972891882211803272) (lf 6125057697579801018376) (lf 972891882211803272) (lf 972891882211803272)) (lf 3383707) (lf 125356808290328)) (node (node (lf 97318390292645) (lf 136353132920908) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564352197) (lf 6493992586751244533782) (lf 14564352197) (lf 14564352197)) (lf 3162431) (lf 1026926278626246684))) (node (node (node (lf 112160656171140) (lf 109963377033268) (lf 112160656171140) (lf 112160656171140)) (node (lf 11585104751532957909034) (lf 1130507969470382092) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 129757741858980) (lf 16643194891)) (node (node (lf 85232590831888008332066826) (lf 8265123229802647207990) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1130512369530224682) (lf 14161633475) (lf 14161633475)) (lf 1728691) (lf 7114244107)) (node (node (lf 11476967587) (lf 136354744238144) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 1071957875511640072) (lf 44535388921869) (lf 44535388921869)) (lf 3457297) (lf 16644636696)) (node (node (lf 8707709976289488437388) (lf 15301853270) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 189121973370904) (lf 828753601639006240) (lf 189121973370904) (lf 189121973370904)) (lf 3162439) (lf 1117012564825030684))))))
set_option maxRecDepth 524288 in
private def p22026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298452e820914be20960fd81cd1049242e2ea860f0f5e037c47d80d115391d4e3a985291206245c49c85d511ce20ec2958d1112162a22688c5d50c1e1ebc68888e71076039468b80df1539345e2948903122e14ac4854d119a22175448b85291206239c41d852b14ae242e088816d0862242a688c9391a0313dc68880528ea724e429a85290a562ac45458199153e1d4c52c80530227004c017814502251d4e07287529273345c49c48fb91f60aac5034cfd8c9215ea56acad5153e03d452a4ad581da03ac52c4aad955a2b540748a6c9273183c2ea88e71076331454e87af1272319e6718a56927303a455d8ab105ae22160da8ab88f5f1d4c15587b68bab1754307c5290a56250463384391271175669b88850a3e14ac11785d50316183c15e8a4d19fa2242307c5d50f5e2c4c6648abb040a32a466a80190026183c0c947af89ea13b469882cb041e084c6808d171a3612443d74d019a022ae2698c5d5157a34c458482d713f714a42958115022214d400c8013016227ec0c94d318a6a14a429885330a56085416f811519aa0064009819300a607ec53281a904122bb24fdc1e9028917562ea84f50a6611fc2948a15087227ea68dc1990a6a14a429582cd059632a40888013028a084c02980651a62346c6808a609a632a7c69880ef14a934d652b8a3d8066014a2eac22f119a140c28f82810baa19ac2e184f50a66233411d818b08fe28f2442c51f110a08bc69a478f8a521edc3cd84390f1d34de2948903122e10e447d48858a3e22141168d358502175433585e91a6708841614d319a62066412c80d9015e2a22698ca9d1a2e2a1a697caa903322aea695c503045a08f2491c52b12a5239e15f852b11ce34ac633483b8a56248a417c52b105e21ec152883a9247239c49148258a5620944174d2d956a2af427c84ed0a562a74134824911ce23624c3c2cb1575209643d82ab1049239e47382a30556261a473c917054a239a64ccc990ba934ae15388d89a5308b411d4d27963a0ecc5904d258a56071c691c019195134860db82d719aa29dc53e81cf15b9347e294852b016204d40894d1d845e0aac1404d1b81d203945458cd514e1346655b84a11581318e6318a5699ff0ed41d88cfe95b306bc56c4d17816232a268ac17d0325344e6898d1514e204645394d158242046c5444d1395162ac408f8a749a0b140c6824d11806a0faa687c2131a0134161168cfc94ef341453b8a7a9a1b14a45808c7f15fd342e07280d29a13025c0488a509a0f068c0d48a5a9a0b074c0e68ada9a0716b42b2c6530ac934062678cb299ff2bc463f8aee81af011c0458cdf01ad33f611d8c97050133ee33585d499f3115c0ba4cf78136025c52c4a77839629da62bc03100a9194632c856c89d713ac2978c570ca133d601c807c99e719642da4cf182da0b82677c02f00f92c8e29a802f0062050a2bec3b3076e2c8a2acc607011615642be45558aaa33b62bc808a99d7194c3014cc18a523302674ccd51599339e29483b3076e33965868c7f1615338e018805299c3194c2c54cdf8b16194c2bc4cdd80be018455b4cdb827632e22c3c6570b0d32ee0458cbb0ac13366324859899a714ac1658257057932ce6598205162132ce6698cb30a6a14cc10a820b03ed33560988cca99a7334c66a8a6e99a7334c659820f15ea07a466bc1a916213356669803900a5334e6598cd1840a183a667c6590b29183e29a8533041607ea2ffc6570bfd153e1d5804b02a6022c2ba85790a9e155430d8603077e10bc19945578b2a154e32c8576800f03fc2ca85990aa6155c2bb860f0116001c1b34ccd8b52059a665c52b0a520442664c5350a6214ac15e8cc7840a0b82662c0af01b1330e32c8580996732cc107820515ea2c440d1819515c933061c98372997f00bc02946418cbe190265ec25901b106662958529197906560ca8015033132f605a81149977195c2ba4cb9806e01f265bc529076a0ec465acb2518fe2caa659c20f040a2bd458881a914de32c665780528c9706ac57a455d8aba192a657c53309ea00cc01a8482995b005c00e819286a300d41a846698a8a157e334855f0cb7196c2974cab86420f9a654c52b0a52045264bcc970ba9329e2038514994b03ec09445c58cbe1712651c3d519430c6c1f34c9f87aa0fa264ec50f0a9209ac28c4c9b8306007a64cc55f0bd1173e2f485c78cd6173a2adc5c7058a156c2f64c978cd6170a64ac23d18e314bc63885c699270344128462b8c5619ac2cf4c918cd618aa647c16d08c932362d08c8b8caa171a644c4f518b1321e20285470a29321628482a7049d06060c0817f18ed320e145820b18ed320617c836e98ff0be41bb4c7d815e033a63dc5470a3931e60678019032d0a3e2958295051d31de295828e8bbf195c2ef4c75853214f2639c6490b1931c632a8660830706040c1850098df0d5402a4c6d8a1a146a635c35300a931a6204851c98cf14ac4aa4c658cae186a22dc45b0a79318e20b8a6898c30bcc630433d85e20cf21a8c35100a931861c7836e98bf0d2c19d4c5d8a5e0b0c32e865f0bd5316e14e853c98b30a6c29e4c578cd6196a62ac52509620d8c2544c538a4a109425c8c5183ae313e29785bf0c9a198a626c4bf0a79312e292842506c61062624c66b0cd1311e1eb83d9003d0e2625a84290711311610e84b703ad) (ReplayFast.packedGroup 6 0xc266598b20848f01cc57d82051a7d01ce1228aef1592054c02f80450a520dcc1bb837905c60bcc039820904062bf457b8027012e022c2ba86570bee0c22039c2450a520ddc00e852b048e08040e3807305d7025c04c82799a863304587407383922bbc2768529048a31fc27a849906ee0bcc1b98ac902a614ac175854304f233044a8805f008a022c2ba86570ad614a41b9837901f601cc53c81a914f909e6299852b074e01ec13c880e85d7335c57a4247848a14a41bb82e306e60de45778cb7160e153c123808d1a6109e607d895080e3008403842478a862bbc564805f02a6011404585790ca6180c2768529048a31fc27a84990822105428f852b196e292c521895104f212bc0228af3066e0bac1fa4245882e091458e820f040a34ea122c4171a7a2c045778b2b149e104420a8ac902a6017c022851f0a5609ec2a189550936127c1228203161a025c045857b0c92178c1598243048e32d2122caef082e2cac2a18d3d160209ec564815300be01141228d41011532d606f8cb49a8314ac0278764848b105c57885430a5609ec4aa849f0936293c208841502a6147c2bd86490bc609141594d3d882e080458682091a712bce022833495df2bcc1088207082e054c02f85291a7a31fc660837705c6350c2aacaef008a0ed42aa8d409a87025c0468a7c9a83011430183349a7f2bdc0d48ae69a7b08441038d3a95e7084410384170a5234ec63f837306ee0de41718d3d15e606a45874d3d8a9e2bbe57781a9161534ee5868d3983522bc22a7c05f0132153a69bc3f7155d34d65428cc1165932be58f8a7f082e32ba698ca7b1606105c6608b009a5f2abc59080a904f6040a696c00f06d5348e2bd86490c6a15dc32c860b15f62bfc6868acb160e0d9c2a1837908821114227844d16062c141a483c49a4314a42958d1b84f6150c4a24d198a522bec5658b070a8611040af879e996b105c5554aa18a5232d241dc529163631fc20b8b1c88873374294852b0886251408180a91075110e550827b154a150c1fb84429a2f0de41b94d1586f20efa688c0e501a90fd61fa84ea9a03044467fcd1915890dae250836a99eb046c400c5290a86105c40043658aca187a007c27b001a003c08183650381334e17183f7066509360e58832848f093412384ea996f105c686457d8afa2c941d78b2a996315d40454caf99822c7263ec27b12792b7e63f8b1a849714a457d8b010a86105c50f4245849609142754abb9576022a0efcaf903be2b7a563c5290a562b1c15182a71289319e294852b11c625ec155891e923b10e448e42ad84f60ab2632c021004629e468f8a8e95b70114013805095ab14a467f48dd8a862372564c3b9196d2b1e294852b120e0a9446a4abb8af619242f14ab19596077c5634aad8762022a2a9cb0904922a9a2a8cce10b2d0046008808b0aa61542550caa11589077e0bf81de954309ec5834a9f82fe07ea54ac20115cd181e2f386068bf7194c2fd830c951b04ec63e4a8b8bca18dc2cd4a8980720794543c17f032529c62bb808a8aaf09ec045855701f927ee04583bf18ca15d24c3caf704f62c220efc52b03be071a48bcad5155923ee01e8d148f1f15942b74761885e28aa3a3c061037904462ea825902221e3c0cc853509f213b42998cd519a223ea39fc20503ed044648b81b315be09640cc81b3122e2a843c785290a5604440978a8d01ca09646928adb0e8e1cfc6908760922f096448b8d23032524e610b82c6922f14a42958013022923ee1348209040607ea473c2a50585224629a8533111707fc10081fc910b0c8423e48258cda175e32f85d6900f33842d6478f84b21e3c0cc85290a56209407780e9100e2a1a412c1990a5214ac54f80e51516201e058811484b309645448c67110a09645448ce314ae201c4c388070baa13e42768825153a098c13582d7156203a43da482584b22a24057c0af01b5201e403876d0baa096c55d4807840a080c69645738c42179c2b947af85e20cea307c1e919e9096655d8807156634d43d7860f0baa14ac44588cd11221d1c15280e5157a096454e47af8c1e2aec13988250f5e295a412c8070c1e17543b080e5153a096c3b6c1ad15691d8628f852b0f6e1d843b682a51a09201e30785d50a562aec13987af14ae06bc0d28ab9156a334c12d8abd153a03943db8761054a1db23d7c0bf09ee0fa41f5840700b300d402c47a99646014a307c5d5157609ac46587af14ae2aec05f87a90186183c559880703622ae2403c53505ae04fc0298caf100d183e3d7860f14ad1ea63d78a5719621ea2307c60f00a51ebe2ea8abb04d61ed407280ef153a2ac412d82d70ea72ad40d48ab88c1f02fc27b804107d517562ea8753104a24e4544860f0f5e34040778a56904b175430789390ea620942948903122e10e447d483b8a862aba412c199104a14c429a88e710760a840ad82df04062a8c4fd81a71541242e1938482904b09241558825151e038c3db48258a6214d4473883b0542056c10182de8ea71754473883b054214d42988753104a0b7c5588199153e09241018ac8904b24e42ea88e7107614d4299890b1512066466a8a8714e2092454a8a8f05ae082454988251521242e30785d511ce20ec48581991952335400980530f5e344416b8a6301ca34ba688cd1114aa06d45534d118a6a14cc072824914a2)) (q (ReplayFast.packedGroup 6 0x1bf206bcb0d0aa62a9c177806301ad13ae1088073035a06d45744413809e1db2207c413081e13aa2c6c095012e33a46a1449f954606fc547419d809e1d4a039c04f022214a4295820700e62af418481150036067425082eb86ee2c720cec2eb00e7080c02785290a5601cc0ce8c7f08870ddc55f801b022906760398207130e0804294852b022a02c40518199008a0564122827d1a1a2bc45558a9902f6092407280d30b1a19242d9819c84fb14a429581150162028c0cc804f0222011403183b309422b9c5488aa501ca0924069858d0c9215ec0458095011a2b2c66a8a7a848b0564294852b022a02c40518199008a2c1c221806115921634324857b04fa022a039c4ed040e13d41988499009e01142948159048a0ddc00d82e319522b141db8543066a1ca430186530af2022c0468073198229ca122c4ed040e13d41988499009e044427c857d130e06641348201048a01844f484a11556150c24f49e98a5214ac08a80a3033205645578d3715ea092406b827d812a023413e4987840225160278d00893f0fdc501424589da13d419884990489110e0228aaf15360bb457a441582aa2abc555836989422a92176c2491a1509f656b8cd5150909165838ae7154a150c1248912837f0fdc6884073809e0254046809915a62a0c66a8ac2809f06fc04b804f093e0814027c1bf012e01cc1b4804f05da080c221827d009f06fc04b804f15ee082420a404f80e606fc1b48529048a0bac2a1804f0f3d1d7629484f509da0cc450d4369840e06fc04b8369161209f613d81bf00e614a4295804f0eb906fe13e81bf159124fe160891e837f084413e81bf03522b5224dc1cd105906fe0df827d09360ec429f480f958e319a24dc3b504f90dae6738b1084fb06d40df849f037e01cc02f80451612054424d8b11011615dc32c85950b6a182c13e853f06d608246968af686d72c2458880730a8614a427a84ed0922287a13ec1bf1612054424d807306d6082413e8af68aab09ec12488d48a7f14a4672449f841e105224dc1bf042210560d68ae886d70cc427684f5093214a4584849f162109f602f8045037e022c2bb86590b2a06dc03989870206028c054827c86d3083457b42ef87ee2a9a176cb091a422c4213ec0db154d06fe10181be83bf10cc4f441bf840a01cc29481df037e081c693841115bd06fe0ef8a4d15da01cc02f80450a52147c2958153040e0c2404585770cb216542da860b08222c6c63f8b1d04022bec0bd84a106d6250451181bf06d2003417682ef04fa14fc25c80ff085a13aa208c3090a5213d427683310829077e0ef82071591077e03985290a56081c24d815100be01140ef8207011615ec32486350aee196430580730a5214ac20883310aaa346c198880f02a2081c039854308820804581844500e6017c49f836706f20f2249fc4f509da0b8c24883408aab054402f8045011615dc32c860b0b6a16540398245154209ec0bd800f06ce04040de837900d6045c0e4808315091046039852909ea13b424c841100e614a42958245015b09ec49f40ab928a04040818367093a128c2a0842d015a02ac275454f8cb2182a0efc3ad03be110e0d68aec83bf110c03985290a56081c52181df09372bd42a1894504f62a520efc05f02a2011404585290aee19642ca815100e6017c29581df0a9e09ec4a28101022e150c24d8555162d153e294857b0c9218d42bb86590c160544039805f048a150c22089ab089608046868b0506ce0d141bd8afc83bf15dc32c85950aea195c2b0815100e6017c0228003001a014408180ff034a09ec08b81df048a15542a74a438a5213d42768b251437126424f480f840234322aac2d702dd153e1dd85290a62118c558815f14261314507444380e614a427a84ed0662081c24c844308220c22221c207075601cc02f80f9008a14a40a8808b0aee15ec32c86490b2a18d42a783770036080406d84428a9f15e4329860309da0cc427a8499075601cc579852905d22cac24fc543143d126e1dd853108c601cc294852b15ae09142278c7c882b1264208ca1f098a286a175c20115f509e60458cdf01a9091e2948376848b0804583407395de09140398279048e0bac0468099041e32ba175c07315de091413c824706122b240a9805f008a14a404585750cae15ac175820f161213442088cae85d7080c13c424782a6017c13d820305d614a41bb82e3040606dc63f8ac9008a14d4299852b0116091c2ba85790af6150c32b86530c92186c30185e3082a0abc24d8cc103f620cc579821d1615126e1108b0e882b14a463f8ac9008a13445858af3066e0b8c2178d1506e9091e5648045011615ec32485e30af2194c30185750cae186c2b5852918fe2c945888415048e088415744158a5234d4208c1cd1a2e01c213cc073048a2bbc2088415012e023404c8caf040a09e220acaef048a01cc208852906ee0b8c63f8ac902a6017c022808b0af2194c3018415040a155220ac045066a20ea208c52906ee0b8c2768c7f09ea1264564815300be0114295827b0822022c0468099082a34d2208c4ed09ea126429584150af2194c30184ed09ea12645648045164a104421c8332882b150c4a84247808a091a208c52b12a1091e294843908620ccc1df82e306f20dd2039c073048e08241078afa848f01cc123820b04022bb41fac1a91611) (q (ReplayFast.packedGroup 6 0x19242f182b10486037c176427d8c9608620bdca3d02f50866027852b14c228f410c821f802a00bc44881c68433013c0298a6080ab013c5308af700aa0fd20bdcaf503462b920b4c5290a56103a0b1c5310a6a01cc16f810302c62bc45868ad100920b0404d804f14d22b44595815100be14a42958ac90a86022c4bd89270aea03ec32b87e30b522c8c0b4844f089a2c9c6378b2882c701cc081817b0a6214d403982df0206058c65f804f0a5229bc52c8c63058206f62a1897a82c714c429a82df028206f416081630432150c36e41bd8a6a05040de8ad71002338c6894163858208641d98162843314a4542841702361f6a0dec04f14de09f452c417b8a6214d416f8ae9159a0dac588804902c7054402f8529082e150c4bd879f02ca058c220808b19fa18d2081c20d001d02461a58056801f01cc0a8805f009e003c5348af1160201240bd827b197e2c0458685350a5214cc29581fb15020734048882d037a20cc2da86590aee10ec045409f8a5214ac48f891d124d003e039809f082a127c02a8369197e09ec294815100be013c2958a5d05d6318c024817b0762003c32c85770bc2022c081821f123d040e13d815100be0afc156824301b2028c08185990c9216dc10c81bc86d309ec03985350a5214cc29581fb093610441b4449b809e14a42958c630936294202ac27b0a52013c29a85330a5613dc5308417147a07dc56e882d039e29f4017808100aa31bc650449f82a2013c52f8af715ce01241d88417197e013c52f805f14f60244045857b0c9218d43d48171088a115c21f8b0507e20fbc5528aff01b6006c62f44438af6022a20ac5310a6a01cc16f8413197e14d429981fb0282105413d8443082e14a4295891f105a0b040e68a74888714a42958acd14fa046c20b87d4882b14a457b8a7b1596046c16084170fb5104e02785290a56297c5308a5918c609ec49f440f882e247a04fc073013e0fd665f85350a5214cc29581fb07460fd413d8369081e2c3c208c1cd082e20b21b4c5350a6607ec294852b14fa105c1b4882c881f14a4295837f082e24d21fac5350a6607ec2948af714f62c0c20b837f10a60da651e8a76849714c4231852915ee2b2c58182c1082e113c4b9409f82a2017c0278a5d14d6297c5308049013e0ea413d817b011615dc32c85950b6a06f40e481cd0396294452d80390496336c529807d014e045c07e424b84f6092a176c04f0a52297452a8a6f18c60924176427d99ea29420e0c4171a420702125c53108c6013c294852b18c629ac52c844f12790676294852b11b223541b188d280e7080403940ad802a014a039c07302a6056455e4073809e0674103824500e602b41258a65163a0c242508b1306d2013c53283310a5220ec13e834b00ae00c40178b231a261ff21b4c2d704b1092e27c84ed04d214ac13d824b15e22aac595824911b9092e13d84f909da09a4294852b0496105c4a083690942092457a424b84f614a4295841711a902b60398207048a13b402784f50a561264056824b14c902b6276820709ea1264039824509f20674134852b04f602b45788aab0492235a056c073040e02b412242ed8a86241a13bc54104ee103a175c4f909da09a402785290a56297452a8a6518c615520cec073040e091406b819c84fb2b3c294853108c62c7c2278a0e838314c40e042598f5205ba125cb1d16360c2420884a1129a03ec3d4880a815b13b427a8499082e02b20e0c46303822cb2122ccff04b10706294852b04f6348449e844f15ad02b6294852b0159067602785290a5629945348a6f04f612846318940815702ac06c40d781b602ae0098052801f182c2da8595082e013c294851f0a5629745328a4902f609ec00780ab038101ce10380d7009e297c55b853100e6014c02d8b2306960d3422e817080e72c1c27a84ed00e5035e5808207160e0ecc5738049009e297c55b8cdd1596035c045808f197e29ea088c02f00ad035e2bd86490c6a15dc32c8595160e0ecc57d84171a3203fc3ae800d1a4501ce24c824a809f01cc10785290a56013c0df8412809f01cc10580d700e6013c088819d1a1e0bba0cec21300e5035e1028073809e14a429580d7157a045400d82eb009e035c088807315da082457d84a104220c22039c07307ea035e03980d7033a082410881590a5231fc027852b088614a42958245037e013c0228ab9153a33745628097076e022c2bc86530c06334c1234245848e006c06d419d80e6067406b41bf822a006c1bb419d809e091c00d8ca90ea5035e27580d7041201cc0278111036a0bba06bc15900e6035c0ce8d390a7d06762758073033a06fc1d88d250392018c294852b022a02c40518ccb022e16340cc8045011615d42bc86570ca615ac2c58245035231940368a7903ca2b62122c045154e2a4c1768ae8837f09f412240d789d601cc027811101ae08244a281990b1a10544a285290a56045405880a303320cc42be804f0222011424f8063011615e4329858b06d206fc2508d371a222a6a0dfc045037e2a421b4c369155d127e0228b0115562a6403080e507ee09e2177cb0d15ee128458840d782b213ac039819d03321634294852b022a028c05883310afa0114177808b0af2194c2c5849f09d601cc0ce81990a5214ac08a80a30b1a0cc42be81a901ad0bbe276833109ea12640318aab07ee) (ReplayFast.packedGroup 6 0x1ec1e441f983de07e22e6c3ad0a69170600c80ce8b7f00841c180510b771e3c03740fd84f6054407e45b785ca0cca2d5c16700de19442d545b5845a09fa2d9c38300dd16be11d85c50bd60b0a228c45102cd07ce0f981f10a79169e22683f102ce201c06a45a58a6a33322cdc1810325154606a855101fd166617883408b2b10b417b41f9873a02020fac1f90a7607d22c9c31d0976322423e458d837a01422c5c39b0101160e2b7853f018d0bde207851f05890bd617b82f50a01160601c81f3073e0202133c49b07e9097e12f84f304cd001e03180068aff02641df457d807a31e22bdc52b190515e61d58af280e3017403845778a4e34122bac5271a3915b601e819280a3011402844a98a4612a2255c5230955129e29184a6894b148c25240fd80be03f207fc05f01fd0cd602583348667012c199433780960cda080c05f0201035602380d486cf018c1b3406f80ba01ba1c4c3bd071108fe281823e847b140c11e42418a06090211dc503047509fe293827e8833149420c42858a4e0a12141c52705050a0629382808a8b14842a245558caa174a1d9c65f0765154e32f85ba8a83194c312453f8ca6160a29ac657196114be32b86088a3f17d42f944f98bea1772275c5f50b99128e2fa85c0894317d42d3449f8c7a18ea24ec63d0c61126e31e8616888318f42d240a18c9a028221dc64d0c8510de3268614884319ac31f441f8bce18a220ec5e70c41106e2f385fc882b192431344138c9216ba208c6590bf1103e333852e87eb199429743b38cba14ba1b5c6630a5d0da6330852e814315fc05042ef8a0634a2176c50d194d0a2e295828a85d714a420e42c18a52107a158c52908350a462958290851b14ac14642898a560a22156c529084101b61b0806c84fb0be419d4277806a31aa027c04f14dd096e0278a6c84b3013c535424d809e29a2125c04f14cd09160278a60843f013c52f4219809e29520e0c04f14ad06f62b186590b02031a0cec4bb0a79066607a816682f717240b5c64d0b7d058e1ce845a822705c40b780d38a9602b614c8c4c813f12fc1d0408b887210dc55d82b280e7179c308406d840a003a024c6570b25003e0458b15001e022c589400f801e066404580f909f213b413185d50092082410880ac8093003c07c84f909da066404582630baa14c40b1853505b6027c0368cd50a6601cc02483a306a20e9204fc00f0116027c0b4408b82c6003c02785290a56022c08a801300a629a4532806d80c6332c097811719aa06640278a6114aa34245288a53008e055401480d300da15b432c85771559034e02781c9039a349452f408b801e013c089800f009e06740b1817b041214c429a82df001e027c0318199009e298467b8a5514b2011c0aa82c1037a294c05280e30762022c2ba85790cae194c2d4858b02d6034c06a8243085e203a0dec04f14be298452485350a52147c299852b1a3e29440fd81cd105e20dc41f8829093a128c13b419d813e29a20bdc00f033213e427682690a6214d40b182df04d9058e1018201001e066427c84ed04d214a42958115002603e40b185d480930124407407380e62aa20b4c04f14c5058e029804f14d2297c250820714dd044e04f8a64815b2be42508b16813f014c01885350a5214ac089404986c60122039c24915d5012602488e0801f01cc007820904220912039c073001e080c584804f14ca082457d8b1d0a6a14cc51e805315c207dc018802f164600d40e58a9714fe02b458c4073813e05a4039825881b3102428a407382d2058c13d800f041201cc0a88cdd0a6a14c4299852b057e0b6c51e805b00a607dc00a8013006200bc591821901b2067412182ad0bca18dc2cd817b161a2a645408a77023e1eea0cec4f509da14c413881a10a2a0d34247417b82a2105c6908d2e81b3096c06c4169801e0824108804f02f629ba0b1c00f041201cc0278a5f16022bdc29a8533147a014c0fb8031005e2c8c01a8a9114f629dc57e80ad874a047c1c087be813f003c039809f042202b204fc5310a6a01cc16f800f0412058c5868ad116020b0413d809e82c7003c03985310a6a0b7c10c81c1037a058c13d819d0412015c1aa84ed0a62145413d816912460bbc25082c115ad06f6298853505be0824583820915ee2b2c1608529082e06f20e0c00f00e614c429a82df041208640e0824a84330844007419d8a5214cc2958031005e2c8c01a8d13074a1f543eb83630fa5058e1048412820700d402940738406003e0078073156a2ae40278a57147a068c559400f80e6003c5768b09009e299451e81a315c102b618484cf1611015601980568093067415288f8801f040c039804f001e29a45958543043e013c5348a3d0091003e0078163020601cc056821900a9087e2958a3d043e014a10cc3b302a2105c2a1825900be013c10c816f02ea045c09d844514a61104053863901fe179c2ce42198a521c44684808b02ea15ec22286490c6a11020bdc04f14be318c690405584320152056c04f14de05ec588400f80e6013c0078a6915e22c3451e81a315c501265718b0d0a6a14cc2958b0103ee09ec126400f80e60afc081804f0a52003c13e804914ba105c2a18711197e02b2024c27d04320afc02480ad197e2a2468340ad876608640a8805f0a6a14cc29582b1147a07fc05681c6856334242a1808b0af6)))) (q (q (ReplayFast.packedGroup 6 0x2b16152894a95870f04204845c95831954262843b0ce2151255fc32b157b06442414abb89ce0a1255bc18b04811976291865c8c4b195425786248ed7057c3b54575855615d4412c8250a89188629386208b4f05342d3455782a2155a2d5c08f0b55066604a81988b67024c2d94609896a18222dfc0930b7d2a461d48a90956b02d406d4ab38a8e31a224cc05f0a52018c5608c7f00c22adc104820d09ea13b424c41e7872e079c0408ab1802e0dc2557c4e508312aae08482c0954f042417584ff18ed1bae02f80610c15126624c86108c33323411e44d18d5e18643758aab09a22a9c29b84ad00c601745588437155d2ac6304838b15661c5a375c4d1154e12b434a86d90dd61c5c30485fd0c051bae5538537095a017c031805d0dd6117423083bb02b60e2c2fe812a955718dc5538503095a018c02e8ab115720dac55a8aaa957314842928712956b134438b853715670eec375845c9563134455384ad0c1210dc281870b0a4a0daa556c6ff085e1c2a30cc6af09a2186438b84ad154e182421b8aac955f140c256836b0a4e1b2a556c4d10a0612b41b585210e59186635784d1154e14dc256805f00c60174375845d08c20eec0ad816d07161864250812b0d291bae26884030dd5198e201845c89a312b455384d100c6018433186550d4a12f43914663895a148c281862489a3148c281806300c2198c031805d00c2313c0ec84d106d62aae21b838a954f140c256806300c22a9c25d86f50a46189432a86f89553313c0ec4aa78a0612b438f85230c4a018c03086550e451ace11882608d5f1acc10d86af0d352a961f38aa389e21452359c6b30d5e1a6c256806300ba01840ec85b90842195435b46af897a1aba550c17d03412a762838a44953326fc26289ba952f0d540884a95884e3292549c475003d2a46173837b06cd2a3e05a8cbc8c930c1c32483be950b05c4491816e95070bac1bb45ab805216aa3e9c7d308a52a0622a853c94ff02fc1f64a7d89e213fc1344a7b82ae0fdc06a4a79993e31822cbc53f0b2d16ae09085aa94ef145453ac4f107d1160e014808f0b0529ce23e8a6f89f60faa536c4eb048109362a5853d05a61182036c06d049929ae08482310515125e236847e8927125c27784928b0704842c14a69897e01ec1d345838b0601ba533c55b1a55294e14b8a5291b3143c13588d88b5f08ac2d74a6584420b1a531c1a3034a2dda530c2e5060d297e2b18411060d2976286851494b72df40758b4e94b3038c5a74a5794ae03a40778bba94af2f0c0728bd88c5314ac3144a558586147c3394693853a1a4a529c109027d29460d58b62949f2d5c0d58b58949b06b40da8bfc94970a4c16f4a49967e06b45e44a43835206946074a1b88da12524f4c231130f0a54145494d85e60dba4a2c2970a7924fe1808500927b00fc19783e506b924d607c8361058118be21d862e924f036c13446e985261ba2315c62b0255185629586149247152c63a491f880e328248ec21319650e26236847c864b14dc1d3845507cd099e2148267071107ee14e84bf00f607ea189c313064a007a47cc2a7058920be281882e91c312f4442c46d1109237628688d98a92145a46ac4b70765234e25e853c9123100c1f34853845620ee061823c906708ac11e482f98e20bba416c50b192520a61e78c4a901f12cc0dc8285094e202e21d85da900f1894253480186d6157426a41878a4e061a3c7c22d192901c601080510f1e01c2298c03b0101061e25981b90cb633ec13f41858a6206140c385008fc7018c1d885348faf087462e47d5882e0d9a3e9c49f07e91efe01680c68f770e741e44279808e09e2394c041003d1c9e23987258a22140219ac3b70669038605a80e08e3b0a8438ac1b705111c460f780808e13322c2f646e9856a08c4144469380f6051233ec5490a790436058810c8cb313142a246118cb2191433e86590c8e128402f805d0c221a4c374812d017e1c7233ec6e908820174308869300be04ac392871502be19f2379c31b07d91ba630886930e4e10b421584270de61c54384840507aa328437446598e52018c03087108c23184438486590e511ea627d847c8e3b1ba4330871c8e4b101439346c988761952308c72900c6018439286550c8e13e430883d50c9a1b223b6c3d507cd1d762028c9e8ea714f427685148e23195439246fd8a060daa36ec22b09d608ea358c15b08c1195625786548cd70f541f54283854a0a0a333c3d50ccb0c9c1f546638966196c21084a88cc30c841f6465f8a961172128c22b054e094232ec36b087612aa32cc4390df9195e2ec8c8b1a55195626284a88c23017c03086108ca705b416e46518842184a326c10905d5192e238801e8c93104430e4643877a18fe25a838a8c7b03341f5463b88e211bc00f46038856180a31cc3d5056118de084863587aa0baa318c21d03b118a614a853c8c4f100c655462588760daa310c65b045a185e67d82848c2b0a4c29e46118d62182e11682848c13018c02e83bd0715180e02f805d02c204aa2fec4370b4517e600981928beb0bc41a2833a8be700ec03f42b384f60aca2f3c02f00fd179605a810c8bc712fc1d245dd816204bc08642cf859e05d2245c35500b5121e243848b0a010bf617e82fb0a01155e03085568bab115c1e145d38ba60b5616c82d50a79174e09e845b044e) (q (ReplayFast.packedGroup 6 0x162a5baccb516e932de11a801e996b06bc0d18b6c9963311c00f80cb07d10e8e03d83a297df140c3104b8197022fba3b2c2a30ec92e060728b8093ef27dc3ca84390f152dd660d8a4316e932be2aa866e9953143c6524ca784da145a652c23504c1324e6498c1b035a2dd23c7c2ef054a1e3a64ac3dd05d5324e0d581b516d932264e284391341320e2a5816d08c100d61ae803500a531f618d83c107da117429b83a70276117a63ac4f107cd31a6298814497fb0f5c18a83e695eb1e7421287868c3b142415384c5043a29522a7c54f0c39280e28680d98a8e03620c0c18114062bd2593c71d05850bb6291842505d92a4e2398a92961b28445888a3496170c541f54afb885e28222b9c511124d154e2a985ea8ad715cc1df452f8a5e15aa57bc16b036e075a57ac6371553282c57d8a2a94670a9c2628af68d6708c458686b2942723fc1538a12944703e409f4a0f95ba2862483c21d120d281e1d988009407060431b8add13fe10bc50c479f8f3e1e4e217879293ef10c4219878893e713142534871895e21c24f6c21d1551278e384823c8b2317142c849d9817203724e9c221106920062f589388c03330c300464f843a200224fc49f0c9d273e01d814286270c4c23e49c9898a2aba4e3c20904ae0a224cbc5210a46291a4bdc22b079925c62368480920f059416348fb8102050a392c46d0e4923060c6884e917314242a248b38436075a458c5090cb122a610b82c290f708dc144486f81b6097a433c3bd1129060631b818090b70f9c29b87a88303060442bc85710b622e421788b090b710cc21888a690af22cc454843911811f4e11b828a8f6f007c082857a846f08dc11c801e879b140c64a438b82ea04fa180c37707490bb632d8c911895060631b8857030212bc43d418190ae21bc0c083211356140c2928305141e10bc4cb8327139d06061808b0b0302274c51289ed077a1e7c1fd8a230a46140c433840f09d61f4c0b2897b0c962cac48341818a060a5c17683f907da03341c583f907ce13ec1e685250cb6324421789cf1896311c07c818109010e2e50383fb0f6d0bb614b8a0f071610bc504854914060bb44d1438b8a4a140c1b5855d086e10bc4e78363141225c442d821d077a13543e9838b1406130c0ad806508da1434240849111f60512180c30109760e9403b84bb052e27224cbc36304cd215e42b886f086210cc190899690af21bc42b8431095e12dc43149b5895e2c9a42bc9b510de2764219850303be131429089c710ae10a41de836b0aba086c26a49d9860231d24e4cc6914e6242c09a859a936b10c443749a5886625aa437c9a510de0c844da486f934a28cc43784b30a46284c1808503052e27dc1e78af516162764207865b06c613ac648841901f228bc2368481031615ec114823a934b27cc4e489e30642269258bc4f107be14524f1c4c51422278c4b98bfd0a9231f458b83e698fb13c41f0851497fb0fb458bc4071349278e42e821d13c62ff447f49e390ba08744f18507162e0a8452aca550a89249e15a8231124d31d625d83a500ee11f4634c4fb08e211bc57083ea939331d419389f3095e1484281829713920c9c6344c79831a08ea63ac9f306022bd425785210a060a5c63489c986d6196c21d8c4919222724262836318aa2cb425281b70542139414680f9189531a621289c895eb12ec1d2829715ea04d46344af595ea11f2634c4bb14e51c56118871498cf067c632c33b09292b4e25d8ad298c712ec4a24bfd955e0a9c52a4b09836e2c2250fca1f085e280a5e1c18303250c0631b8300939310e44e4430186e60c9c25d8300962f143c1188297162d2d5e25d832707112cb626284a509be1512595c18d15e12ca61d985eb058d2c9e25b887890f712dc43d4b1785160a240828b1695e71ba415a8af296470c9c590c2f306e1283e2178a0693e727cc5074871896e21c258fc4bb08f90c061bb830108f92c760af81289637140c2d084a11916103c271823c95bb10c456e4acd818605745664b19920a25e41538a24962f08244934b15872a0fb2589c51108ea1402588c439086227d2587cb0f1422109c4024b0f884610ac3ff4b0d84120a22585cb0b084610a44e94b0b93b2109450947dd8fb6108c3ee4b0985420a3230cc22b018618640964b07817e20ca582cb050fe610a44024b05885a10ac4eb47f1960a10a421587f0960b2754216880291f3058447c4b0387aa2c06020803d07d51b7628186dc95ff0a9c62e4afd8a5608c4287850095f710e44f74af982c22b32325c2310dd20ad4287826b04120982195c48508fe0cac3254af794aa2aba57ac4fd0af52516295894495e708243594af1845608ea553c297154d24fe17f893e94db29b42074aef80d60e3236ec6dd081d2bb61498231056a0a2a574c03900fd0bde0b082f6959b0a9c5664ae787ba042c1754ae585f20dc201ac357006a0d72571c16102ba1e82570c0cb003d2b7e5108a050872291a3b5c76b0fbd2b7621989e495b30ca431e467d853219f256bc0b1019d2b562a3853c955f142415385448f1f325c2da465d8a4e140c3c7462f8cba136426d84ab0c5e106232ec65b0cba32445574ad3863a0e22568c0b5021d2b3e0c58482959b156c419448f88da123a4f9c43913e5123e286848e9597322c12049f1887227c2564c017032d2b1e3058c9705dd) (ReplayFast.packedGroup 6 0x16762ce8490829305240b34bc981e21efa5ddc31d1305074e03281cb17ba074c5f242fd85fa0cea044c54b0c29021e1fe86230a8217fc2d683330112021c0b34bb7876a11341f783331a8e0ff25d2cab11a062e4a168c0a705a11f561d887d48b23050401b813e828700f401c8142894f129c405827e821f02c40874559806e01fa07bc0c301ee164441943b789da034a19ac335076e15625c3c63b09012dc62818c5c967b2cf45b881b3181516560ae8594970b10b42074b65853a04fa5b1c2091a7d2d3e00d8017019d2d0643683bd10a90b6e29b853b05b52cce1e083a693cf279c2198a0c965f08c46744b2d979e2cb45dd80f3169d2cb607680e71681188628186208ca7152c14d865294b7296c59947e383aa1d660bd823a8eaf12f4241455198e22caa054c0a90aa11d2e0dc8b2c8b9b12fc0c043a3897e0e8a2cec4fd09de098216fc74b0eae0a9c155875881ff0a6c16f4073875a024c1bf841701fe167466c80730ae20d9c001806e85eb02742e6417d82fa0bd20d6c1ad16c62e145b281a9165d06b65c38b65165e06b45d24489829a1f8a05dc0bb017a12225d2c203170912362068376891312242468500852308241484b93812a03d40284b8f869a09f25c4c58f083e0ff25c1c2fb07d52dae1a4827c96cb2d9451e8b830362080c5c34b65970a28f40d38b8296c7080c5c38211099e2e225adc0b719792cde0308cec8e530be462f42f585ea1ca2562c34700b1254632b8d0e91cb07a42c548d791521c2463c4771958a25fa151c8e512a20a8c489476591ca0a9c15288d68eaf1d2c3b287708e971d2c3ab4b3398062d6c0768bd8839f03b407980f5176d072e59981cf03962e4a599cb8f039a2f7a19ac2e5066901c60468070801b00341994a4f949e06b40d38b64949f301c0d98b6c8e9b1d3459b81ab16651d360d681b517491d2e3a5874c949b29345274b3d834e06b45b44a4994922f240d58b3c94a32dac5b18a5096d706c40d981a716d534f61528d3c85db12c41764d5982ba355e1fa84410251355619087a91121198620186609aa7100c1f44bc9835a06d45e44c05897e316a3ebc4b70fad0bde21582f693c708b44f14b7382ba030c5e04b63835a06d40d98c0496bf12f44914b3582c22ca2598cb3516be2cc40e58b3696bf07340e78b6294a329445af4b6185260a3259acb3516c2074c5b9432b89760caa6a8c4070de529be1938a6f12151f763ee842b084e25ca6a7c91f06360f5c18047d3852a1f4c0e2887a862b0f5418a83e708aa310a3e9c01f02161f4a55ec4bd065a2af26a6c471031e242a6a5cd070601352621583b290d306344344d478bfe188a6a2c10915d9350e22283c887370e6c2f94d4181322b6a4fbc4b513951e7e4fb879f0f4934fe2888268850b08b40dc82849a7b149c62e4cc184ca330406d4d3b838a0a3a69cc4bd08fd34de19383e68887011404b84429a6b14ec0a04d31803a005414b887a9a5f14a429e4d2d805e02025f6c03f07cd2cb6155822f04fd260e25d8484924302c405982ea86070db418148e59306248415588e48abf148c2578bed0876129459684d90abd2fb6338836b09ae15125f0cbe10362069c60d4be1981e06ac6034883831a230a411c883031a208a012c02500a1296e52d80f501d22fb25a4cb4901ea2f825a4cb6701d62d2206ac0a901a934a605480fe9a4f0a6c0a04b21871e2c823d7c3f307f90d0e1a187ae977300840284b4d80d61d02140c22f05012cfe5dc8b4d167d3496030805f172d00ce0198197032612f423e4d238a8e1192228c09d08a1348617c83408c670e140ee443f887e03fc66786329a3f311c1f3443d887a110a68ec427076501060208bc49a370e4c1e44d1983860602682c0ff1a0a01425edc15707e22f6a68bc3b50b6d34561d782e90665344e053814701fd2ac6226814d03311636558807e85a3008c2c642c985a20b2429e4d11872601fc00b836e977303bc0748bb897c303a45f04267896a099a687c22d05010ace0a882b28bc701ec2f14abf897e2afa485c4bb12151826214860899eb12f467a49558a422552659c50311852c962948b25196631fc0074d0d884a0da2646c40308c12a5654a8c8d1a55278e4f18cdc9a1712bc25a89de979f2f3c5be80e517d934261528a549a0f11bc18c847c969b03bc0718b4c9a0b333c2b14d01853605b40a2474b854a1d2a67fc511092933f61ea83d9022933de1ba800e99eb11c40c7847e99d308d408a46218372188252cc1b903ad1ac635882c494af295c5ad8a591681339e687824499bf08b466f4ce5864e0e9a4aac5270a462552617c31907ae0faa606c1b70b692ec629c814497472e8c6178bb1039e30425d1cba30396074c5d64ba3974607346064cdf854a0a0264ac107192917e60dc827e8b6700ac2d94019803217e25e2c2f3003d2d4e1ba846f05e6120a5a2cb53178a2d140748bbe97b7029406a4b5396ba2d4c0778bda96bb038c0728b5c996f32dc40e4247848e003a54ecb1113d610cc508455b8ab608ea545ca9d140103f605380fd15160aca128c50904a1337615282c498870db41d04bd1987e150c6214b8197022f4266bc511196a140266ac02300a1334e25c81dc96eb06345634a4396ea2d945218c06999b06341774cc184ca32f605c8500996f22340dc88ca996b08cc65b458b8076))) (q (ReplayFast.packedGroup 6 0x2c3654e8b0d15f635aa124cbeb187a09246134ce799ce03fa669c06b19a530764c983bd136530263b983bd0eed097e55a825e96df1e443ce84390f712d9e61480ed17c5298e5b78a6316ce06a46084b6f983a2dbc60441ad804600840d64dcf93fa285c21c8a3e9b9b14a446942b394de0c9c25d8c2f060200e41598d4d00f92b3e2338ace9b9734841d047cd8f9a109c47f4dc994de0c9c6a681910565371e2a68c4e9b8b04445b643599a420d623b5c5230ed5370e25783b29b830c9c3b64db39b1208046c64d4f864e29a2485ca6f12162f1606680cb0c752b8e5348bc507451dae2598d488e6b1cd4571876b12f9352e4638d4e8b3b080c2ce432b8656329e2378db29737017c5cd4b0b87ae2c2a403c523100d20be2a38ca6887f054c21f48038976352a168c0f305a10bd60a682f480e7054c03943158a6e0c523efc527105d1cd63ef873502ca200a01fc01700f200fc1804501821a18d2239c20d09250f8e1f18500808701dc02143db82da34040588d26867332bc32c430388e60ce418783db060536fe29b853903ed2a4e0f4808087b32a4c6d140dd81ba33141ec83e88f5312ec3d44d6d86c21952197c0b1065d2b7625e8d5495530c6c25f8ca10de6328c1eb83d91ada0c024f8c31b074d21ee56e8aa88ecb0a5400d8013038621ea151c7650545279e4f3843113e124f6572893c9b7b100c6514935864e24d230cc0f90c3121164208425108936ee13886529b7303e40328d26991f323c2c58d008c4312cc3104db782da060223cc3191961067e2368d07033e11f21efc47907bd36ce18b8b1e9b6308246d94d9f807200f40a24a1b88da286c1788c6494e70c646d84935897629cc4c180cb1b3d12a60dc8285126a12a262cc54b18b12df65be8c369a7f34fc2484db5892e14dc2314313897a0c4a132cb1f14e613bc27e80af04c936ce10181f69a7f14441098b5b1a7d2df60da8b7c98cf11b4288847f12e214cc196831918ce335a0cfcc65033e36c6236832d19ad36be6d78d9f9a0e11f427d84f509de367a1efc3df0a0136be242847f1b5b0cb431d4dab80aa016424247a9864e1ea469b4311862232c26d4c0130101369e2c880811a4d249e104892696c708c415a818116c5369611882b516c72bb43748ad116c5368e29483d50a0101b60368ce699af311c66b4da186ea0c7c03c830081d32fac0748b7a97db2fb41f44d9f99360faa31ec3230c79074e25c81d28b3b144410282070b391c26177870911cd367625a8d0c9b37100c6414269956a09a267fc19f19fd36661508a6a95b32b645704d978a4219a24d8c9b1085226425fdc22501fd174603d8140850308bc155882d0ba2175c1404bd5925a10a449440ff8a9605b407f4b558cda19624c6cad104d118ae31584189243248419747e98f9210ac47647e58fca10b4215898c8fcb1fa421487e496932d245aa8bfb01da2f5244dc18d11352d565a48b549b2b081416e4d93822a349a6c6c29d1b1935be1158d6e9b2305845324d8f82ba0b1a533c15d0186299a33ec4bf0cf9363625f807b03f9362e0b68d269aef148c29089c299e30a5c084828c954f05843bb464d9aee26821eecaa70c9a07141ee4b5b96b6036a598c54b053633c2466c4bb1199072e5988ba301da072a53acc87080a29d2535c29714d50cce1d5833298b712f462d4d0d8a4a34326c4c29d00f612fc0ff4d87853a12f456a4d85829a059a5b7c1af16dd273e01f89ce84a7066c1294a7389760c9c539485b8642101c42d8514995713c42038caa90d321a445d433d868e0cf25cdc05d00c62e6a2afc4c50abd360e14a82888bc3100c1f642b3988e0faa0a8c151056609ec2f08ccf02010f761ee83db003d360625f8b329aff148429389569afb0fc406a4d7b8a421b7215ec2bd1879310e1878c429af3089c61a4d7793660fec3bf4d7597ca29126b9c4b50cb535c61ec80ce8b9f34dc27d890a858b173c1624bbd88da1d5a5a1cb4301da2ef259cc0eb167135be25783cc862733d41894d6d80f2033a6b5ca9d14492e960138ba493e712bc4f94a5989662962221c061088531f62018c7c9ad30eac2db4bb9811a2ee25edc0e717b5345e1f78d169a2704646894ac38a8e2b0a6b3c13b0ab13596097810e9a4b0174692449589da13d426384950a5231fc109800e8c5f1494317464f896e193a07ec15101f92d760738b5c8c8710a43214b1384662c4a5c1c2f11705358e28188b6993700f464d432f819e00fc3b640d5829e0352179c03b05e60e5419745a781d6169a6b0c4050a8e11726afc0cd01962a4a466c31d074122f60c084bf128922b61108b28913f2334456889f086622f26aec3610c710a061408d5b81f218d2465c21501fd0d761af859906b9231e2038ca28313067c0c4489f9196231c46580d9113d33a6117882c944702fc5114cbd84fa027a62fc46d1215231e28688c696431db45908638989f12fc3144c0b896e0da2459c4b711652f962628a4097bb12ec1b683170749074e035842d189e07720e5c1d303962e42424cbe50b8a17ac5ee8821109220d411082c3054e2142424c84910961524286851507ca25c25f2c81917ba2c1c4104bdd97ba143c424847f090214dc1f2851497bb13f427a84fb10921c94425426584c6083c1324bd997fe2f8c0748b6c979f101463d45cf8b9e093a19ac04b0669) (q (ReplayFast.packedGroup 6 0x502027cc59098e35d40278ce315351f562578a4087430e8451687d5104b28742178a008fab0e8405f866b193e102c1908a3687431d2c05f87b10536152c0b68d01027e2ad43ea8a1d1a5e19ac64f803b073e09dc3888a570742095c07f47d5940210e4522474b8faa277425a86e3129e23241168bc1101a149c3a547e7831a22ca3eac6e3129e29043ea887704d623223eac80d11921b8c4a7822d1482149c14c84bf095e1b943a5c3cd01861ec2372c42b084e28b46f68a1c8dc71ba452081b711921ec46e88d75095e1b8c40680c301121b945e084bb146d1b962818523100e139c1e646e3940229146a28439143916461528552838323242a58a4118c6253c11681410bb2322c63c4141845a06e4142827f01f20a84040c0ff02da0a6c09f8ce3028216442a586e3010228dc631819d129e0704100827b043d1b8e07f816d053605042a581e903de364c51b46b18a422bfa297c2e707021f54297806e8c7718f4570445382be10ac22945c1802a1702276c63b163d064e6cf8192892b220c4394245802e015c108c4f509da084424a804f09222a62108c203048a0844267804e898710e405d448f905a02ea224c82d0aaa17b43584447886602ea1c2c50d0a2d0df6236850d18ca084419d848e8673085c6c540bb81762672198c23104d3271c13440bb8176266a135c21b1b1502ee44b846d134609ac42184bd1a7233d423e818b0176268446c895b06622d7449543318a5629ca135c9a3017612dc44b85030a2235dc10d818d134223644ad8709125608c45ab898b1bee1f9c14b826b0fae1c74628426b8852321c4cc40bb8176130c37286e31aee23ac1358843096e086c44b8503031a2cac2e485c309d605ac2ae8c4903ba268c2848545081e13540ac83ad070a111c04989fa85fb13541be84a484d712f423680bb08fa268428682111435066e3a582ab104902ee17e895b133e225c4d0899b0a922374135850d08da123c28a88eb0922268c198822b033608242628b25049e0a84155892b05262d8405d833b0bea234c00b8cad170d093e2848339049d0bf64cf84af112e08844d189a10a1a266c23684910336112417e892b16ba362c0c58d391085112644b82bf0a0635dc475882f04561424153899918ba112416242fd933e268c26289a11336123c1988b250a1a08c417e4d8b831a05ee52c817b199905f60be849697bb27144b282a5126106460c8818f003d21ee136850f04e506b60d68050875f012c03183af19d90e9e29b83a68ec31d8443d89fe970301946c54b5d84421c22536c503031a29b256cc07b17ba0f546e48d4d15b12d462a5819c969724542628918968f140c5364b4588061bca548c74103721d8a2a7cb3b0a9e2a4259dc3a906f615fa006c5870bfe0fdc1da800d14f52ce60f98de88ec321ec3b047398436088439c41cf968a073c59c8b5d01e22d1a59cc1cf16722cea5a1c1eb044d154e10b8552949b2e045a180f301ce2d42524c17502890e861d08a49149a06d40d580e3169514662878518976305d45d84043819a010a660c4f1198107161da8c22831307140c44dff86422f1423e4dfd880e32726fdccf5003e06441954abd89f62af46234dbd8a5219f26dcc427085a285c6de89da9b5b12dc40e4bc387aa2f0a6d4c32713052f0e2948b03178508d66d68bc4846713fc119823517da0fa418880ce97072d3c5c14ca98b92170c0b58cfb03ba36e46874b0b81f622da49fcb4f16150dd649f837485c314dc29d82e090df32a44374d81945a10a44ee4b3f819a2cfa660c4fb09fe3302658cab50c691d965fe8cb1065203341f642bb85761d92021c3290085287e50f8a469ae328d421489e09a63131444f4d1f838a34c218fc079063e3602188c3111a3d14e66508d710de50e2e29c838a9b4f17142eb8a2296670c6c5994cc7998e0b72564c01d1591288e6958a231a1d04566d38da90229198e1e086628f9b1f3421584230f9537e6290836899570c9c68f418988ea062242dccab10b509961938264895312cc254419f910a067a6d0c0171b4118ae213862a98cf37bc6334c8f8a96323a490c921193d37de10d81d29beb01946804de58a96251415a8de50dd1249e3748aed0216249a6f9c21b03b937c625e84968eaf11b43ab8319157a14ac6f88df29b9b0a746e64269846209a41454bc589f62f141f54df3831229ca6d4cda907b5369e0b6829b1b4d097e1188293056a1ba4104825e9be314ac0e28cd6831308cc0c44d9388fe13d429e4b5396a6003a1edc16d07b6364a23ccabd08f137be1908970871b10b41c64aef885a2bba4c6c98d130d37b62a58d2e9bd7014c5274de583c603fa454c2211bc9154e0eb8553115107562a981d49bd3050c47d4a9380722a4a6f3c4b513a9379610d883c8ccf199c3ff84250fe5199e216842713a10ace33382b29bc712dc25a88549bc320442158a309bbf12bc51d4bd7901210ac5144bc1901a10b44ee4b5986c618ba59fc3230cd50e8659f8bc116b203945eb425f84be0a2a1acc359074137760b2815d1009284e50989729bb727044c98363135111ce10484729bb31ed426287b89baf1f5c3b74dd581c218d26e9c3cb074d37465228a2d0866280228cc5470a312a9e5538766987b14942938942943f28c42198a048ec31d8450c42d985b2349a4f3cc3d13ce287a61ec9e7145d) (ReplayFast.packedGroup 6 0xde40718bff011604c45f8813b1796029c08b8aeb01e630a467c815305aa306c1d88417012e001a039c07300360f24613407381c62ffc045813b1796006c6138457185203cc039408b8036309c0718bff197e2db40b8845718522d9c079808b179501ce65f8b6c8037006c0718bff02de006c03980e317fe2bac0898b6d0146336c03e8bcb0026039408040a395d6038c5ff80730036028c089854b03e62a140f78a428227179c0898cee8147038c5ff8171003701cc0718bff15d604ec5e580a316da03945f1801b02ea090c06f8cc107d5090e575824305aa324a00dc07301c62ffc09d8bcb01462db40798c29027a2bac22c853d00363084121c03b0b020e7c3888a42816f2cdc60c401b80e6038c5ff813117e204ec5e580a316da03cc6148459088a006c61284170a9d006e57580e317fe01cc09e853d01462db404c813b179604c45f880a7022e006c61183ab00960e5c0f38b391832290c2ab8205183d028e65f8072803701cc65f801a811700dc546401b80e6038c5ff801b1796359c66d84bf02762bac542401b96da03945f180db00360d045b680e517c6037c05b8aeb1982121c1674073811601cc5f1827b1842091c5b6408b84f6040c610407386ee2e9c04980af01be036c55a8bcb04862fc408f80731846012c05180bb02a6124412e8c1f0402022a248c20519490b3e2668c2a814701cc0718bff06ee037c1038493009e2acc167886e80e702bc5e58ba7156a2fc408f80db014609ec6108073068a0d1c2488c2880e709f40398c24892303cc5b6427f98522d9c079827e84f72e9c1c1802b075a17ec1c1809301c62ffc2b7861f0b660efc08b844502e1040606d8be281c704045b6827b17c6038c242cce3179509ee55a810116da09ec5e580f108fb30a421ec27718422fc45e5811900b60d541a68c27038a0274227847d065732fc5d3427b820205466718b6c820301340ad832a8117306413d805f011609ec02f810102a2336421e447d870615ac2d940b7816e036a123cb6701ca091a22dc3a918490e8e0578be287430f94610437789a6306a0e6c0450c3e186c2b282f500020142038c071039a083460c432b97b203bc13f431797e20c2655a8be284ff02bc5e5424787ca2f2a0e8c297046204245358c77054206dc2a9406d898a14b413f84a709f2137c03640d38a92164a036c6730cb1015e1068490801f13d455f84bd194e11f418e80570a520ddc036800e803b0074349829d0ba202c4195801d0d260a742e880b1194e064200ec0d303a2007400d8017062e2b8c2f1845705fe0f9a0e8c0d300f60a7425e8d4f08b6334412340d381a6329c0e88c9506ed07460c88db281a70e8c2f1831d0795020607c89e8809f28dc069894f0a56074414a8081189a013c2a6808103a2353455e8327112226f2040c3a114822774522852101022f046b984211892034c4a78a45009e26044e48911046207445008a8b0872196450e82a11b0618e40db8d6c83f70f545fe8bed0fa5074651b88c903f6020440681d1178221dc027898109760c9c3d8815d127217ac2e28ab7090907ee040880d0f62030c46441d1809e2604040880d10ee085c0e88d8f0f61074643b88c90a0617ac2e28c7909c6235209fc54d1809020652280d3129e18dc0408a1c81a72914464804f13020a940e8821501a60bbc3c78577191606dc07c84a913ba04fc0fd830881a707440278981027e034c184c21d10ed034e0e8818b042a362406941d1809e260415282c30a3e0742069c04f13020a9409f829d0a8a034c28f84f919ba056c51140d3809e2604152867317ca034a0e8c503009e2604152852705861c242f5818b0b8a175c69585b51a1e02fc0db80f90612103c0e888770cd227742588a408cd3363409f430983160c245378a368613277421283088a8b27740278981054a23242e18c8b19f6343c07c84a99192140c25a8d0d061318d450e413f809e260415288c9101a299c3d840d395161512040c4391401013e37188c90612203402789110a06020425480d3145a10ac3ea840f09d620cc05f8dc9146d034e254813f129e14ac069808089531b8c46483090a0627745e084b518e20c2440688c9009e12a448843098612020411280ff145a04fc4a781c305320a340848824861304fc15b894e827f020451b83a1097a0a64184880d0dca149c0278911148a1f5409f430991922914520804f12220aac2818081146e12f42938be5098e12bc184813f18b236045168ad908462872040c081101a21dc02789110cd2277403588c9028312dc0a04669838228da254c8530f610e8628188c883830c9c25d8daf003236a20a0cb2b031a17240b58df2827f14241558be50cd1020646483a110ee02040e08a3681032774027891104560e840b6829b10ee29043d884a90bb218b40a0894f027e02fc11e85c30b8e28040278911045620b4150808101f204243a5413f827e18dc50080f90e9720a450e44a9809e12a448846e38a422912254cc8b16550e8643b804f122229040c0894f148a35d40cdc5090335013e1d087d5009e1d2c43b8a2d0dc6253c4648d2b0b8633ec2e4843b045a149c1e68423143a29046ba84a88e97013c51687d507421b8c4a7874b119208b429383cd0846360450e8ad9146d013e1d08a370e962324520882f10ee12f4027482f8e961b8c4a78d2b192e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c17182f918460fbc04340d5811a2e9c1c98c29000e3444640836f0262308c1718bb717fd023606a808d17fd035600d80d514f20fb206ac029022e023e0b7865f02e102361b0808d00362f2c6148007011e0534090844d0052059c53c85ad184233ac68b80d4811b2db40468070828f006c1c981e480e330a4612801b17962db4011800700e2309c22583ad00a215842b485ff083a0efc1bc81471842345c0f28c22828f30a40388c2708962db41d6800700362f2c01180510ad210741df8379193e2532038cc2916da051c1e4801b1796008c0038aeb06f20e4c1c88ba700a207bc2b081170242047c2ef858717fe2fc45ed817317c60afc16a82c90bca306c60f827500e2056415785431855051e5b684451852006c5e58023000e01442b38415080100a600d8bcb028e006c5e58029000e05445b681bd177105460a88ac5035d079664f8c80835f309c0d78c2900362f2c01480071846031c2c2841f07de112c1fe41af835e2db4613809300362f2c0148065000e06f40d641af84ee0546613801b179600a40038c210b6615bc29f814f818e052600d8bcb028f0294053831682770d1413e411b871e038c2ea8bfe821f006c5e58bf1023e2db40468007184216fc1688c271852040622b83c881c7038c5b68355078d038e00d8bcb012a038c2b384130202045c090858d174d04061e48007088a3612071c09500362f2c011800700a103563948c228123006c5e580a7076a001c1f7843f081a31846108d170c021efa037c3f7061100c61a6805a804b167464940219a820d9459d401b874600945f880211852006c222800707e22e246be4025804a0084018876d1ac900c60108c2907e201bc61180251842006c222800717fe117c0188b6d004e159c20a83fc806300c40484027804e2e4a037c0211852006c2228007015e2f8c3d7800d0c4500960378c2706a22db4012839b174e012c61180071772159c20a80211852006c222800707de0ff2037c04b1846008461483ab0036111400383ef07fa188c2ff83368097012c1a18c2680970b3c2698207183500ae1ca8c2507520d1c5b68099009214d430d40218742006c6718b6d02022e9c010808d000e00ac613845717fe012c61283b105ce0e0406a8bf101c601bc30640e3984a00941b3840d021d035608d852e8097012c06a827c805703540258ce316da00ac1d480e28203006c0128ce316da2bac65c8559097e0404603813b184e2a040f681af183504ee00d80250ab232e402583bb08060f9465e4101803600942ac8cb9097e338c5b68aeb03e22a0461383ad0201012e6718b6d1846012c61383ab020300ac1d0404b8742006c22b8bff029a338c5b68095038a0354611804b000e009c02885650cee33b206ac403003500ae012801b088a001c0808d4106ca15fa012c025184200ac5d3813b17fe04d45f881470036045c222800719c62db4013809502ce16b404bc56500a100960158ba702762ffc09a8bf1028e045c00d809706860094054c35116d900962228007012a059c2d684130aca02a40128c068153162c47281e5183630640e28442812f00ac5d3813b17fe04d45f8814700be045c00d8445000e309c04e80971846012c1d585a4812f025c5628b6c812f00ac5d3813b17fe04d45f88147003611140038117184e02740b385b1083a16b42b2804d004a301c0248a93192501261bc839508b60efa015c04917fe338c5b6802b1842025c1f28c28812f045c0038bb90ace104c558404999c600ac6108117003604bc5f883a3000e053c0248457185235f42c48ccf1a52103420b8c61184901265b68c27029e008400381ef17720de41bf8561184a0124694840d129900ae015808d02a101be2b28ada805700ac614801b022e11140038ce316da16fc613845717fe05340b385ad0aca2ee2015c3a307e200ac08b800701aa18142b88d170b6601bc6118c2706f20e046128c81081a025c5f8814f0151025e08b812f17fe2e9404b83c681ab045c00d8445000e31cc20980d502922fc40978bfe83df2ee404685ba839b2db40038bb91926293c3078ba68227027400381cc80072db40038ceb0aca0144001857882030de41c18559174d028e55387328037001c08087770036309c051844b185104060518c290036309c003810102260c8422587a0822730a4613800718421db41ab8c81184a0dec22587848203028c0038ca10f5213c428d87aa8147006c61383e51842028c1bc8151000e009c6a0856308220c32071c27d1849028e1f28c210036309c00380a301c6308c172810119c62db40138a5f1a8104061f28c2107062e9c6b380370ab22ffc08b813517e204040298b6c8203051c04e80071a82159c209844f02cd038e20383e51842038c1bd8ae51849038e0038786816735041bd82e714bd028e00d8c27000e302204bc34b16d9006e00d83c88117001c3cf40739a8e0ffa00dc379000e0f2c18d8c21015e2f8c00d835506922db4611802714c200342fb401b800e328c3cf400780e62db413f80e317fe006c61384570796006c613834f18420d246118007174e01cc5b6808d00ba06d460d8205183e081c6158159066901ce00d8c27091601cc2424077819e02cc1f340738036309c1a88a7e800f006c61380e317fe022c09d807300ee001c5b6811118de1bca003c01b184e01cc1c98c25073a) (q (ReplayFast.packedGroup 6 0x2d3439b402f90ea0634462402d837201b40c3402b8542232a014c037016204d4067402796423582012cb7f035230e2011c5030aa1008615284c50a0e295200dc217054e295200bc227032a22a424a8273181d003600681b503622da2006cb790366304a003c53b0a6e365417040058a4237da001c0031842012c006400380362f2c0108b6d0046000c5ff8005184a001c57580b3184e06cc60380170ac62ee40e68ba7192604f42e98a9302c61eea00bc01b1796001c0108b6d000a309417380230366301c0018bff0822330c183837907022e9c57481170262005c3df4021801a2b14010801b07d90086018800d804e00840018bff001a0014612800701b62ad405c817117e20ab420b84030ee900860018bff001a0014612801b1796001c08b802116da008c01380db02922ad405c8bf1004a115c6138153082e02646824027801a006c57580df19820fa2012c2eb0115008606b800d98462f8c1fb8be3000a30946118d1500362f2c05280070c0a31cc53d4003804a00345d38003004201146e24021804a309c227809d000a30941d8814d00c6006c5e5800719da29c42d28ce119e6045c08c8bf1004e0084610801b17960bc40148be317b617d46144029804a00345d38021184200ec03e81c9016a2b442f2801f0fa609d414381790e8e3062013cc23000a3094174856519d60094613809d00362f2c003833300de33545b64021800600940068ba7184e113c0028c25000e00846e24003804a309c227809d000a30941d8801b1796000c610802d05ce0dec32440038006308c012800d174e309c227814d000a3094031801b17960d141a38c2916da0114024802b004d000e012800d174e309c227809d029a0014612800705d200bc610800318520fbc199860519d6104c30f802908a100be0028c2505d20094613844f013a0ec4003837b00420efc5b6861f00de33ac1994003804a00345d38c27089e02740a6800706a6000c2d6861f0052059a013c1170be500960a68005184a006c5e5800700e230840168025004e0d541a48b6d184602540288565075d009e00d8bcb00e230840168005184a001c0138bf1014e046420b8073018d009e0128071184205340028c2500362f2c0038aeb079611140438ba700fe025404d8b6d183600bc0fc8a8103da009a03fc00700362f2c0028c25029a01c461083cb088a021c5d38025152e01fa043c3810b5501fe00d8bcb00e230840168005184a0ec40a68063000e2db4022809719d9009e09c8cee804b30a40388c21000a309400d8bcb00fe2fc40468063076205340128b6d004e021c05d408d800a3094031807118420ec40a6802516da0b9c003834b176e308a043c00515d60fbc0708c2306760cfc17d872705622cba03fc0a70232105c5e480738b2e344a037c01b07de01bc23e407181520014612801b1796001c0228023012a014424485608093008c5c98d030331009e00d8bcb000a30940038be3014a04440138ba6808f106c2c24029822e01242f940278702160a012c045012a32ec0134017814e2fc2006c01b179604840144005802e2e9c0128bff00362f2c0908029001a30840168005000e038c1bc848b03de2db200bc0170726309c0128bff089e0eb40238c23013a0de4002827d077e0d340898b6c808f005c1c98c27001a30841d5802517fe02741bc801b1796001c038814d089e059c1df81190c3e2fc4675806f1ad1005e0128bff008e309c04e8007029a113c0388167022e01fc00b836f001a006c3354071801a308400280070b5a15946a08b6d00e22e3c6114071800e003461085ad0aca35045b68ceb004a2ffc002801b1ad201bc21e4047804a2ffc0718004804b00140238ba7004a0e4c0804025800e309c0388073184634840128be3001a30845b68d410aca309c5b68099008a021c60f8155011a0eb410080b6811b0ddc6134087984e084c1674025804a037a039c007001a30840388b6d1a82159404c804500e62f8c55a8bf100be054c1d58cec80e70524003800d184201c45b68d410ac2161c53d40718656011e00d8005001a2f2c0238bf1023e00a42458b6d184200b400381ef06f2043a023c00d1842006c5e58007156a2f8c052804700e6308c0e2807080e72dac0024047800a2ad45f1815700362f2c052804700ba00346108007184e00a4049811700e60eb4611827d069a32ec0e64073875601c653d83f70b1e181c2db400d800a006c5e5800700e22e9c09d8c2300e6309c0148093023e2fc413b8b6d035a158455a800d17c501ce002834f023501c6002801b1796001c1ca803b00fe045c0388b6d0046021c1a78073184d021e01d839500fe14c40028aeb05e6316c0438c2708aa0f12043c395007601fc00d8bcb00e22db40118117000e01ce04c80510ac6330c0a74071807631ac002c005011a0caa002c00517e202345d38c2906c201c46138393028e308c03981171a860242039c3ef000e0e6c61080731a2d001606a8c27011a2e9c614808f02a204c45ff8087000a30841ca8370800b02742258007029a059c2d6853f0b52006c5e58bc9000a002417a4151811a2e9c1b080d5184e01c400d8b150bcd023e0468ba706c2035461380711852112c1d68007022e179c1bc808f077e187c2a08400811f03546138117013a023c5ff407196da026403840d581aa006c64f4087889a) (ReplayFast.packedGroup 6 0x1bac56385d90bb6062c6458437087634ac30480bf0366195437c8a6f0e4506ce0c586f514de1c7a0d0c06300c201a438d81a10e2d06be35b81ad88661aaa0d1c42b08521a220c3c06300c21cc435a872b030e1b340d0c6eb033f1b242ed41878e56061c34b829b0e321cc40c08d450d761424084873100be018c02e8061098a066456086f7054201ec146820d17390666031805d00c2190c3288654830f1ad438c842b0a0605e6398852100c60184312872a82270c14031872102260c9c37b417389761a420b8c2250205058e1e58a68807f12fc01f415996162232081ca9f03fd039600f82371a75034e5808196807b103c1e684eb045a09040c68830802b377c685801d136900360d78103001a034c01e80150791034e2a485150a1a0d72006c0d30a921454286808b10b606642638a990019034e069829b0a9203940ac83e708f61d4a0acc549154503962a48aa50a922b2400a8a5d007a2c5c1f48a3d13ce18e4590893c81a7248401e854914ba279a01ec03d002a0f1c32f403d8a9200f4230400d967a080c006403d90b629d40b6816305ae32745018ce30b8215f40d08a50802b05cc00a810307d900560b98c9d0a92058c0c3801501be00f403981cf05a6034c52e8ac3033a0cfc0b840d382e6058c01e8073193a061c00a80df039e0b5c0ac8179168a034c072417382b200540bc816319c6173c64e818701be00f4039809101a62d2416b80e590fe03440d18bde81a7226c40c4015830e00f4039806907f6152464e81b31baa00540da88bd01a603940ac803d030e05cc219881e82e705640ca8187007a01cc1fd8173035a2d220b9c15902c600f403982d719b6298c10481ca81cb058c0ac803d00e6061c64e81cf02e60b3416b80e5149a086c0cf41b5924206ca00ac1b31242058c65f8187007a01cc03483fb02b2152414d88bd01a6338c0ca8a5d028a0b5c0298015038e2e8c40d41b3807a215a0acc03d02b236f442b41598a920edc28a403d8a9200f433181588353030c3de415982b200f464e854902c6061c06f81a900b605c41268399154906a632f803c82b30564641803c82f31ea40ca417184b608641f9824a807b06a40bc85c102e232ac01e85ce82e306a40bc8c9d198a06cc0cc857d02e206d448b867d1692063442441b58366006a0d4c549053606a404581b38a922a8c65041af8a922a920d6c433005d05ce0ca8bbf178e034441140d3853615240ce80d302e506a60ce84f71a6d068e10d8818833f205440b82ab103d066602c8c5707d9061e05d85490a2a143442d89f882f3152453b417380b6096a0b7c4b70045059e10d8cd282c7152428e415997060cea0aac87b190d054e202845c82a30d441f340e597ce03945bb414f8436274a0a6c4bf00f62ff4180414b80fe37020a4c0bf1b91051e2048547027b145443d851c80df0c9c159806f0b9d04ee3b1875f10b6006a09cc07f0815006e00d877c826302e424b40a38a062dc43ef840f042a062c27c8c0d03ed006e09c873b0276028c3a781310ece006c3c041318116028c3a7813b02721cec10d84af0efe15240988073031a362c595875b0b9218540b5855d09761354319877281471dfc28781390e7623643b380730a060ce43ad80a3190e1dda09dc4c50f0104e6045877f0ef602e46f8404989660122051c7670e7611140c0873301461dac400413189661dfc6bb88d900e6008c3a7409588da025208dc2ab117104663ae84050c6a04bc691885b078d027629083690aaa0274358401b8a12006a089c4b915dd043e23a8cfe820314440cf40fb84aa271a071c4b70c61035e15a86e9040203fa06ac0c308562c72063c529048a33da05cc37d195a12f468340b5852e1eda059c965043a213a054c4b7096a213c00e899281370a5c1444097811623d43a78d77012e026c05480b3016a1f2406180ad01722082056c00f015902e62818c0b016f063456540b5803a318c41080b511a102ce25d861511a202cc00e8821016b09ac47940b38fd210143d440a98e9e025c04d826d070a23c204dc5031aee15242a388df11da059453285eb01360ecc49a87e8813712bc47940978e9e140c6bb88e9096a025c2a4854711be23b40b284291159025e47484b50e9e140c6bb80970f92030c2168369191609040c5818d104212f424b88f0812f23a404b8821031a026c6438bcf080a320c43d409b896a23b421487df0302234204bc4bd1b56084462d408b8116026c477408b9372025c04587eb0ef226e431b892f050202ea045c9b71372045c05980a9011618d2059c097137102a622389ac814f33a405d40a58212349a04dc09b014900861108020814b26b422389b8813b08ac6bd81a31909026e4db80998a1e321a04bc4c3134d02562868a1b090101a645d8069117d024e155802c80d3216c44c406786c612c407d8a9512a234ac0a585c90b86172c21d8c9119f61104625860b025a13941e883d3037601a403384a507720042048c31b0782100c33183a719b6117a047cca71bf502364a4892d10b6251a045c75d080a0cba043c99112522104135889480ff101c3c884030f4610cc3dc407d895e1ed203bc3d505d619ac5818ad680e71d243a2885b0e8501c61108d3c80df00f403b406d97420fdc5c64051991226a2025c231131901260dc8590808b11bc241403b885a12e41b440318f0e))) (q (ReplayFast.packedGroup 6 0x1b402081c515aa313c268842d0df101d600480410d31011e0e28d2f189a068c26840278082002434c800900da009c38d875d017e07c2013c009004e180c2cf8cfb0dd6002435b402782261b7a005c42d1ae50026004804100c6018400580270d2a067c023402780be018c030842b004e180c2d1859f087633ec32a82830d95009e089805f00c21af436c84af03cd002e00480270015011e020811300be018434282830d0d009e03180610caa191c27c804100be011c14180270d09011e08981e0804f018c03086550c8e13e4250805f00ba0a0c353813b02ba05e2005c06d0e2e1014013400980da01040e2829500ea054c08280090d2a1bd438b842d09a22b52004c2950a4201b402081c500c6018432a86470c8a10ec250849b030e0004347854711a61a42000c4af00160024000805f00c60174216838d0dfa04b4095815d0616011c0644187852a01b402081c500be017434486f115aa19e40ae86af02f3030c09341058a42068c0bc84af0332041434441798d2a1bd430185fd0c11041603180610c06168c250843b0209054e03a81130db21b4408980410d0e10b4036806300ba018432a81990c8a1b5c24d85470c7e0eec0a9407587aa01040e2829500da12fc56a8ae705620db40bc85050c2201d411b83d882f30ac40368041038a0a5425f8ad502f21c5c21986fe82f30db40368041038a0a5425f8ad500c6018456082a10fa601d603c84bf1a960ca46e9406d8082044c031805d00c21b6c34b807502f210ac21687190dee1cc43808507038e1a8c3958ac105420a9415386cd0d76313c0fd89e9062a100c22c87d3067619fc55a807902ba01b20bcc1790a061ad20b9c4af0c5d01d6020869702261b6c02f805d0e1e109c03a812b02ba19fa03ac0410d2e109c02f80630b3e32440d0404180ea16e42108041037501d602080750d46044c0b986da80eb010402f805d00c2065c0c381090e621cac03a8b97041a13145ce4075832e061c03a83dc830f01040c3870e835b100c188419780821b3402081bd035d061e020870108721cc20b1c05d00c2058a020c113039a01020b1c4b713d902162878330808301040c081630082017c0308187010a0a0c15285d70bd60b0c66e82170d42059433a408580be018404286a4830f0104046869d00ba018409d86a702ca085c0c681d51271058e020869f0d7a017c0308b750d51041625584d9081d02165ba86b68083061c082805d00c601845d5804104162eca020c063020a01740c38163176a06b4020808482c7061c082805d00c601841068baa820b01040d68187020a06fc6924105808206b4106820b037e01040d6818700be01745ce8b99010b150c0f7871b085e1c4a020c18700be0174030804103862e5a020c1b3117a061c08b8085001201740308041050e2ea40ba8a8f0a262e7c5c885a71759010668f8105030e06b40d981e5003a173468c8d8d0082065c6d0816283cb018c02e806103862eaa0d9c1ad030e018c02e806103662eac5cd8287176601740318061175608345da854303c906ce1b981ad8c6e061c14e81ed003a292405f81f30d8e06cc0d6806883e71b3c0f8c1b30d6d07be3698703054a1b0a0f6c6350c7214a40f781ec83c31af437586a8830f061c0f081e583e61c6a0f0c18700f607fc0f884310ddd061e0c381e5042201d403d805f00c20f740fc81e104262fcc1058bf684270ef437c84330dd9078603d81e1077a1be415286c083c3017c0308bf303c208345fa84cf17f1084668d82c083f3017c03086d10d7a10a425a81e797de1aa20f2c07507ba1c6c36b805f00c6018404682830bb610ec32a8716830f017c0318061030e04240f286d70e2e1c6c046865510160a0a0f2c10900f6079c0f2418783f2061a0ffc70508721bea0fcc07b03ca07c40f9c713085e1c0a0f8c199155907be0f2810903cd07b602f806300c21b5c38b871b0caa191c21d84f90ce20a0c4e4808d0d720424287823106e9079e02f806300ba0184321861319f6079c36586d905061cb20f3c06300ba190c309842119f612d402f8061033212ac55d86ce83cb017c03180610da21be437a86550862191c37784f902120a0c36041cd880a151c52e861082e7017403080e2822705cc08981cb880a00320e2cccb0931044e0e58697038a1a8c39581730e4212bc0e6805f00c6017403080890d6a1b3414285db02d610dc21d811303b62b3c25541c5839a072c34b817300be018c14c8ded0e1e109c0e2849d0343068420c41c58e56018c03086450389073e2958922839b072c34b81730a9614cc29d84d1085a1bdc0ce872083971cac39081cb02e6152c02f806300c2373400e80150e1e1bdc212862e83971a8c0e3c72b0d6a12cc02e8061031a071c2dc81da838f018c0308421038b195439841bd8bb610ec0ddc0610e62018c32a872a835f1bac35a41a1879e1c020b9c173034206bc3988173034206bc218870e835f06bc21784310e0506d6203800c8367195c37541af801a101c37341a182e6061e37d870508721c6a0b9c187034205cc33d41a18342192c149854900c601840b980690e361ae46588d2f0df603440d7868f10a61c5c36485c8835f017c02e806102122aac5e981e7171505ce0d082930a9234bc00684d1085610a420386e10b9a05ca0d0c00d0342101c35f41a1834206bc02f806300c2) (q (ReplayFast.packedGroup 6 0xc20b1c931011605fc0be884f02c623d43ab804e82ff058c0be884f11ea08c4295818f157a1c944de417d8a0600ec4b28d7703920874045812703a607044c94163807625944e28acd006100ee01d893102c6213c450826b138100ee01d87ed0a560a4c0be842b085a26cc4c98b51011505f60b1884f096e22846bb86fd02d605f401188f482fb058c42788a10dd206dc3f34163936e058c4d98b5f0a52014201dc03b0227058c4d9403b914200ec498854b13822714135884f136e373400789a91326376c1ed8113084a0a842af4113801e152c6e68c5b01fe2a4c08941798a120aac6d38b548077228406b88f5045600ec15089c50a12006c4e086590cde1554247403b8076194a054c0a9011505ce20583c3183a193462041678a4a34720abcb4f185d04e60ab813882c702ec21989c4812f025c43f415582aa2f3a0afc9f9009e216c05d40bd88da08c429585111a7e11b457e82310a56144412b8291138e02f429d817d0711054e25b818d0fbd011618c804482971444493405980b22bca09dc18f0311003e0078b5e80b308c415a829304d1015602a80590905019e25d8ce48003000403340118002004209cc00104f104ae4ef8855037224da093c18d1141048e10d8221107d04861618964823f2a846d8407d845608742d78b0900f9044e25e800f16a5041618e8b1f09de146a071c18d02cd0326064815f02ba25ca064c76902c21e5204dca11166a25e203ec759188901d610d8221106d01ce51289ab10b6286202fc4b702c2017a037c40700b501b628485748067152c646403196de357400587a300621e1c3da852300e6140c5b78267060a04e43b640318f56002c3da8073006200743a0818100d900c6037807f0035002e5b7852900161dbc2a580310532234c3d540319ab601d401980310f0e1cdc21680730a061ed42588523081e128409680bf07aa354c00d407580161dbc2a587ab16de37341ea82eb00e61d043da80f9021204ec54882850bb605ac3f3403b81ae09c2019c033009e317c3d540338f56062c005876f00fa02fc01985c90b86322c0b58cfb00ea1d8c295829301922d443a0803b1bea038a01dc7870e821ed429180730a0600ea03ac7b5095e002c3b7854b00e6140c03a8299029212f4697809a80eb01cc11682750f6a002c3b787411522296414285f903b60854150811f01fe1cda019c18b00e601d403981050316002c3b7852b05262d44089847b08ee08ec57882290eaa0ad4374825f138e08040bf80ff00662a24018874c8227002c044876e820b062c005876f00e612f417781cf0ec501f60c580731596002c3b7807d053212f4082800f16a10416039800b0ede152c69787b5095e140c04dcaf501350326005876f097a073a03ec62d03161ed4005876f0e8201f43b1852b05262d443c380c918b205b407180651a6a03e4084879d10521e42071c00b0ede19bc2de87b5095e076c0ee81b7042a1ba407f87550f720a8445840c98f0e01cc3da84af0a061cdc216809b9bf21ee203ec7410b7a1ed40c5821b14b101d6177813a80171eac00584bd009e22143bf400b8f6a01cc3a0800b00db09ac09d400b8e8208743da84af00161e742928073057e140c03e878700da026c2078dd7168e314428f84a309d60a840db893903ba08ec09080748137002c3ce8427126a1cda03ec74100e6063403982bf0a06002c3ce8525084a375c15087b5095e103c2518d9d1916087411d8c4503a606dc03ac73700bb08a404d400b8f721eac110800b00ba1d8c3c885070f6a3764519875500c3366452a400b80ba1d8c15f80610016371c02e876300c2002c25e82951a5e0f5419382b3064a00a431a400b80ba1d8c03082950e6e01f42908073057e140c3c3800b085a1ed4624840f1392147c3aa804f0a2209cc69982a10d65018639b852100e6140c3a0821d00c21e1c031c18d03a501860a5801a80bf3524400403b80761cda02ec073054a08b446b874116ba062c02787ab177a0c8400d4047914a1f1c035881c8083148c6e14009957a1c92000c0090226018c03080010b72108436f86550db10006089800900021a7c02e8061096e086c0ec40098002010434d80410012000402f805d0cea05740618047024d0106004805d00c20874071816b0bde0b1c0ae806d008201ca036c18d00e50106281821d00ba0184071816b0bde0b1c2de8c8b0fc60904271812302c5009e64c88e68013010434c81130d0e0004341806300ba018407185b908420322000c00100821a6408986df00121c4c02f806300ba1c0c1e7862b02ba1a02000c027001207fc03a800900be018c0308105000201b4213817280db00243834001801201d40368547157204ac32281050936191c27c84a1087601040e2811300be01840a986d50506000436286ef052a06720a9c00900ea2ae40958645093a0414210805f00c6109c20c84db095e196a095c00900c6018432a81058e1610e437f40c98caa1a5203ac00900821a3421c868a804f0104013869900820024218868c804f044c004805f00c6017401387130dbe058431583cf0e05009e21580091572009c30184a108621ab4281840f095e1c2a013c009022610c436a400980ea002403681130dbe009c2a3871b0c060584023c4410be22992013c009004e1b3c14a80410192011c38d40c9804e0024367829500ea) (ReplayFast.packedGroup 6 0x16546ac893905420204432401180e6010404b804101220044020804b00e610cc3fa404b80e6058402584ad095e2504219822d054a299c2ad818b13ca125c3cc404b8a0614846a485eb1b2101060348087002202344b987f900e60a94533879480230044020804b141601a403a8af11656062c42e8df1141901d604389730b8a17ac5098d32809701cc025804110ae01d404bc087134901d611585030a1214842158161054e2b3457c805f086623e402882c50ab603042f685ef0bd212b421a818b0aaa31241288aaf0996132409c81a50142019403a8295038607f203ac85f092e2182020c04b0022021c44088e30f9a23fc2818d910bd60104481404b8022021c3ed82210f961ff45198072802300443ff808b0ff500460398087012e215c00889790fba20dc02582a112ee140c04384af098a365c283896a80230044505809700222174118852b141a002609d80088023215c281809700e6148404382310856058403a80a305420aa44c38d8301f206dc025870d144212bc26288071aae026c234846b018a030411184350021012e118898715a20a54287804b01f6098a051c52105ee12bc0ef407582c210ac03a82c70bd601044314075810e01d204bc073012e027645b808b1169025e29080870a06027404b842b0116282a04bc0870a42140c04b809d92f2017c5084097896e140c1d985eb010e032449c89750117216c00d4087811623640434091914e10cc039408b9ad602444a18c3d01161ffc45b8d630062030c69584eb02fa27440078a16812301cc045852b142e2d7c54e408b80e6022c048866700e2006a048c865096e358c6fc8c8b116e021c666804f1b4a250a045c865096e22dc6b18087161e37e46458ccd009e2d8c4a1408780fa285c03e88b7120a1ffc04388650282013c0358b5713a1021e039807d010e274425a8667097a22dc482822b1ac637e4645823b0316125c0274087829201cc290807d001e2c3c48288b71ade288203ec1b5003501c60488b4480772f142378471065a02d2010c4bf00f60db418783a4803700ec03881cb0076021c4b08021011600ec0388547080a01f428780bb11e208ac153801a80fb00ec6438070804326fc010807d0075022e01d8087113901c601d8071010f008403ec131011501c64df8447135d017648e80c6809308746844021804212ec0454021814e008402e80490a6e00ec26080a911390176024889f009221fc02e888f0a7614dc299808b11a6206410e8a3311450086024805d111e222444f88a3004202ea024c05d0092259c045805d0092258c29d85370a66234c41a803b00e2025c0a78d8b123602a44b040718a7614cc045805d0092258c29b88d3106a140c2568d770456024c48d8023011612ec02e804912b21094216895d0c6e1f62024c53b007614cc04584bb0a6e234c0388087085210b402488470f7a046442240498a7600ec299808b00e2021c214807d097614dc469805d031a0554024408780fa14ec29b85330116234c01d84bb1322210410e8a33010e025a038c07d0a7600ec299808b00ba14dc46984bb0a0612b46bb840f00a2147c04b814f00e22994699815b0542028c04e8087931e021c054c0bd0709028e01d850f0a7614dc29988d310561acc05e884a813b140c256853b1aee0da4645836b02d6063463c87e701c607745a38229036e019405f8289028a1f4203ec53b0a66022c29b88d310a2063404e853b0a66022c29b88d310a2087425d89951386140c6bb817b03a62bc449987ef191601f46ce810900e5027629d8533011614dc4698851043a12ec4ca89c30a0612b46bb8097031a028c6fb82310fde02740e884e900e6109462982ed168e03f43eb409d842e14ec25688d704760a842e48af70511012642389b112be1f94024818117a9025606889c9195e094200dc44900350176053805d0152027404588f3109a08ac59589bb0b86171c00d803b017602e4068850b04a6025204ec89f00bb017413a809d098a028c053c4bd0115027600d805d04ea02a429d85370a66022c04b88d30146046c155866f0aaa029a02ec0a90076003429d85370a6612b404588d3097601742028d770302049a02ec08b097614ec29b853311a600ec00d80a9001a12b46bb809d02c6131404b80b300ba25ec01181a880bb00ec00683f91032017403487c50436135424f845282c7022c01d800d0976027429d85370a66234c25688a310a21fbc0c68d7701862d1a093c8d1111220ac5ea8022824301ac0a040b3839600ea054c8d90075028e4e188a3126609ac428409d807610143f2405d90ce01a201dc8a10076022a028c503013900ee0b187ed015200ec4b28d7700ba0a7425e80b300a224c45ee80a280a301440b186370fd902ce0bf899302c61fb421289a90c6e271405d803b12ca24c401089c080bb05fc4c981630fda02a401d89650a0635dc427805d02b624e42f585c5076610944d486371262049c177405d824202fc01d80b3109e06340b187ed015200ec4b285031aee061c20787df0fae31442758931054206dc02e823a830f05fc4c981630fda00ec4b284251352294c49887091389048601d80b3109e05fc4c981630fda02a46bb88c1168e090421285c90b8a26a40b585eb03ae04845ee81b7054233c20bfc9b702c624d43f6417d896a2e120b1c1630076259413a8bdd14ce)))) (q (q (ReplayFast.packedGroup 6 0x2a031c0811022007c4ef887900ca261410e8997113e140c0314081803600dc5238065130a21e410e804f1bde227c502818b08721c24005863712a5003e685800f1bbd019656f803700ca12f403282991bda287a032c037012e26d4049816d0102254c44f822d10f20194150818d043632a463c4065812e26d4049816d0102254c44f822d10f203fc10a818d18f217240b581dd00ca349c00d8cfd0c4d025e04b8a31084610a400589df00f70f5403d4097913e21e4040815312a5024e408808112a6227c1168503132e00c4061823d09d605f44ef82b3064e17042b689828103024c51882930a5621e44cb889f0a06063401b8b5113be37dc4088db7010224540b78141084a0194052800a812b318c01b409381262bb407c84450302204443c8031113e030c06a80b70b41024e44f8915088a06046f08879132e05ba048cd31119d023e64a800a81170f5400540878436088441c407b9a6e00342054079898a0d8c62584e5094901de14b81430b3501ce335800a80e30ac4005405d8c6a002a022c05d07bd010e2a58043097a2d7c6e68089008a0f6c088807103d2339a038c04316be13d469c404595ba010e6418403039626da01bc037008a230c021894b101200c40618d2b1916377c01c8503147e37e46dc89b6808b01144bf4043947e27f46e78043086628a201bc0371b9d018607c8620808700dc4bf88c30086377c1498ded0a9628fc2908061101201cc07c8071003e276a038c42d163625ec0968129121e01ac0ad82b50dd201c4439407380c200dc4bf82931bda24844fe83f9147e00c4461804310120f546ef852115da0ab44878dd512f6034421680f713b6049408e8397171501c60f18a4a806f00dc51f40438086018651f8045006e25fa022c071057e0114030407180e20116022803880e301c40c0894a80e321cc461826b147501864bf829b118621cc01880610a9605b4487822b04e22cac16e85c30542171c41689fc80cf356c00540458a9601143148a3b147e131415f80611b76243c461822b0542093c03382711661019e16581eb040e069c60b406192fe01844bf8873118628ec040826b129501866f28045929628fc51d829b02da230c0bc890f05722fea01fc4c50a420b0c52a8b710bd617bc26f86410aba0bf201bc03f057e005c01b82a1054e01144874037806e34ca022c231044201144048295051206dc51d804f0a2201842f58d8f0f55018632089f308ce368a022c9fd1476141c51984c500c2243a01fc2bf0ee200dc01f40439012030c3d5403f857e1dc46994037947617a462486590a0e27f2013c02719bd007e006801a801308c42958008803325b4045896e801b007c203800d003209b400f8407123e13c428d401f803e2c3401b85370cc500de5a28b33006e100c29c8c7d161a007e00f8ad31946100c01cca2913fa10cc51f401f863628dc5dd893500ed006600f8039003200fc4638016807f00e401f885b04e6099201fc04507821d8201cc045078237f401c8ca3161900e66fe804507822c34022848b003e00640ca8dfd07820c6c294866b07aa00fc58980390606010a01fcdfd003228da01cc14b00cd006618d8bbb00322c0c01c88028033007c18d801909d9007e18d80450782007c01f848b080e0d241398169027e09cc1328a37021e167403880790726311c1588b0c80e309cc1328473010e07d201fc31b0de6328c0a6803e803f0c6c25f82990042007c1f384f7189a01c403d8765020633f416c4071803e2aa201fc03f0a7100860e186e8803f01146fe83c100e22c3403d8299097e0c6c3358021167e032c0b8801e80e30114038831b1bfa0f04043807307c22c3414c84bf07820ac468d888a80e70c6c02283c11bfa01ca043c57d00e719ac5864071808a0f046fe8dc9011e02c431a8b0c808b0c6c02284bf13e232fc038835900e60d6a038c071008a12fc4f8831b013e32fc0484071808a12fc4f88079063629a4294866b07aa310c589801f05761402022c31b010e14a433583d5118e01c40228ad306062c4c00b814b0c76019e4aa866b196621c405f88c317ae00f2022c0930636021c1ea866b012a12ec0228067119a00a45414095810e231c51b409383820652048cc7f06b5021e04380711619021e6a88ce3080e0c6c1af4075915e030c3fb407386360d246e540438086357c66b40118a1e145a005c01b0022216c0058011036a25d2005c00b0139017618c832d1969012e11780928017021c00d801100ea012c039800b142a240404a89e4801701cc3cd800b0e7a024430e87508017002c0e4805d0f0600743cb405d8e7a002c1bc879b0f1201cc15f8011098a10cc3ca8797028e01746c34091810e0264008408780ea283c50540758036216c00840418c7a06b2008ca17002212f402788850035004643280110082250a008c865001601cc51084c500ea00440408979043a295428389ea802301d40398a21120a142432c866d0b8a004443240758016060415080751b76020606b818080eb0a8458c800b052e08c41448209009e144413982608083288413588b680232cac45b400b80820044005808b0f2d012e28780d88083010404381550021010600d80110082012c18f84030a71012e020801b00e20042020c8b700e6021c4bc87ff018605744f18943159a24146b185210cce27440be84b50a3e) (q (ReplayFast.packedGroup 6 0x8c02788e1006d011e1e68d71008a131402380f6804700e400f8022808f019c0364045811a10a449b402384e205ca004c0db0112011449f8023008a0034246800900ba03040c889b6808b342c4cb8063004602a414980390a06022403d865b08420ecc336840f09d60284063805d018200240c5823f006e02fc6178190803b01ec07d801d018e0364038806b0185008e00f8de3011200e40118503012d008e03d8023008a011c46789190242204a023c045012601ec290840f0946038c0594023804614844f0404590b221b4219887c8073013c2888059008e00e425e80750976018c0808533095a013c0518d7f0a22140c01e8083017e10c40698073008a319a080c0170852028e034808d04d621b2023c037009e22142368055008e013c4428c1d078609640804047808e003420580a31a6d03ee4f089cd0866275a07bc90d086623f2047c08f13c1008e01188a481cb0f5c1f340db818e01c206cc86d08662162059c0b30f85020e43e815312ad008e42a802311ed00ae01585f880f308c42628521081e193c28f8079077624e40c5815b1b6a013a016c06304d600b200ac089002a35fc04140d198ce26da059c07b00461f3a051c0c7011500260048295044a0adc0e186e903ee09c416d401d900a10cc3fb4009806e018c257801d0012013a00ec01d015201ec05189970166036401840a38152007403d85030a420da4645865b08420ecc33680a3052a018c050883b006102ce4bd8918814701ec40987cf00a21f82050c4e70452138411580a11231020e281865d081e20c404689250a3e241a03bc0b300d100ee457801910b208745b8401790aa22941358936802701dc009818b08fe13f401d4013802e12dc295801318b20222009c0650106004c2128102810724d403b401380ca149400b82970026233c4c485030dba103c48c823100f1004e03280130a06012203cc21d0a3e128c0514013928a15340328525002e0a5c20784a3002602fc5a388930fae311415087150105004e4a280650a4a196c2108c9100ee007414b801311f603e403180790205004e009832d046a0fb424184591b3d01de03b80888107221c153889280ef020c03b801d0981028e5938c44810714ac62c808280ef14dc04a4017803a01dc42a80d1002e2d5c0274077803a034441e84b5044e028c413881d04de01dc05e842500a221f203bc29700ee2f84104820f0519028e118801d01a220f4110881d10fa018c01fc4b5052e00fc150828b051203e405e81b701450346044801d10fa0014062c43910b1022600e81808107007400b405389fe002a00ec03701060314031801d002a0a5c0278089098a018c2918083003a0a5c00a80c5009e022402984250152140c1fa849d01a203e462583cf1411034600a8083003a018c14b80c5009e022402984250a4602a4281840f0a3e2624532815b1a660a846868c8b13d22d945838b4a811302a425e8089084a0d8c28185231a1a0fd432d8c8b093a10842528c5509ca139c0db8c4b047603e40c5873f051902264b489e1011228cc00488f6814b08d455e80a4818b020c02180c6811f0ef451a4089844225a2041c0bd052e020c047800b09f60bfc25e80e50322273c2414083817a0312003c0050062152c2318461091609c4663829b000e17944ec800a800f295c086805c800b001c0028089095a00cc5768997017a01ec3e18a6d0f8d001e0028997000e01ec3e187c702de1f3a002c0890526001412f8aed01f60304041801b0526097c07d82b50982036c53e862681072bb4060829301762d442b98a36800b0a4c05d800516a2011e00689b6800b045c0028047000a221c0028117006209c402e80e1115e03440418b94800b00cc002811700f603dc08b807b0062186402e40058a0623dc4138919031a0012083c10701ef378c2818833191603dc035897b0a4221f2083c82700d623da081c9e101ff10e44e640f79bf22782061c3610c7d02e625b887c80eb00b440e4007853605b42a582710ca6332400340338066006a003c0070a79014e26289e08067072c05f80530066178420180b9015200c403a80c301ee204a029c0bf1aa613ec27b84f103961784201832316b600c40298b2c806700cc00680bf1aa613dc330854b05a6130429e40fd898a018a07bcd530872022a06cc8cf0186204a06bc3210035035601b832706420f1a069c08b07d103260e58154818f2c4457d8a34812302a440e802d001a022425d89b6805b02440164071811601c2005c2eb00150316160800a8183042c00540bd8212002a05dc529001502e60218c8e816f0a542bd40a98152230a05ac43300d102a646780810125012621c88ae805b018c44688cf0336221c0278063111a00dc28888cf0092224c04b802d1786319a016c063111a00dc10d8cb71b5a149c00580b50152139c01682a1016e01ec3e3865b02b2185a05bc54b053603fc10083db197e087c0ce81148153201c21280a8816b223426c84dd13e6203c32380f902b2128c3e38b8103b1012602482a509ae138401640b3877a2292054c01f1149029e281803c814b11e41f340a3884a2d62050c9f30e3a196203dc01f0cce0f5403d8037013f189c00d407b806e2c3c03d8b04813b060c069409b845a08ac46d4099820e002a04bc8cf012701a421988ae80c7287c01b806301032b7400d40658c6e) (ReplayFast.packedGroup 6 0x1460a81b1034e30d41018002800b000400d8005080e31b2002c001003600b4000801b156600140708aa1000606ac61a82050492004a002c029005e001400580b70055002e008801b09fa009c18987a6800b000400d8a03000a014c000850d0036280c0028011004e00ac147800b09f6082402b402f805608e400880b7004d00ae000801b005600b62878001080e146a015c01700220b7c15e40298022009a002c0050023006c000802916f6004460080f5005900460008017005e00a45bd8ab5015e2f340798c41081205dc000801700522dec5e680f318821024015838b002100be000802916f62fac076802d880e3102014c029180200b462080eb01e22fac0578bcc805b01bc0004029800200b402d802f081200a2017c0170002338c65f817717620042016c001002e338c055805b179a2fac0738c41081205d2015c017005a30040158174805b013407780e9198a2f32015c001080a00a60008c410a3200a45e68cc517d603b46718b7a805303cc0738b7b01562faa013c0170e7235e2010c08b003a2fb406980cf0162017200ac001002a000400b813d019600a4010829d019a009c188801a804f000400b8537004e1434287887b023e03746f58a3d02ea296c3d940278a6e022c05d809d004d00a667a80a4804f06140fe80290015008e00b8195005e048c1138c1080430324000401d802a000200bc07d00010056203801a801300041368009052e0212004c18d031609b4118852b0442140c00a80091be21cd45138a650a4612bc28f840f003e1fc2004c1770316089c43487c100122dca00ac001031a09b4042829510d5001600287930f49001621c80048027057c48484331225003e1f9815e80130004286846d07c625c2002c4310f1500060028113006e0004470804e800b00dc040800180020014004801f12d100260028001107a00243f0800f084a01940168924801f018c0028001107a00243f080191312224c21c806500ba018449240098002262429084b9112610b437e816b01c5001601b8009000a022c04f4009801e01ec0048005011600dc6f1801300ee2d040478c1d0a061484190840f07ce147c03f8ddd1271004e04b8009132e378c007807b0a060dac21b801d001e21f451a805f1025003e0028013006e00040108099046a003c29d81370266120c1908031156a00ac011400f800a008407c800900ca01d46f18001002e009c05f8031001e0052013c073006e2c8c03840178042001405d80170a7a009c22c812f01a5009e002808b001200dc0108099046a189c00b80130056120c0138c688057015401b4027802600dc0028021013208d424183e5156a00c4000827314b5005e002808b0042019429b801707ce034c2ee80d508c9005e0108005001200dc00b812f00e230bc1b84017800a0024000802100ca01d428180631afe378c0138145017e0f9401588a9044e005c01e8c31070e2eba015c00104e5009e55a8031001200046968135004709cc52b4021800a0172009ccad0025003e0078044802700dc002801301ae01ca009c00501162c040c58009006e378c05d8001017e032c0098c9b08f62d0c43d88a9150e265c0058c31185a02f409a812b196e2ebc1c38b46802700dc6ff801a801300dc49a8005001200dc25d83270116055c00983a5150603046d74013806e001404580130cc9002605d8037064e022c3328001053e06740048325002700a402e400980021532002c9b5000a140c0114005800a009c0244005803e0084004852513c21094207851f1272056c015801310260014018402b8a6e031c6468038804f007c0108009004e149407e803700a2193c21c89cd11fa006c1de806313ea01e429d8d548047008c457402180562162004c0090042255c03d8425006e21f446789e11216062c17785c902d6087452c80628043002404188ce80130024010852500020a9421c803a8013031403d8425006e002449a8936801300240244027884a03fa010c4391275003e32e8951054a35c2004c22d054a235a003c0270872019a002c15d140d000600080bb0012011c004800700020012003c00f00ea018c0078001011602ec0048033009e008403d829b02da001c589804103260342010c4af0a0635fc01e400f800202ec02380088003003c21c804b00120084021807b00c602a42a580330e5e204c4ab8001006e02b44f0404b80120084295804796be00da010c00f004200ae21c887c804300242a5804b0042025402340218096013c010806300ea00ac0c58c5f092900ae004816d001e152c01982410b8633ec015843912ad00ae116802b02f50086010802d126d012e0108525001200cc027807b0096144402c806b1bc6029c452404b809601ae0358091001101ae035800f087202e2035c07b0a4a00240198a6c809701ec0108009006622943f988f7020e0502023c0090a96366c0b68039878e118a010c00f0042008e21c88ce8043002401984b9084a1494536400f801e21645048009009e00842888059005a24ea010c859096e22bc28188fd0456008449d804b00c5008645785250a9600cc1e6807b084a02544e6400f915e140c292800900660a64021800f00c601ec3fb865d02ce1bf449d83cd0cda10ec01080a08013031c00480390116008c006806b1bc6018c03a8047017e0fac1908036808f026c6bf804680d7))) (q (ReplayFast.packedGroup 4 0xdc006800300360fec034802f1bce28ac281823304421484003808d001e2ca45b880f1054200045a34003806e00340018a2b004610bc06980150041000e01b8003006e02d429080370a0610cc6f389d50442001c0468231001e2ca40048012801f27543f88009807e289a000c009000100360138000800b00640004003886600ba000c01d0082000400683ef0036000c0238004801b00f40af4003800600aa002c00d0009000e01680df006a00ec00182051925000e001803d098d000e01e8017006a00ec001803d001e00a40228543004900a601e80430402360c2798028808f00f42cc80468087010c007cbe91876003c61f4035805213c40a8803d008e0cf401a801a808f31d4014403b807a00b41018209154200ea022c03d0036004451c402d806600a2002c00509a630ca000c03d008a006c263820517a228bc0168a3918060004227800587920012022cb7d008e082461b8045147a00ee6df803a808f30dc0d58002802f0d042cc80e48013005c0044045802e021a000c1050001010e00b82a2808331ec000403d98da000201dc51d000100e628a8000806f151c00040338a1e0002018c407000100be00b897c805b005c0ba402b802e089a014c51b0001009e28980008033005c1364013802e1cd2008c85b0001002e00b8018800b) (q (ReplayFast.packedGroup 1 0xcc00d803100710006002801f000600dc000800b0f1a272c4ff88ab13de27dc21485210a06059445640038022006a000c03700021eb421987a08003) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22026 : (runProg 6 (evenMask 217) (s22026,get4 s22026 0) p22026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h76 h84 h87 h90 h106 h107 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s22026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5035 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5809 u51 51) u60 60) u107 107),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z7448 u28 28),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,Z3644⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5319 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1470 u30 30),Z6080,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4047 u76 76) u127 127)⟩,⟨⟨Z623,(R Z5482 u50 50),Z623,Z623⟩,⟨(R u65 Z1704 65),Z6472,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4615 u60 60) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5645 u51 51) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6852,Z1931,Z1931⟩,Z3413,(R (R (R Z4848 u36 36) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5210 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5833 u60 60) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2347 u111 111),(R Z7589 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3696⟩,⟨⟨Z360,(R (R (R Z5361 u36 36) u60 60) u90 90),Z360,Z360⟩,⟨Z1553,Z6180,Z1553,Z1553⟩,Z2735,Z4227⟩,⟨⟨Z663,(R Z5516 u51 51),Z663,Z663⟩,⟨(R u106 Z1752 106),Z6600,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4687 u50 50) u60 60)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5678 u36 36) u60 60) u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1971 u110 110),Z6939,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3454,(R (R Z4883 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5247 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5864 u51 51) u60 60) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2425 47),(R Z7759 u28 28),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3803⟩,⟨⟨Z446,(R (R Z5402 u90 90) u127 127),Z446,Z446⟩,⟨Z1614,Z6272,Z1614,Z1614⟩,(R (R Z2821 u117 117) u120 120),Z4379⟩,⟨⟨(R Z702 u110 110),(R Z5562 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6738 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u47 Z3230 47),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R Z1049 u23 23),(R (R (R Z5703 u36 36) u60 60) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2067,Z7071,Z2067,Z2067⟩,Z3534,Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5287 u51 51),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1389,Z5988,Z1389,Z1389⟩,(R (R Z2503 u110 110) u111 111),Z3876⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5432,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1658,Z6368,Z1658,Z1658⟩,(R u57 Z2941 57),(R Z4471 u36 36)⟩,⟨⟨Z774,(R (R Z5593 u36 36) u51 51),Z774,Z774⟩,⟨Z1871,Z6794,Z1871,Z1871⟩,Z3351,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z1105,(R (R Z5752 u60 60) u127 127),Z1105,Z1105⟩,⟨(R u106 Z2166 106),Z7211,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3608,(R Z4989 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5045 u50 50) u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5816 u60 60) u107 107) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2285,Z7497,Z2285,Z2285⟩,Z3661⟩,⟨⟨(R u7 Z315 7),(R (R Z5328 u36 36) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1495,Z6108,Z1495,Z1495⟩,Z2655,Z4079⟩,⟨⟨Z635,(R Z5489 u51 51),Z635,Z635⟩,⟨(R (R Z1735 u36 36) u50 50),Z6500,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u57 Z3031 57),(R Z4631 u51 51)⟩,⟨⟨Z859,(R (R Z5652 u60 60) u127 127),Z859,Z859⟩,⟨Z1945,Z6900,Z1945,Z1945⟩,Z3424,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5222,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R Z5841 u50 50) u60 60),Z1235,Z1235⟩,⟨(R u62 Z2362 62),(R Z7593 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3732⟩,⟨⟨(R u1 Z398 1),(R (R Z5383 u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1563,(R Z6196 u28 28),Z1563,Z1563⟩,Z2743,(R Z4263 u90 90)⟩,⟨⟨(R Z675 u30 30),(R Z5521 u36 36),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u106 Z1756 106),Z6660,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4707 u51 51) u127 127)⟩,⟨⟨(R u20 Z976 20),(R (R Z5685 u36 36) u60 60),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1981 7),(R Z6972 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3469,(R (R (R Z4890 u50 50) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5252 u36 36) u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5874,Z1358,Z1358⟩,(R u47 Z2458 47),Z3823⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5410 u51 51) u60 60) u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1635,Z6300,Z1635,Z1635⟩,(R u56 Z2881 56),(R Z4403 u51 51)⟩,⟨⟨(R u7 Z710 7),(R Z5570 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1849,Z6750,Z1849,Z1849⟩,(R u126 Z3303 126),(R (R (R Z4797 u60 60) u76 76) u90 90)⟩,⟨⟨Z1076,(R Z5718 u107 107),Z1076,Z1076⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7096,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3568,(R Z4954 u36 36)⟩⟩,⟨⟨⟨Z265,(R Z5292 u50 50),Z265,Z265⟩,⟨Z1393,Z6008,Z1393,Z1393⟩,(R u57 Z2524 57),Z3880⟩,⟨⟨Z551,(R Z5443 u36 36),Z551,Z551⟩,⟨(R u1 Z1672 1),Z6408,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2947 57),(R (R Z4495 u36 36) u51 51)⟩,⟨⟨Z782,(R Z5606 u60 60),Z782,Z782⟩,⟨Z1895,Z6805,Z1895,Z1895⟩,Z3359,(R Z4830 u76 76)⟩,⟨⟨Z1114,(R (R Z5792 u107 107) u117 117),Z1114,Z1114⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7248 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3614,(R Z4995 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5052 u60 60) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5821 u60 60),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u47 Z2299 47),Z7518,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3670⟩,⟨⟨(R u7 Z337 7),(R (R Z5348 u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1499,Z6124,Z1499,Z1499⟩,(R Z2661 u116 116),(R Z4099 u50 50)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5501 u51 51) u60 60),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u106 Z1740 106),Z6532,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u121 Z3059 121),(R Z4645 u127 127)⟩,⟨⟨Z909,(R (R Z5659 u36 36) u117 117),Z909,Z909⟩,⟨Z1953,Z6905,Z1953,Z1953⟩,Z3433,(R (R (R Z4874 u60 60) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5233 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1274 121),(R (R Z5848 u60 60) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2404 47),(R Z7689 u28 28),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3739⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u23 23),Z6236,(R Z1578 u23 23),(R Z1578 u23 23)⟩,(R u62 Z2780 62),(R (R Z4295 u51 51) u90 90)⟩,⟨⟨Z680,(R (R Z5530 u36 36) u60 60),Z680,Z680⟩,⟨Z1765,Z6717,Z1765,Z1765⟩,(R u126 Z3195 126),(R (R Z4731 u60 60) u127 127)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R (R Z5689 u36 36) u117 117),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6988,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,Z3475,(R (R (R Z4896 u51 51) u60 60) u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5257 u36 36) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1364 u28 28),Z5956,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2472,Z3833⟩,⟨⟨Z503,(R Z5419 u36 36),Z503,Z503⟩,⟨Z1642,Z6328,Z1642,Z1642⟩,(R u56 Z2888 56),Z4427⟩,⟨⟨(R u7 Z719 7),(R (R Z5580 u51 51) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1857,Z6755,Z1857,Z1857⟩,Z3319,(R Z4805 u76 76)⟩,⟨⟨Z1083,(R Z5730 u60 60),Z1083,Z1083⟩,⟨(R u57 Z2100 57),Z7141,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3574,(R Z4967 u36 36)⟩⟩,⟨⟨⟨Z270,(R (R Z5299 u50 50) u117 117),Z270,Z270⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6032,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2542 121),Z3884⟩,⟨⟨Z559,(R (R Z5449 u36 36) u51 51),Z559,Z559⟩,⟨(R u65 Z1689 65),Z6428,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2956 121),Z4527⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5624 u107 107) u127 127),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6817,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3376,(R (R Z4837 u76 76) u127 127)⟩,⟨⟨Z1119,(R (R Z5797 u51 51) u107 107),Z1119,Z1119⟩,⟨(R u47 Z2196 47),(R Z7322 u28 28),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3618,(R Z5006 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5196 u36 36) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1194 20),(R (R Z5827 u50 50) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2320,(R Z7568 u28 28),Z2320,Z2320⟩,Z3679⟩,⟨⟨(R u7 Z341 7),(R (R Z5356 u36 36) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),Z6148,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2665,(R Z4119 u127 127)⟩,⟨⟨Z653,(R (R Z5508 u60 60) u127 127),Z653,Z653⟩,⟨(R u106 Z1746 106),Z6572,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z3120 u122 122),(R Z4667 u60 60)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5673 u36 36) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1962,Z6923,Z1962,Z1962⟩,Z3446,(R (R Z4878 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5242 u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5856 u50 50) u51 51) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2413 47),(R Z7696 u28 28),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3757⟩,⟨⟨(R u65 Z428 65),(R (R Z5396 u90 90) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1584 87),Z6252,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u62 Z2792 62),Z4343⟩,⟨⟨Z686,(R (R Z5555 u107 107) u117 117),Z686,Z686⟩,⟨Z1794,Z6731,Z1794,Z1794⟩,(R u126 Z3203 126),(R Z4771 u76 76)⟩,⟨⟨Z1032,(R (R (R Z5697 u36 36) u50 50) u127 127),Z1032,Z1032⟩,⟨(R u47 (R u7 Z1997 7) 47),Z7042,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,Z3527,(R (R (R Z4903 u60 60) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5283 u60 60) u107 107),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1373,Z5972,Z1373,Z1373⟩,Z2499,Z3868⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5427 u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1652,Z6352,Z1652,Z1652⟩,(R u57 Z2935 57),(R Z4455 u117 117)⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5587 u36 36),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1866,Z6782,Z1866,Z1866⟩,Z3328,(R Z4813 u76 76)⟩,⟨⟨(R Z1100 u30 30),(R Z5737 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7192 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3593,(R Z4979 u36 36)⟩⟩,⟨⟨⟨Z292,(R (R Z5308 u60 60) u117 117),Z292,Z292⟩,⟨Z1459,Z6052,Z1459,Z1459⟩,Z2596,(R Z4007 u76 76)⟩,⟨⟨Z599,(R Z5463 u127 127),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z6456 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2960 121),(R Z4551 u127 127)⟩,⟨⟨Z811,(R Z5630 u60 60),Z811,Z811⟩,⟨Z1924,Z6838,Z1924,Z1924⟩,Z3385,(R (R (R Z4843 u36 36) u50 50) u76 76)⟩,⟨⟨Z1125,(R (R (R Z5802 u50 50) u51 51) u107 107),Z1125,Z1125⟩,⟨Z2242,Z7391,Z2242,Z2242⟩,Z3633,Z5029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5036 u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5810 u51 51) u107 107) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u106 Z2279 106),(R Z7449 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3645⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5321 u50 50) u90 90),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1471 u30 30),Z6084,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2611 u122 122),Z4055⟩,⟨⟨Z625,(R Z5484 u117 117),Z625,Z625⟩,⟨Z1706,Z6476,Z1706,Z1706⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5646 u51 51) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z6887,Z1937,Z1937⟩,Z3415,(R Z4851 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5216 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 Z1202 56),(R (R Z5834 u117 117) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u62 Z2351 62),(R Z7590 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3725⟩,⟨⟨Z387,(R (R (R Z5362 u36 36) u90 90) u127 127),Z387,Z387⟩,⟨Z1554,Z6184,Z1554,Z1554⟩,Z2738,(R Z4247 u60 60)⟩,⟨⟨Z665,(R Z5517 u117 117),Z665,Z665⟩,⟨(R u106 Z1753 106),Z6632,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4691 u50 50) u127 127)⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5679 u36 36) u107 107) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1974 u110 110),Z6955,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3455,(R (R Z4887 u60 60) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z5249 u36 36) u107 107),Z87,Z87⟩,⟨Z1341,(R (R (R Z5865 u51 51) u117 117) u127 127),Z1341,Z1341⟩,⟨(R u47 Z2427 47),(R Z7765 u28 28),(R u47 Z2427 47),(R u47 Z2427 47)⟩,Z3806⟩,⟨⟨Z452,(R (R (R Z5406 u50 50) u60 60) u90 90),Z452,Z452⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6276,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2825,(R Z4387 u107 107)⟩,⟨⟨(R Z703 u110 110),(R Z5564 u60 60),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1845,Z6739,Z1845,Z1845⟩,(R u47 Z3231 47),(R (R (R Z4787 u36 36) u76 76) u90 90)⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5704 u36 36) u117 117) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7072 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3563,(R Z4935 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5288 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1390,(R Z5992 u28 28),Z1390,Z1390⟩,(R (R Z2504 u110 110) u111 111),Z3877⟩,⟨⟨Z547,Z5435,Z547,Z547⟩,⟨Z1659,Z6380,Z1659,Z1659⟩,(R u57 Z2944 57),(R (R Z4477 u36 36) u107 107)⟩,⟨⟨Z775,(R (R Z5594 u36 36) u117 117),Z775,Z775⟩,⟨Z1879,Z6795,Z1879,Z1879⟩,Z3352,(R (R Z4824 u60 60) u76 76)⟩,⟨⟨Z1106,(R Z5789 u107 107),Z1106,Z1106⟩,⟨(R u106 Z2171 106),(R Z7217 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3610,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5047 u51 51) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5817 u50 50),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7500,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3663⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5336 u90 90) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1496,Z6112,Z1496,Z1496⟩,Z2656,(R Z4087 u107 107)⟩,⟨⟨Z644,(R Z5490 u117 117),Z644,Z644⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),Z6508,(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,(R u57 Z3034 57),(R Z4635 u117 117)⟩,⟨⟨Z864,(R (R Z5654 u36 36) u107 107),Z864,Z864⟩,⟨Z1948,Z6901,Z1948,Z1948⟩,Z3425,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5223 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),(R (R Z5842 u50 50) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2364 62),(R Z7596 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3733⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1566,Z6212,Z1566,Z1566⟩,Z2744,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z676 u30 30),(R (R Z5523 u36 36) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1757,Z6672,Z1757,Z1757⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4715 u60 60) u117 117)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R (R Z5686 u36 36) u127 127),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1984 7),Z6976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3470,(R (R (R Z4892 u50 50) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5253 u36 36) u51 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1359,Z5906,Z1359,Z1359⟩,(R u47 Z2459 47),Z3829⟩,⟨⟨(R u106 Z473 106),(R (R (R Z5413 u60 60) u90 90) u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1637,Z6304,Z1637,Z1637⟩,(R u56 Z2882 56),(R Z4407 u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R Z5575 u50 50) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1851,Z6751,Z1851,Z1851⟩,(R u126 Z3306 126),(R Z4799 u76 76)⟩,⟨⟨Z1077,(R (R Z5719 u50 50) u107 107),Z1077,Z1077⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7097 u28 28),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3569,Z4958⟩⟩,⟨⟨⟨Z267,(R Z5293 u51 51),Z267,Z267⟩,⟨Z1427,Z6012,Z1427,Z1427⟩,(R u57 Z2525 57),Z3881⟩,⟨⟨Z553,(R (R Z5445 u36 36) u107 107),Z553,Z553⟩,⟨(R u1 Z1675 1),(R Z6412 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2948 57),(R (R Z4499 u36 36) u117 117)⟩,⟨⟨Z783,(R Z5617 u107 107),Z783,Z783⟩,⟨Z1897,Z6807,Z1897,Z1897⟩,Z3372,(R (R Z4832 u50 50) u76 76)⟩,⟨⟨Z1115,(R (R Z5794 u60 60) u107 107),Z1115,Z1115⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7252 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3615,(R (R Z4996 u36 36) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5056 u60 60) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5822 u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u47 Z2306 47),Z7521,(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3671⟩,⟨⟨(R u7 Z338 7),(R (R Z5350 u60 60) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1530 126),Z6128,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2662 u116 116),(R Z4103 u51 51)⟩,⟨⟨(R Z650 u69 69),(R (R Z5502 u51 51) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1741,(R Z6536 u28 28),Z1741,Z1741⟩,Z3116,(R Z4647 u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5661 u36 36) u60 60),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,Z6906,Z1954,Z1954⟩,Z3441,(R (R (R Z4875 u76 76) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5234 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),(R (R Z5849 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2407 47),(R Z7690 u28 28),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3752⟩,⟨⟨(R u65 Z422 65),(R Z5390 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1579 u23 23),Z6240,(R Z1579 u23 23),(R Z1579 u23 23)⟩,(R u62 Z2781 62),(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z681,(R (R Z5531 u36 36) u127 127),Z681,Z681⟩,⟨(R Z1787 u36 36),Z6718,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 Z3197 126),(R (R Z4739 u36 36) u76 76)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R (R Z5691 u36 36) u60 60),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u7 Z1993 7),Z7003,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3503,(R (R (R Z4897 u51 51) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5260,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1365 u28 28),Z5960,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2480 u64 64),Z3854⟩,⟨⟨Z514,Z5420,Z514,Z514⟩,⟨Z1644,Z6332,Z1644,Z1644⟩,(R u56 (R u52 Z2897 52) 56),(R Z4435 u107 107)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5582 u60 60) u117 117),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1859,Z6760,Z1859,Z1859⟩,Z3320,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨Z1088,(R Z5731 u127 127),Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z7176,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3575,Z4968⟩⟩,⟨⟨⟨Z271,(R (R Z5301 u50 50) u60 60),Z271,Z271⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6040,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2547 121),Z3886⟩,⟨⟨Z561,(R (R Z5450 u36 36) u117 117),Z561,Z561⟩,⟨(R u65 Z1692 65),Z6432,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2957 121),(R Z4535 u51 51)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5625,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6818,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3380,(R (R Z4838 u36 36) u76 76)⟩,⟨⟨Z1121,(R (R Z5798 u107 107) u117 117),Z1121,Z1121⟩,⟨Z2198,Z7338,Z2198,Z2198⟩,Z3619,(R Z5010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5203 u51 51) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5828 u51 51) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7578 u28 28),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3689⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5357 u36 36) u50 50) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1542 126),Z6168,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2723,(R Z4191 u90 90)⟩,⟨⟨Z654,(R Z5509 u36 36),Z654,Z654⟩,⟨(R u106 Z1749 106),Z6576,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R (R Z3121 u116 116) u122 122),(R Z4671 u127 127)⟩,⟨⟨Z917,(R (R (R Z5674 u36 36) u50 50) u107 107),Z917,Z917⟩,⟨Z1963,Z6926,Z1963,Z1963⟩,Z3447,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5243 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5858 u50 50) u60 60) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u47 Z2415 47),(R Z7734 u28 28),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3762⟩,⟨⟨(R u65 Z430 65),(R (R Z5397 u50 50) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1590 87),(R Z6256 u28 28),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u126 Z2815 126),(R Z4363 u60 60)⟩,⟨⟨Z689,(R (R Z5557 u60 60) u107 107),Z689,Z689⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6733,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u126 Z3208 126),(R (R Z4772 u36 36) u76 76)⟩,⟨⟨Z1041,(R (R (R Z5698 u36 36) u51 51) u117 117),Z1041,Z1041⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,Z3528,Z4923⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5284 u107 107) u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1375,Z5976,Z1375,Z1375⟩,Z2500,Z3873⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z5429 u60 60),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1654,Z6356,Z1654,Z1654⟩,(R u57 Z2936 57),(R Z4463 u60 60)⟩,⟨⟨Z758,(R (R Z5589 u36 36) u107 107),Z758,Z758⟩,⟨(R Z1867 u116 116),(R Z6783 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3333,(R (R Z4814 u36 36) u76 76)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5741 u50 50) u60 60),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z7198,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3594,Z4983⟩⟩,⟨⟨⟨Z293,(R (R Z5309 u117 117) u127 127),Z293,Z293⟩,⟨Z1461,Z6056,Z1461,Z1461⟩,Z2605,(R Z4023 u76 76)⟩,⟨⟨Z609,(R (R Z5477 u107 107) u117 117),Z609,Z609⟩,⟨(R u65 Z1700 65),Z6460,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2961 121),(R Z4595 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5631 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z6843 u28 28),Z1925,Z1925⟩,Z3386,(R (R (R Z4844 u36 36) u51 51) u76 76)⟩,⟨⟨Z1126,(R (R (R Z5803 u50 50) u107 107) u117 117),Z1126,Z1126⟩,⟨Z2249,Z7407,Z2249,Z2249⟩,Z3635,(R Z5030 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5040 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R (R Z5812 u60 60) u107 107) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u106 Z2280 106),Z7490,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3647⟩,⟨⟨(R u7 Z302 7),(R (R Z5323 u90 90) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1472 u30 30),Z6100,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2612 u116 116) u122 122),Z4067⟩,⟨⟨Z631,(R Z5486 u60 60),Z631,Z631⟩,⟨Z1712,Z6480,Z1712,Z1712⟩,Z3018,Z4623⟩,⟨⟨(R u65 Z854 65),(R (R Z5648 u60 60) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1939,Z6888,Z1939,Z1939⟩,Z3420,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5218 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1210 87),(R (R Z5837 u60 60) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u62 Z2356 62),(R Z7591 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3727⟩,⟨⟨(R u1 Z389 1),(R (R Z5371 u60 60) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,Z6188,Z1557,Z1557⟩,Z2740,(R Z4251 u127 127)⟩,⟨⟨Z667,(R Z5519 u60 60),Z667,Z667⟩,⟨Z1754,Z6652,Z1754,Z1754⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4695 u51 51) u117 117)⟩,⟨⟨(R u20 Z973 20),(R Z5680 u36 36),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1975 u110 110),Z6960,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3456,(R (R Z4888 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5250 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,(R (R (R Z5868 u51 51) u60 60) u127 127),Z1352,Z1352⟩,Z2454,Z3808⟩,⟨⟨Z457,(R (R (R Z5407 u50 50) u90 90) u127 127),Z457,Z457⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6292,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 Z2827 56),Z4391⟩,⟨⟨(R Z704 u110 110),(R Z5565 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1846,Z6744,Z1846,Z1846⟩,(R Z3233 u64 64),(R (R (R Z4793 u50 50) u76 76) u90 90)⟩,⟨⟨Z1054,(R (R (R Z5707 u36 36) u60 60) u127 127),Z1054,Z1054⟩,⟨(R (R Z2078 u72 72) u103 103),Z7078,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3564,(R (R Z4940 u36 36) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5290 u60 60),Z247,Z247⟩,⟨Z1391,Z5996,Z1391,Z1391⟩,(R Z2506 u110 110),Z3878⟩,⟨⟨Z548,(R Z5438 u51 51),Z548,Z548⟩,⟨(R u1 Z1663 1),Z6400,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2945 57),(R (R Z4479 u36 36) u107 107)⟩,⟨⟨Z777,(R (R Z5596 u36 36) u60 60),Z777,Z777⟩,⟨Z1888,(R Z6796 u28 28),Z1888,Z1888⟩,Z3353,(R (R Z4825 u76 76) u127 127)⟩,⟨⟨Z1108,(R (R Z5790 u50 50) u107 107),Z1108,Z1108⟩,⟨(R u106 Z2177 106),Z7227,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3611,(R Z4991 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5049 u51 51) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5818 u51 51),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2295,Z7508,Z2295,Z2295⟩,Z3665⟩,⟨⟨(R u7 Z335 7),(R (R Z5338 u60 60) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1497,Z6116,Z1497,Z1497⟩,Z2659,Z4091⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5492 u60 60),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R (R Z1738 u36 36) u42 42) u50 50),Z6512,(R (R (R Z1738 u36 36) u42 42) u50 50),(R (R (R Z1738 u36 36) u42 42) u50 50)⟩,(R u121 Z3046 121),(R Z4641 u60 60)⟩,⟨⟨(R u20 Z875 20),(R Z5656 u36 36),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1949,Z6902,Z1949,Z1949⟩,Z3427,(R (R (R Z4870 u50 50) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1242 57),(R (R Z5845 u51 51) u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2368 62),(R Z7633 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3737⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1574 u23 23),Z6220,(R Z1574 u23 23),(R Z1574 u23 23)⟩,Z2772,(R Z4283 u90 90)⟩,⟨⟨(R Z677 u30 30),(R Z5525 u36 36),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u106 Z1758 106),Z6688,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u62 Z3191 62),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R (R Z5687 u36 36) u50 50),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6978,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,Z3471,(R (R (R Z4893 u50 50) u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5254 u36 36) u117 117),Z141,Z141⟩,⟨Z1360,Z5918,Z1360,Z1360⟩,(R u47 Z2461 47),Z3830⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1638,Z6308,Z1638,Z1638⟩,(R u56 (R u52 Z2884 52) 56),(R Z4415 u60 60)⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5577 u51 51) u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1853,Z6753,Z1853,Z1853⟩,(R (R Z3315 u120 120) u127 127),(R Z4800 u76 76)⟩,⟨⟨Z1079,(R (R Z5723 u60 60) u107 107),Z1079,Z1079⟩,⟨Z2083,(R Z7132 u28 28),Z2083,Z2083⟩,Z3570,Z4959⟩⟩,⟨⟨⟨Z268,(R Z5296 u60 60),Z268,Z268⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6016,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u121 Z2535 121),Z3882⟩,⟨⟨Z555,(R Z5447 u36 36),Z555,Z555⟩,⟨(R u1 Z1677 1),Z6416,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2954 121),(R Z4519 u107 107)⟩,⟨⟨Z800,(R (R Z5619 u50 50) u107 107),Z800,Z800⟩,⟨Z1902,(R Z6808 u28 28),Z1902,Z1902⟩,Z3373,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z1116,(R (R Z5795 u107 107) u127 127),Z1116,Z1116⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7253 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3616,(R (R Z5000 u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5193 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z5824 u50 50) u117 117),Z1182,Z1182⟩,⟨(R u47 Z2308 47),(R Z7526 u28 28),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3675⟩,⟨⟨(R u7 Z339 7),(R (R Z5352 u36 36) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),(R Z6132 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2663 u116 116),(R Z4107 u117 117)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5504 u60 60) u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u106 Z1743 106),(R Z6548 u28 28),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R Z3118 u116 116) u122 122),(R Z4655 u51 51)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5662 u36 36) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,(R Z6907 u28 28),Z1957,Z1957⟩,Z3443,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5235 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),(R (R Z5852 u60 60) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2409 47),(R Z7692 u28 28),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3754⟩,⟨⟨(R u65 Z424 65),(R (R Z5391 u50 50) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1580,Z6244,Z1580,Z1580⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4307 u60 60) u90 90)⟩,⟨⟨Z683,Z5534,Z683,Z683⟩,⟨(R (R Z1788 u36 36) u51 51),Z6719,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R u126 Z3199 126),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R (R Z5692 u36 36) u127 127),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z7026,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3519,(R (R (R Z4899 u60 60) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5266 u60 60),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1369,Z5964,Z1369,Z1369⟩,Z2497,Z3861⟩,⟨⟨Z515,Z5423,Z515,Z515⟩,⟨Z1646,Z6336,Z1646,Z1646⟩,(R (R u56 Z2902 56) u64 64),Z4439⟩,⟨⟨(R u7 Z722 7),(R (R Z5583 u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1862,Z6779,Z1862,Z1862⟩,Z3322,(R (R Z4811 u60 60) u76 76)⟩,⟨⟨(R Z1097 u30 30),(R Z5732 u50 50),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7188,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3589,Z4971⟩⟩,⟨⟨⟨Z290,(R (R Z5302 u50 50) u127 127),Z290,Z290⟩,⟨Z1447,Z6044,Z1447,Z1447⟩,(R u121 Z2548 121),(R Z3983 u76 76)⟩,⟨⟨Z564,(R (R Z5452 u36 36) u60 60),Z564,Z564⟩,⟨(R u65 Z1694 65),Z6448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2958 121),(R Z4539 u117 117)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5626 u50 50),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6829 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3382,(R (R Z4841 u36 36) u76 76)⟩,⟨⟨Z1123,(R (R Z5800 u60 60) u107 107),Z1123,Z1123⟩,⟨(R u47 Z2206 47),Z7348,(R u47 Z2206 47),(R u47 Z2206 47)⟩,Z3620,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5206 u60 60) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 Z1197 56),(R (R Z5830 u51 51) u60 60),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7584,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3690⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5358 u36 36) u51 51) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1546 126),Z6172,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2729,Z4199⟩,⟨⟨Z656,(R Z5512 u107 107),Z656,Z656⟩,⟨Z1750,Z6580,Z1750,Z1750⟩,(R (R Z3123 u116 116) u122 122),(R (R Z4675 u50 50) u51 51)⟩,⟨⟨(R (R Z943 u23 23) u51 51),(R (R (R Z5675 u36 36) u51 51) u107 107),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z1966,Z6931,Z1966,Z1966⟩,Z3449,(R (R Z4881 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5245 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5859 u50 50) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u47 Z2418 47),(R Z7736 u28 28),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3763⟩,⟨⟨(R u65 Z431 65),(R (R Z5399 u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6260,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u126 Z2816 126),Z4371⟩,⟨⟨Z692,Z5559,Z692,Z692⟩,⟨(R (R Z1814 u67 67) u103 103),Z6735,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z4776 u76 76)⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5700 u36 36) u51 51) u60 60),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u56 Z2044 56),Z7044,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3530,(R Z4925 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5285,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1386,Z5980,Z1386,Z1386⟩,(R (R Z2501 u110 110) u111 111),Z3874⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5430 u127 127),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1655,Z6360,Z1655,Z1655⟩,(R u57 Z2937 57),(R Z4465 u127 127)⟩,⟨⟨Z770,(R Z5590 u36 36),Z770,Z770⟩,⟨(R Z1869 u116 116),Z6789,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3335,(R Z4818 u76 76)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5745 u51 51) u60 60),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),Z7203,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3596,Z4984⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5312 u60 60) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1464,Z6060,Z1464,Z1464⟩,(R (R Z2607 u116 116) u122 122),(R (R Z4031 u51 51) u76 76)⟩,⟨⟨Z620,(R (R Z5479 u60 60) u107 107),Z620,Z620⟩,⟨(R u65 Z1701 65),Z6464,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2962 121),(R (R Z4603 u51 51) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5632 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1926,(R Z6844 u28 28),Z1926,Z1926⟩,Z3390,(R (R (R Z4845 u36 36) u76 76) u117 117)⟩,⟨⟨Z1127,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1127,Z1127⟩,⟨(R (R Z2264 u36 36) u42 42),Z7412,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3641,(R Z5032 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5043 u50 50) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u106 Z2282 106),(R Z7491 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3651⟩,⟨⟨(R u7 Z306 7),(R (R Z5325 u60 60) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1487,Z6104,Z1487,Z1487⟩,Z2651,Z4071⟩,⟨⟨Z632,(R Z5487 u127 127),Z632,Z632⟩,⟨(R (R Z1734 u36 36) u42 42),Z6492,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u57 Z3030 57),(R Z4627 u50 50)⟩,⟨⟨(R u65 Z856 65),(R (R Z5649 u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1942,Z6890,Z1942,Z1942⟩,Z3422,(R (R Z4857 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5220 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5839 u50 50) u117 117),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u62 Z2358 62),(R Z7592 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3729⟩,⟨⟨(R u1 Z392 1),(R (R Z5382 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,Z6192,Z1560,Z1560⟩,Z2741,(R Z4259 u90 90)⟩,⟨⟨(R Z673 u30 30),(R Z5520 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u106 Z1755 106),Z6656,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4703 u51 51) u60 60)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R (R Z5681 u36 36) u50 50),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1976 u110 110),(R Z6961 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3458,(R (R (R Z4889 u50 50) u51 51) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5251 u36 36),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1353,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1353,Z1353⟩,(R u47 Z2456 47),Z3809⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5408 u51 51) u90 90) u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6296,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z4399 u50 50)⟩,⟨⟨(R u7 Z707 7),(R Z5566 u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1848,Z6749,Z1848,Z1848⟩,(R u126 Z3302 126),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5717 u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7091,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3566,(R (R Z4950 u60 60) u90 90)⟩⟩,⟨⟨⟨Z262,(R Z5291 u127 127),Z262,Z262⟩,⟨Z1392,Z6004,Z1392,Z1392⟩,Z2507,Z3879⟩,⟨⟨Z550,(R Z5439 u117 117),Z550,Z550⟩,⟨(R u1 Z1666 1),Z6404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2946 57),(R Z4483 u36 36)⟩,⟨⟨Z780,(R (R Z5597 u36 36) u127 127),Z780,Z780⟩,⟨Z1893,Z6802,Z1893,Z1893⟩,Z3355,(R (R Z4826 u36 36) u76 76)⟩,⟨⟨Z1112,(R (R Z5791 u51 51) u107 107),Z1112,Z1112⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7244,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3613,(R (R Z4993 u36 36) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5050 u51 51) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5819 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u47 Z2297 47),(R Z7512 u28 28),(R u47 Z2297 47),(R u47 Z2297 47)⟩,Z3666⟩,⟨⟨(R u7 Z336 7),(R (R Z5340 u36 36) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1498,Z6120,Z1498,Z1498⟩,(R Z2660 u116 116),Z4095⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5497 u50 50) u60 60),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1739,Z6516,Z1739,Z1739⟩,(R u121 Z3048 121),(R Z4643 u60 60)⟩,⟨⟨Z897,(R (R Z5658 u36 36) u51 51),Z897,Z897⟩,⟨Z1951,Z6903,Z1951,Z1951⟩,Z3430,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5231 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),(R (R Z5846 u51 51) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2402 47),Z7639,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3738⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5388 u60 60) u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1577 u23 23),Z6232,(R Z1577 u23 23),(R Z1577 u23 23)⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4291 u50 50) u90 90)⟩,⟨⟨Z679,(R (R Z5526 u36 36) u50 50),Z679,Z679⟩,⟨Z1761,Z6713,Z1761,Z1761⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4729 u60 60) u127 127)⟩,⟨⟨(R u20 Z982 20),(R (R Z5688 u36 36) u51 51),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1990 7),(R Z6982 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3472,(R (R (R Z4894 u51 51) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5256 u36 36) u60 60),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1363 u28 28),Z5930,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u47 Z2463 47),Z3831⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5417 u60 60) u90 90) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1640,Z6316,Z1640,Z1640⟩,(R u56 (R u52 Z2885 52) 56),(R Z4419 u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5579 u51 51) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1855,(R Z6754 u28 28),Z1855,Z1855⟩,Z3318,(R (R Z4801 u36 36) u76 76)⟩,⟨⟨Z1082,(R (R Z5724 u107 107) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z7133 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3572,(R Z4964 u60 60)⟩⟩,⟨⟨⟨Z269,(R Z5297 u127 127),Z269,Z269⟩,⟨(R (R Z1442 u84 84) u90 90),Z6028,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2541 121),Z3883⟩,⟨⟨Z557,(R (R Z5448 u36 36) u50 50),Z557,Z557⟩,⟨(R u1 Z1678 1),Z6424,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2955 121),Z4523⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5623 u60 60) u107 107),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6814,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3375,(R (R Z4836 u60 60) u76 76)⟩,⟨⟨Z1118,(R (R Z5796 u50 50) u107 107),Z1118,Z1118⟩,⟨(R u47 Z2194 47),Z7261,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3617,(R (R Z5001 u36 36) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5194 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1193 20),(R (R Z5826 u50 50) u60 60),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u47 Z2310 47),(R Z7530 u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3677⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1536 126),Z6136,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2664 u116 116),(R Z4115 u60 60)⟩,⟨⟨Z652,(R (R Z5505 u117 117) u127 127),Z652,Z652⟩,⟨Z1744,(R Z6568 u28 28),Z1744,Z1744⟩,(R (R Z3119 u116 116) u122 122),(R Z4659 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5672 u36 36) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,Z6920,Z1960,Z1960⟩,Z3445,(R (R Z4877 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5239,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2412 47),(R Z7693 u28 28),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3756⟩,⟨⟨(R u65 Z427 65),(R (R Z5395 u60 60) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1581 87),Z6248,(R u87 Z1581 87),(R u87 Z1581 87)⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z684,(R Z5540 u60 60),Z684,Z684⟩,⟨(R (R Z1790 u36 36) u51 51),Z6720,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,(R u126 Z3201 126),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨Z1023,(R (R (R Z5696 u36 36) u50 50) u60 60),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7038,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3522,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5277 u107 107),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1372,Z5968,Z1372,Z1372⟩,Z2498,Z3866⟩,⟨⟨Z519,(R Z5426 u51 51),Z519,Z519⟩,⟨Z1649,Z6348,Z1649,Z1649⟩,(R u57 Z2933 57),Z4443⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5586 u60 60) u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R Z1865 u116 116),Z6780,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3324,(R (R Z4812 u76 76) u127 127)⟩,⟨⟨(R Z1098 u30 30),(R Z5736 u60 60),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7191,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3591,(R Z4975 u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z5305 u51 51) u60 60),Z291,Z291⟩,⟨Z1458,Z6048,Z1458,Z1458⟩,Z2593,(R (R Z4003 u36 36) u76 76)⟩,⟨⟨(R Z569 u28 28),(R Z5462 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1695 65),Z6452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2959 121),(R Z4547 u60 60)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5628 u117 117),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6835,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3384,(R (R Z4842 u36 36) u76 76)⟩,⟨⟨Z1124,(R (R Z5801 u107 107) u127 127),Z1124,Z1124⟩,⟨(R u47 Z2207 47),Z7365,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3632,(R (R Z5027 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5207 u90 90) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u20 Z1199 20),(R (R Z5831 u51 51) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7588 u28 28),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3691⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5359 u36 36) u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1547 u90 90),Z6176,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2732,Z4203⟩,⟨⟨Z657,Z5513,Z657,Z657⟩,⟨Z1751,Z6584,Z1751,Z1751⟩,Z3124,(R (R Z4679 u50 50) u117 117)⟩,⟨⟨Z958,(R (R (R Z5676 u36 36) u107 107) u117 117),Z958,Z958⟩,⟨Z1969,Z6934,Z1969,Z1969⟩,Z3451,(R (R Z4882 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5246 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5862 u50 50) u60 60) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u47 Z2423 47),(R Z7737 u28 28),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3801⟩,⟨⟨Z440,(R (R Z5401 u60 60) u90 90),Z440,Z440⟩,⟨Z1606,Z6268,Z1606,Z1606⟩,(R u126 Z2818 126),(R Z4375 u36 36)⟩,⟨⟨(R Z701 u110 110),(R Z5561 u51 51),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6737,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u47 Z3228 47),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5701 u36 36) u51 51) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2052 u36 36),Z7049,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3531,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5286 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1388,Z5984,Z1388,Z1388⟩,(R (R Z2502 u110 110) u111 111),Z3875⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5431 u36 36),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1656,(R Z6364 u28 28),Z1656,Z1656⟩,(R u57 Z2939 57),(R Z4467 u127 127)⟩,⟨⟨Z771,(R Z5591 u36 36),Z771,Z771⟩,⟨(R Z1870 u116 116),Z6793,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3341,(R (R Z4820 u50 50) u76 76)⟩,⟨⟨Z1103,(R (R Z5748 u60 60) u117 117),Z1103,Z1103⟩,⟨(R u106 Z2164 106),Z7204,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3606,(R Z4985 u50 50)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5315 u36 36) u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1469 u30 30),Z6068,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2608 u116 116) u122 122),(R (R Z4043 u60 60) u76 76)⟩,⟨⟨Z621,Z5481,Z621,Z621⟩,⟨(R u65 Z1703 65),Z6468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2963 121),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5641 u50 50) u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R Z6847 u28 28),Z1928,Z1928⟩,Z3395,(R (R (R Z4847 u36 36) u60 60) u76 76)⟩,⟨⟨Z1128,(R (R (R Z5806 u50 50) u107 107) u127 127),Z1128,Z1128⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z7413 u28 28),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,Z3642,(R Z5034 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22026 ok22026)
