import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s37252 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929035) (lf 7305703374689027883040) (lf 90117)) (node (lf 1008911880453062800) (lf 1144030862041055256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981897982089117834) (lf 8043681236124437119030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 101165136265224) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 125353386082344) (lf 118759605190694) (lf 221195)) (node (lf 15771984035) (lf 9150449837458353291292) (lf 15771984035) (lf 15771984035)) (node (lf 52232641470487) (lf 981890277923536960) (lf 52232641470487) (lf 52232641470487)) (node (lf 3416479) (lf 7231790286609372577804) (lf 3416479) (lf 3416479))) (node (node (lf 3422724115) (lf 1106006) (lf 118761215098942) (lf 3422724115)) (node (lf 1466515) (lf 1035927976698888232) (lf 1466515) (lf 1466515)) (node (lf 1144036915530023070) (lf 126458467762266) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440941) (lf 7674521155976508391444) (lf 3440941) (lf 3440941))) (node (node (lf 8043492070650799079562) (lf 954848888546885656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 8412535047308448284716) (lf 13356277955) (lf 13356277955)) (node (lf 16711999689) (lf 8634103167064992415834) (lf 16711999689) (lf 16711999689)) (node (lf 3490139) (lf 972865490508840982) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 1105944) (lf 972888580924456992) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1117015860944044056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448523) (lf 954863182332723254) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 101166075904008) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 864791193073483830) (lf 882806693443436586) (lf 774698310208405636)) (node (lf 97318390243469) (lf 128653330300956) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867454554312) (lf 13422477384) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 8781343810401557757964) (lf 3326221) (lf 3326221))) (node (node (lf 1946329107) (lf 981901273039798283) (lf 1071975471858434118) (lf 1946329107)) (node (lf 135802102669463) (lf 1008916274136809512) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622460577) (lf 136355146301546) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522871) (lf 7674566191972782178324) (lf 3522871) (lf 3522871))) (node (node (lf 10537361557) (lf 136347495235608) (lf 10537361557) (lf 10537361557)) (node (lf 117111478853765) (lf 116559775957036) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407411962027) (lf 9150621013826612281444) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539301) (lf 936849887629803542) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483134469) (lf 139647037456408) (lf 101166076117028) (lf 2483134469)) (node (lf 125355869642884) (lf 1026906483658653724) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632502259728) (lf 8486484158687564480566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130777) (lf 936845484885409800) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 7674737344151785357360) (lf 1695889)) (node (lf 7449600047) (lf 8634058096983858167836) (lf 7449600047) (lf 7449600047)) (node (lf 120410684874907) (lf 1144024264971305032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 7305658327697637818380) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 139647037456470) (lf 1237015) (lf 1237015)) (node (lf 12013887643) (lf 1053958868151468072) (lf 12013887643) (lf 12013887643)) (node (lf 59930162520101) (lf 9150593983432754987092) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162439) (lf 6494001592850987663380) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 1144014369366392856) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1026915279752052780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 91267720003622) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342703) (lf 828750302701420570) (lf 3342703) (lf 3342703)))) (node (node (node (lf 581639) (lf 1053928081825431563) (lf 972888581192892452) (lf 581639)) (node (lf 26940786663461) (lf 7379517370382741323804) (lf 26940786663461) (lf 26940786663461)) (node (lf 981901281160872082) (lf 900825484362317888) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 14093884496544365527102) (lf 999906875724562440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214731785) (lf 1144019866924613643) (lf 936857586492899398) (lf 2214731785)) (node (lf 106114751783085) (lf 900814488306286632) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701855) (lf 119860995244116) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277089) (lf 7305793435686459179020) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 1144037459715145824) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 1035951066443415592) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 1035951066443415638) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293521) (lf 999900282278887444) (lf 3293521) (lf 3293521))) (node (node (lf 53328528744465) (lf 1053952271081603096) (lf 53328528744465) (lf 53328528744465)) (node (lf 119310502125765) (lf 9150611975841031946284) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773485231) (lf 118756651139080) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375485) (lf 909811792090742810) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 139647037456395) (lf 936849888300892192) (lf 155659)) (node (lf 2886000675) (lf 128649974693912) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 8633977046484216512566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 118757322309640) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 136348502523944) (lf 999890383050096678) (lf 1269899)) (node (lf 26941055131661) (lf 900805693153017884) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672326) (lf 8412697187890150195264) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3383707) (lf 972858892767887372) (lf 3383707) (lf 3383707))) (node (node (lf 5570224147) (lf 15033171979) (lf 8191246189211708604484) (lf 5570224147)) (node (lf 169328146415636) (lf 12885426216) (lf 169328146415636) (lf 169328146415636)) (node (lf 193520556818464) (lf 125359358771296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244337) (lf 6125012668180596998164) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 1026906483658555416) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 105564659515436) (lf 13624729795) (lf 13624729795)) (node (lf 2040009) (lf 9371981937213971415130) (lf 2040009) (lf 2040009)) (node (lf 3342687) (lf 972867689532129302) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 116553869885451) (lf 828753601907441700) (lf 1335435)) (node (lf 55528357437477) (lf 1144039658134208536) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198023) (lf 8486457137089800208438) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 936838887815544840) (lf 17114800375) (lf 17114800375))) (node (node (lf 253969) (lf 12214919222) (lf 882806693846089776) (lf 253969)) (node (lf 95119165653132) (lf 8043735265026314502172) (lf 95119165653132) (lf 95119165653132)) (node (lf 12765696389844703002698) (lf 126457259802696) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 7231844329804901122060) (lf 3260687) (lf 3260687))) (node (node (lf 5704458261) (lf 1117009264881107028) (lf 1071975472126869578) (lf 5704458261)) (node (lf 1107986675685277862) (lf 704552) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7181475939) (lf 1008922871206690900) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 6125057704176870785044) (lf 3309887) (lf 3309887))) (node (node (lf 10805813389) (lf 954857684640038936) (lf 10805813389) (lf 10805813389)) (node (lf 1026930679425286276) (lf 125355869110316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130857656139946) (lf 9372063007504822370404) (lf 130857656139946) (lf 130857656139946)) (node (lf 3359083) (lf 7674728322658879438870) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 864776894657298443) (lf 118759605174308) (lf 4630814725)) (node (lf 30239724199971) (lf 1144000075715117084) (lf 30239724199971) (lf 30239724199971)) (node (lf 15101206673) (lf 8412724203990356328502) (lf 15101206673) (lf 15101206673)) (node (lf 136905708208312) (lf 108863999754248) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1302663) (lf 900825487650652224) (lf 107764488110142) (lf 1302663)) (node (lf 11745452199) (lf 8634085118581622439964) (lf 11745452199) (lf 11745452199)) (node (lf 1794205) (lf 9150566955237920948296) (lf 1794205) (lf 1794205)) (node (lf 3244315) (lf 7453250294686092181516) (lf 3244315) (lf 3244315))) (node (node (lf 47832447000599) (lf 1026940568519524363) (lf 47832447000599) (lf 47832447000599)) (node (lf 11946770586) (lf 123151745466408) (lf 11946770586) (lf 11946770586)) (node (lf 1603340847750594596) (lf 9371972926716181774420) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293511) (lf 972868788909555732) (lf 3293511) (lf 3293511))) (node (node (lf 14966595743) (lf 105558888153112) (lf 14966595743) (lf 14966595743)) (node (lf 927851487757353094) (lf 1144008871808516140) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503584176538181550126) (lf 1071947979034574886) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424627) (lf 7674566195271317061658) (lf 3424627) (lf 3424627)))) (node (node (node (lf 22541666164741) (lf 94567060045864) (lf 999917875538673700) (lf 22541666164741)) (node (lf 1333091880732508196) (lf 8043600157037493141532) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531270608053633044) (lf 116561118134336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114775774) (lf 999913472794427400) (lf 17114775774) (lf 17114775774))) (node (node (lf 5436088337) (lf 954873081225707592) (lf 936859785516154954) (lf 5436088337)) (node (lf 12953460909) (lf 981879282806915112) (lf 12953460909) (lf 12953460909)) (node (lf 105785658223678075989245982) (lf 128657088397396) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 7674755338759085572108) (lf 3211559) (lf 3211559))) (node (node (lf 1261021641035644936) (lf 1144039658134208523) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288670369) (lf 1035953265466703912) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911047) (lf 1035953265466703958) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 7305793440084505690132) (lf 3424597) (lf 3424597))) (node (node (lf 87046201075363972919820304) (lf 15033171992) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564270279) (lf 9371999926323713490988) (lf 14564270279) (lf 14564270279)) (node (lf 16040730801) (lf 738671705165299720) (lf 16040730801) (lf 16040730801)) (node (lf 3473789) (lf 738678303980027936) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 2684551179) (lf 118757993725984) (lf 548883)) (node (lf 11476967587) (lf 1026940568519524376) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 12214517814) (lf 6376005711) (lf 6376005711)) (node (lf 135255098540210) (lf 909811792090447880) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 80999653353768227677749252) (lf 900814492534374444) (lf 8191237165519779430438) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 8486403079600620503068) (lf 59926672416781) (lf 59926672416781)) (node (lf 136904298930389) (lf 8486511185782886891584) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 16643981319) (lf 999917877686157380) (lf 14161191059)) (node (lf 34638307581975) (lf 1026926274868150312) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321425) (lf 139653010145376) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 7674539170375017906196) (lf 3391797) (lf 3391797))) (node (node (lf 1279039888305635348) (lf 1144000075715018776) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 9150449846254446313516) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084363) (lf 8486529217773582450784) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 972868789043773462) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 119852807421963) (lf 8191102056431446442020) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 774704900767809564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 981884780365398070) (lf 16040714439) (lf 16040714439)) (node (lf 17114783927) (lf 882796790993436680) (lf 17114783927) (lf 17114783927))) (node (node (lf 385055) (lf 100064618528822) (lf 999900284157935664) (lf 385055)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825607806998102042) (lf 8486457146985404858440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227925) (lf 972865489837752332) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670547) (lf 119855827861590) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 15435874344) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772459235) (lf 1144030862041071700) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 738671706910261268) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 864791188308672536) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 139649520484396) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 82471626653704) (lf 7315742821) (lf 7315742821)) (node (lf 3506539) (lf 972886381230080022) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 118758262161444) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 7822194192156302082076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 8634103147273783115830) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 122058139484168) (lf 1007725) (lf 1007725))) (node (node (lf 1695903) (lf 105562176667712) (lf 122058139484222) (lf 1695903)) (node (lf 26941189365801) (lf 9150611967044938924060) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159933780124) (lf 9371954905720602493000) (lf 123159933780124) (lf 123159933780124)) (node (lf 3375389) (lf 828759097855049740) (lf 3375389) (lf 3375389))) (node (node (lf 84023517546408279848181766) (lf 1144034161180262490) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 139646433148968) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369543845) (lf 9372062998708729348180) (lf 15369543845) (lf 15369543845)) (node (lf 3195211) (lf 7305703368091958116372) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 1035933474257109016) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 8634058105779951190060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 118760544362566) (lf 16040943823) (lf 16040943823)) (node (lf 3408249) (lf 828753601236353050) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926082057) (lf 105562176487464) (lf 828759099599880230) (lf 40134926082057)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 14295916741) (lf 125357211287616) (lf 14295916741) (lf 14295916741)) (node (lf 3187075) (lf 5682263784414951669772) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 981894675969933323) (lf 999913478834339920) (lf 14026940557)) (node (lf 1466419) (lf 1116987273641295912) (lf 1466419) (lf 1466419)) (node (lf 140202833862815) (lf 15033172054) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 999917873928060940) (lf 3326247) (lf 3326247))) (node (node (lf 10404098780955983101962) (lf 1144042956669141003) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115221553312) (lf 1117019159478976552) (lf 106115221553312) (lf 106115221553312)) (node (lf 15503777959) (lf 1144040757645852758) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 7674737328758622568468) (lf 3359063) (lf 3359063))) (node (node (lf 106113677893777) (lf 16643981336) (lf 106113677893777) (lf 106113677893777)) (node (lf 972891882211819716) (lf 864791189785149494) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974947) (lf 81368021368840) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 8781388857392947822624) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 105562176487448) (lf 8191237162221244547104) (lf 1138821)) (node (lf 12013854883) (lf 1144034160575987736) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 126456051843126) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 891800691847462920) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 1008900880973791243) (lf 8191291208715307974694) (lf 95118293082253)) (node (lf 11068532857727317475340) (lf 10469687324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159866671304) (lf 9371972915721065496640) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 17046757502) (lf 972891882009526342) (lf 12013756563)) (node (lf 101717107957927) (lf 13422362664) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025113761) (lf 139653278580836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 6125039689778361270292) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 116553870016536) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868501719538221060) (lf 8043681230626878980140) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 109412288176133265261609002) (lf 9150621011627589025888) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 8191147084731138834454) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 126452897726488) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 125355869642914) (lf 954848888546983964) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750363153) (lf 1116992771199778870) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 101166881308680) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 1008906378532012043) (lf 7305793455477668479024) (lf 1187979)) (node (lf 4228243499) (lf 1116978477548617756) (lf 4228243499) (lf 4228243499)) (node (lf 14698504347) (lf 1008916274136924232) (lf 14698504347) (lf 14698504347)) (node (lf 3277079) (lf 7453223273088327909388) (lf 3277079) (lf 3277079))) (node (node (lf 116558702747794) (lf 126452897726550) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 116554004594728) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772442819) (lf 9150566961834990714964) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 981884780365135896) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 9150539918246993887276) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 118757323137046) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244399) (lf 999917874599149590) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1105927) (lf 85767678558219) (lf 8191237164420267802660) (lf 1105927)) (node (lf 1035923583015338118) (lf 8633850931400998748188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 9150639002936354357302) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 114354578505736) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 1026926277217255488) (lf 118760410644548) (lf 1140957193)) (node (lf 11215908654132681343016) (lf 9371999917527620468764) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825498701915) (lf 9371981927318366765128) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 118759604977676) (lf 3522845) (lf 3522845))) (node (node (lf 100065692762246) (lf 1053965467167572064) (lf 100065692762246) (lf 100065692762246)) (node (lf 11732696719620923834398) (lf 1053962166686400552) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029808136231) (lf 1053962166686400598) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 891813891221798932) (lf 3178833) (lf 3178833))) (node (node (lf 53328528777241) (lf 13422362648) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 8486511174787770613804) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718415) (lf 666609712007053320) (lf 17114718415) (lf 17114718415)) (node (lf 3506553) (lf 882806692369694746) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869319544422404) (lf 116557292929064) (lf 882806693175001126) (lf 79791760605869319544422404)) (node (lf 11611234467) (lf 864776896133988380) (lf 11611234467) (lf 11611234467)) (node (lf 119311307415701) (lf 139650862661696) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293443) (lf 6272559594774731063308) (lf 3293443) (lf 3293443))) (node (node (lf 936845490254913676) (lf 1117002667811340360) (lf 936856480001851454) (lf 936845490254913676)) (node (lf 1499315) (lf 100061329932328) (lf 1499315) (lf 1499315)) (node (lf 1008928926708908190) (lf 16643981398) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 6124994653782087483412) (lf 3244331) (lf 3244331))) (node (node (lf 10537361555) (lf 819740897712504856) (lf 10537361555) (lf 10537361555)) (node (lf 5033730115) (lf 7379517379178834346028) (lf 5033730115) (lf 5033730115)) (node (lf 16711999717) (lf 8486511200076538052698) (lf 16711999717) (lf 16711999717)) (node (lf 3359067) (lf 8191291198819703324692) (lf 3359067) (lf 3359067))) (node (node (lf 1008894837821505680) (lf 1026937269984591896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 8486367065097252634678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 936830091722391560) (lf 1007699) (lf 1007699)) (node (lf 3506559) (lf 972868789714862112) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 9060401163) (lf 972874287273082912) (lf 155653)) (node (lf 1335331) (lf 119852807929880) (lf 1335331) (lf 1335331)) (node (lf 1053955576127045770) (lf 8265042165009354391606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13651140118577370775602) (lf 882787994900283400) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 352267) (lf 125351036780555) (lf 999900283486847014) (lf 352267)) (node (lf 8633859947400709554314) (lf 9371810766343270563868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834326425623) (lf 1008911876090413120) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251))) (node (node (lf 5570207763) (lf 704523) (lf 122060286967870) (lf 5570207763)) (node (lf 3422855189) (lf 1053942375476805672) (lf 3422855189) (lf 3422855189)) (node (lf 1843297) (lf 128657491050586) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 972859992816402452) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 85767678558232) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8486322023603420708908) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 9150612001129799385178) (lf 2040037) (lf 2040037)) (node (lf 3539291) (lf 8191075027137100775446) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335431) (lf 196619) (lf 972891879459389472) (lf 1335431)) (node (lf 1351717) (lf 1144037459110920216) (lf 1351717) (lf 1351717)) (node (lf 14027448519) (lf 8043735279319965663286) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 882795691481792520) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907479523466) (lf 864791188308672523) (lf 118759605223466) (lf 774704907479523466)) (node (lf 96768634470564) (lf 136349911810076) (lf 96768634470564) (lf 96768634470564)) (node (lf 1794139) (lf 119860189937736) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 6051252709085342334988) (lf 3162383) (lf 3162383))) (node (node (lf 1946361877) (lf 1026937269984591883) (lf 8781650087062056714310) (lf 1946361877)) (node (lf 100617327796375) (lf 1053952271081603112) (lf 100617327796375) (lf 100617327796375)) (node (lf 1013431976446263456) (lf 139653681234026) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162431) (lf 972865490374623252) (lf 3162431) (lf 3162431))) (node (node (lf 10537361549) (lf 139646432772120) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182341) (lf 11543429164) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411765419) (lf 9371981942711529554020) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359079) (lf 118759605059606) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630618117) (lf 139646432641035) (lf 882806693040783396) (lf 4630618117)) (node (lf 56627600613411) (lf 1035913683047612444) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027448521) (lf 8634058111277509328950) (lf 14027448521) (lf 14027448521)) (node (lf 16712130745) (lf 118759067353096) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302667) (lf 1116992772206690358) (lf 972886382974910512) (lf 1302667)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 8265123239698251857992) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 972868788372684812) (lf 3490073) (lf 3490073))) (node (node (lf 47830433718291) (lf 139646433148939) (lf 47830433718291) (lf 47830433718291)) (node (lf 1458346) (lf 1117009263874179112) (lf 1458346) (lf 1458346)) (node (lf 55531981545509) (lf 8486529211176512684116) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211591) (lf 828753600833699860) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 900825483422728216) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 1035922479141011500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 891803993939427366) (lf 69826438291503) (lf 69826438291503)) (node (lf 3482023) (lf 7231844337501482516506) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 972891879727824932) (lf 1237127)) (node (lf 22542605918217) (lf 100066027552796) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 8043681241621995257920) (lf 1744981) (lf 1744981)) (node (lf 140204310388959) (lf 118760543928328) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288473609) (lf 13422362631) (lf 118760544862278) (lf 3288473609)) (node (lf 11879702701) (lf 11543085096) (lf 11879702701) (lf 11879702701)) (node (lf 69825364451415) (lf 123159530176596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 7674737324360576057356) (lf 3326241) (lf 3326241))) (node (node (lf 18143619768329) (lf 1144037459110920203) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028272) (lf 1053965465221333032) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012120989734) (lf 1053965465221333078) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342673) (lf 1071957876316946452) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293657) (lf 1144024264971190296) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490512069) (lf 9371972904725949218860) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 675621309442588680) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3391869) (lf 7674737332057157451802) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 85770966892568) (lf 118759605141536) (lf 286731)) (node (lf 3422871587) (lf 136347495612440) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 999881586956746760) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 136348770959400) (lf 7305793449980110340134) (lf 1400971)) (node (lf 24741897609229) (lf 8043681221830785957916) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 8486484164185122619456) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 8191020978444014092300) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 15301640203) (lf 8781541999571487998020) (lf 10134659219)) (node (lf 20669825044) (lf 954868679756480552) (lf 20669825044) (lf 20669825044)) (node (lf 1585320401457250336) (lf 126458870415456) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260721) (lf 828747003763834900) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 1035913683047514136) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8043645201829859950636) (lf 14161600707) (lf 14161600707)) (node (lf 136354878750920) (lf 9150639022727563657306) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375457) (lf 8191093041535610290198) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 9060401176) (lf 7305658340891777351716) (lf 1597579)) (node (lf 2751766533) (lf 1144040757645852696) (lf 2751766533) (lf 2751766533)) (node (lf 14966972619) (lf 8634031089679745056822) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 118758261948424) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 12214255627) (lf 891813893100847152) (lf 385041)) (node (lf 96768634421388) (lf 8412670146501176623132) (lf 96768634421388) (lf 96768634421388)) (node (lf 12765696389844703002650) (lf 128656283091016) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293455) (lf 7305631306099873546252) (lf 3293455) (lf 3293455))) (node (node (lf 1946329093) (lf 1117009263874179083) (lf 999917878491463760) (lf 1946329093)) (node (lf 1107986675685277846) (lf 14630469672) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7181492323) (lf 1026937269984608340) (lf 7181492323) (lf 7181492323)) (node (lf 3326271) (lf 6272631656766815633428) (lf 3326271) (lf 3326271))) (node (node (lf 10537312397) (lf 94563771711512) (lf 10537312397) (lf 10537312397)) (node (lf 8412670170696942895236) (lf 126455380754476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857655943338) (lf 9372063008604333998182) (lf 130857655943338) (lf 130857655943338)) (node (lf 3391851) (lf 972885281718435862) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 900805696441352220) (lf 999900283352629284) (lf 10000375941)) (node (lf 56628540203047) (lf 6715389547731715719196) (lf 56628540203047) (lf 56628540203047)) (node (lf 1008921229322158224) (lf 8486511180285328752694) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 111063023042568) (lf 1040507) (lf 1040507))) (node (node (lf 1433735) (lf 900825483422728203) (lf 108863999754302) (lf 1433735)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 1843413) (lf 9371927884122838220872) (lf 1843413) (lf 1843413)) (node (lf 3277083) (lf 972870987395973132) (lf 3277083) (lf 3277083))) (node (node (lf 47832447049751) (lf 1035947770123173978) (lf 47832447049751) (lf 47832447049751)) (node (lf 11946770586) (lf 125351037157416) (lf 11946770586) (lf 11946770586)) (node (lf 1603336999258325028) (lf 9371981933915436531796) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 981890277923356696) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 8265123224305089069100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110621361574202983892762670) (lf 122058139721822) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506547) (lf 972865490777276442) (lf 3506547) (lf 3506547)))) (node (node (node (lf 40133852209157) (lf 94560953106443) (lf 1071975469576732708) (lf 40133852209157)) (node (lf 1333088032240467976) (lf 8264961085922410414108) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531270608053633044) (lf 12885606464) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114710238) (lf 122060286967816) (lf 17114710238) (lf 17114710238))) (node (node (lf 5436219409) (lf 954873081494143048) (lf 118760813297738) (lf 5436219409)) (node (lf 11879686289) (lf 1008900880973791272) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195727) (lf 136353669906516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 8191264172823892541452) (lf 3227943) (lf 3227943))) (node (node (lf 1261025489527685128) (lf 1117019160485757030) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953518256) (lf 1053967664244621352) (lf 12953518256) (lf 12953518256)) (node (lf 16040911015) (lf 1053967664244621398) (lf 16040911015) (lf 16040911015)) (node (lf 3473749) (lf 7674728321559367811092) (lf 3473749) (lf 3473749))) (node (node (lf 87046201075363972919787536) (lf 15301640216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119311039013061) (lf 9372062976718496792620) (lf 119311039013061) (lf 119311039013061)) (node (lf 1712305) (lf 747678904554258440) (lf 1712305) (lf 1712305)) (node (lf 3506557) (lf 7305649331493499338784) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 94560952975371) (lf 7305793446681575456800) (lf 548899)) (node (lf 12013838499) (lf 1035947767908483096) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 119858981978166) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 118757590777864) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 900814488306286603) (lf 7674737338654227218470) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 8633977032190565351452) (lf 59926403915789) (lf 59926403915789)) (node (lf 136903762026697) (lf 8634085138372831739968) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 16644104312) (lf 1071975471724216388) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1035933474257109032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321377) (lf 126459138850916) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 972862191839690772) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635340) (lf 94560953106456) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8338874188302428700867) (lf 109962706092076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 8634103170363527299168) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 8191102048734865047574) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 123151744958475) (lf 7453250307880231714852) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 864776894657396764) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1008906378532274230) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 891803990382395400) (lf 16577781943) (lf 16577781943))) (node (node (lf 647199) (lf 100061329932299) (lf 1071957878195994672) (lf 647199)) (node (lf 4228259887) (lf 9371900838335818137628) (lf 4228259887) (lf 4228259887)) (node (lf 14967070923) (lf 8634031099575349706824) (lf 14967070923) (lf 14967070923)) (node (lf 3162391) (lf 6125057699778824273932) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670533) (lf 123154362794070) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 15704342568) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 8265123246295321624660) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 7231862348601457147924) (lf 3473729) (lf 3473729))) (node (node (lf 2214846487) (lf 900819985864507416) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 8412670155297269645356) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315742765) (lf 101165002874900) (lf 7315742765) (lf 7315742765)) (node (lf 3539307) (lf 8191246163922941165590) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221666949) (lf 954848891969896476) (lf 999889283538468900) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 9150611981338590085174) (lf 6107619411) (lf 6107619411)) (node (lf 25502367852) (lf 130854232637448) (lf 25502367852) (lf 25502367852))) (node (node (lf 1695919) (lf 105558888153099) (lf 891820490707484740) (lf 1695919)) (node (lf 35737416622121) (lf 9371972895929856196636) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826911) (lf 9150611991234194735176) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 7453277316283856453644) (lf 3391773) (lf 3391773))) (node (node (lf 84023517546408279781031942) (lf 1144034160575987723) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956079) (lf 1008926169741606952) (lf 69823350956079) (lf 69823350956079)) (node (lf 125909249589412) (lf 1008926169741606998) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244363) (lf 972874286467776532) (lf 3244363) (lf 3244363))) (node (node (lf 35736342749213) (lf 1053947873035026456) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 9150566939844758159404) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 118760812798026) (lf 16040943791) (lf 16040943791)) (node (lf 3424633) (lf 972868789312208922) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79790579942186610048679940) (lf 109960223064104) (lf 7305703377987562766374) (lf 79790579942186610048679940)) (node (lf 10994466657705893576714) (lf 7379562406379015110684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916693) (lf 126456722931776) (lf 14295916693) (lf 14295916693)) (node (lf 3195139) (lf 5903624713299868942348) (lf 3195139) (lf 3195139))) (node (node (lf 11879587985) (lf 981894679258415176) (lf 122060287705182) (lf 11879587985)) (node (lf 450611) (lf 1144008871808172072) (lf 450611) (lf 450611)) (node (lf 140202699612367) (lf 15301640278) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408169) (lf 1071975467966119948) (lf 3408169) (lf 3408169))) (node (node (lf 85232590831888008332066826) (lf 1144050653854679160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115221553312) (lf 1144040757645852712) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143297191) (lf 1144042956669141078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 972886381095862292) (lf 3408215) (lf 3408215))) (node (node (lf 123708011454621) (lf 17046683672) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 8043645207327418089526) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 882786895388639240) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 828753601639006240) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 105557411430411) (lf 7674737335355692335136) (lf 1204357)) (node (lf 15235080355) (lf 1026943867054456856) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 128655075131446) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 936836688792256520) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 1026915282100977708) (lf 999917875672891430) (lf 95118293049477)) (node (lf 97318390292645) (lf 119857237147676) (lf 97318390292645) (lf 97318390292645)) (node (lf 136354476007636) (lf 9371981922920320254016) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 17046683659) (lf 8191291226307494019142) (lf 14161240211)) (node (lf 101717107957911) (lf 954873077803057192) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272273) (lf 128658296356966) (lf 15101272273) (lf 15101272273)) (node (lf 3359031) (lf 828750302298767380) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 123151745089560) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940559313576148996) (lf 8265042159511796252716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 109412288167125515646877738) (lf 9371981940512506298464) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 101165136592918) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 128651921014808) (lf 7453277329477995986980) (lf 2483101701)) (node (lf 1026915284114751620) (lf 85767678656540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502259728) (lf 1144014369366655030) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924214) (lf 882802288551657480) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1026920777309929479) (lf 7674728336952530599984) (lf 1187975)) (node (lf 7449468971) (lf 8265123215508996046876) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 1026930672914841672) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 972867688861040652) (lf 3293463) (lf 3293463))) (node (node (lf 116558232961156) (lf 136348502523990) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 981901273039798312) (lf 16644513974) (lf 16644513974)) (node (lf 15772442787) (lf 9371927890719907987540) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 972867689397911572) (lf 3195205) (lf 3195205))) (node (node (lf 4228112411) (lf 1008906378532012056) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 9371900847131911159852) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833839) (lf 118757591572506) (lf 61030076833839) (lf 61030076833839)) (node (lf 3260783) (lf 8781650060673777647638) (lf 3260783) (lf 3260783)))) (node (node (node (lf 73735) (lf 981870489734168604) (lf 7674737337554715590692) (lf 73735)) (node (lf 1035927981061849222) (lf 9150359765465805717532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 9371999931821271629878) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 14496022536) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214731789) (lf 1035933476472012864) (lf 999906881764573252) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 9372062967922403770396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690001999) (lf 9150639012831959007304) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178785) (lf 999900281742016524) (lf 3178785) (lf 3178785))) (node (node (lf 100066162565254) (lf 1053965465221333003) (lf 100066162565254) (lf 100066162565254)) (node (lf 96114251527134608588390430) (lf 1117012562409111592) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 65427854647335) (lf 1117012562409111638) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 909828289731313684) (lf 3211601) (lf 3211601))) (node (node (lf 35736342732817) (lf 981894675969933336) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535120437257) (lf 9150593961442522431532) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 693631310173929480) (lf 17114718383) (lf 17114718383)) (node (lf 3539321) (lf 891813891624452122) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605869320014209030) (lf 9060401192) (lf 891813892429758502) (lf 79791760605869320014209030)) (node (lf 129204227498147) (lf 8412580074508629049372) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295802005) (lf 8412670166292385923136) (lf 14295802005) (lf 14295802005)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1117002668079775816) (lf 936857579513495614) (lf 1204243)) (node (lf 12282388643) (lf 981884780365135912) (lf 12282388643) (lf 12282388643)) (node (lf 1144037465621479582) (lf 17046683734) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309867) (lf 828744804740546580) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 864776894657298456) (lf 14698127515) (lf 14698127515)) (node (lf 5033746499) (lf 100067101294636) (lf 5033746499) (lf 5033746499)) (node (lf 15504023753) (lf 8634085152666482901082) (lf 15504023753) (lf 15504023753)) (node (lf 3391835) (lf 999917874464931860) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453079196) (lf 1035944469373550616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 129206509461699) (lf 9150449851752004452406) (lf 129206509461699) (lf 129206509461699)) (node (lf 1007667) (lf 118757188075528) (lf 1007667) (lf 1007667)) (node (lf 3539327) (lf 8191102054232423186464) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 882806692772347936) (lf 286725)) (node (lf 2617548835) (lf 123151745466392) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212746) (lf 8412616117599299239990) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023651) (lf 891795194289242120) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 126453166161960) (lf 1071957877524906022) (lf 614411)) (node (lf 1417261) (lf 109961632350236) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1026926274868330560) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 14630469643) (lf 1071978764487606334) (lf 1812127763)) (node (lf 20669939748) (lf 1116992771199516712) (lf 20669939748) (lf 20669939748)) (node (lf 53332689952801) (lf 136354072559706) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 8191029990041315360788) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 981870486713761816) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 9150404810258172526636) (lf 14161584323) (lf 14161584323)) (node (lf 1876169) (lf 9371972930014716657754) (lf 1876169) (lf 1876169)) (node (lf 3277151) (lf 828752501456273430) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 1138712) (lf 999917875270238240) (lf 1597575)) (node (lf 2751766563) (lf 1035953265466703896) (lf 2751766563) (lf 2751766563)) (node (lf 14966989007) (lf 8265096208204882935862) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 891802890870751240) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907278172292) (lf 900819990092513334) (lf 7674737340853250474026) (lf 774704907278172292)) (node (lf 792728653582860428) (lf 139648446742556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909840411) (lf 123158724870216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 6125039685380314759180) (lf 3211535) (lf 3211535))) (node (node (lf 46731190542357) (lf 1035944471588290644) (lf 972891882277961802) (lf 46731190542357)) (node (lf 135801968320663) (lf 1117002666804314152) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859683) (lf 139654620758136) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 8191075026037589147668) (lf 3244351) (lf 3244351))) (node (node (lf 88521223348365) (lf 900814488306286616) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276696404162) (lf 119858310889516) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 129207851638955) (lf 9150639028225121796196) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408231) (lf 999900282413105174) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483200005) (lf 819740903148535836) (lf 891813892295540772) (lf 2483200005)) (node (lf 56628003282983) (lf 1053928081825529884) (lf 56628003282983) (lf 56628003282983)) (node (lf 15101206729) (lf 9150566945342316298294) (lf 15101206729) (lf 15101206729)) (node (lf 136905775325369) (lf 12348538888) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433739) (lf 1144014369970962486) (lf 972891880533131312) (lf 1433739)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 1843419) (lf 8486484168583169130568) (lf 1843419) (lf 1843419)) (node (lf 3162395) (lf 8191102043237306908684) (lf 3162395) (lf 3162395))) (node (node (lf 30238650343447) (lf 1008926169741606919) (lf 30238650343447) (lf 30238650343447)) (node (lf 1458330) (lf 1144030862041055272) (lf 1458330) (lf 1458330)) (node (lf 59930162274341) (lf 8634103163766457532500) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227975) (lf 7305658332095684329492) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 12885426200) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 1053936877918928940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 936839990213214246) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359091) (lf 7305631313796454940698) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 8191291207615796346916) (lf 1368199)) (node (lf 26940786663433) (lf 7822239228152575868956) (lf 26940786663433) (lf 26940786663433)) (node (lf 186922681647172) (lf 8265042170506912530496) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204243271902) (lf 999907975236206600) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5435957257) (lf 13422878792) (lf 999907981276201030) (lf 5435957257)) (node (lf 12953460911) (lf 954857684640038952) (lf 12953460911) (lf 12953460911)) (node (lf 105784551419033653416149022) (lf 125358553464916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309861) (lf 972886380558991372) (lf 3309861) (lf 3309861))) (node (node (lf 18143619751945) (lf 1053967664244621323) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 1117015860944044072) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007367) (lf 1117015860944044118) (lf 15504007367) (lf 15504007367)) (node (lf 3375445) (lf 936830091722735636) (lf 3375445) (lf 3375445))) (node (node (lf 87045020344130017658339344) (lf 14227767320) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119311039013063) (lf 9371981911925203976236) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958097) (lf 693635708220506120) (lf 1958097) (lf 1958097)) (node (lf 3416479) (lf 972886381498515482) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 85763786211339) (lf 999900283084193824) (lf 548875)) (node (lf 6644097059) (lf 139646433148952) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 9371846809433940754486) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 720660604922314760) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 139647037456424) (lf 7674728331454972461094) (lf 1663115)) (node (lf 26941055082509) (lf 8265042150715703230492) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419007622332438) (lf 9150566950839874437184) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 8781316788803793485836) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 15435874315) (lf 972891881875308612) (lf 10403094675)) (node (lf 1499191) (lf 981890277923356712) (lf 1499191) (lf 1499191)) (node (lf 193520556703776) (lf 128657893703776) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309873) (lf 7231817312605183361044) (lf 3309873) (lf 3309873))) (node (node (lf 10477894764999764770828) (lf 1053928081825431576) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 8265006130714777223212) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 9371999951612480929882) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 5771558923) (lf 7453232293481722200100) (lf 1335443)) (node (lf 6778331173) (lf 1144042956669141016) (lf 6778331173) (lf 6778331173)) (node (lf 16040714443) (lf 9150539923744552026166) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 999889283538255880) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 954863185621057590) (lf 936849889374634032) (lf 647185)) (node (lf 1433647) (lf 8486457122796149047324) (lf 1433647) (lf 1433647)) (node (lf 12765696389844702937114) (lf 136352864600136) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 7453205258689818394636) (lf 3326223) (lf 3326223))) (node (node (lf 5704491029) (lf 1144030862645379156) (lf 8781650092559614853200) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 15033172008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024067) (lf 1053958868151484500) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 981879282806915096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276495052932) (lf 128654404042796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129207784521898) (lf 9372063010803357253738) (lf 129207784521898) (lf 129207784521898)) (node (lf 3441003) (lf 8191237156723686408214) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 1071957877390688292) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 7379472334386467536924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 9150593966940080570422) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 114361557975048) (lf 1007723) (lf 1007723))) (node (node (lf 1695879) (lf 12885426187) (lf 114361557975102) (lf 1695879)) (node (lf 16040452263) (lf 8486529180390187106332) (lf 16040452263) (lf 16040452263)) (node (lf 1843357) (lf 8412724213885960978504) (lf 1843357) (lf 1843357)) (node (lf 3293467) (lf 8191120057635816423436) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 1117012563415990362) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 126450683002920) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789637) (lf 9150639019429028773972) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 828755799856988180) (lf 3408201) (lf 3408201))) (node (node (lf 14966579355) (lf 1008911876090232856) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 8412697176895033917484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 118760410144836) (lf 16040943847) (lf 16040943847)) (node (lf 3252619) (lf 7453223280784909303834) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 100064618266664) (lf 8781650068370359042084) (lf 22541666230281)) (node (lf 1333091880732508168) (lf 8412535038512355262492) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 186922681532436) (lf 119859653066816) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204243271902) (lf 130856380121096) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805715085) (lf 109960223178824) (lf 1071967774337515594) (lf 10805715085)) (node (lf 12953460881) (lf 1035922479140667432) (lf 12953460881) (lf 12953460881)) (node (lf 140202833862875) (lf 139652204838996) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260711) (lf 8781559983183671934988) (lf 3260711) (lf 3260711))) (node (node (lf 1261025489527668744) (lf 1117019160754192486) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953518240) (lf 1117018059967332392) (lf 12953518240) (lf 12953518240)) (node (lf 16577781959) (lf 1117018059967332438) (lf 16577781959) (lf 16577781959)) (node (lf 3490133) (lf 972885281584218132) (lf 3490133) (lf 3490133))) (node (node (lf 106113677910173) (lf 15435874328) (lf 106113677910173) (lf 106113677910173)) (node (lf 14564270277) (lf 7379562420672666271798) (lf 14564270277) (lf 14564270277)) (node (lf 15973613744) (lf 792714901499052040) (lf 15973613744) (lf 15973613744)) (node (lf 3539325) (lf 972867690203217952) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266648) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1053962166686400536) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 123157516910646) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 101165807435784) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887652990688889487364) (lf 11543085067) (lf 972886382303821862) (lf 9887652990688889487364)) (node (lf 11068262641749675245580) (lf 9150485866255372320796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136904298930377) (lf 9150593972437638709312) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 828747003226963980) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 16643981323) (lf 8781650085962545086532) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1116998268757737512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025179345) (lf 128658162139236) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 8781343814799604269076) (lf 3473717) (lf 3473717))) (node (node (lf 1279038238836817932) (lf 105557411561496) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 7822320301741961707564) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 9150612004428334268512) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539297) (lf 7305703369191469744150) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 125351036649479) (lf 972870989006585892) (lf 1089541)) (node (lf 125905692565637) (lf 900805692213231644) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 1026920777310191670) (lf 1712209) (lf 1712209)) (node (lf 1144050661371723958) (lf 936839987327189000) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647215) (lf 981884783385329718) (lf 891809487940730928) (lf 647215)) (node (lf 7449485359) (lf 981870486714236956) (lf 7449485359) (lf 7449485359)) (node (lf 14967070875) (lf 9150539933640156676168) (lf 14967070875) (lf 14967070875)) (node (lf 3211543) (lf 6272631652368769122316) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 123151745466379) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 16643981352) (lf 12886417590) (lf 12886417590)) (node (lf 15369789603) (lf 8412697198885266473044) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 7305649324896429572116) (lf 3506497) (lf 3506497))) (node (node (lf 4228128799) (lf 12214255640) (lf 4228128799) (lf 4228128799)) (node (lf 56629748359235) (lf 8486457131592242069548) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693613) (lf 936830094608564244) (lf 7315693613) (lf 7315693613)) (node (lf 3162479) (lf 972891878788300822) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221798021) (lf 954848888546885643) (lf 7305793448880598712356) (lf 13221798021)) (node (lf 127005338427555) (lf 8412490002516081475612) (lf 127005338427555) (lf 127005338427555)) (node (lf 5839151171) (lf 9371972910223507357750) (lf 5839151171) (lf 5839151171)) (node (lf 2089087) (lf 107756703432712) (lf 2089087) (lf 2089087))) (node (node (lf 7600842271574581133446) (lf 981890277923356683) (lf 909834889216999492) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 9150620974244193681436) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690034775) (lf 9371972920119112007752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 972874285930905612) (lf 3440925) (lf 3440925))) (node (node (lf 819742003734659206) (lf 1026943869403299936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956063) (lf 1026940568519524392) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 1026940568519524438) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 101165002375188) (lf 3293515) (lf 3293515))) (node (node (lf 53328528793625) (lf 1116998268757737496) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120453701) (lf 9371927868729675431980) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 122060287205470) (lf 17114718439) (lf 17114718439)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 1105960) (lf 972874287675736102) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 105563585773596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564368581) (lf 128655746220096) (lf 14564368581) (lf 14564368581)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619))) (node (node (lf 14027071633) (lf 1008916276754251848) (lf 130856380727406) (lf 14027071633)) (node (lf 417827) (lf 12214255656) (lf 417827) (lf 417827)) (node (lf 140202699612319) (lf 15435874390) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 8781650055176219508748) (lf 3457321) (lf 3457321))) (node (node (lf 10404368998033136959498) (lf 85764591550488) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1597507) (lf 1144042956669141032) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1144050653250650198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 8191246162823429537812) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454609) (lf 116554004594712) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175256455500754599946) (lf 8265006136212335362102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 891794094777597960) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 7305658338692754096160) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 109960223064088) (lf 972886381901168672) (lf 1335429)) (node (lf 12013887651) (lf 1035951066443415576) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 136351656640566) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 118757993480200) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 1026915279751708683) (lf 1071975469710950438) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 125354795368476) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354006204616) (lf 9371999937318829768768) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260685) (lf 7674539165976971395084) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 116557292945492) (lf 8781587036667273412678) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 109956934729768) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272225) (lf 136354877866086) (lf 15101272225) (lf 15101272225)) (node (lf 3408183) (lf 7231844334202947633172) (lf 3408183) (lf 3408183))) (node (node (lf 10805813403) (lf 125351036780568) (lf 10805813403) (lf 10805813403)) (node (lf 125908377182403) (lf 8633977040986658373676) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176132714901618730) (lf 9371999954911015813216) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457381) (lf 882806692101259286) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 136348502523928) (lf 972874287541518372) (lf 4630585349)) (node (lf 125355399856260) (lf 981870486713860124) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513254010252492816) (lf 8265123229802647207990) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 25233924214) (lf 891809487940616200) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 1026920779659116598) (lf 972885283463266352) (lf 1302673)) (node (lf 4228243495) (lf 8412697168098940895260) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 1035937872303800392) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 8781388846397831544844) (lf 3326231) (lf 3326231))) (node (node (lf 954848892909928580) (lf 136347495612427) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1008922871206674472) (lf 136352328261814) (lf 136352328261814)) (node (lf 8634112179769926238370) (lf 8412724220483030745172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 8191093040436098662420) (lf 3227973) (lf 3227973))) (node (node (lf 6375596059) (lf 1026920777309929496) (lf 6375596059) (lf 6375596059)) (node (lf 56630687948871) (lf 981879282807259180) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324303) (lf 747685507328426016) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 6051252716781923729434) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 981870486713761803) (lf 972886382169604132) (lf 188423)) (node (lf 1035927981531652230) (lf 9371720694350722990108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569923) (lf 9372062982216054931510) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 122052099424264) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288473613) (lf 1116998269764829248) (lf 1071964475802632260) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 819749693805658152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701911) (lf 9372062992111659581512) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211553) (lf 909804095509348364) (lf 3211553) (lf 3211553))) (node (node (lf 819742003734659206) (lf 1117015861950873696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732696719070564040734) (lf 1144034160575987752) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13208400242012121219142) (lf 1144034160575987798) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 936849887495585812) (lf 3244369) (lf 3244369))) (node (node (lf 53328528777233) (lf 1008916274136809496) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477224663142154308) (lf 9371954890327439704108) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203773485287) (lf 720652908340805640) (lf 140203773485287) (lf 140203773485287)) (node (lf 3187075) (lf 936849887898239002) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 119855827861544) (lf 909828290939273254) (lf 1138699)) (node (lf 15772000427) (lf 8486367050803601473564) (lf 15772000427) (lf 15772000427)) (node (lf 972894631594852500) (lf 8634031095177303195712) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326211) (lf 828743704692031500) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 1144024265575612488) (lf 118760543928382) (lf 1543675923)) (node (lf 12282388627) (lf 1008906378532012072) (lf 12282388627) (lf 12282388627)) (node (lf 9371954918371161129118) (lf 123159932829786) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326251) (lf 7231799298206673846292) (lf 3326251) (lf 3326251))) (node (node (lf 14698143899) (lf 900805692213133336) (lf 14698143899) (lf 14698143899)) (node (lf 5570617411) (lf 7822239236948668891180) (lf 5570617411) (lf 5570617411)) (node (lf 2040039) (lf 9150593986731289870426) (lf 2040039) (lf 2040039)) (node (lf 3440987) (lf 828750302432985110) (lf 3440987) (lf 3440987))) (node (node (lf 8265006124671624773776) (lf 1053958868151468056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314800843) (lf 9371810780636921724982) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 999880487445102600) (lf 811091) (lf 811091)) (node (lf 9059893259) (lf 7305676353091263610912) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 548869) (lf 136348502523915) (lf 891813892027105312) (lf 548869)) (node (lf 2885984291) (lf 125351037157400) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173196812426) (lf 8486403093894271664182) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023635) (lf 936831191234035720) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 128652189450280) (lf 118758396379174) (lf 1155211)) (node (lf 26941055131685) (lf 7822320292945868685340) (lf 26941055131685) (lf 26941055131685)) (node (lf 65426780905495) (lf 8265123235300205346880) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567))) (node (node (lf 3422740499) (lf 15033491552) (lf 972886384317087812) (lf 3422740499)) (node (lf 20669939732) (lf 900825483422728232) (lf 20669939732) (lf 20669939732)) (node (lf 193520556818512) (lf 139652607492186) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 6051225691885624573972) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 1008892084880637976) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 7379562415175108132908) (lf 15235326147) (lf 15235326147)) (node (lf 16711983305) (lf 9150621008329054142554) (lf 16711983305) (lf 16711983305)) (node (lf 3318163) (lf 738672806421889046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 116557292929048) (lf 1071975469308297248) (lf 1204363)) (node (lf 3020234789) (lf 1053967664244621336) (lf 3020234789) (lf 3020234789)) (node (lf 16040730831) (lf 8412670160794827784246) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 909817289648668680) (lf 7986667575) (lf 7986667575))) (node (node (lf 139275) (lf 900819985864507403) (lf 101166881423408) (lf 139275)) (node (lf 96768634470540) (lf 954848888681562140) (lf 96768634470540) (lf 96768634470540)) (node (lf 50033349713947) (lf 125357748158536) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 828750301761896460) (lf 3244303) (lf 3244303))) (node (node (lf 1677893637) (lf 1053958868151468043) (lf 999917878088810570) (lf 1677893637)) (node (lf 828762948696850582) (lf 14227767336) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6913040483) (lf 981901273039814740) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8781370836397368541204) (lf 3277119) (lf 3277119))) (node (node (lf 10805813397) (lf 11543085080) (lf 10805813397) (lf 10805813397)) (node (lf 954873085387358340) (lf 123156845821996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130857656139978) (lf 9371999957110039068772) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457383) (lf 7305793441184017317910) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 819740897712504843) (lf 936849888569327652) (lf 4630683653)) (node (lf 56628540153895) (lf 1116978477548240924) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399313) (lf 9371927874227233570870) (lf 14027399313) (lf 14027399313)) (node (lf 16711884985) (lf 107764488110088) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695883) (lf 1144014369366392843) (lf 999917876343980080) (lf 1695883)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 1794261) (lf 8634058121173113978952) (lf 1794261) (lf 1794261)) (node (lf 3195163) (lf 765688906628022284) (lf 3195163) (lf 3195163))) (node (node (lf 47830836387863) (lf 1008926169741606923) (lf 47830836387863) (lf 47830836387863)) (node (lf 1392794) (lf 119852807929896) (lf 1392794) (lf 1392794)) (node (lf 1603340847750594628) (lf 9150611997831264501844) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260743) (lf 7674593213570546450452) (lf 3260743) (lf 3260743))) (node (node (lf 10805829783) (lf 954868679756480536) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 1116987273641639980) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503584176538449985582) (lf 118758396878886) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391859) (lf 7453205266386399789082) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 1144000075715018763) (lf 8781587017975575740452) (lf 1630343)) (node (lf 26940786647049) (lf 819740899860201500) (lf 26940786647049) (lf 26940786647049)) (node (lf 186922681647124) (lf 9150485886046581620800) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114775790) (lf 118761215098888) (lf 17114775790) (lf 17114775790))) (node (node (lf 3288604689) (lf 13422362635) (lf 1071965575314260038) (lf 3288604689)) (node (lf 106114751766673) (lf 94563771711528) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424664121374) (lf 126458065109076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 8191246158425383026700) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527685140) (lf 1117018060974129252) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926222913568) (lf 1144037459110920232) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007335) (lf 1144037459110920278) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 118757188419604) (lf 3391829) (lf 3391829))) (node (node (lf 87046200935750735069642768) (lf 14630469656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027399367) (lf 9150638997438796218412) (lf 14027399367) (lf 14027399367)) (node (lf 1958065) (lf 720657306387382280) (lf 1958065) (lf 1958065)) (node (lf 3441021) (lf 828752502127362080) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 9060024344) (lf 891800691847708704) (lf 286739)) (node (lf 11208532131) (lf 1008926169741606936) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 116560447045686) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 101165404733448) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 139646432772107) (lf 972885282792177702) (lf 1155085)) (node (lf 59926672416805) (lf 8412616103305648078876) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709622493385) (lf 8412724209487914467392) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 15704342539) (lf 8191291225207982391364) (lf 12013707411)) (node (lf 30239992635415) (lf 1008911876090232872) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321433) (lf 136354475212896) (lf 15101321433) (lf 15101321433)) (node (lf 3375413) (lf 7305604288900155785236) (lf 3375413) (lf 3375413))) (node (node (lf 10477894764999764770828) (lf 1116978477548142616) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 8412580083304722071596) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084387) (lf 9372063002007264231514) (lf 61030211084387) (lf 61030211084387)) (node (lf 3440993) (lf 7305658333195195957270) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 119855827861528) (lf 972868789983297572) (lf 1597587)) (node (lf 6778363941) (lf 1144050653250650136) (lf 6778363941) (lf 6778363941)) (node (lf 14966972615) (lf 9371900852629469298742) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 101166210138120) (lf 17114783975) (lf 17114783975))) (node (node (lf 253963) (lf 954863182198259723) (lf 118759605272624) (lf 253963)) (node (lf 3288719403) (lf 8634031075386093895708) (lf 3288719403) (lf 3288719403)) (node (lf 12765696388194831515674) (lf 139651399532616) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195157) (lf 7674566187574735667212) (lf 3195157) (lf 3195157))) (node (node (lf 83418980732527781374738436) (lf 1144030862041055243) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986675685179542) (lf 15301640232) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15504023779) (lf 1117009263874195540) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 828752501322055700) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 1026915279751708696) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 136350985551916) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1071985919098699946) (lf 81372115009544) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457387) (lf 7674737329858134196246) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 10469212167) (lf 936838887815757860) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 94568469331996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 8486529194683838267446) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 14497021960) (lf 1007707) (lf 1007707))) (node (node (lf 1433759) (lf 954868679756480523) (lf 14497022014) (lf 1433759)) (node (lf 1450033) (lf 8634103132980131954716) (lf 1450033) (lf 1450033)) (node (lf 1745053) (lf 8634085142770878251080) (lf 1745053) (lf 1745053)) (node (lf 3326235) (lf 8781415867995595816972) (lf 3326235) (lf 3326235))) (node (node (lf 84023517438318590189256710) (lf 1117012562409111563) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211743) (lf 136347495612456) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789605) (lf 9371999948313946046548) (lf 15369789605) (lf 15369789605)) (node (lf 3162443) (lf 828759098391920660) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 1026926274868150296) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278150) (lf 8486484153190006341676) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718443) (lf 999906877670932548) (lf 17114718443) (lf 17114718443)) (node (lf 3375481) (lf 972867689800564762) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926016521) (lf 100059182333963) (lf 828755801064947750) (lf 40134926016521)) (node (lf 1333091880732491784) (lf 8633895967397272535068) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530437) (lf 123158187999296) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 981894675969933319) (lf 118761215950928) (lf 11879456909)) (node (lf 864788446912544912) (lf 1053936877918584872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862863) (lf 14630469718) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 972891878117212172) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1144040758250029158) (lf 1269787) (lf 1269787)) (node (lf 12953452704) (lf 1144039658134208552) (lf 12953452704) (lf 12953452704)) (node (lf 16577781927) (lf 1144039658134208598) (lf 16577781927) (lf 16577781927)) (node (lf 3539285) (lf 8191237155624174780436) (lf 3539285) (lf 3539285))) (node (node (lf 123708011454623) (lf 15704342552) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564335817) (lf 105565330604086) (lf 14564335817) (lf 14564335817)) (node (lf 1007735) (lf 101165002031112) (lf 1007735) (lf 1007735)) (node (lf 3359103) (lf 8191093047033168429088) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 100059182202891) (lf 972885282389524512) (lf 1106053)) (node (lf 11476983971) (lf 1117012562409111576) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 125356540198966) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 882793492458504200) (lf 8121147495) (lf 8121147495))) (node (node (lf 95117487743109) (lf 94563771711499) (lf 972891879862042662) (lf 95117487743109)) (node (lf 11068532859376786292772) (lf 116558702215196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1117015867454554312) (lf 8634103152771341254720) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 7231817308207136849932) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 16644137080) (lf 972888583474593862) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1144019866924613672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179297) (lf 136354743648356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506485) (lf 6051252713483388846100) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305586188) (lf 327704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042054213) (lf 900814489246040108) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261609034) (lf 9371972933313251541088) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375461) (lf 972874286601994262) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 125353386082328) (lf 828759099465662500) (lf 872488965)) (node (lf 94569074278532) (lf 10469310492) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412361) (lf 1035927976699150390) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 118758396182536) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 118759067467824) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1026906483659030556) (lf 3154468903) (lf 3154468903)) (node (lf 14698569931) (lf 981894675970048072) (lf 14698569931) (lf 14698569931)) (node (lf 3227927) (lf 7305649320498383061004) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 125351037157387) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 17046683688) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772475619) (lf 8634058127770183745620) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 7453223277486374420500) (lf 3522881) (lf 3522881))) (node (node (lf 6375612447) (lf 100061329932312) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 8634031084182186917932) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 118757188919316) (lf 1957999) (lf 1957999)) (node (lf 3211631) (lf 8191291199919214952470) (lf 3211631) (lf 3211631)))) (node (node (node (lf 882795696851353733) (lf 85770967367708) (lf 7674728330355460833316) (lf 882795696851353733)) (node (lf 819750800901554310) (lf 8486276978811053899804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698586323) (lf 9371981917422762115126) (lf 14698586323) (lf 14698586323)) (node (lf 69826975227999) (lf 108856349278216) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187857) (lf 1008911876090232843) (lf 936856486981271620) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 9150638988642703196188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690034767) (lf 9150620998433449492552) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490077) (lf 882806691430170636) (lf 3490077) (lf 3490077))) (node (node (lf 86871553228934) (lf 1035951068658057312) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732417495893667069982) (lf 1035947767908483112) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 56631493189671) (lf 1035947767908483158) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 882806691967041556) (lf 3342667) (lf 3342667))) (node (node (lf 35736342732825) (lf 1144019866924613656) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 8412724198492798189612) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 130856380227694) (lf 16040911023) (lf 16040911023)) (node (lf 3473785) (lf 7453277323980437848090) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 327691) (lf 101166210334758) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 7822284264148849655836) (lf 11745468587) (lf 11745468587)) (node (lf 14564368533) (lf 136352327729216) (lf 14564368533) (lf 14564368533)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 14027202705) (lf 1035937874518523976) (lf 891820483057057854) (lf 14027202705)) (node (lf 417811) (lf 954863182198259752) (lf 417811) (lf 417811)) (node (lf 1144037465621479630) (lf 15704342614) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195179) (lf 6051207677487115059220) (lf 3195179) (lf 3195179))) (node (node (lf 10671595675) (lf 774704900767711256) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 1144050653250650152) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 8412724223781565628506) (lf 1892581) (lf 1892581)) (node (lf 3490135) (lf 972891878654083092) (lf 3490135) (lf 3490135))) (node (node (lf 864779649745649808) (lf 981901273039798296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175328513094792527882) (lf 8412580088802280210486) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007715) (lf 909808493555515400) (lf 1007715) (lf 1007715)) (node (lf 3473791) (lf 7674593220167616217120) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 109955994812427) (lf 8191246169420499304480) (lf 1597573)) (node (lf 15235113123) (lf 1053965465221333016) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 139650191573046) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 999887084514967560) (lf 8523800663) (lf 8523800663))) (node (node (lf 702640716170477700) (lf 1053936877918584843) (lf 972874287944171562) (lf 702640716170477700)) (node (lf 95119232770189) (lf 126454307012636) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354476007624) (lf 116561655005256) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 972862191302819852) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 116554004594699) (lf 999917877820375110) (lf 1220629)) (node (lf 135802102669479) (lf 981894675969933352) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206689) (lf 139653412798566) (lf 15101206689) (lf 15101206689)) (node (lf 3424567) (lf 7305631310497920057364) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 126450682626072) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 9371846803936382615596) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407411962059) (lf 9372063005305799114848) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506533) (lf 891813891356016662) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409392645) (lf 136347495104523) (lf 8191147092427720228900) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1008892084880736284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1513262256791076880) (lf 8412697182392592056374) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3080313) (lf 909823886718533640) (lf 3080313) (lf 3080313))) (node (node (lf 1433745) (lf 1026920777309929483) (lf 8191237171017337569328) (lf 1433745)) (node (lf 7449468967) (lf 8486484144393913319452) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 1053952271081717832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 828753600296828940) (lf 3408153) (lf 3408153))) (node (node (lf 116558702747780) (lf 136348770959446) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644571321) (lf 1035944469373550632) (lf 16644571321) (lf 16644571321)) (node (lf 1876069) (lf 8634085149367948017748) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 8781388850795878055956) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 1035927976698888216) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 1008900880974135340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324271) (lf 101166076616740) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309935) (lf 6125039693076896153626) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 1008892084880637963) (lf 8191246171619522560036) (lf 319495)) (node (lf 8486322024707295297670) (lf 7084369465202851627036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 109964048269376) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 118760409694216) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5435957261) (lf 1144019867529101376) (lf 909835988728627270) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 864785690750451752) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332690001951) (lf 14227783764) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244321) (lf 118756651548684) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 1117015860944044043) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 1026943867054456872) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 1026943867054456918) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 118759605043220) (lf 3260753) (lf 3260753))) (node (node (lf 53330676293661) (lf 1026930672914726936) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 8634103141776224976940) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485263) (lf 909804095508938760) (lf 140203773485263) (lf 140203773485263)) (node (lf 3219847) (lf 118759605092378) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106507) (lf 123154362794024) (lf 936849888703545382) (lf 106507)) (node (lf 15772016811) (lf 8633941003393546321948) (lf 15772016811) (lf 15772016811)) (node (lf 52232641470535) (lf 9150539929242110165056) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 666609714825691148) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 14227767307) (lf 999907975236206654) (lf 1812111379)) (node (lf 1466531) (lf 1026920777309929512) (lf 1466531) (lf 1466531)) (node (lf 1144037465621381278) (lf 125358956118106) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391789) (lf 7305586274501646270484) (lf 3391789) (lf 3391789))) (node (node (lf 14698111123) (lf 10469212184) (lf 14698111123) (lf 14698111123)) (node (lf 6644359235) (lf 819749695953223724) (lf 6644359235) (lf 6644359235)) (node (lf 1892553) (lf 8486529214475047567450) (lf 1892553) (lf 1892553)) (node (lf 3473755) (lf 7305631311597431685142) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880453079184) (lf 1117009263874179096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314768067) (lf 109963377180726) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 1071938082556772360) (lf 811059) (lf 811059)) (node (lf 9060024331) (lf 828759099197227040) (lf 9060024331) (lf 9060024331)))))))
set_option maxRecDepth 524288 in
private def p37252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da353c6a70d1e01da955c571079d4aa6290844aa54f0f9422546ad8d5a02da952c65906b94a8e02d8163029d4a862ca83f8a53f02f4061809ea53b14148a6529b8d1e1d7233ac05b0ce949860b19260a5331a8c05b52978aee08e294ac241049d1f1e3f287c70c054a4e1c08479074d4a4602d8263007601ca947c2e906dd1c263478708a51b058c070826505621bba945c36105bd4a262828440a3fb19642e446ef80b648843c386ef049a003c00291fca443016c34986bb2441483e9078250a50f19641ad47278f7a1c9a8ffc0b723fe07aa901c015016e480c33946fb8f0e1bea942c10b250505660318158a507018c0e78156a4f706ec040927aa4fb018c085927c8e7b1f3439e528184220a9a93fc06324fb071c0ab474b8e5a1d2a93dc35702e21ca43c386cc8cff19fc05b5279809a0a7c93bc211046d1a9635280b6a4eb0da419f514d816e11048a686a2a4e703bc1775271a46e0792936c05b01b249b2937c637067d49b6048807524d71a3c34d526988a61354255526789aa365a8f4c06523d109ce0418272a4cb490c13486f50fad498e16a8366a4c3016c07081b303ca053435b86dea4bf15dc11e525d8c8e0cfa92dc7630e5a1a821e4c06708460e041e452598df61e1c34f525781de0a841775213810e03bc1509212a4ab1f4c39852538fa2490a4fec9fd024604a455749fd93fa04b44c65251858a095a927c63b249b194c3e887e50fc5492e38a86f58f861bd2924c06302160562923c4510d0947a616291e8a48b461c28452438c2a18ea3bdc7e50ef547568ea85088fa71f543e952418d5602da91fc7770f261fe23b3c7e50ecd48f60af83068cbf187c26e865e8d031a0432947ef8fe21fbc8ec523b884e035291cc2090ab2094a375c7cd0dd548de36f868f8f9a1a3a0adc06302b548ae02f8265245548d61af82dea467017405b921502a548c607a852103fd48be0468404a45b0c1490ed1d70c75028604380a08d331a6490e82daa45700e403952278fbe1a628f6d1ed05b5450e301865322861f12344c6890cbd47de2a4860323ee1e5a909c04d01391bde3ef86f6a41f484c37546e780be489a33fc6a30fba1a5a33dc74b016e19fc35646718dce1bbc338867b0d161d2490747458d4e02da33ac0b70d461a9c33886750d161d14907d20f00ed48a63e68744a44f0824127522586f612141e25223820a4842910c0730006053290fc09105ae1a6490ec7df0e0d486e04692198842035290bd215016d484690880b68d6f1f3435b52158d6e484e3e686a6a4231aa48b3814c8e1b19ec386520f800e0f02359c7dd0d65483602e803b01c2058c8f5c073016e47ac34546cb8f7a1b2a905c7410db54826043809ea3f347e4373520783720532902c7dd0dcd1b1e3ef86c68e831f743a052038fbe1a92900c6db03cd47d68fa86aaa3ff47ac36d46ed817a0bba0aac10b02a91ae635c87bd0dd947f60a6807323f71acc8fcc7dd0d151abe3ef86aea3ef1fc43e251f5849a47ce33d86eea3e31fcc3d5c7e50f55090637780b70cf61aaa11cc239003a09028f7c209049947b605b870523d71f7435151e9841e095a8f3c479027544ee89d8638a3cb019c1c083cca3c7007c01882368d131fbc34487e18fc2194a89ec61522791c862ea86668d0f1a1c39051e18432086c30851df848e3e42342c4670eda18f434287d8a3bb076428451db8c2e18e28ecc615237d475e3e887118fca1c428eac78f0d071a0c3e98638a3a71f4c341873106c5474633887590879473e31183b90911473606984fea39718b41998648a393457401951c78422013411d51c58c42197a8e1c1e306c91c6e3f8871aa383077c1b251bf8c96197a389c71306ca1a0c39851bd8fde1fc438751bb860e457e329915f0e2546e6179824706251f263e48602a36f1b543b4c7d50ed11de63bc87f10da146d63148666a3671c5c0b686c38d0a1b0a8d8c0711c1146be3b291ad8fe21de28d5c0f305dd46a6341871f0629469e301877d0faa1f228d2c48923471d943b8c7f10ee146861a2834705fe0a0a8cfd1950c21467636a919b8faa1c4a8ccc36f232f0bb417280d4a32b00b4017853ca327087c1658282a323189c8c7c149091546361648282a31718e48c4c507230f1f4c3ea878ea30b18841a88312a307113c2325181803600bc1d3517f842608441a4517d899645ee1b581faa2f3043c09a514b8712452a8bbc08d08520e242045175826a00b411e517385b61b9c3ee8704a2e302f406084f8a2df0acc16e83590e0a1c8e3ee8722a2db030406881f8a2d7019c1e451698e8e459e3de86b8a2cb15942b68610a2c7031c0668032a2c3194c3cd915f8faa1f9a8aec213042a18428adc06708520f228acc62909ed455e2129155839213e28a9c40d087d45460e381f8840302ec06481fc83f7080405e81faa29f18a4324514d8fba1d628a5c08d085210028a4c1c90a2607e227dc08d0706452227bc4fb01a213da8a4c4210801451e32983630fc61f9439746818fce1a0c38987e30d021f4488251458ca61de48a1c7f10fc1450631d85490fa21e663f28798a27f0a5c32987030f861fa289ec63b0cba44ee3e791398fe21fba89bc6190c7944d608d8180a267186c31e445988b2116c01951058c7a17d418250ffa20a43fc2ac9088a263085c164825ea25f193c26a84530951) (ReplayFast.packedGroup 6 0x15a41f183caa6f710443c9515fa2be0c229bcc51903fd4dde0168134a6db00dc1ed936ca6eb1a543b18440a6e7160c19f53718b9e16aa972c06325c94dbe06781f6a6db4a3403a536b85761d129b4c0d308954d9e37d869f0f914d9600b9208a6bb03bc026935ca6c706ec0b8536185f20d229afc6c70dba07929aec2a101414d6e1bb83bea6b3174406a535780aa0e9a9aac157005e45aa9a9d2270db94d4621783d0a69f10bc1e7534d8a6216b29a5d23703cd4d26217916aa25344a420f9126a57f00dc06c92bea527014c9495347884645aa9a2c3e322d54d0e2b483d0a6831ae4129533f829e19de8b38676a67b108c225533b81e206ac90453398b0608e299bc38122d54cd611f933380620ea2998c7930d5a1a2c3a58077000e0efa997c48502a548063c99200a65b45fc11b532b830604f2994c7870b8d4c9e1c083d0a64b008c11b5323809a48228aed15d047d4c863478076a63f10c41c083caa63b19f4387531b86ee0f0298cc1a524114c5e1c083e307554c56016823ea62715441d5531187a6112a301c7770c054bb602692e181e2482296cc04b01494afe048925904e94ae69138094a56b03d40fc52b18ca60e1e39b8364870b0e1c1c28610a54706f43c9409f809a027a950c7e70f22141a90fc2b104c20374020828d243d4a6607a844aa52b042c0ab528d8d1a489c049528b87d20f3a944c3d325f50cbe02581a5013d0c9e1938609065d47f620f91fca43f01fc90f467f80fe19fa936c05f2529483e02f920e8d13192c344523981d64b6233dc4150cf519c60308670a41b06cc906522581ca4afa8e2c411251145f6159928aa2eb0214950513d857a4ae23f8c06124711fb620b92248fd701fc93647e9899e45f23f2c05122e91f8e0d992ec8fbf019c97047dd83664a8a3eac1b325191f3620792b08f9301fc95a47c380a208da3e0c64b22791efe32591c480ef016c03b407380b601ca03cc05b00f101d602d807480f7016c03d459d8c9a16722cdc64d0b35166632685988b2f19342cb44b18c9e12c2256c64f095912a632784a882e302040b8424d80be093204ac07f012909d6041827482e702040b94175810205d21e0c0610781024603f809087ef02141fb43bf80c20efa1e2c06107890f0e03083c284a7017c129424f80be093a128c05f04a1054e02e8152829f01740a7415180ba05420a6c05d02990fd604283f4812701fc04943f9810a0fe232dc64b0cb512be32784ae8957193c255465d8c961972330c64b0cc11ef63ea87c88eeb1f543ba471f8faa1c7a360c7d50d811e6e3ea879a8f6b1f943f146ff8fca1bfa369c7e50da51ac63e686b08f271f7494c466f8fba19ba3a7c7dd0f691ce63ee874e8e6f1ce439b47198e721c6236cc7390db11e463c987908f031e4c3c047778f261dda3b6c7930ed91b5e3c986d68f5f1f0c3d747a78f861e9a3cec7c30f3919f63f8867c8f531fc43d447a38fe21e8a396c72d0f811e2639687888ec71cb43b1473f8e5a1cfa3c3c7870f7d1b963c386e48f0b1ef43c246e18f7a1b82339c7df0ce51cee3ef873a8ca71fb432947e78fd6194a3f1c7e30ca51f2e3f486528f8b1f9c32946038f96180a33ec7c50c05005633e80148cf319e400a46778cee0052339c673002919be3378014a4e3038402d9270a61f06ec15c8356a3df017c8f75207820a017490352ab83624c3a934c423255549460329250a457193c934465f8c96197a8c9c08b23254636045918ca2f301448bc4401811a1002052c0870149095e0328256880702342014407811a101a12fc06504bd096e032825a84b3019412c425d80ca0972141c08b05050f2e03383ca82bb018c0ae409d810e0272051c0870145055e0318156a26b022489a4181811206021e6c06707990f3e03383cea2b70e248ad513180ca44c2362c0e703620594915868b0fba1b149875271a4e201ca0aac06302a94c3e04080ff030a05c2986c53900654c2e38a87038f861c0a984c0e324554c1e0e3815aa60b0acc073836105ad455e28c9156813f021c076809ea6071d6421f53018a4207ea97fc1c90a2e07e297ec51703f50f4603383d0a5f7191c24f52f98a2e072427f52f78b9e19aa394c7870e514bd626e8bbc8eaf1cb43ab52f38d2e4bc63ee86c4a5df01fc06e828d00820242976c0fd02be0532975c089039a4b7a974c22d22814b9e16692d780ca4b5a972c1c701a94b8e05e80c10a011aa616585e2894f129c8a140b78d5202da970c0f70846035296fc0f7084a035296ec48519dd19fe33f8094a5b70a1416d52d987b210f296bc56b04b14b560419232a5a71d04345467b80b6021433d92aea5a31ce439b83668e871b1c3a14405811a1012955c06507ce4aaa950c37b25414b3e6c68d7b09ba3562907d20f016d47be15b91eea59b1d6422052cb8e861d463ef8750a593022c16180d48d47016c05b86a30fba1a2c03b800525294b1e17580d4a58b03cc0fc52c380aa0ea290ac0b7242a053a204c08d08114b0603282c501a94afe1ed843aa57306ec04092b8a57b109428046ef86221bba95dc4330a014ae6082831124654ade2c99142880b108420252ada55a102295ac03701291aae05b86ab25671e1c3df85c88df31a3c37c52af881a016c1bd92aea563016c957c3d90781474605b91d10d451a9e35380b6a55b009406a51f5a3ea)) (q (ReplayFast.packedGroup 6 0x3e82a91c163201954860b081631e49547e0318e0b1c3e057c6fe551d90fe078c438551b80ce4392a8cc3510f7e0d8ca8bc7370ff55456388830691eb23d440e81e31191544e0b181651e01544649981e311a142b632390acaa1f091c41c550d899e0e9aa5ec29b05dd214e42994bc9137089c116889aaa03019403182f9066142b62c480cd017615f42c1844b019202ec03390e1215a07fca80950b907220741dc882aa15b3934032907f00c63e8400b802329ee54241328263215a411c174823aaa13203c43d814910d9541e0328e2f20e2099c814550584ca098c81b5503914a091c47b550180c63e847268163201153fe1dc839721a553f613290aaa9f7005c011823c8c07188c30191cea9f3160c11e54f780ca018c19354f5819a02ec22551a3889e53cc8d19190a9e704a4a0854f189721002a77c6910e8e0f641df800700e94e960da93a4a9db0ac493646718ce2093aa75c2f9068953a60e58156a9cf04ec2678134a6434c843ae54e5803e0094015803108b211f2a71d1630795538621883caa9bf15c4a3054dd81a203040ff54db87061002a6cc6310ccd535e15a80dd0e8953561fb85c50f0e1d52a69c4a502e94a960e182c1254953460dc810502a5533e1c88610a99b12fc8a554cb856e094a13ac2750dfa1cb42e25487a90e1712a64c3a300a2154aa63c1e3298b495431f459f885a167c1c88402a9871f2c3d78596a983055c19854bfa97e26240948aaaa97f048c09689f8a97b202c096882690a7048c0948852910308bc1138880a977019412c802901a952e625587798ef2064aa5bc5d5296b18bc33254b3872e14a42a354818be617d4a4054b18c6219a2a57c4d9095152b61a88364a1cf013c05250dda1ba394c1eb90e6a95738bc83c83d720f552a6837907d0b2a42128fcd1f900ed529e3b8848aa94b0494a0854a38c4a14ac8a147218c5e1c82a50c1491f4950cea198508a93f162424c549d8c32493aa4dc76d08c9526627c866aa92f3c6c78581871cf9525690e8306a927021c00c808b005208f415454918a92523e3ce8714a91b021c04582e9054d522e1798123060d52261798306a90f1e1c92054859e2e061c73a548388a2119aa40c46728ff0c1ca3ec7190edd51ee3d78598a8f30064014823ca7bb4f742cc43158c360c528d4d1a90fe90c5618a94778c7a1a1c3ed547589b212aaa39c03700ea49ac3e44e9d8316061474e53eba7d61f12a03d40708c951c62e785ec9d630624758546f8592085c12c546da3f60532a35c2c528c151a62f885fd09110a4e38887b505260c2aa33d12f09aa1deca32c78d0a11518e04182af2481518610782588cdf017c102866ea8bf03cc1b482eea8bb021420b8792a24f03740738ddca043449c2829020a8b703bc14e80a0a8b3163414154578c3a1972a2ac0f328a7072406a5451a1b20f6c877544f9eba0f6c7ab544d88620f3aa25c2c30b4e0a0a3f7c7ef0f9d51269269132a7374e6c1df5447880216ba00ac7570029511619a8648a88703d40768e86a88300dc049543f894a0fd2a1ec3db1f5550ee028813aa4b30824048925904e550e60dc810502e11a660208698a86f4a6c21e5435a4d60242a19c7910fcd50c62ca85c6a85f03f40828e70a85b144c0d481fca42b017490a46f98df209caa15c0552853154411e542780aa00caa12c6330c21508e1578207050e09d234cc28d0d320252a10c1cb02260572a07c429281d485e0d9921702a1507e1388342a83b17c432d541ba3361cc2a0cc1a706d9505e17c8342a82b091c83b54138a4e1522a08c44f08cd47de29391f6827304fc00d8138a81f0e241e543af8f361eb21d2c3a5003e0ebaa06c04f07060e9aa05c2f328131c6418254078eda1f9aa02c4d90a114f362d893cc8963138c258540384460c12a00c4dd0a114ffe179835106294ff63e587af0b354fee3008306a7f309f41a453f78a62169a9fac1f306d94fce36b87e6a7e30bc418353ef89b212b29f6c081010a4ee4228877d27d71da423353e98f1a1e3c3b387d308ce17cc31e53e783c614329f1d3e3060d4f9629a853300654f8e2fa863ca58f0b8c96353e18bb6035292ad25506c94f7e0968194a7bb1ebc3e553db84fa16a29ecc6530bde18f29ebc27d06854f5617485eca7a7173c33353d185964f3e1088282a79b021404193baa7971f4c3d653c98d061b529e3c1d106dd4f16040807f2787077c0c953c1a4564efe341877ca77b109422480d4a77714a42cd53b988a212ba9dbc05f0e9248a48f987450016093a9dac08508321e4a9d9c08701da03529d8c01b046d4ebe1c083e122d54d4e0f2935301214eb60279208a757014411e52d387824b4c03b516980ba12143f6916902a54ea601f805d01b64e9c3f186b30d2d4e9e0c58090a74b0acc1b08356a74714dc2d353a185660d84920872906ad4e7e06e80430cfd4e7601e83d707824e6e9698074a733430c85ec3d721794e5e26281810036482225ec4bd22694e560da9270a72706fc188814ca723154426383aca71f037c0218094a71b1a2c03b538b809e0282986c53b26194e2625184f8a70f109427f53198caa140229ec53d0c211b96079931887170e341c586108cf31b9433c51f9a3f2093a9c2c1a924114c660259318a707108c1e553818bb219929bfc20525224df68fc824ca1db104c20790ed21be) (q (ReplayFast.packedGroup 6 0x56261238888ab0f112c73355838a5216c42a4518987a6033405d911308964622431c86303be23728c4c4371cce0f4c41b84770941444eab084372312444aac0c223061555f63a886e8aaf7149c2a354fb857a1bba889d57b07ae53ec21b883700ca008cac1896b2afa444cac095858aa24eaa889d10d0bca444aac1c065004615dc9d59581911255feabf826304ce425c2f59074aaff40bc83182650bd640f2abec3d3019a02ec03285590896425aabdc437106e019c0329119212a17ac86182651112019c0329095223217ac86180631f6218fc3e887d90e221e44285830f8faa0c3c183557988964462abbc711061553ee21b83d3019a02ec03394fb08963dc2a7dc43707a60f5ca7a8f6b2aee55e4a7d8f38aaf301947a38263106e22248c4d1890c7d55de0328f470aa255ac79c55759f3a058c8025573a1c255c61eb90d6a627009400b9312aa0f5414a83556f8aa253ea9b2c0bb26c93f16ab78fc503123aaaab7c18b030a3a6221bd53907b610dc1e9883700ce127c883806700ca425401280172adb0ea42a8905d2ad7098c43a55698c0217d42445567907a20ac30c863f0fa21f3c3888771060e1804244556582c6404aab1c06700c63dfc0b08f1eaabf185432d480f84c6203aaaec311057a485aa9cc067086e55847315531906e125aa7cc46f092d10de1ea83d907a610dcaaf8e5ea3eb0dec1fa443787a620dca7c8497004a005c1e994f9075615441ec84370872557471595391c1a019471b820500c6382402c8e5b0cce06fc18882bd0bce390c13087ff23e953e606680c92ac254ecaae4e0d80ca38dc0318e090c62198c317953129f2396a6eec7d10e220c126edcddb1bce37640c38de49bb7376c6ee81891c19376e0c581851bb555861e9955f906e127aaabc0c9017607fca965555aa063922aa8c2f9065942b63b39464917b004c00292d2906f22f43239511117a019c00b8023215a124c2be8583101e542c41b823d045a4112aa7c03d00ea0e6c39d868caa8b0ba41b9553387b63e9a856d5332a2242b42c48067004a005c40e83d907b6160c1d590d2aa675444a99858100ca38bca7b950eaa67544440e8025002e54ccaa88e46aa6742b403383d51c9137ce0338df307b20f6c7b44df380ce37d41ea8df2aa5b018ca96551180c622f43238065064e22f432390ad2a2254ccaa283d907b6019c0318f9f21a6058423c8f58aa8b22f4a8884930c8e03340648063114a23b40a48fa52a77131c27c5533917a191c0328e2f117a5444249953b114a54cc476553b917a191c033953b2a6615f446083b91c9154ce0a488bd0c8e018c7005511a93e22f243cd54510f1540e1ec83db21a553e618888c091eb01a490148bdaa2223d440e8583117923d647a91cb0b0e160445e950f2a8d22f6a7c88f5117a019400b80232a6608f4a81954b205e0da41339074aa07098c132954f06d240f2a7cd5112aa923d645e95112aaa23d42c4881c91eb032405d81ff002e008caa5826329f2553a45ed511019202ec45e81ff1c3a162447a48bd80c638248e595092396019471b80631c12005c0119503047a38ac72d8311045a22f2a88d0ad00ca018c00b80232aba54e4a8891cb2aae382471b95090b0608f471582611c8655662f391b4aaaf472c033806500c60f647d890952abe43f4038886d862221b2a88c0c90176019c0328017004607fca8883d92ab24254aab880eaa230f4c0338e632a2215f4a855511819202ec0ff8e1d00ce398ca8883b92ac215f44ab556183c615f446d555f8afa543aaaec0672ab739ac1ec911eaab3019c03183d91f62058c80e55578b06098c11e905caaab162443955518b060eaa9cec3772739550e11688d8aa83019c0328e3320e740ac1339072aa0715e42c39502aa7f09841318e42aa63019c73685591cc5547638482daa15b42b4a8e9530aa73033406484feaa63203ca988e6700ca38dc00b80232a8554c64078017004654c413182652a7253e48315539802e008c2f58583047a40f2a98c5832a8d54762c195412a720cd406480bb03fe54fca9890ad002e008c11e954b2a9e55447338e1d2a3a0984aa9c5eb1c855546032806304c621fca8e850b1f021e340b08711060e0bc4198554f80c655367c48e2b02c63fb2aa5c06500c638dcaa4cf9102c63fe2aa0d539215a0194031801700460cccaa08e371f22160c11e9547205e058c7fc836920ea099ca845547901e019400b8023047a20dc116902eaa8b249412388acaa6303340649530aa8354e419990ad00c6005c01195411c12399ca8495438bd6390c13094f91c555506a9c90ad2a82018c7da8333002e008ca84826504c643148318369047a408c2bc81632a1d5506a9c83332a7e42b406680c900c6550427c85eb1f2e099443d880f10da468c2638878aa8353d400b80230b0e08f419995090bd60994131903caa7f54e4856806500c639ac8958fb921365504199953f2a11550685680631f7244ac73580c9017607fc812816300ca426c407953f84ca17ac863553d8e760e62a87c80f2a1e2052a9dc87b1162091c2be8938aa7342b4a9955378b1223b2a9ac9391162091c43d5533819a032487986492a6318a427f552daa5654b46f780632a5f057c700552d80c63854a95d52b02c6059477d552b9e3605847be552984a61ae40a955278042005c09d552582c2) (ReplayFast.packedGroup 6 0x5942668e1b10153dc600b93249c3703240c1802100ce041c70d8fc5098a060270dc18326c910de28284369c33062c06d8092861f019c1878e629c2f131c1d34df3804a005c26583a6861f019c187810700c63814410815f0a3a3862187c0671c92019c1e992fb1cc5041e1e980cd017637cc2258107202a019c1878e491c8e0f547264e079c2e386c1ea8e18861f0c3c9448df3820e40541878021002e146c26584cd026e37ca6fcc3d51c0d37ce6f98df8820f0c3c083851b019a041c05d9310820f3de41ed8107061e019c84c8f708fab0c443ea50998042005c23b813a812b0a3404a4f79820e405418783d300ce434c3238f791ed142463eb863e9ed71214415410787b20f5c80a830f07a63dac08386471ef311dc24e410787b20f5c80a830f07a6033405d806700c655cc7ce81070896058c2909004820f0f641eb9015020e019c03280632ae63e7483c8f7920cb17ac8544f6b9ed6406628d94f4a02b0c3c809c3d310f53ede3b1843e9f5b1c641854f018a4253d24accdef1eb20f647ae487b804a005c23a83a6861f0f4c0128021002e0c3c26684cb074e04f443d430f9eea0c3a43dc0671bf63dcc1eb8f6c8ab74fa40ef850c861f041c03380231e023eb47db855b061e083488c901d07b614144ac91068ab73eb47db806500c6008c2ad83d707b2443484b8fb52b0a1214831826310f53ede06480bb034e07e27d6c021002e133426581369ef3106c02c81c1090a200c071826505621e4c90a868b000601ca7bac3d329e93c060338dfb1ee60f647bb495780ce255672790e307b243ba2adc0631c3a399c7048505090a24ca187c0671cc5041e1e9810712aa156c780830f07b20f5c4ab91110a224432187c1070ab63c041878f74901f203c82d4f7580ce0f4c88c83db12ae441a7a3c2b70dcd0c3e780855b00c6019c7d889551e8e146480e816301c2019484a9113061e441c01e8f7500e609942f593989eeb018c0338fb10a3240740d9816301c21a4437081eb0bd6430c1b090fc861f156c03180671f6225547808f470a3240740329095086a0e541ee874d0e2217ac18790c29ecb098c9bf4f51859e0994aa04f4780ce447a780c55b020e019c7808e6307a6399c1ea89571cbd1fbe3f792429e0325542ad85111cd53bfe14691ec849f1bac1274e0d84c253b26f8d21d2911255e012801708f60e9a2adc9550a36156c0838df11c1a39a41ea89571cc1383628789549bff1e4c9814dfd82f653aa6fbd4690ab937d631895009be3156c03389550a1e39922adc955020e019c03280630ab60f6c1eb9527092237c488d90931f5e145c80d80e102c606cc41e882b0c3218e43e887cf0e2244e43b895690912114c41784ed108246fc15e86ef04c60c226f8c06700c614542908fb3203e058cab3455b820e2554889850f0ab5373e80483d9200d36be80983d92029156e2ad8daf07b2255c8878521203136be033910912af11e4a93455b80ce008400b855b23ce44222adc0e112ae0f4c032806300b20f646d79527092211e441587fd107a3eb46e790db21220ee41db8619090618e43e7820b0ab60ac42f590be9b6b009400b83a69b5f038403280630042005c8878fb7213211e40d99313026e41940c1895da6964a424abc021002e479c033806312ae0f648848fa70a2e55924abc957221e3ea428b81632029255e28a85211f5a058c80c4955aac236bc889810712aa0f646f88db492ab36bc889883712ba033406480631cd638246fa8df712ae24cc27f84871c1a18e403380650fa21e644aa85d50ae937de1dc89329beb0f4c06680bb1cbe0f54ac34db587ae0f64032910d211e17ac6da90bc9b5f55840338e631b5e0f4c06680bb00ce441c1ed95789b5f444c6d781069be3019401195852afe21fa6f3c7d11bcb1c44a444de3862243ea6d7c3d3004a005c1d38479041a019c0118e6312b356144ac905c841b019c0329094820f444c1e9806700ca009400b81071e8a37d41068f711be636bc1d4855112b23cd26d7c10700ce37d41068f711ee63dd40318eff0a2e3c7c0b180671bea37cc0328f4507a6009400b83a90aa2203c79a420d80ce041c7ba820d0a2a3dca106d113020e019c6fa80651e8a17ac6da8f50820f041c88983d3041a53d46d74db584ca21fa6d7c3d707b23dac6d7956f1e7136be0328f4712b3098c43f420d87a6041c1eb83d92226018c10685111eba3ddc32385171e420384a898db500ca3d1c7ae80631e02016441587fd107a0ee42418487076e18e43e7820b0ab60af47b2420d80c63dec7bc8f051ede1484a908025002e0ea42bb950a820f37f488983d3020e20dc24f8dfa820f01946f580631bc637bc066805912b2379c0d98dfb0a2a37e46f9840f07aa03a432381070772120c243820d1b5e156c04280811bee379425f94da9b5f01946f582bf056237fc2f38dec8ab706cc05b92410dc247cc2ad420d9bf637bc3238daf00ca37ac102820d041637a43cb87cf0aa2152c31c89668ab706cc129830d02920cf41af81ea84170834105867c820f36bc0328deb00c6378c02c8803127637c415e83110e8a48cc9148011020e04241e2855b0aae462631c867d0f9d256628b8dfa92ab0e54292854d0a6e25544ac85b10a8d444e1e980cd0176140c21b91132312112c6fc558b8e8e48a48b387450012053a8c4c5032311)))) (q (q (ReplayFast.packedGroup 6 0xc9419191e10c220e4401947fd84fa0a8a37cc6050c164784373c2c504b1027614e804f0139041e1bb840f00864e3c33f869b028e48a41df40cb85e6450a058c0cd0176018c1e980b1020e032c37383d91f6a112c065810701620f4c03186e707ae37cc7d546e780c63822083c1070197032c37392888ddf0f5473446e78c8e0f4c358c4cb09391abe2288464890f44ec32d4439840a383221bc1e71f6e1b8a1dbc51527110c3e25f818083fb06cc0739214829708dc2a9412f8316036c9a9410787a607f4058814b07b20f5c0838df32219041e05881fd020e052c0b08f6b0a2204ba150c18b030a3a7a097c3d301620f5c097911083fb041c0a5816101623dac0fe814b020e058441b883c8493099444441fd87a6033405d844b0162052c1ec83d7221a019484b83d3019a03240fe8485090e44ac31c84f90fb2131c3c8931320c6098c283887e83fb041c0a581611055052e058824902960edc415414b8492041c0a58e1d00ca38dc0fe83111cb507f63fe81b301fa0164357921101d2039caa98e66829702c41e982a11cce0f5472f8df3019602c415086af020e03f41248e67081e0c3c06680c9017601640fe8183086e10e40a580b7242a1b2c2428e6b287245540bd8e1282970a8473386b10382052ca9c89328d63032c05882a11cce041c07e8249081e0c3c21c80c9017607f421b86af00b248440dc819d1c251abe0328e3705620afc72185e71cd910e621c8906886f01fc0408de10336384a187c0651c6e01641b48e431cb60ac40758311037e1ff490842a1849202c41e980cd0176112c28c8f6b1cd50926058810707a6057c70e82491cbe0f54733851f29e90926083815f1c3a0f4c06480bb004a005c124950d03f109261e98df28197041c06582490542058472742a18492018c7d14249820e047c065952d01620f4c03182491c020f6478095248493041c08f80cb2a5a02c41e981611202121472885172a22127a065c0cb07a609244ab8e4d01620f5443d8e4684930f4c06680bb0896018c0658e01016220ac72784850a2a3942097c0cd017637cc22540cb8196038407180d9025e3b441508ffe825f17ac05883d907a6019c4ab887b2ae5032e05883d900ce0194065812f2ae641fc948956f208d04be08380cb01620f5c032812f20f24c24832412f820e00e406580730bd655bca8340cb819604bc8098956825f032c09783d3019a02ec031824925523e8a124c3d3019a02ec95480b107a653d428c8f6b21e504be34586b30d1a041c01c80b107a6019403180590ffa0c3c124900b1f46420421b87e3036603f4875841506f604ba187c10700c61ff434586b30d1a02c41ec803900ca01648048fa120fe1f8c0d980fd029e0ecc1db812f825e19ca124c3d3203108360e08485029d04be1248792819702c41eb806520f20f6486b86930e1a1a2c3a792050196019c01185e50bd64374854841d0ab20ad413282db0dce17141429459214102c61e980cd0176019c18780b1025e0834357950325524382357c0b1041a14741e9820d08ea009400b83ab0b06125a106c06721c604be10680b1025e0c3a21bc025002e385c27d412f825e0f4c0128017075215447a88874854302ec00b9384841b02c41878107041a0a840b088208543019c03195331f5d083628f8f74825f0da42f5925d07a6019c0128017041a55b488383db223102c6187810700ce01940588ff5025e400421b86af054255ac7f546af8176005c050443780ce3aac06c80631efe03f40328ff5023e558c06580bb201e06fc15e831127261bbc35d82630e523fac1ab835f05de0a1414d8ffd00ca019c7fa8209056e03649b38272825f041c033806301623dfc07e80651fea047c187956326121a2c3599393201d02c6083830f00720f4c033806500c6059470d86f9100a10dc05881b3036a3e7c7c78faf1f2a0f6c98482651f4e3ec4345868d0c8e48143578db508c604bc0078101049a0c5441e4437861e041c0b283d300ce0194031843721263ebc860930904ca0ac488c87ff1dc110de187810702ca038401c83d300ce019403183db086e079c36f868f0d6201cc7a88de326123e3c407908a9bc7019c03190b91f2a203e98980fd08c604ba21bc503086d201681c84cf07a6041c187880f07b640e47718de301fa06cc0b280e100ce016401280170bce0e9c87b910b057a0c4420984cd242210dc4024ee380ce0f4c0328025002e54348454de380ce018c01280172a1a3e9a407d0390df2386c187810700ce019403190931f5e03f4407835f1bc64982407c067101e3f8c84c83d300ca019c84985e7223a068c15f8ee300fe405284cc0672231203e03380652126059408f80cb02de06b492b880ea0731be4187810702ca202a80ac06300ce3ebc032909302ca038401c801700463b84948905b046e0a14150829b1dc649648524ee1836603f40b280e100720164345868d0d221acc3c986af0dc21f7409781e708c6140c26d95308df3386c187810702ca038405d806700ca018c00b818303163b848498faf1dc606cc04e8285202a484c14e905b214a4a4410282b70df1405603180671f5e019484990c1202a099437790fa9dc3041c0c1830f07b6062c03383d326ca3b8443d8ee4a02b019c15882bd2169386e1e980cd0176386c2254f519ea2019caa08f7984c640e270dc30f020e) (ReplayFast.packedGroup 6 0x31dc6928d0f1a3a077c9b392d10f651eb63d68d0b18e6347c30a93ba8f5b04b413886171e4e4d9c3d6919b291253ac5f793bb18293c9e68893bb18f1156e13883f3270a100c8f3802f003e0e441c184350aee04f42a986a90b0a0a7c22580f50ab63c569e48aa28ab704b478a855b1a4a16e468e455b825a4f2c2dc8d0b0ab631ca78acf151e4e061c74653cb825a34442ad8c78a7932a949448a9ea777077c341538588424e123fdc7fb277633a413883f323251fee9dd827109920fcc3fd91930b122a840968b33195608b41cb924c8ff74eec3fd8c9705d209c426483f32326348c5508d21025a18549e48df118354f26a75836f02de07440c88b330daa08b4a6b53bb89924eec6a28acf025a4f2c62894890e2e1db4a088d6aa77733943fd8c9705d213241f993c90afa2a7468c8d13025a4eea9e4c7fb192e0ba426493c8a79712e4a7553c99a2e2a7468c8615025a4f246f88c16a79353ac1b7816f03a24f240c853bb84e24d9c3d687b323361b641b781d1032252240b794eb182d325e33484b927951fee13884c907e61fec8fd8c97232656846744c97ab3e3392569d3fb08d51fee13883f30ff633948c98ce88ff713241f984c5097209c43fd9193154231d48c98cf71a1a2b4c69147fb84e21fec64b8d6b1b4e364c5678ad3889e077c26e93bb28c91fee63882712b462b143fd8ab715a613743f9901329d629b2ad1c12d1a1233cc68c81df215b13748569410ab43464c550812d1a42520431e87d10e224fec9dd559fab3e04b454e559fab3e345a9f5c44f27d5567ea40863d0fa233cc22793baab3b1374a1953bb8ece119c0968aa10ff71eac9dd8a9c870f0e1c3fd559b9f9619a2accc5b10f69565e11695958c9a14a42d89161a2c215226eec2f31bb9530e32685290b62530aac9c08100fe2434a3785591d2156460ef81d71435563ea34863ca9db16e4a765259a4b229ea4c6c1df1319563626e8d54ab0f35bca338d84ab0b02c447e557f816223e2464c0b1119155e61a89254aaef00bc00f813aaae7113c3de5569945a04a4ab4556f82520c1aab6c271232555ae0949246aad3520492355678c3235ba9ddc5b1277555961168b588cbb18841a8865caac71e043fc865aaac3193429586172311554e3178574a77f4efca2c531d85e64c74a4447b188a21934295861d26ce1eb43d887bd0f020bc4a8893b8aa830caca9cc1cb022606028e2c63d0fa21c443b391c4aa6718042335531a8fa119aa92c223072a154aa90cddd0c7d4fc69f883448e271c4ca4455138fa218fa9f1c7b50f8a1f448cd93e2aa2305bc1a2550b89c6358aa83c1df032d53d68a29458a9df191c70a54ed89c60ee489154e9a89e37baa6bd19b061553563878304a9a7091c18b51b1829246c2a65c4d909ba349aa59c12d0252264264cd193193151a6abb87d0a8b31144a57545188a252bc30a93bea86b119424483d50a0d50b62719518a82718a49c051af88a24ee48d78464a7fb04b45604d6189c635826d5cd8f1b5633746ba83b909aa447a4bdc12d025225ea9f4c669279718241a253a781d64742341c68306cd4cee227933aa72f514472753918b62323a9c4c01f04794e1621685ec8e63113c3985187a30e18fa9bfd1870a194db61dc855ca6cf14ac2dc859ca6cb08442a95353825a50429a5c39723054cee0968730a64b0ee47b947318c321a12341c6830e61379e6f39132a6271dbc38c9488a4ab49548995311846a154a984cf551ec619647b053058ca64a4438c85ff060d4c0e0e280d4a5f71f14954d19b2911485e02e9216a52319349fe52898c2a16e42958ee10b3949969e5863ea4b307644e752579eba3c6c2828f60909702c4425524d88da48e6a3e830a91d302c4474521d848e49928fdc6290cd1479e2f682cb0aee178a8c9c64d0b62464a7bbcf231eee14147bd51c5a7f6119a8c9c52927f946363258615249d45f6926863ea2eb1064a6a516980aa4e4289dc0e529dd449e03f94d6a23b07048b4511385720d7233dc41324710256072867a8083010404a510b837a534a86ec5b1296542fe06f8092a17b0724a1650b5899a4e5a852c03f274d12c622984b0a143037c9b65099857209ca839c0e923894196073917ca07710548ba47f185761fc23f6c0610fd91fae01b87ea9e0308647804de380aa378a6dac40d1b6921ee0e6887aa0730734187409d81de027270cc03f1c31406608994e8a02b038c893501386a21efa3f1c05d0fc51f2606c87c88df3159c37c44bd839a12f2807c04b267516862d09192a003007400f8ffd8506034c20146718ab219c271fc43305960352713ce3f1c4e099481d4e3f84c2098c71f4feb885e4eba7f1d19d060d3f2e30483429f6f08bc14c4fab841e095a7cac2f906513dfe116886a9ef312443244f75845216d4a094f6b858a09727a8c02d003608f2780c31904b53b8e107825a9dc34f2c31e4ed18c1e0cb2758d1fb00e93a7e07880a2917b0a1c9824671917a19c270dc2092995385e028813c85430a847588fca9c27188c30c861f1b5538361cb8b18926700dc4994df3840a0af41264de385361544108823a890f18542434db586f20fd2520c56929c1255e10b918c92670364a1a807290ff41cc1328f7890f710ac25f84fc901f203c113822d14a9203e518822f1481201607981f7099a07fa191c08d00c6)) (q (ReplayFast.packedGroup 6 0x47c28afd15f29e9474e8e9863aa9eb087ca7a820707e6101c1c883830296154cacf822319d633b492187d10e221dec182860119c252bc6714ee1859e17b22adc6150b623b842ad5565859e4e12a7ac20729ea3392697c4531a5d53d6aca822d164d47c62ad91f1283d526e2da87b4a1bb06041a2479f872e4374a4d879ea8b3113c6ad515f843e457a56fc22f045a2b7aa28c66b2b3610b42ed95d10811081e10f820722bf48bc8a2c42d0cd541660d182a89ac755b41544d1588a20bccab047b184ae15d2103c7b1040e457c2668aa08f631ec42c1821f040e1ec48bb922f080e1084018801f070608f42c48d231a0634548a2905909c613646b15059a0b2443c8848e61045a0f645915145872e32aa3d8c21f0f6256848a253cb8252119a9b2c1292b1d451610f915f040e1ec48a293652796133456b53cb8c2a55ac4f75365a28a36046c58615142a04a431e87d10e22559418551459b1a55a46d64be98a6a4d92340cd8d17d236b432785b5045e1a023d8c21f040e0fcc6818d0d1a4651446904207840e457c10f83f3245e101c068802f0b061ec426693cb2b811ec61f9857d29ea1ec4ae1914528b21eb468555c38f5a34023d8ccff1a12344c26c861d0f621fcca0f54f5ab86341a103c21f040e53d4ad0d5a12b3f1334917840701a24e1401783910706570414d8552a9eb087cacf94f4ab9b14a41168548ab3f0fccae68d0518fa19343f3959f2001573630a918d0b6233fcab589eaa9eb3494a7a95c78c9a45f2ae1d4f50c9a571c3f3959f84e21e04ae593b8a9eb16c468c54c38b661f9a3d8c52b08a219343bd87ab0f8e4ee4ae29366840f081ca6187b11a1e087c1f985771a0a516426c87810ff23474a0fc5b90c3a196a3d8d4f5043e0fcc2bb8cfd08a2342c3d8941f2ac153d610f83f328a2101c1c883830aee154c11192430fa21eac680952126ce507e178941ea987081ca618d24a80f1144a0354c39a22530c1f985771a3e476c3e8877b225e33eaa61c21f1a0d45162d8864d2289462617991888f6f138c6af4657a5a22f52103c207043e0fcc917840701a600c414187b729ea11442cb864d0fc246b425493b902de567c29494c30cae570c8a1559fa31a567aa7ac597277f463468247b7a45e034c2cb864d011a0fcc68387e1235a4ee40b791a0840f087c10383f30f6e343c63e864d29ea34123dbc7b7220b32748c647b78c2a4efc67f85b12319081e10f83f3245e102c69282071a3109ce0948f26840f0a142d8864d23261f14a61919b0fa60aec8ed85c90f6e1bdc13982072209457e10f95cd22be56860a58406a2bf57348af95a0aba300c414155cf8aa60a6c9c255cd843e060c203802f245e0344210842d27aa457c0c08d23270a0b3ca75942d983631d4681942d19ed571613895c4ab9705bc1a355c9ab2a08b4578857d15d9567e3268d9517c2360c2d994f4a2bf04b43268183043e48bc20380d301a200c401781812b3e052c14185970f8a466c3e9876906920bc418484670be6114431c915f045e089c5aa559f843e101c1c18391005e48bc068818307e6570413891932b3e4e1414d8553200215f4ae38cff0f62344aacfc3f3030648bc203802f01a25704138838307224e1414d85530c6e464c0c1959eab8f464c68c55c582de570e1788348ab8306041a355bf9d06121474555bda97e5222a3fd47f08d956ee17c94170c5a0ccc4ab8328ab73137432d55b7844e2d02adac2f30c4a19f29b6c52b0b724db2a1ac7910eee1db430f844f09ba50d2a98c44f2a625222ad9c0f326de0bbaad8d5b10fcd37766ee9132ab631db4a7955afa8fe53ca9e3d197278d56b63148664992f0bcc64b87150609325e294879d0a91087e64b821eab5710d42db85ecab53013405255a797763524968c22f2b29087e10f92d0ab4b08bcad1c2f30609533e1c794ceab4304b45d694031a2a348ca32c22f2817192c9f8cfad0ca5458e3e587af0ab5457e32685970f961ebc1f98bb1175e156c2be8baa9ffb08bc18545978b624fc20a5c031003e052a2adc52b0b72165a10fd15f0ab63ff410f8ce904e20fcc8c98ce4a2bf156c7fe821f04e20fcc8af84c922c6500c56c8a59159e192c11784b929d629bc982d40b0ca5458e2649162a2bf156c7fe821f260a500c0968d15097253ac5d68d23183608bc32582f322bd4c1613883f30c9a04b48c993f12609500e68a85b517594fc62d98ba8a79709c48b1d193153940068c98d169ffb00b40178ffc843f400410f803102970e441c1814a843f100c8b1821f04224f262a98585074d4dfe05888a48ab7156c968c4b9068d4a261799402a38b04b4793d48123893c5609692d118f1353630a864d249d1c4e1a88712993b16c46844c7d8b62345a3fdc5b115391eb62dc94c28ab7325c3fd84c50992160c2ad8c9d1a9a2abc69f8f1518fa0ba49e387ac9e2b353c30a81df0f5a0b3c34147ad8f5a353a64ec5770b0609c467583f319da4a24673455b8ab634843fd855b098a132425c8aa1193a0ba478a4c9d825a3c541678f27193a4b4630a91c49e4f04b47938d9d23cf185431d87d10e224fc2793c12d29024eea78ad38508060e441c1855304461ece09694812b1d1eb69c291e7086a4dfc921455b8ff6131426484b90ab60ba49c291e70b0a112c07a836e8ab709c41f9855b059e15dc78a82710f5a) (q (ReplayFast.packedGroup 6 0x57deafa817b2bed56be09495aea7b3160c9ec5643818213fa9ecc4c927b159063da87f30cb558fe325864d1b5958f62158402ac771f5c3d3855eac7304a4a415637842257e2b1ac4d30cd158ce3048666aa4b078c1b353d9a7b258cca9295fb1a0a1144af38d21183a0bcca5185771a395496a9296291a06304cb18c64d2891549632796352c62186ca9256358c9e1ed4a2487d123b615dc60c5633899e33acb1796250f6a1f44a2491db0aee30a2a92c45105e618f43e887110ece1f1c18286af0a4a5492b18cc1b0b662deab17cce90b662e829ecd3d9099e33acafd95e72c5e53ac0b787e70f0252c42698d0508a212aab17c4cf19d6579c17c8d0f068a57ec3f3878102de3414a3a8d24ac5b007401883a6a7b34f64b15d4eb02ee52c4a6c95c98bb213e2a12c52f284956de32695c8a7b30be4adb834502de58aa2fad3d90e3217d4182562bac5657b4ae38d22ac57463492187d10ef6589ca3a96299a0616cc5d2547588a251d2b13cd0d0b662e9aadbc4cf068a05bc6768615248646343e887cf0fa63384388877b2272338c26c821f0956196c3008591060a56dc5db4b8b89b22e2a472c0b111c95896327864d1a6d588e30d861718510bfe17f8342ac430bcc30d8312ac3f0b541b154af818652bab0ec0b11039586e8d78d7cac3358141a1561789ba468ab0ac0890689584e7d190811c9e3d7c867831102c226eab08c6150c36185c62b560f82ae0c9aafbc6290cd246d421984f9018657dab06d22f085610b4ad6560b868a0d1c0459604ac1302240458346a71703bc9c55607ac0a00cc0bc8344abe353ac0bc94eb2be205dc0ab5011a02244042829102ac0b0bfc1808032ac07404488190871cb606dc4ae56019fda0d8481e4bf18c7a186c30c8bf0abeb0d1c1a2808b0c1257d2affc64f0fc246b49158c6aabfb48ac4dc55fb8c9e19346c553d98fb64f622fac5fb0bea493aafcc2c3050557de0e694aeabeb46841a382cb0ccd57ce30c861b186557c617c863117ca0cc22d0c3430b421842af7c383080557b669185b3176157ae326949ca447017491155e9a7f612aaaf3cd210b662ebaaf2c2712b95578e0f8836eabc3137464055df85e20c12a60c2f9298157761138304abb7138caaf54af819e46822cdc64d0fc246b43e587af27de52bc0b785fd0b3609c41a355d9823e5252aebc4dd090d535e111922ca85b18b417c942c8e03535c38055c98c96193c6c655a1844e568aa03c64f280d514639783668c07077c3018196a85b0d141a1817702f2255ca6053e389ba47728bbc28d061544b63888772a247568c62c511b8eea1df288ad3e3221f17bc2fd94948ab7081c26595a1080e0e441c7922f085a10842ad945127aa443c69094132b364e14167942d1a45443ead0922f085a51442ad8d0d0cd6156cad08d030ab6348cad0922f085a10842ad83f327aa31d426c92430fde1f4c1a8821f05f2306a734d10f22360f5c7344d63a8d218fa66ac64f249d1eb60ec81908c071b5436c919b0ca617ec183455b840e132c2ad82072b4245dc9178407018200c400f838f07220e0c2c1857d2b36133c904823d084210b42c4858328260fcc3018cd507e6358c968863707e61eb4ae44cd5a5a2358c5d846038c063354ac68d130b724454891912d07aa329aa76c453095133566668d5f1b2253b46bb46038c9a36146b78da319aa31546cb84d508a614ac1798602ab1b1364ac655d5845e2ec2ae9c3510cbd5746117822d15d51c4e09181d70e2540065e995a51889156e10384cf0ab532662c2849e8ab756849178407005e03442ad83f32b8209c480095a1245e10b4210945101a2101c01795c107060e4464c5451840e133ca2855cd86760db2a28d5a12b994a4607785eca32708bc1168af09acb138c26c8d64a28b01c40b64c998aa60a6c2f64be592ae0d0a2add5a1040e32649178421085a4f54a2884cf2ad248bc210842d27aa101c01880d305060e4401780d122ee0604a7583490c121ec4210842d27aa165c32683f3228a4b445f295950ab608b457651458f8a1f4c921863b0c2e368a64cd5a1245e4514ad08c99040e133c53a8407005e48bc068864d07e657041389193252217c4927519387e61fec5528577153e464c8ed55878c2a561aae7c22f15d1561e30c8d5c993356841f98183193216c4294922f080e034401795c104e24a42882c0d103013266ad08207245e101c21695d1099619ac0c180d1005e5704138838307220fccae79385059e326430a9105277631c264cd587193157460c195cd880e00c491780d3050600bc06895c0ab8718341a155879b2e077cac34fe385e6048c7f1819497cb19343e287d325a2476c5f255a780a60ea2ad0c4c7040d464e2dc87d10f9e1eac89c93670cba09c4a0b8a62a2c718548afc6171a3d451e1138b5e843f1df4a8893ee840f081c10f8ce8984b0d448a3421fa2be081c10f8583184a48bc216857d08424f542c1959f28260fcc32695a722c6350c9688bb4984b087c917915f080e0e3c1c8802f040e567cacd857d282603441f99385059e309426695c104e2464a612d59f0c9a309463487c5228e466c1a895a31a9208b45a25193a3264a442958d42ab3f16c4672559b85f218b4308556da336568a5f4cbe9050555a69178407084210b49ea814aa9eb16c4ae64c25985e30a46118c2509b2) (ReplayFast.packedGroup 6 0x1f6c89945938b263434a0e8bbf0c2a16c429492e90b262cb25dfd41d0b2616c4294942d177e18649748aeaa85b164c688822f283a14a42d885932be257cc8a0541d8b26195c687540789c62efa99ac4e31b5948fe02a9334978b48fc2454b7f88a642422c9cb7f0b26129c9ec864f28122f14a01949ca5a31d8c37150919b5a18f25bfc593094e16c48488b7f29d605bc9e08ae7256f08b42fa50918b62501a5bfc64f293a51245bf500188a236b63e8877b2a2212aa6d4c7d10f9e1f643b387710f2259726d0c7d90f2214240e895cc9b1705bc9e04d83a12215226aec5b52319164e25385930c2a192c2648d5d17a216c49274d5d8b6a493a2cdc4dd0fdd164e2c984c72c52166c25395f12b6e52746ae4d6da94e1f3a2cdc59b0c96129c264940917a240045de459b8b26129c26396290b365024b40924e98b318c4a164be783c61a060a48f7c8be301c471044a7899e129a2cdc6190c3630c22c9c4a70a86195c26495b70d0216c48be44a78a86195c9ec963f0be236a46ca8be11a8e36942d984a705e20be462986210992360c228859b256e5072253c5f10cae4f642a1963f1b5236546a38da517c216cc5e98d830b3650742c984a71ad92f4e0bd83448be3195c2f88d0e8f7b0bcc31087bc8be3195c2f985432c7e13242f88beb17ce2f4c294859b094e2f1a2f8c6570be6150cb1f85f10fc246b4329871909924b446d68d8b2b4a51d462c816f29d517ce2da85b117cd17c632b8cea8b334f6468445439b42150c9ec859917be19345e0966d293916666d093d90a861324b3f85990be22e1462845f1acda51222ccd67f0b66530c31894eb282e05bc138949d249e17c42f985991aa9530e2d994a3a892527461a4da18a86195c9ec8d4727b2195c5f08da50b6619346ca87e70f0213246c18da129d659bc6b64da197c236942648d8308a219342d98c5305e6528c3908da0a287496c21d4599a9861f843c087a90956450c2cc55b181d610f2a04c5b5280f08bc2fa51898e721a5a848c79d2121450e26985b70cd9448e07582b523d940062d8949c9a77186c8c44b85a9d605ecb154543a7b259b42a184c90bea08bcb409449293a58ac5bf4543a8122e1432b95fb0f8a466cb1590011a76501c2948543224534eeafd87c5233640042288c1d2b4634ec1178bc6970b195c6908657281205eca75864d0a521f148cd95b1045e2f1c8a18b84ab63195c0bd94eb2b463072a04c65719d656eca04962b2b6150260bd94eb181e0bcc30d863d0fb62e841179408ab7716d42d88bb6ab6317d41178bb72c622df2ab7c7710f9d311e3138c46aadb51f42354c478292311a88dc5db232e578c06a4c47a23612aa32bc65727b2311c684512d860e44b42454c478cae311c68644e5816e1e14272542d85f22f947ca4c47a85a195c5d38657099214a43268c15045e0bccad1870f19fa311c678535fa3f659dc27c52ad9a761f12623c4530c4e19f2621c08d25591dce179956e8caf195cadd95f727b2310c26495b7188e56349af8d811ad6314422994030f6a1dcc8c88a26a6bf4f6432b95bb18861324afb8c472d0a56dc26785972b1a4d7c2cd87b50fe6196c2c984a719e54d7e6aa8bcd1a6a16ccad88a10988f56dc6b78d851b4e2f8c62a845309aa16cc3da8773232228a2621d3d90cae311c26484cf188534c611695ce988734c4a018d310c9656ec3e2919b0ed2310cb24864b09b21f848d6922b2b9605bc04591a105860dbc0e894329887310cad28bd09a63192cadd85b10a521f149af859b094e2e8c6988c10a6bf16c432587c52336592a623c6572bee4f6426484cf188d34c6117956c988f56dcadd835f030659b43f087c5235a1da4af287c50ed21f848d68529188e34c4b2396392bfe4d7c67d55ff89aa33eaaf2cd8d1ae6353c91584d529e64d7e3e287690f6a1e34a0894330a0e4aac0d880e926bd34c66988c2f2ae7114c69dc2f30c4e1ef2623cd5d188e34ec8a1c2f30c4e55ca32bc4c927b2195cafb8c711a325634b368cf30c3e1a241a8942d182d195e9ec95f70992195cb3691432bca1364adb966d0ca61c64b2b95fe894f1f848d6861f24565a2425355ffa85a59aaaf2d5b72bc9450eadb914318f1577eaef8344a28731d463585290c3e114caff91432d1305bc17883448caf57dc2648c6d0cae33bc5d284dd045e46f4a168c128caf195c6c655e599f627cc26a9656ab97572c915541d89b21ed4af287f328395a1e09495338f8a46ec3b49532abcb1f848d687a928ea57942cc4f9782c23e5ab42c61f0c4230d297ac4d925e946f680991bd2b455a0e26c84dd1405578626c95e08e0314a42cc4299845e1c0414c4c97845a325ab40c64f0c9a2f42b3fc64f0c9a3602a3dc7cb0a5251eaa0dd1c328360c1ab3ec30b2cf71c4435f5679848e157ab3bd1b5086647ea88dd11b091559d621584f8ace7089c5b5567185e608bca488304acdf05bc915566d8b2e500ab35c9eb134e56944da566987160f42b33c04b0275530e32694c2a78318649e0566581a2112ab31c11702b159862db91b4acbf446c897565da822122c0af8508acb710ac9175659a35a12aab2bc1e3286559566188bbd2b422d1ab29c64f0c9a340ab28c4d323f5593e22984d5232159361138b46ac972e9460995a3044e2caab24cd2d2c722822b23d22b19f55916016803108c1))))) (q (q (q (ReplayFast.packedGroup 6 0x8dcb408019002e368413f80d51eef17449c293f69b4353ac250836923d20d1c1a29277060201540ae85eb2022584c6d08f76a0234e5c6564f77a72e32ba779c0bf01a6434272ec02d276134ce94784a70a62132419082230132060cb4092770422015402881ad02de0d041b785eb0bce512c1f9887b1a66349431f87d10ef639746834d33894234cc68794a31eee44ac7788e6b222240940b290a09a67185492187d10ef63bcc69993b91a5212b2699cd3326ca283a779d2430fa63ddc10f8ce10252279a72ed3b919d936661c1803296e30e0c9c28400864302649ff84c9064207c40d3819d1afa07b42bb84a729d614c4b408553011651bc13f918102ba397425093f7229614c42a983950aee2dc46cc95f327b139762e885e724f203525b8c5772d0251bc25093f72296052c200842b2c2612846d0945916e1368692187d11b421c4426e84d92ca9257620385330706154a190c32106d90e9e00e803127910c86264809927fe15dc1af8183094e14c42a983952d0251bc19d94eb02de06841b785eb0bce4fdc1f9814b10f60e9c01a833b094257dc17c895d1cba3b7c1908611089a3bcc3e8924321113bce3b3877b08ca12bc6994edfa7163c8c6fd81631e05397617c8f7727160c84308844d1cba3b7c8d78cea9dbf04a469c4e5da4861f443e98767043e1194670495da0223b7c4ae81c3036a40924aece5d0cb23bc47359069204a426c4ae912a9cbb41ac7369027213a39747794edf9dbe414488080df2c05404680892711cd641a4812909b04c64e52938c4e10cb241ac7369027213a098c93850ff8b8e1cb43955089ac3635024aec0df12b9397606d895c96e3528c72e9053211243fc1318b70ad0703f40a756818a6216a42d685d12ce7052c20053ff85d20aaa9c5d38b1c1205947c0538b82be058470e4099813206a4b39954506e64e2c9ff5673834635f6a75833a9ab70e3c2004099899e02625eecd651ab613746be49db98ee0d4460e409983522f749ff8099099a59cc225964b267a108424b81a30356132419f90d91c9e402c87190eb1ebe3f7c87983d7094a05944ed567397ba133424b833f272e06ac8058e4f1ebe05944ec566b9c9e42bc1329080a7ff133425385310aa6013411b81a322fd440e21783ca971b18849ff4b8bacd6089c5c58b8ca18340948818361218d390672090bb07ae43026e7cdcf1c2959be8679459a1e6196487a540d84ca2c8a2a1c54328b234e26ccc4f71b312f762678bdca4f302c4a82887297bb15dc266966f094e14c4a0685ad27ee174402792790bce4c9c05084c9035202f427e8bdcacdf013c1d386c5013213342a8966f0bd6592c26481a905460e045eed46f17b959be027966f0bda516c0d18346acdf013c1d38381006213342f394cb054613240d486a908662f72b35cb0f09b22c32b2ec63319061842b2cc03900e9572e11385f0aa0b572c71095052051595e1138268ac8f045c30855ff97aa17b2641c2fb2cad2f7624b833f2c8e579464190f297ab02fc06085e297932f745ea84d51791572eaff95caacaf0bf4019564b884a112ab24c0b110e5532e16682589a53532c6945647867e491c84090492c57098c7275629a1de43ac84090cf21c6393c87a8fdf057e15640dd8094a1a3112c2f650b19f4a420c8588e5121a21f5480655ff84ce0984717496192c2254426a8940a48f2ddc5a28b7316ba268c0948617248d515e22984e3239d36ae57d84d915f936666d58d9e8cc31984a2b8d8709b23662afbd5f30c7e3492af9c7d10ece341c3578cecabe3393c4998ed8abcb433c8578361201534a669484e31a655786b418a0f09c6281250cca192b9f135450655cd89ba13645a355cba0e2541471c4c83abc2320aaddc053027556962438c768e3f1c7c3fa55678c5a52ba088c10f02221842a61c129215952be17e8328a94f18d430854a389b23412641cc65190e324464184e307724392a3acb65048e3662a24c61919f5507619f960ea2bf18ec921915e8d8b1324a0e853104fa16a42d6842d08020e0c2a99439099a160c2bb85850bce0cdc77182a7099e068c0d481ab092e42bc727900b21023f7c3628f5ea87309f4a0b542d86a21f02a0ec4c904fa14c42d685a9085a0234200802504fa50741a381770ba60352a0ec09905ce0a9a7d4c017004a019c1d683f08fc311443f04fa7899a129a701cfa91c060f647d35403867e0c9a6a2c4e31a894f66b088638a5e705247d152e99bba303a6c1d5210bfe360a8c7c64b0c9a353a848c35106c5369e228844f19013516229918e9a5f4bcca1c4c5185aa40f2623c177295d1f86b2c87e0978b187c5e2865a97bf1d443ad4bcd88a6311a32bc397195916662ed86668b2713bc335454388a234ba253c5930b324f642c984a71ad64f6432b8593094e369430c8543098e59fca01924e8a874f6432b8593094e36942a18da70c2a35146b5844f09ba2f3417c84c9212236025e6d3d90cae164c2538da517be3144b398ddc8b2f36a489b44a7894e164c9ec8bcd0b2e4ba25e6d41d094e164c9ec942d098e51242d98be317822f3497a8b7f8c2a2dfaa24c4a70c9a164c9ec949d19e550b6a0e84a70c9a164c9ec84c9285a16cc5d98be317822f34227861525ea4242a16d24f231a559a974c2f925d150765c293d90b2e129c9ec859325d31934a514bbf8e32) (ReplayFast.packedGroup 6 0xc5631884c9062a22c426a88b4862b132448084d5029220ba125c9010496241a03cc90700f22404125c4dd123101e603686130c5e18c403c88b105e654d4a3b831680f318c43178655120e01b430984df09aa136c03c88c112960bcc89b83150fa21f3c388871b062e092c22784c71249092e1af824b057a1dc4058848d0cfa0dfc1e08747049f1c9c1ac424b857a018c6d8830506b2098c102824f0e4901e648384d509be01b432a835f0c26018c23f863d0f9e1f6438d87710f2212341dc887905e60c5c18a8557048e092c69d8db1292a0d6401c87250d1e01e403b816501ca143243cc6130c6218f43e88767116a211631884c9108a131c9a988ac88ff241c26a86310c5e019c0328063089e11fc7c7887d098e21e243ec06700c601947c78631116a091c43e4961889e1222494c559090d196e3f783111ada44da2bdc06306223e92036c06d0af6196c31888c3127624a40318021002e20f409d849b029204a4781493181c2079491b807491f3241c9d080cd019213fc4948021002e20f409d849b02523dea32dc90700da15ec4b993a1019a032427f89291276019c032806311f2426c7dc911f0cb61fcc3b394f31079196e30991bf0cb60c442ac88c30c6625aa47cc06d093615ee48380c90176008400b88370c5215ec32288f50276201ca9684c903f123d6483896109ba1364498488d81620912403c84109ba20aa2bdc6290c5a4e6c31580650042005c1de891d2a6a04ec41581291e910ef60328063077901b6483806500c602c403688370c5218b4315939b048a124c2bd83bd89ba0ef44b791df111915ee4a084d9098e24c21dec06700ca1374242896f111a091c84a424591da137447e406d819a03240328063127601b41228f8d271a13fc31888c3029220f2122c06d111220f405888f900c6005c01182451c02382c13188c31f0a091c11e857b12d5091649d814929ee230a036c889016223e449d8807120e0334064806700b2005c0118f930afe16144b58967047a08b41de8247048609144618631107a13fc9d08143028e417c0368e2c877b0334064806700ca40ac242903109fe18c419d406d87760ef403688f49f270cec705c907019a0324033806500c618cc318896b09fe4e847c98e0b1f6615641328fbb0bce3e629d0c97309ba24ea9cdc8b109ba23129cad24523b54e36033806520f61214841538b80ca018c306860506594d9671785591c9119be01d866f27194afe380822304e20a8a950c767230549c69ed924784fa570a91dc5732995444e0dd9112a2ef057c8bb47018b621c02020c0dd008142f607690bca14b036c852410780ba041a8fec2c123f9487e02f955ca423017490851af836a4e82876c40d21d946ae02e958aa2ef06ccb41513b87b600f403a47dd82c644ec1ec91670fba0044001939a85cf0b9c149c65105220a4ca2842e78f6a1f14397919b22ee0d9a170c2e705c20352888c053230204da87ac0f5247543ae0919494a18317649f050bf89de4e02851c36b20d70b1ca2a505183ea0dba81ac1df0a1140467af8e4f02c23e8a6d0d41705360dba6ced0af20923b6490f90809b1b105c25291f49ae735cc6ce84d51b19276e303860902390e1e363868c8643114423542078842112a0bcd05113b641aa04cc4cf0aee1334250832109920cfc1c382850132060c0bc82a728de368410390109b4312846d0420789420cfc92187d10ece59acaf88b2b2c722c9a0bcc38702f21b14264820706421334250833f050a02640c1829b28d6179c85190eb21023b6472790f5056e08242ca92be82f342fc1c38321067e0a1404c82a90aa651bc3068345034205e481a50bf870e1b1419080990aa24604add84c9040e0cfc14282a9055609dca379181099a40d40d6880529ba1f042f1946f099a128481a81ad29ba4c9cb145035899a12840c1819d02ee583ca108ed52069427e83b82631c89427629a83a6840f596c10350359c9e4124af8826321013dde26e92a09dab54ac70a952f1bdd3b2e2e685a89b5713645d34da78b6631d26ccc4650bd931e60468d9898a3314484f8ed5051640f2628cc51050e0a347654c519d760a2481a4b8ba0d23bc414690c693b71964834466181720314177446581a642721c3cb8b08ca067419084cd099242fc25381d11eee15dc69292990bda16dc63b838729d6276a1c3c3870cc12e2e26684a708ca067426684c906425a0413f91ab1eee59cc9fb85b70aee51bc5c58c5104460d14178952098a318fc3ed873703a2314459b926317613146243942d068a0be419b95051b552e2e31f87d10e2231e4ad28b8b2bbd1f0605e966488cb42fc26684a71eee132404c96812ce609fc9fb85e50f8242fc26684a709923ddcb3985310aa6133c1ca93f709ee16dc19084648f8344443e0805102ee06b23e0d6810116444400b80f901a9119624b846518f22cdc5d8822718a111962328c771a1e528c8604465a486121c3e087d11a521d9c35784651b4e113cb00964d17791bb606786eca22349dcb4050bf8642132426684a7217e5a0416182ef018249dc00f840121a3179c9fb50bf8a62154c2f393f70b520e0c1618401213b03041774321899a133c1904d33808642fa190cd33033a35f4190908985d20daa808d66b166936867279081215e099492343219a66069c0ce832122fe07b40f884c9094e)) (q (ReplayFast.packedGroup 6 0x124c49681290c8e3bea19cc079062a052406680c909fe241c03193a104163e9218ac1d500f201b406680c909fe016448380bb062a4e8447c8339099e07e219cc0632a3e0ce479281631e090ce60b081651f050c5648388372736050e0a186472aad050e199814283ab01b44838021002e04ec0ea93a10493124c44641d580f2033406484ff00b220dc0ea820b2a02230a105c30d0675078630f91a90cbd075603194f72942230a0a1c06500c6554203cc1d5120d01b606680c909fe241c03680790285075641e8807106d050e0319011100e43ca03cc06d019a032427f890700ce019403180790c96075430a92430f9e44e40a184dd0cbe39ac88f909b1f723dec2cb82bd090624a407e81bf02c2053410593408287075403c806d019a032427f80bb00c6078447a882b1dbe07e40c1814283c302c4033806500c6447c84d8fb91cd63dec24387ef125210741e180fd037e05843a39167029d075603c806d019a032427f81d5127602c4a9b41d5920e018c26e88371cd63ee47bd8161107901e60368941120e032405d806310823b7c0e881ff00f225cc89b87d10fb21d9c3c894f3125a131c47a850880f302c447e8941120e20dc199939b0b020ef2036c06d2a4e02c447e884100f216244b940799282033406484ff120e018c89b87d9098e1e4447a8e6b1f72058c284406d819a032427f805900da23d441b80791276540445881d503c108062bd908283c3047c8ec8de50fe50756a808597116101e603688f5019a032427f8079019a032427f8e6b106e02ec032806321e620f484d8fb902c640940ff83690492431a03cc61f120e019484d80631f72019c88f84830cb639ac0ea816301c206cc417861f0fde0af403c41d5920e187c8ea406d8042005c264813480b3016403681d503c220dc18a83390c62230c48380c90176018c100433980b201b40f080cd019213fc41b81d5120e02ec41e81ff03c60cfc806431580da078441b893a83c3016403681d5120e078449d86290c5a4e6c4a083510162091418a8643219d0c563148059120e032405d8021002e124c322813b03fe54b44034201907a07fc19c8be683c307840368907274218c402c862f12d60cdc461890709aa253403383150992218c1009006862b019403184852b123e320f0c05900da0754316890709ba18a446280c90176018c0ff880703c605247be86451f01075648388dd106e18a446f84dd11a101b602c81d511a201640ea881900da241c31b861309ba237c31888a106720bccaec955683ab01b448381d503c220bc26a882a83c301b40ea81e10c26241c31e87db0e6e18dc02c80c90176019403181e3238607fc1b383391c2a3fcc7be826510d9078631888f483ab18dc02c80630042005c26384c9027a08040ea849b1dbd075640591c5104d050e264885680f318f43ec87910f9e1dc43e8877b08a64f04897850709160204206922280db016403c806d0caa02ec06481ff0c6e033403184ff02860ce47d295231ca1050e06480590c6e0194010941c80f301b448380590c26206431e87ef0fb20d443c88815206a18cc4058839105620ec264882e80db18dc02c806d00f20ce40a195571055050e03680790c26047c6f888b080f318c44a0406d80b202ec06481ff120e184c066806700ca018c03686330c6225bc46f84ff101221040f180b11f063fec80f8e1f0d06050c1dd816104ca038c3378d6280db01b4309890700b218f43ec8791017603240ff8079103240d4264880a80f318dc19c86090042005ca968bd3026901b602c80bb019207fc48386370c26033427c806d0c5e18c419c806700ca018c6e58fa521ca420c728900d0906058c41c88150aae34ea036c8df108218f40f1924480b3241c0368079062a123402c894112a22104229913727821f3c0b78771232253ac462405988fe123406680c9062a13fc03c890700da18dc1af861300b2136c40188451056127c31e87ef090e1f6416087910a12141c0ea81e1082602dc35687270e96216c186835690b70f4c31a855507860ceca8d44db8c6e0d7c3098869226e1fbc24387cf05821dc442d863309b6351443c44db80c6136c45a485ba26e1f643c891dd0fde121c160863706be184c31a830d10f2133c42d4879a26e1f643c891dd0f9e1dc422993c10916050c93d48698c1221a4417483b8c26181431e84870fa216dc2dc877b107644bc1f985a690d354449e0484580ce019484d911f125224e431988b10fde165e032806321360c447dc44db86765282246c4c708ff0334064831509fe01e4483806d08fe1234319863700ce01940318021002e04ec24d909b1f7239ac88f8f7b02c224a441c448d8c6e18d4246857f11d1123631b8635091a02c42bf88ec891b18dc31a855506be184c31e844f0fa21f3c3ec8da90ece44e43b88791286a50448c191d92abe12242838509025a0ddc0da841d091911fe309894108fe24b2246c0e903ca482c1e0447f889e165c420431580f201b448383150cc6184c318863d0fb21e442838435115237749ea80b108fe22444348585113511fe11388810b0a592218ac07900da184c483866b0c7a1f643c8850903a2092e2f3836e80f3241c0368079062a092a1acc12d29110c5631886130c7a1f443b3831506b211fc4228149104111fe458882b10ae0dfe17990ea86b31824064802121b9) (q (ReplayFast.packedGroup 6 0x39ec13380eb056a51bc16d9485850e39e226fc4df088151dea218dd90e0e099c01d91d6a8e7057473754698eba10f29d8c3691cf94e861bb8e80a3af039403b474f81d61102383c3d91bb11bf621685a3097248ba37bd41d1cee083c075874f0eb21ee49148787083a01841ec844109be1554a378e7928c639fc0df8e6f04b60c7473e44df87b210743e692af07864e8474284df27623a2a1aac595055e020ca1182870dfa1bdc39687070d4a475c1aa82dc84eb0aec13a545985860bbc13e855b08563a5aa28c0d1080150d60da8e7ea86309946ec541d9bb24f8607582bf04ca4f661ec8670a793070c0dd8e8b097e39c28fcc001001647e29d8c40f27621ee491483c106ee4f2474053b1856a03ac20785c50b92163432a93d9078248a43ae84410a0621ec9d853d986ea58f29e4c8d1097e4ec673881bb1cfd4e8600682b501d6103c03091d0a73751bc73c538d835e056a9b0c3e3148144369b08e5f07b244329b0c3d507ae399a990c5b517612496492949698ff44cc62a4a5198fe04b454049a9a96628024bbc977024604a45284977935204b44bb43ad81ca4c8441343a78062086c1d383aca6a7103c21e534d886248ec2b9803107a14d0607e9210a28f020c8a35333883e1e4a997c0d928e54afe1bc92bea623012c09e527ba4f610f295fc8270b2a49ee3ad875107ed496e02a83aca4970c343f85237a86e01d2911c999025a25d290cc43107a1482e92d843ca3bf51bca3582a8a3af0aeca1851bf80220efa8d4cf6b10b624a251fc98b02522ab2519c0f12c9526564ca8a3f03c607645194a3f961e075c51f4995933626540ef8974a34b2b7c588494b89662342150c2a1129545ce043808b0551259e4b39012a28f0ae4908428b85160a2479650eb82c23d527ded4851e0d3a8e7518fbd03123c5a867c1d702463c5a7e2c45309553a960c48ea492773f1449d50c78116428e0449360a0d7023404585aca05700ac00c83a8a03f1fb43a1910aa01b08b47fdd4692485325e2d88c969f873f0413c96189f8300cc0bf960a9f7714c4017827d06024f6c9a68349085a05fc2004fb3811602349a64fa587464c427ccc27d0ffa3e4e15482f781de4822090c2f702420c1a7c7d46f0df216a27c1c4bf22a92f5eae8914717ad3e062ff83049efb4f542534f1f82462a9a78ec68b00e53c66072913a9a832b2c0968d40956304a4558480386a2200a789c983025a27d250cd5e11432288a787c63306613c3631296789e1307149624f05a496595a765c1c9038a4fa2754d67723f63aa48da45a1868212f42d04ea9a1460db274bc38f0976102274ac01d26653a46219906a9c3f10cc21593a29c1707341a241e98a0a07a26f2c05b01c60abc05b48b587be099c45a4dcb89b2557a6d8c61909aa462a6d4c4c5099a0602563d183089e4692494c5371d9524965638925125135b614680dd22e52f9e2e693a2958f062c4944a7d831606147484671883a19c24b9c0d900ed25be0da80e90d5925ae21183ce92cf545ca56495192a206240c28ea892a33a5c0c58fc2927724ec741494d927239da4a5ce891e26061c79149419e1a061c78e493b9e3e061c78749399e12061c78c49299d4e061474a492583123f0248cc22d044e2e021efc03b07bd241e01d80749203393c0b18fa291fb097412c831f23c123e6088813491eb04140b948df8c3218e48eb95dc91a310aca6d48c3842e4b5a460c4a3030122d638482d691530acc8ff43df84ce01ca1e4c3df079122461bd84150781223601b807491031084af7486d803621b243ec1cf02b521e604180811d2521b601783a890d3104c14691228e7f1cfc3504863958e262c0f18a7c90b7085c164825690af10a41c483d0908b0034009926c9083137442081e303be260a420c9c903b229e241ec6f928d6154a283c41f0826141a41dc41f0b9519de02e805f062d053e18b814f00ba19da41cc2cd04b920de0949514905f038ca8e8076905713542844827881a10f211fc055047d053e1898317037e053a40cc42b080120569c285d10b4d1fde3d387f6901714a43ce87af257e1522404c05518f1201e031960b022600ca401c62123521efa3f7c27f04ee129a3a6c1c5011203d490c46a780b61a9a337d1e104b5197e2b893268cb700e407f818501c205cc1c380748c8b3c041e8966900620c7c12d459781160b2406a457b882a0dec1df455781fe06c40b944db83824cba246c5152c950ef607884212412007c20043398a6216a2122c5cf0b51082e123856282871d9c3a6405980da016419c8143077a0914032820b08ff420418890ce877b09140a1830d00c60cec7d1424580da091402c8339ac6a20da18ad47d282109260718076848b01b424d8059019a0324a9d866884031624464414380da37d4454406d80b201b448081430c6e0324032802129820cea0eac73d0735050e48391370f9e44e406680c909fe07540a1891883ab241c06680c909fe2464058806700ca018c26e90e5210624a419388c10afe22920a1c06509ba080432f40798a6e4f6a036c06d120e01e449d8837028622340108017092604ea0a1c079105601e449d883700da241c0a18129049224720a1c079127601b402c8065028602c447681d51e861604a9a41d580f201b4323893a80f3075403c806d120e018c18a814901620ce441b84dd048a) (ReplayFast.packedGroup 6 0x4194743946d2476054473b81af0d460994aef44e7a0ca3a1ca36913d1d06054473b805f035e034427382bf0e8a1a3c89d93459d020e049a254a3a0ca3a1ca36923b02a239dc0d781c7038a37647378e71285e39fc04082bd06221a8c908826509ce528c73d546d81ca376291dc555227a3a0c8328e8702a239dc02f81af28da48eca078e85010a4742a36c151274339dc15e8e7ea4773a2489e83e91d0544f68328e8702a239dc02f81af227a39bc0e581cf038e39fc7388e8b1ce60af404080e91bb20f6494e520d87aa4d6a89ed0651d0e103c0a88e77035e44f473980e9241a121474581cd1cfe39c4a1782bd0622020490881631bb148368328e87227a39cc20780e90fbb1f746ec513da0ca3a1c20781511cee07140e48dd91ce23a2c73f80e5090a44f28fec41b23fa3a0a832cdd920ca39fa8fec41f082e3a348fe8e84a0cb419432251fd87122902832d1fd1cde071c73980e1039639c404081cf1d16054473b826502a239dc15e805f035e17948328e8d26661c128fed1fd09ce481e2f28e8ca3fb054473b91fd04ca19128fec1511cee06bca7d88bd81c6191241dc3e512d51e160718dd882a3054406796011cf90f0e2b8825882a30f0c7468e6f1bb2139c0a88784878722f41e18e6f02a3054474447859ce639fc0e48e8b038a39c406783c304b2095c45e8555061a3a3490386bb0f0e47f21e1ce73038a086410b834a82a337640a880e102c60f0c74688bd041e085c73a8e79007601cc349870d107639fa1e1cdd902c65a041e1803b2cae39d21e1c16302a2483407081af078601cc004946c8787139c02d8151035e038494591ea82a305446ec83c31cde033c2738e8d1cfa1e1418e8faa8787033c9d0830d1bb20544273816300e23a347398785038a07241079461285e3a2c91d85551d06136c242841b0d7a1d2c1e153a1819e095c10781511bb2139c3c28e8c8c8b17ac73d4151835e033c6ec815128c251bc12e8e750f0a39e418682672a2a3a3404182bb1cf639bc2f586451d0e39ccaaf80e5038a50bc90841519bb2016c0d785550ad615c47468e83083a054473781cb039e071c73f8e711d1639cc16086590102038435541518ad63a342b88e83083a3764b3481511d1607249d05669819e095c1078e751cfa59a42be8336acd3376473e82671cf60da49d0c6451ce5054674184851d1a15540d7830d02a21af43a5966b078a01bc006801124224a2e1608e7e917b033c96b483b917a577a3c2ce7504ce577a273ce8909ce59a473944e7819e058c7378e7d09ce580473b44e781a25a140b18e6f1cfa191cb458e8301c206bc02d8e7f0582072c7388081016e1e1492087870e8a48a40e78e8b0cb24a2c41d858d09ce0f4c1f693a10781139e7458e71035e034424f8503098a139c252922f1d095a2e1f496738d62127a945c5550ab24a2c7415669ad0a016c0e381c5039239bc7388e8b1cfe59a473b96730582196404081af01a21ab489e872d090a1724741855525155a16b408e88ac030c74b005681883a104c20c8e831d0e3a14b3cc3e522b559a60b18e7300ba59a4b39c0e301ca46ac73d566b890a0f0ab34ce7f058207247458659083e07147388081035e033c05b86ad0e4e1cb42e4855504ba51bc18691131cf14836186885b1cf20aec04180cf04ae083c73a825d1bb2483420e85711d0519166ec80e11cfe06bc067805b0c8a0c347d5885b04ba39d473c85710ad6099c7418e8d1cf61074a91868f120e0f648d5c5eb1d0d19166ec80e11cfe0344b2b8e7504ce39ec73e85e71d1a46ac74185710c8946ae0d782c1083a46ac2428e8b039a39c4a178081242146ae8d59217010659960068e79078a1554a3756579bb20384067820f29be518474185550ad63a3420e939d28563a02b2ac3df1ce9593642d80831cf1591e2f48e7aac530c3412b561b81ca1a9a74bc4bb288e3a5ab09c2b3058239ec74680f7084e4b02b01c40f058a0f64b099603006a00ec01e8e751d02083ca1456138d161d041e0855528de0bfc12c560387b20394207806123ae406473880812bee15542b583c11d1a48a473f82c103761d12b00c257005a0562afbc2c528d60974a8a8e74abe703cc97255f1881a0de41fb55ef8562577aaf0c5e51d0d577e2f38e7aa8c71554aee8e87059239e41628e7b059a3a3402e82ad28c61e1c2e4952f81a6033c32a86591d1654bc27f55dd859239e404182c51cf60b34746805d055a034c06780eb08261ab4352872d0d8e17142e485950caa19647428e8b0a02128c25f8e71285e05d2aecc1bf00ba0c44a94874524661bac0078252aa5300240059528a9a3094c35c94d0ab4b0a94143826715c1562e9208729061a4e92ac4c1152c8d557607b8e872abe035c6ec80f31ce6557473b80bf2b163a0cac48258ab1703cc7398dd902c606cc02d80f71d0e035c1ec89070d1e548c73f5589806203041e8555f881a103c74288571d0555760b181b304c653ec73f555182c651caa9bc48528e54a76208929caa6b0f64743952f8a2a3a22a95c1b505661e4aa91c08305721d12a8fd443081e546e20684131d063a1474695178ad2215aa8ac2631cfa0c7473b5427870a509aa80c06507be01cc73a8035041e00f401983851d01530673e831d1cdd528e2f38e8ca943406473848c3855a0abc15882b51cf239dc4618e8ca92f)))) (q (q (ReplayFast.packedGroup 6 0x155408e46cd8d7239dcb148e7b0f0a0c34aae8e6f038200b412d946304ad1ae6aae8e6f2d0a1ba473d83c71d061b3474685590d72557473781c1090a4a2c07d811d2a5248ca35cc3c71d06557473780fb058639e473f83110d72136a366c6e91cf6557473781c1078e3a0c242928b01f60b1caaf86cd02ff015c738802f02fd1ba63748dd8876f1564a1883b68dd31e14aae8e6f03820f1c741848500ae39c4945802f04ca0edc2ac8e8d0dd205fe04180851cf23a1421685a302fe1022374d55d1cde4a2c0e083c71d06121407d86cdad0a48ca1dbd3b7108a0f1202bce7f076e39ec02b8e772aba39bc18886cc876f0edc74680571cee557473781b901020f1c741928b01f600840138151058e557c37480d501e603dc6ec8e731d0e058c207968524211ba61db8e8d2aba39bc0dc8081078e3a0c02e928b081610b421984270d5a3a147458e870e960dec2428707077d1b36366878500ae39dc97e83c71d0655747378021004e0544205840f01aa510c6ec87d51ce51b363c283b71d1a015c73b955d1cde06e41e38e83251603ec017815101a60b2c73f8e7906221b349878175083610542518e8b1d0a10242f08500876f015c73b955d1cde0edc73d878521310ede80f80d3078e3a0c02b8e772aba39bc0dc80fb02a20b0c73c8e7f04120c449a687f113b63a2c74486e928da1b1c74383b702e9407e1e38e8300ae39dc2ac955d1cde03ec010802702a2442c06b946d01aa3a1c21284211d16407c742510baaba39bc02b8e7721335a144edc3c71d061074aae8e6f03724a2c040805d0d5a1d2c92091f300ae39dc2ac80fb24221b9e907825300260f040388dd8823b0f1c741955d1cde03ec010802702a2035ca3680d51d0e10942108e8b223a3a1202bc02d00ae04743c286e71cf504760b78057023a00b44ed82c9058a39e473f8e7b21324c3a4edc05725ad22f6212851509f104761e38e832aba39bc0108027005a0544205841d0836103c7468e8b1d0e0b3487a92df04be035417e811d1bb2117c2b992e280af22f42aa8e7f0ace15ac88583c71d063a3420e955d02de276c73781b90102017494580fb005e006c0108027005a054492086ad24661ca43a584851d163a2488993191cf64b7c9288e8705fa59741958dd908b2191c957849d1d0a0fb402b53198aaa39fc2b58e8d0ace442c1e38e83083a4bf61e38e832aba39bc04081b901f64a2c9198e89090a3a2c02e92410e521a9436391af06ae05c4739835f03064bf2987c3c71d0655747378081037203ec94592331d121214745805d24821ca435286c726c64c3c0c191af06be4bf4739511383720b24aee8e791d0e54bc889510b878e3a0c746841d2aba39bc0dc808100ba4a2c07d802f005a054418696291cf61e1412b885b0d4a49040698e790d8e1e1c0ba84a3288e102474285952216172c98c8e8a878f0f1caae8e6f294239dcb42c3111cfd52862b894a0acd7104c2b48e8cacaf5574737802702a203dc73f92c1062239daa50c02f29410f1eaae8e6f00ba4a2c0179657081610bc21484231d163a1474381c1010a51b43568763078e0f341e98826878f595c2178e8b2aba39bc20581c108463a1ca3680fb251610a474280851d1248441e38dd902c639f473986470a3a127ab2bc02f273a45aa03bd65700ed59a613282492caf001412646b98d72386ab14c2c5005a58a2b2ad23321330c3412d46cd8d9a1ca437d86c90dd608241889099049a0b54987560383fe39cab00ce852bef155442b55efa86239eaaefc42b1d0922f6a368e87117a3762aafc021004e054406b946d01aa109c743555d8226546e08a8344a5af00b412c528ba5ae4a2c74652d7a7420ab401692d6aa2b199430285a6a9a3055c73754a3806252869ce83cca76306dc94e539d87d23a229cdc3e7268d4e4e32a85c8a69b0afc242855929a14d16209841d08323a1c7418e85011a1f7a2b9c6551ce606cc18680d7017239ec166815102c603e473f961306c20d6c392856b0d1e5184b2a4011837e0174a3681630ae6492c345868f0e821acc0a68009002248ec746934d1d06103c3e695230aaa4e6a925d46d22763a041c2807507a60f647418571079915ce0df805d28da000400380030076053473a86bd0d6e51ac3a585550f9a3a0c2b98e8d2477104c1608744a27b39fc832c1bf1cde06eca504e9782a2055a191c55907810926132824880af023421585e71d1a41947398e831d020f4c0a88dd912de15542ac8e7728d60b1496086f91cea015ca378f6b04b239e401680312aba3a5c1918e6e92df0ddc207806128da4e741e081630e9639bcb0190191cee39c415f8e7f010225ba832c43502a203cc1f88517276207fa33ac6751d63070c73f467587b251b420e80610576020c05b87930d5a459c345874b1d6219d42ac8e7728d63dac73a830d007601dcafb8e6f090a46fc26d467581060aec20e8eb100c251b492091f30d5a1d2c1ec81510cea59ac73795f71cee492c0ad4eb180c251b4356874b07b205442aa86752cd639bc0ab815b05fa045ca8a94251ea239d2351c083050e47b2273d1f31c3505466ec815120ca3a1c89e8e8301a20f6c9a24151a0ca3a1c0a8913d2a3505466ec94a31ce64194743946d02a239dc27380810002002473881cb1cde39fc0b18eb12725139e0a88e7709ce3a34af784e71d1a) (q (ReplayFast.packedGroup 6 0x39dc3398e751cfa0da47398e7f002206d442d95511cf2241c34795228d4737641ec840b057e39f41b48e731cfe06d404a8e8508563a2c839865925661d82339d29728d509d613a8e8b0b2a577a2b9c3d923ad0eb61ed83ac849f46ac12785e71d1a15cc73b85591d0615549ce940f1d0a10640428067057e376402d801302a251b433982c325920bbc217829b1d1639d4131820500763a24351874523d61bac1268805061a1ae6aa88e728d4706dc739851d29b919cea3685e71d1a15cc73b85591d0615549ce940f1d0a376473c867323ca3a02339c41907b64afa127c5731cee15542f385eb05ca3a3474382bf0ab23a0c9ce946d02a24d141af8dd900b619cca07842f1d0a3a2c0428e7f0cb2070c12780b68ce7019c06a802b079515ce2aa8f6b28de505a273d1e104b1136ea60953688130ad43a243c3881e0f5498d40779d0639dc158806128da102c0098151283a3a3421684331d0a3a2c042837b0e0e3ac492087930e8a47cc3459229077e54dc1868076842f3a342198e8b00c251b4205820f042e39d473c82af1d621a8a192d4a30785046e73e83251cf60b1415c8083078e50d4070830d00ca054418e80111cde3a1c08d9217228e50bc04492eb0fbe56fa08dc0f7058a054420593452582046c7464325857209c404183c7286a0384186806500b6004c167832504ce39d4ac5820f0816136c2b9807508123a0402a84e68ae7102c0328013006a00f474084e798f2197c74284151d05136e3458723274910261e983d723fa3a0c7458571269d0c9673d8e7f21460f1ca1a830d0f0a004c17c93a50e4a1ca434792212a020c9473743c782c653021adcf6b01e639cc07b8e87048739f4008c30d063a0c7c18c8e6f002239fa120c26505621e1402d855523f259ac3c9417f8a62154a0a9c38126c104760098e96815b06dca2e40579ce6376402b80ad2c8d015e08d815100ae0b1c96f411b802600a400c802b011a3a1420a8e830ad20f9ca7140ad80ca046a02bce731bb239ec08e840b02a2035402b8e77015a15cc9de840b02a213fa0a2c3191cf902b673f83611bb204740b180ad016a3eac73a856b116a44c4a42411d859a046e73b80578faa39fa009c02f078e3a0c02b8e710026102c20d841508123a2a009c0571ce25574737928b01f600840138151023a3a2c009815304823a340bf843301aa046c743944325d639cc73d8dd902c607f208dc11b048639ca08dc35b02a60904746817f023a3a2c26d8013023639dc1e38e832aba39bc02e928b0042009c74887071bb239ec99884e70e921d2c8f986952cd2051403d44e7878e3a0c38382411d1a047474580130866015c738802f0af6102635c8e8486b70904746811b1cee04747458021004e090c7398e912bdd090e0a9811d1d16136c00983c71d0655743ee8e6e8483054c08e8e8b00265574737811b1cee136c94583c704823a0a0a9c013023639dc1e38e832aba39bc945815304860904746415381a6004c08d8e77078e3a0caae8e6f01f602a4a3687851d0e39ecb2b82c70586054c7468e790d76156427342438026046c73b955d1cde4a2c07d82cb1cfe39e40df831125a909062ac95d91cfd004e08d8e77023a3a2c1e38e8302a23a24009946d0f0a136c7438e7b01a61454b2b82c7058613e47468e790ab2386cabe884480275574737801300d306fc73f40139cfe0f1c741955d1cde046c73b805d251603ec18880131d1a05fc3a286a524221a3c375824107720eec034807780ee3762034c11b1cee5574737805d01f6090c33980691bb10906aae8e6f251603ec908805d0e8a1bac914811b1cee0f1c3738e828027090408d8e77023a3a2c02b8e71078e3a0caae8e6f00ba4a2c010855906b61d1490792290dd650c41298e7b00264bac1e087071d0d0d6e1e38e83023639dc2ac85b7023a3a2c02b8e71005e00840138151010602144868e791d0a10ac25f840901aa4b8c2d295528483046c73b811d1d16015c73883c71d0600bc0a880d30482020c0428e791d0a0b2c25f84091d1a14042d285592aa62432120c2411cf6046c73b955d1cde017494587450dd60d6c74682cb1cf250c48f7435b878e3a0c945855928620942120c11b1cee0f1c741955d1cde017494582c705863a3473c85590106090470d411b82360d6c1628e7b0f0a55747378e7f037e518a1adc11d1d16046c1648e79059a3a34041928b058a39ec3c2955d1cde017473f81bf0d5a1d5c42287930db6490439480d301f600b40a887f11ce60d84b2a81bf09f21404281865503d605241ad484580ae39c41e38e83094612fc81d8e848fe3046c1648e7901064a2c1628e7b0f0a5574737805d1cfe06fc3568757059a3a34069811d1d16015c73883c71d063a2428b86e922aa3a14251903a8237015c738811b005e006c0108027005a095c12c85672cb91ba62158f828d9b10ac35cc4bf0801136e010802702a2035ca3680d5084a3a1a08ec6b91cee00b473f86cd09b61e1473d82c5023a155412c44db9cfe1ba41e38e8301f6557473786cd09b61af43a586b70d7239dc0e0848500ae39c408c805d251600b49199523001a39e41e282c90aaa05fc12f8e8d065618c432c89428dd30f1c74180fb2aba39bc36684db0d7a1d2c35b86b91cee0704242805d25161ba491995232cc91ba602b8e7102361e1473d82c511fa) (ReplayFast.packedGroup 6 0x147418011006a39dc1588dd904ca1e140a28e81007a0f6c35391f9010a58020a2c069000a3a0c00880351cee0ac46ec82650f0a016c1c081450e8a021474282090aaa47e4120c3d322b508260028e83010a3a142149326828b0014741820922d608240028e8308523a1404283cd0aaa0512104cdd9002200d473b826500ee3a1c347811b1d02001474183e11d11046e01e83db23ad01de0028e83023601dc1048e85010a09040a2c1451cfd09060028e83023615544b5414580d2004401a8e77056237641328785002605440a2920e80ef39fc2118151038606d47458e73269e146403b411b800a046a104c00501673a0c1f3915a80d33a240028e8300ce0544b408e8d00d23a2c20884171d0e3a141f2921b0bae503a034d6811d1a00147418feb1d0201a474383e5012b15a4a2640699bb200f405980051d06004401a8e7704ca10341ed91d71d0a1a2c1208856800b004c0a8806901660012034c24f00d2025473f4069806a39dc0348e8704123764008826505620944378872d049e17947468e8900260544a1a8e7302ae39bc0e08e8b084a4e4c97c424f80260544002c157000908262ac9206800b01a47439207000a004401a8e771cde01a474382b10f0a054420e83b7090a3a247458515084a01de39084fe800b39bc00880351cee0ac46ec82650f0a016c03b8e8d0ab210741db890d24da483c3c9800502923c7203bd5e100d30ec400880351cee0ac46ec82650f0a05449f0807707b2103c74682091cf2022c16580d500c639bc03487ff042f016c3c987450d4e4cc434586eb000a01ec0a4824c841339fc01a8e770412020c2078dd900220ac4132878500b6004c0a890650e8a1bac12681458622534204ac1bf058500d60088035059a3b8404a83ef1d11046e1f38e82812b02549348e82812b00d41648e79010639fc1668e8d055a00443c28dd900b6107404a811b1d0a22041c184fb0b1a0ce41d493c900aa490473a86fb2845046e01a82c91cf20b347468095083a39fc00887851bb2016c08d83551ce9046e107942a812b376474083d7012a00d41648e7900220b3c08d8ee32b4a39d208dcdd9006a0b2473c8e7f023639cc73e8e890c8e148424f4095806a0b34746841d059239e40418e7f055a00443c28dd90aaa159c12a81451d0a085c740803d06ee0f5c04a92d2842f24a444041459d1a39e404182cf1bb20fcc2ca837b0b5e025459183d71d0250ac73a82a5050e2bba04ac555083a1e146ec805b002605441338e7528563a041eb83c12452055c3a281bf1cdd00d603280110f0a376402d8151006a3a1c90d8e85010a05147418095082a0dec13385e51cea39f474694611f560c7418c831f056a15542b38e7f1cde18440df874524520f043f683d307ae3a2c7448e812a6a191ca7c4145806a3a1c032815108460354015857107ce4e0a04ac0351d0e01940a883f3012a3a2c212859701aa39e42f28e8d0b2a17942d58886812b00d474380110bca3a247468eb1056a0dec20a80850f0a376402d801302a21d1491480950fda136c1e24095856a1e146ec805b276a1c14345801302a21554a308e7507be025473983c72aa1025615a9235246100d60088dd902a2093c741840f028a15542b5856f0ace3a3415a8217006a099c73a8e7d0dee3eac18e85c90b8a39fc18c8e6f0b1a196430881bf1d160254742842b0976310a01ac7851bb215cc01a8007007a00ec3e68e811cea1d242a8820f0e1a4b6c11d4217881e37641ec87850d161a543a0876309bd05161278e8300220b3c6ec815128c239d401d82670ae61a4c386949704b2085ca5d40119cf600440a28e77058a093e2b88324828b19147438e7b0022019c0a883ad028a104c2068e8d1d0a0b1c04680d4828b39ec12781451cf20adc3228e8728da376402d913d01061d143758e1b061a004c0a882751cfd0eb60a28e79056e37643228e8728da39ec008824f00b6102c217842908623a2c7428e8d1d6216540419486828b37641d68e7d04c639d43228e8728da39ec008806700b6054496481451bc610bc214843106d23a047458e851d1a39cc73f83db010a0afc0da929c875b1914743946d1cf60044033824f02a2159496483ad081610bc21484311cea3a2c7428e8d040a021415f8eb124d915963228e8728da39ec0088067049e376402d81511cf2020c15b8f470dd647cc33a856501aa102c21792411d623a2a2b2ce79011a22142b28e848ceb39e4041946d1bb2016c1638e8d1cfe44f491d45658aca15a42d78e8d0b2a221a1d6c6451d0e39ec00880671bb205449648de308523a04742803d075900462f58e83049e3764743946d07b2103c0088e85255e48a4a3442c3861a4e347374275862251ca008c01102a202349608e771d0e3a0c6ec85e71d1a0afc37382631cea09d41748f71232d09d62f38e8d1d0e376415f86e704c639d40a28e790cea3a2c1ec824f02a2252c7408e890a1e25bcb014145858652f2008ce83049e376400886bb0bce17ac7468e8704ea39dc37c91df0d4615bc3838e8508563a2c33a8e7928b2051430847079bb20f64a3692af24521d744134275850a102c6ec82bf0dce098c73a829b1cf219d410482748dcf3764a3693d88d770ba400846a390b647a41544673848639ca008c24f0bce3a346ec85eb1d0e0f64a3684650816016c00981510d46))) (q (ReplayFast.packedGroup 6 0x56e26ecc0831bc935e60e493789adb104cad847bd8c961ef26abc41523e928fe1f28a3e9a8b103c9064cc3853e471a519c5111465223606c888c996f0ba41514973806e25ca2abc1850aad21e603f887898f303c49d6410787aa041a621c64f22f91a66209912281bb037434c4b23881643b253fc61f1a8929de2da8fb6853316d414c4a3f88461bea4f9ccb71996137466149db81da4eb2127c4bf049d274e02891c8931b01740df924092df013c1c183a89187037477f48b585824a1a443c2cb0b464f3a442c6071da11aae0e186590d5508668868219220d2206aaa90e0908b181430683c6905720ac0ec81e314fd20ae4c689d29013461c8ee46b98d720aaa3ffc4dd0fa91fc61f48a408fdb1754a6c47e1a48a44da3efc4f327011f7617486b927fd09b6123826c8fab077c4b347cd8132162a3d1c1e30a11082e31383b904151e3e3188785a9d60be4aa0475780e237ea3a4c5270ab9086610c91188e4b1d9ca08446d825a11b2391c2611ad91c1e29585b90abd1bee29092988df3397470b46f781e607fa378c14902cd088614082208dd7104c9d346e99fe63e340b18e2e8bef17dc334426b8de609aa373c22d0d771f2c329879d0e321aea367c5b5045e1e6438886bb9f0215220b5c05d00b605aa35cc239250208f2353d30d0b591a8eaf28d9c8d2706cc0f3465b82ca196a33ac123025229da339c56b1071197e30b922c8c8b188c3b887a31bed17de1b6836b1d22199a2cbc597165d175e1c5916a8b5f02fc9b745979c1a2c9a2caca3f025a048c4fd457181da028a2b7c5cf29b1159e21084008acb0af4131961a89bf105ca1f44db8d520d0a204c10d03010f9e02592e087bf07140c043b799f60edc5528477098e132c27b8d071a4a344422984d513e607641ef8c1f23221dd43c7882a87bf34444f981d902463c940fd83331ec1059e09181672cf652221e3c38b07990f0e2be849e876f2a941db94490c7a132c2638d1113e6076468387d10fb21b4c3c891dd094a048c0c843b7898e2a942658d071a2233ec4f981d928cd0ec621694da875b2f746cf42c7845a0b1c18543898e4213da154c27d05510d6e1c8840686ab16c468143258b6251ea18fd4eb282e044ca378330863b173403c43198ba64d62164c5f722810adeac382b70c26199a163d48f0a950ade15b95868587255c78742b78c32185c2ea8d56850f00bc00f813484eb04a40918aa884ab0234215945284a73e847ae81611c9909466ab84dd1af1093e0e69674849b46046d44249a99616a2121ce6b1cda196472d4219a21a0f6c73142178c5a082680c832a82a32404805414d852a4c2c182414588a64cd208ec0e723d902d605081ac81670bcc41b87d1226d01de13e85ac80af193c3f040358c1a181419440138822070c3c9401182723b52007c0e70811001e20880df094a05cc36786cb0eae1a741fa80070125002e25292dc801303a49bd4005809e31e2001c003274200247398003016a001405c8dd902a239fc15996131cf63a1c121800e8013000c00280f3118639ea001c0050006547c0018011000a03e40048e85001602ca004c11d1cde106420b80088023000c0058e83000a030405f815101ee4d147438e8d081a3a141c49342801704747378005081e107420d8e872886002674680571d15000e08e8e6f000a035c0608dd900b639fc0df800b1cf603dc0798e871ce6058c0048e7706223d940018e748013002c73d80091cfe003e6ec91e91cea00ec002835b023a39bc0798e7302c603dc74381bf01ae016c928885b043239e42b795230d1e492a005c0091bb2002c1338265029a39d41078e768017001406b8dd900b604747378e7f037e002c3a286eb0f261a2c00480c1001e3a040088e77062253ec907966900ee15540358573006900460048dd9002200ec73a820f000a02fc12b4011801204747378e7f037e376402d800501ae002c3c9868b001e3a0405f801302a247acaa88e731f56004473a400f9bb200f40a2400b801239fc08e8e6f000a02fc05d801301060214000800b1cf23a140078e7504222024740814d028a1a2c90282091f5639da104c3110499053600280bf1bb2099412b8e76828b001406b8dd90026054408d807328861ae2007c009023a39bc73f8dd904ce003c73b831110dd003eb2680099cfe00240078e7680d3145c3744011800a0304034400f801e020473880851d0a020c73c8005018251bc73e85670c660c6430884c11ab5003e186811d1cde06fc00280d7017e376402d87930e8a1a2c9148077001e004473d8e810236099c73a94df28c23a0c2aa83c280ef001406b8dd900b63a1ca2180f71ce646bc73d4011823a39bc0df8dd900b6001406b87930d16030405d80b9002610d40078e7b01f239f418c831f002239d4034d4770cbe3a0a008c20f284d003e0028dd901e619ca004c30d023a39bc73f81bf000a035c0608dd900b60044a7d8f6504ca39d473d80f71d0e000e00487930e8a484434586eb0006003c89d807504a63a041ec8555006b4c9c7414009800a03dc743811d1cde035c6ec8083001239e40a68de322ce3a04348913a80230c3408e8e6f1cfe06fc00280d70182376474481631ce6510c0798e7b04ca004474093af1d060f6410b800100164df41244011807a046c1ed86a70d16002c902824c800b44f403b8e8700d2) (q (ReplayFast.packedGroup 6 0x551a00bc0590996005c006800b0162008409d80cd0666016401180631dbe01b40f988531e060194a8440cd8162191c00540b18162002c2b281a500b102c605880590016124445080cc8047002c0118017047a161c47240cd824e2072064c3d7211902ee1bb839880db0034031901106d23b7a033c5ef0bf21a12005c875001655fc033800b00da132c02c406d91d202c4006849d11da44dc3e88767294a212c03681f300b101b60318021002e04ec76f406780165872012d0691cd6098c84d400b80b2002c00685850176005c26692090fb9002e2c28021088a132c036850f099a13140648da9002e0094011823b004204dc066840100ce018c429889b1dee3cd479b8f0700163cf2032c065100a20846f582611bd9208613182671e8120160328f291bd2099479648019e8237b41318f2c8d07049477c41a5801a005c0319011004206940a8434f87ae406a0ffc14905e644b2093c8e9016223b400680bb00ce018c0108017027601644429011025207cc97f8126834b07cc09a400d801a49740ff81a484033e5c7a941a584020d3c71581a51002390a1a7c34f040209944008682869f0d3c10080c900ca552c8178805034a41d20ffc02303fe005c11e800d0b0e0cfa400c05903fe17ac2c284cb1f5107fe02c84cd03fd1a0e1008065207a098c83a45658b1258721a7d61d0b120d3a23fc4a308010d3e19f800c8403080444485892c9107feb0e80c90176018c010801703fd094e17995ae840349bc00641ff83ee04d476f41a580ca099c1308e36815302a403a406d8b0a3ea2006c821114a03240318021002e01b4231813b20223b54aab92310019049e77d8f59090a3d82006c063002e0084231813b20223b5428b8065025200347a1406d914a0f4c10080c900ce01940318021002e07fc036813b1002404476a81d12462094c48e91370fa21f6c388873706ca0c9c45694891bba05241a781271f3e38047c6840f0ac901b60ff806d114a080406480bb00c611fc0a8901103ee06940cc818300c6404408f89011bea22c47d18ed91fbe1a0cac78d2f25dd11fe247805883ff21cc489406d90e6244c452820100c623640ff8151091e01b20ffc8a5019202ec032806303fe123c462847f1f45231606480bb03ee018c45281ff091e40440cc811f29ee479c46248d980ca018c0108017027624b476a81d12af20c9c45648a591b221ccabf8885023e02c4032806311da1864a4a82f3064e229246cc8732afe02c410081d129ee229489987db0e6e37741b38223059e236247bc49d2021232623c95ba910b018c76a961c90e701940318873110a4e2cacd4873840216244648eff0afa21cc1a8958490e702c403288f7282a21ca77fc58926fd236e315864891b3019493c48c980b21624b0e914f019202ec24895272a5a13340fb48a1892a0162438c3512829080646482010afe236a100c20100ce019445088d910e241148148559209921c646485852a8621c246ec4450bd9236600b80231dfe2322450c8dd00c608040328327114216dc30b88c90b0a21c446c824723b6149cb1d48dd9192162446e4e2da07e38b413290309eb7099c71b420184020cfa7a7c45722693d361a086109e8f58242fb48b18c32186c4584f258c2e186c5804f21a8de3e5278ed0370c8e40f2787c87d23f53a8e7518fbc9d5f3abc0c481871e413abe00181851d5d3c2e04493029d473a8c0c581851d1d3a6e26284cb08c1356e03f80851d3512ee25d842b1ab53bfe2c2823c9dc31ad439d839a9c1b1864706445f810601fc0428ec888bb184422f845d00653b46551949d15313ac620984409d5701dc21693da9c7f013411e4d8d889217b21c3c557070e3a3237ed0eb1c890af613e82a6823704b49f84027811638fa006cf61001a3ac4013405f81024a8a013cf5d08220f4c7ac8def01ca3d7c0138f4f04ca0fb47ab94370235009e072841107a610f402f875d0eb61d649148751057a121477d927f004e044c7858081037a1e4c15682bf2be63d8c2168d8d1eb50af61e9935b07da3d5a006c00d057a3d52006cf5d24ae3d8420883d31e3603a421d87590eba48a40db805f1d561e4c7ad800d0dfa3d8c1918f591d630fa47af46fd81023c2c04186fd1e993aae20680e9015a4b326cbc527045a152a3dbc7b71b2d330626c84d519812e5e5cb89a516f21bc4526428b8516000a74bc6671d2219a2746c03901c205940394e8b81060abc3a24e8981c203647554e8784fa0ce22f9cd170b6a2eba1eec5f317c216cc6d24143a306050c1ee4e85818203440fb4e838bae15d2740c5cf0cc939fe3888e7a81bb0acc06e4e7d8cd21e4426990349cf71e340f196350a1139ce06f8e72811f023c9e14e79885a1002559c2b101d63c64132951c935352cc4d48123156504f6017801f027939de02a8551262d39d613a812d13ed39ce206867e9ce3064436a86d1233646b4af44ab182da01c45ad49ff93fe048c55849ff93fe04b44c74e6f8b62348a552caa5238a33b2649cc69238a29d2564d3911925287e95486d485730af415c906e905720ac6498ac903ae287a736c97d151b29cc0f18a8c861351f41844e1b88a6138c2444e178c32114c26a86392ade1222706c61b0c2a30ea6fbcbdd1b1d3796b0491a0916b070c45a47078c3a1c1a1dbc4cf076d0c7e17e831e8cb706c432d4de38c3e) (ReplayFast.packedGroup 6 0x505c4ab8b6a973b18c45ce4cc78b6e5362662d635206908ee018801f047532fea379461054532f66b494111a851ede3db8d7685870be425382c2997702f4b2142c3a9d6505ca9c82c288af115c3084cb9aa164b3a65ad2a10fe532ce0e7940299070b0415a90b698c70e045204c619f42058c726420985f208241a24c47854638fc15346578cae329a604c61509b2462a602d4b1086653625f6d01929d52dfe2718b7e96d70be4a75901906612c861598012963f042c150432d82160cb2184c44f025a0c242334b1d83be2a3e26e87e0951319345b54a7385e6535a4efc87d1f45202e2d8880a93bb27cc26c84e3197115d60118cae83c305240f040278aea4e8a011c0271512008c26389c38c5259dc2658681a7a619a43d89155039a4a3cafa4023951218a40138599004652c439093d30996159417c862926be115cacd919502ae0cc447e832a8acb0be4705444585f2133c1a18345098e51bc114d5390661008e01384c713862a243148027047251142488f0f099e008c4ee84450aca29cc0fd8335163a08a47f38e6d03be1a024eecc0513be2a3c66686f11975270e54486290b32009c2be825d00c6133c26581fb236a47eca22833509a621f423b8a851daa179c4e189dd13bd29ce5f68c0914e52c760108b21163e2c744ca84d52865277601089dd03be50cc7f98e151ffe16c4a064c0998c2319437889c29807114c2fc47a98c6252c43d494d8819b173c06647a98b42505a1c4c389296d1de63bc84ae8f2f127c80546f183b21bc2380c7970f521c024eecf0f0d03277465c8c0303ae1a020bdc1f103da4554005817b068d2e76278866883ff189c0ff4b978c16183c7414ae1851a2b82462d609118a07b49478c4690430bb4410459385da0b940f788ed0b260352549c4c50c6253aca58831f09e20602544c7210b15214e264960906de578c0f688ed0f6252643358605084a20547be482190ea23b42c947b190a619a2036cfcb0ccd009e64f882100da329c01087b100420d2432b86e71631002e005802693c3002c785445d801611724e9c00b1e8d25f600589d2925b002c74b45f7801617da353c00b0d4d09560058254923b002c8cc431980160c62002c00b0009244e0058fc29203002c7e048f380164f92478c00b2c310b8600582e091df002c87a474d80161d32476c00b218123a60058e9091cb002cb0348d98016320a462c00b223522c60059604915b002cb0548a580164b22450c00b28a9226e00592c69113002c9d9488580164ef243ac00b232d035600580d48067002c019445980161162031c5cf04fa018a1a4c5cf27b609f4306860526e20d24127866480db329c6508021089e32b4a4e91370cae1a143e785cf04fa01b49ed941719522ffc29295b490e718c4a588dfd10a757243334821904204b465389d9194220741168b1890973da47b784851df9208665384cd151225f4094881d045a28d2031c0630cc913b627694b0903b48e4a79480583ae0d9a3dcc4d50fc11ec62be868517261f143cd8ca91eea165cabd47439d3e4a440514575a2b615d2342c5b51725195e2d88caa8bf308b429382f32b6a53522eec3f317cd172e2a295208acb16d42d88b9c80c74dc403182448a7314dc5f38e1f2296100401887b0804300843258cae864709f4ae1807680f30294873804d02fd008629c864d004232cc2fd8cbf2b5e2782010c021004718a49e94021804619340108539196601e4264812d1525008601085310a7219342f7864b0aca173c2bb824527ee125c8ad8dd71ba21074a378dc7057e15642e58cd7197a32c43dc863924521f44191876706ee460a010c5390aca125c010811f074a37348878175996a195c66940218aca14e4011864d0c9e0e9401084b50966125ca758dd31b9a0de42e78be726e2375c9a79131083237446e383f925960c8a010d4b1004214e401183a50aca193c2e786652a2a125c302940f097236dc6e68dd51bae09146e88dbb083e44c41bb80ff037a371c191874302e9159626280228a73131c0114445970e26945cb81d714990e66093861085df40d40d2c4d325ed04ee2988244824f002c98640798c9a194488a8cda80db177403c40238c9e1934663806d004603369e992f70c121814066406d8c9e19342e78cc68047193c3268cc70b9e01b4304864f0c9a331c011827f0685008e00581270c9e23cc33584f101aa035c036862f079e19346638605198a18c460085030046318c47888ef099a09149de8d8d151644c4a2a8b1f048e37246e18dbd1b82371420e81d3058237fa093c64f0c9a331c036860527b6008c06082ef102902c62f0866680db193c03640638a722062011c64d0c9e008c03184ed198e4f4c005802300c613b4327864d198e13bc27896090c120d0c13f80d503ea4662031c64f00c619346638023016218243028663019b0d1412785a68163193c031806d8c9a4f4c66340638046582427984f500c6002c8cb85cf06de019694c85ec80c7002c01184f509e6134cb04864d0bde333c0318cdb278e4752031c00b2c123aa4199864d13c232fc604815b0292191c6dc4059993e04b4542402380461314a5893e9284219ac8fd864d0b9e32fc604849f13c205246dc40238c9a193c97b8cc680431774a5a4017838a06640fb400dab12055a005c00d001602c419980172c3a1604a8780cd0b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dd623c9110929b25346ed4e55aa9a098caa44e059caa38141eb83db21f5395687c8e5507b243da7b8c24713153dbea0794e127ed39961ed83d9217137ae6f482611bd539867da943d1c11396672190c507b2430a72bc4cf074914d629a8552929b3a8c131894c9c0b395c1ea8e589c0740641934df987b23b9253cc85b0ce60ce2517ce611c5d285e7018a791bf1282e5058a1709c628ba6fccdf91c092bc68b692988b5713dc2d54aeb95e22bac57395d715e5398683d83d920fd1bbe73086ef1cc916ae4ee90f2824f16a42d5808d024d3da61728f6585060d0a7b1d25106dd3d6e7ad953f1c56099481e4f5ba0ea3d6c8174f479c56418c1ec905c8757014c1d542019e8e09941004f479e9205847c84eb1874a0862753c551043138ee28f92b49c47388c71b4e35a08a0f648234e3181b203847534e23a11e0f6c84b49f381b647fa384ce231c6d0b7e71b909507b2425a039c0e304ca0b7c3848072819303244f9456d8ada175a714d39904ca388e84783d72129334605f80cf03f1323e14d9636990b389471483d51c4527ce6428e3493bb27744f98cc119a1321671883d51c65032606483db07b2422a064c0c921252eee01c803700052ab671d83d51c7907ae07081ea94f30f6c1eb8fae9103220453c95711c992a9e9a7944d2b5929ae53590d8950f01c40b44a7b95ee052459c4a79aa060f547234a6b9c9e0f5c8714a65a9de38724f7cca326da34024e4ca59025a2eda2fed5a1148911ae2fe846a938f16cc8be49c58a5616e4786497ba7a219aa4bacbbb2b422d1233ccaa7155a0ee454342318cf208c245dc64d14d520ae32695988f2f16cc4d341098212306c08489ef0f2e042464747978c3618e43e8871102121dcc2678ce889071c4419ec22d2b450426084833d13690d3631f87db0e6e1f5c37a82d524c6089c13781651ac50cf619e84830c7e1f6c39b87d90d860d34084827314ca2bdc0eb8805024622ea19ec4cb0f2e0424241834d0c6e0cf40fd882b03ae297a45dcd6304ce05b2415cc9920151e5e265810909060d3431f87db0e6e1f643c886c32b8e16c44158aff117622fc5368c490a1253141b381230a1a070c159841114f5120e0848bee869b04242678273181d0426642834d1d62042430d86390f9e1c6c3eb87a70fa21c4432682f32b46522402285770f2e089426585950a56091cada83170ac2040c1be84831e8e522c3b98aa68f2f1c44265879712ea0d644cc4797a9161dcc51c467592f619d44e341098aee27144e481fb0c6e0cf43cb861b0c721f4438895a3044a08ac17987cf0e361f5c3d3864d143a29e429582472b6a158418b810906fa120c7a3c82d029d29e61798a1d247a534a4e4c1fb0c6e0cf44ca8796938b18dc19e861b0c721f443888637093e272453c89c4990b13346424f419ed620e42f64f359ed6097441c8ef29d6316141a64c85990a336e1118ddc990b18dc19e834d099e15dc84e825b09922574642858509424124840962b04e6265a642c61b0c721f5c3d3864d249e2c9c673852b048e3c342c8907c98f709947ff4a7b82da451407291d0905f0994853434d8c3618dc19e86390fa21c4453d8cdb18f656f430d86390fa21c44ad1834d101e522c4d795a113390d3614284cb0c3618e43e887112912568c02287db0e6e18dc0fd8ac520160d9c92a849f069a0f4c4178e1498f7133c66d864d22fa386cacf482f84ce20ba53dc61b0c721f443888c7b190a29ec4e74c858b62571a63dc61b190a273c2678c7a990b18e43e887992b0608b45844c7b98f63212033c12500ce1ed270dc27313d5336e2d8963094f7522c53d45af8b5e222205ac15b2842492405e81c7016931ee0598c7a94f34bcc0ad9249038e336a535c5b30f6927264e4948b14f1297e5358a5e991f0dfc5504ac5958a564492c8c8e9af303ac75845ef8c3e386a164c5ef05910e9e10783a683d303a40f44d5b81ea35e223bc0811ab5069e0d3847702711c8e15887229e1f19349ee42178666085a785c05b23d51bae15a86ea820f037c08343258c9a0c92164c65105910dfe30d837e9a6f039ca954009836e00221d3c01d074d001e0de8006920358244804671857e19c20f4c1b703d1201eb04880690f3564c43c4913ac12244a478d60911e12b260e28888905720ac2d88ac52b2249645644ac594f626240f18ac494d729ac0f18978972f181c5cb4d2d9a5a051469b4f079ad605146c04efd872e3bf46074effa2fa019cb124efd93ca052466f4ef9872e2792461c07f11853aa60ad81c706d93a961798df49d2f28a44de8351139d35861b0916e8f6f56343db4d2f8c36185c6274a7d9a5e32da4a6c94d14fa3a947df425184a213646b04e9186760daa355c41f0d553a0e3258e8298b7192c3268c5a9d07193456c4e6d8b662cca71fc1df24c5387e69782a29beb04b4a3f4ded81da0a9a6ebcb930b6632aa6eac70f0e3646126e9c2271bb9047689987db0e6e50b420f9579212206dc08e4dd18c360bcc09494949b9b52245c6815f2af137262d98aa09b8f3a142914dc1a8de3702170c2e120a137162ed94d89b87034c1e84dc184b20b141514249a8de092258fd019163d36f605f92089b77353c6dcd1c515b1287643181d703be28726a1d63d0ab534be99182a699b7393c7af81652015334e26e9034999f0b1447e4ccd8c62) (ReplayFast.packedGroup 6 0xdbc28f81dc80df15dc102803b0c6e05fc095853107460894037822b0bce169ca6d80d105ee3e3c2f3833902fe0e741d1856f09ee0d7c18694eb0502201c7ff847b03020c9c07d83691dbe28647bd90251de23ee4735818b24c108ae01d817f0ade14c48b182251f7e17b42db8b710b5a51bc095817f073e081431b8639093e1f3c7ad9139165a2cdc6f18b28844b05fc095839d00760e8c112412b8b0a04aa112d41705022402095c637025601bc112412b8aee081431b812b09a201e401d853102fe58b41248a2109420c34a7584b927ee179c2f28f5b16320b7c72c8f471b361c8c6fc420589960812112c17f27fe08864ed928e841718c42fb42058b0a00ec0bf8637230213147df81dda9d636a40e681c5093a148a0a7c5b91b9500ee01d8637029e1334362810905d2214c7ef414f807618dc7d3812b82fe01bc7ef84c908d904860d4928e80df14c40bf8fdf0992173c7df85a727aa052c468403b80760484607803b02424274095814f0aee08840378a38829f15dc01d81212c4618e43e8871129162792037c2e904b618dc037412b807604845938dd3174104860908f27025a298a090c61b05e618ec3e88711292a04b42bb803b213a096c1108637146e568452782e900dd0116096956d06b100ee2c2803b044218dc0228cb705d2216c037c33b2a09011657a85771e4a18ec3e7871b05e619dc3e8871100760884263806f050a14fca4495a3008a28dc5988b2b024204ac9ea84351b622ca2095c8770c761f3c89c87d70f4e16dc6e58b370b9e2ccc29595610abe15741be8205046101be2658b2c80770a445bd829103ba186c31c87d10e220a44105803b099615dc7b5812b00de2a14a4589a480df15dc30d86390fa21c44ad182250456194417987cf0e3619dc3ec87910fae1bd416788951756293c123826d29160484b10831700de053c16081bf0a0e480c90a84550a5a34ea095c57717362f64b1382470a6205fc51085eb02550a461058dd3044e00ec03985b317fe306c2bb853102fe28842f584751e8d082e57a8a3706fe265a095c47505bd00ee095803b03bb45f432784c7174900ee0958073007504ae01d863f0fa21c441488561172618fc3e8871105221f643c887cf0e3615dc2658ba7112a2eac5bd8a4f0c2e091c1798df12b460dfc090812b2c420c5c11281bf098e2e940a785b71906141c2f684350a1a36c40ee9214829f091c3e7871b0fae1e9c2b1820b076a053a2b0c5611ffe375a2b0c03b0c7e1f4438882910fae1e9c2bb8bab16f6185c1238ba304160ee42b0858f1ffe2eb2148c2270b66568460d817f00f211d481e82911d7501ce11385f4807715dc792803b231a493c327864d00e6131c5ac8b5d1f7e51c2039c17f098e2d6201dc2211cda29e403c901506be18dc19d8e4f209242bc8408d9d00760a3c158807306fe2b7280acfff1cdb39b45714fff88ea05fa7e1c1f506313f0652f817e844304240bf822114bf3e6402782a8947700848be42218aee0882236c5cf1f85088631b810902fe0cdc11085852222297cb0886390fa21d9c1ca8a3b08da125c7e04a3b898a3ffa236cb27230611b451d4fff821208840bf8fc30bce18dc19b85852222297cb0886390fa21d9c53c83952a0a2c9c3578b2a94bf439c53c85cf1f8613147ff8a5ea017402c7e08994844304240bf83a3073a3ecc4588220a00746343278d06844318dc084900302fe0e8c2988fb304421164a535003821205fc2e784c71f853ffe1f68496845308a41a24fdf8b0a0262110ca7904413f2ea3783428e87028c5ea87429f874fdc7df85ed08ca536a7e0ce4f2092098c1339081215e179c7c74fbf8bca13ec9fb4fbd8b6a2dea7dbc5b515c53ed632592430fa22cbca4d8ae29f5f427c8204f958bca086276ccd8d01a923ce479845c8ce3265433847018bce1c026e4cdc9149d399621384250cd538f643f8e3304c238f2380c5e501f223b2013c5cf0c5e15fc29b80268bc31c04ac1406384fa3ebc031401586f600546ab45df8bc2177c06a424582b6071c947421b84b6216c10d824494bf07ec76c90811ebe402c4ca818b14be091c4314e4199a20dba341c24702921a0a556ce411cca2ab26f9d1b7294905d67ca817492a318c419592830cd125064a8894100051c8e3918df29f5f18141224f2b9f32012c1544573807615ca6c2c28b1e55234620088d11b09380e70183449f570c642d44fa9a6423462703c5b5149d36be293855e992b075c0c84acb8b6a2e9a4eacc9513aa078c5654c7d98fa34826c7c64b0c9e363a540c5b5171119c670e9003204e3fe480e9017202a0f5c33849d593aa3254540434f9c0e36bc1ed834e9ecb033c7b243ab88f20eaa510d40f263e169a12fc0d304bd263e510898e9bf337e46f04fa38bc617b27d0c4c714310eae09e83aa9f3f05648084f9b8316263a1c9c6070c0a0e4a5eec64b2c8109461288bdc9f2f33942da8ba08d0b1a146534f939f260a8a7cacf951a8e0e5c68b4f95872e33aa7c8c5b513d532560ec81d71929288651081df13a9049e8358319024d37de67d8c1106a231aa6cdd1011cb60f6487e4d89943a27426c2c5df0cd535c69338d8484a309446c484d51ae12f761288d9a875b2f741d68df709aa35d237ec6fd1f353e0e1cb8ce29f0315442c54f7d87ae416a777c9b5048e27b26fccdf91ddd)) (q (ReplayFast.packedGroup 6 0x33921daca751e2a31a2080c50702020ed495b84c72ca623121dad4090202141c29a84c7104104061da82f9109e01cc00a85b10a8a59b46868c7515420404047c61524864eec3e882cf0da60d14155816f011d151628385b5076a01cc42780150a6a151440e8a811596077c5478ba2918b493c30c8b288203348c3188cf7020244da427c4cb0a0d20865d186191041141e42783b50a0e15bc552484f8c6e213c550864d0b623b42427c84f256e44540968b26909f16c4674933b19ed15162b78fa88a0f0ed400a918d0b6a0be49eb8507063d1496096830b0a8a2b4a1dac84f0a4a01cc31b8337021208b495b83b50a6a3cac4228f2e90a7128c8a540279252216c013484f95ea186c0398a37021218ec3e8871128120d645718535164d2116531812d181d2086a048cd517492076a048a4e900f4eb41f847a99df22762398c12910391c8e29f8c7c82f710cc0bd45398b9a14e2170c0b905c11aae16086aa8d5f03a49d846a385d229f233bc35f1439163e3188b6a8abf060c73a41f592ee16d4a5f407383ea01cc2af8563980a53642b788c48abf18dc2af856185d23a422afc0730abe129c2af80cd03e9157e26680728a4b08b46ee407383ea01cc1beccb727fe09dc9478ecb1112176473293d480e70df403981f5002a0334b3692b728122b9caf58aee876b0ed45df8fbc80e707d4039850da962536431894170b4253aa039c01506fa07d406687212cda34bc28684c700e62a248be450d9a5e59fc92740738c721f4438880730a490df631b81f504e71c84b048a931d222084068833b06f907d628681f5166e005468c8e6f256d07d62af827303ea133417492430f9e44e43e887990c2a132426787fd0ac213b468194f5165515863cc856113d255ac67e45619a7e53d459e455f83ea09cc26682e924861f3c89c80150992133c2af84ed19fd157e30a8d3d1aee55ac50d453584fa3e6400f84c72b8614ce03b8eab080107d60fa82730c6e32dc9ff9089067609dca75928f22da2b220fac27327fe18dc844833b29d64a3c0e281f52169143613982e90ff913fe70584fe89db372cad58c0888db16dc9384273802a13b41398fa928124adc579427389da11b413984cb1aba2e9ca75816f098e2e949e08ba284e713b400a8d5d1f6a4adc00a8f9704e6269a283cf97201a04b452744ed802a346427684cf002a2ea492187d10e22192c3da831f153a089c185812313d513b600a918d1c363e5a236c01509da11b4286850688db00542768533002a11b4276cb2f09da31546e98be28a6750245d84525976629541ac8b808a1b3574571450795e650245b7446da4861f44388846c89db490c3e887111752568460b446d876a4ada22ad2d120e50ed619e8fbc87633e0c684437dac120db40f78874866352fc1178976863f3edc59742f5805a0602104c3fd0ab504ae7c889a680cf33fc2da8ba4802b15dc2c2803b00ce0052090d17100150056095801480cf048431b833f00cd005600a803b0242053e31b8631067e0822080c7d90f22343463a8cc51541005600a858502020c7c67d8d111a3e32bc1dc8e17098e341a080c10122c60c7c00a86390f9e1dc489c87d70f4e161401d82f9098e0bd40a7814513dd053e6778cf5029e33c217ac2f519550c7e265801485eb346c681945719ed09b66d38b88846314c41184101802a048431b810102fe0e7c265849f03f6402a118c5ad07620ce2080c12124dd019e3188f21282d005601d8015213a371412c863105f253aca5884b5045100568b18121046218ec3ec8791002a324c66f8ced19c6334c54b4015a2c618dc118863b0f9e1f443b380671f8209b4328831f089e460c1ca85850aa6125c29288450cfa2a943e8876723060e542a985330e62011c01d82f91a8605143988101238a0c0c17a8851109e417400a9060863f471454c4291aa72500a118c0670462154c302860d098a00ec84e8dc1045108c601d91630c721f442628767072a08c417c8ce119da051466f42318d5e460c8e28ab480cf08c431b806709360c7c8be81390c9a27f46db406784620c7c01d918d22fa0a4431f864d09da1f4456c8d4f00ce28b218fd62f04e647144bf42919dfe45f4327864d27fa5892136d24f231a19346dc918e84631614090803b0c6e05fc8c0962d222201e4298833f04920c9cb0786ed038e072c24e82a10d4508ae1dc820590fe38f471241dda82e53aca37820482431614037c03b00de0774090406f80de04ae31b809880df15dc09082e9024200ec0ee8121025601bc01d82310456131c1b482e5282e53ac5f4953923ca11d423d8edf09ee17ac50c82212ab644aa118c4cb025508aea0b94eb098e255c102d539064d04ae09082e9025507762f394d882570484037803b282e57e4b168534824315dc09084cf024201bc01d812b05460aac0ee94d9296230141b782cb039222220eec4cb05560774302855318f257fc9d6412b807601bc09582048443375c51d4205a9d60dbc3d481c51c7633448b68fa28257132c090c20502560484155412b825601bc2538205825600ec10282ab03ba18141108552844b52bc9418326840b04ac037803b05f2505ca758fcb20320cc430285532c5a390414141dda82e09e418f90c705f23704114833111e6025c8a8928e8257077401d86370aa6181418f812a83bb460401d86370257) (q (ReplayFast.packedGroup 6 0x311c7a889a7009a08548bf86a71d5653c2299c9a70a65083e2c18585041e257600a8cac841f16142c18cad0a9e088c2c2813b0b0602642bb88f70fa21c444ae86350296350c185820f02fe131c02c46358aa204ec2c18585013215dc1198ad9098a35c4a75863492bb04ec2bb858511ee1f442c18099150a161409d87110a9e088c01085770f6a0c1418582f1025a25746eb820f02fe131c64f495d868a4f5c43d855a91ef18ec921861719b1206619f888082ff18d409d85830b0a02640bf8d3f29d505fe31a814b0ace101c40c840111ee10b406880d30276160c2c2809900f200540bf94eb2a7210240c0918109960eb42f6945f08ea29d476f8ef11f36409247bc13b0b06161404c83272a7253aa31ac13b0b0616142bb88f70446154431a895d23c6159c200833b281e2204ab28b1917fe32a490e8cae92bb160c19d863511ee04ec2c1858501324224084895d2646361a19cc5e705360ce24aec635211204242c1813b0b0a026405e80c1080200bc438c27d2b8118d647b8551027615dc2c2940f0b0618d40608401245e052c175833b10e2179493848718b0642241428585013222046058cdd18ce2a543898351156518d647b854f0aa204ec31a85830b0a02642bb940f011a4c8c43891e30ace101c20080d301a210b47d5927700a225742f6945f195a24ec0648a7115aa091c523495d910232b2438c8f70b0a154409d8577281e160c4ae83371b3222046058cdd164a319c4388cd69b33161409d858301324c8c2f582bd0809257609d85830b0a0264ab486a305d24a3c2d193850bda147c94c48f792ba05fc09d85830b0a536c0688383002a18d4456801b00a60e8c0ae833b11ee27c231ac5830b0a02642bb8d7112ba14c40bf94db0462034489a86351e992686a8289a09ae3153c69f8d71005e060405e93231b0e40e42ad4d879d0e09f42f382a69ae314cc2034d3fa3c639748828400977708d411980329297192c4d48db28f9b2eec03a413b9a7e4f4c09d92f70c12173c4a58d710bda0a6c72e87cd20720d126b8cd3f25ee1444066494b9a7e14c497b894b0aa535be7ad8b349a7f156c259965a9567391486490cd214e2acc83b456b8aee1614a0742cd859a15ac47e4d1180c2021420a874485af039c14692ef03ae0b5a5c7c7631a212b7e56f91a5044e2e3a65acf3102be3e1a431c8630cee07646484c45a16e421c1328e5a978b26940844ac99c9639442528e0e8feb361c622824716b51ede65a87b71add1f8e11c87cd8b0a173626684a726721f8c2e785cd0f991f8e2649339099a129c11c809927ee2b24335476ba7f2183403b4489889e187426e8de30ed62f143f987f50ff21d9c3ba87912822122428480470fc60eec7704bdf9a3e2f7c6da4d3d9d2a50aa69dc583004534be31885009a3f10349124d1187aa4d4a66ac6b30e82121420d91bf0419331601e80751e3203847fb4cc39a32305c1a88c70996b1edc6b84cab839247ea4e6ca2313760d444e64c9382b2598c00d802f1475175e2eb8218990745cc3304c65a02e40741eb8e1c983717a48da4c19a2e2592a604cf7112f12efe9a783cf12d6371a338cf5b0ce12ee642d8f6b05492a265448b1097672bf40a48b48975b3d9486e4ba1817e4da25c0c2190c860f1a5aecee520ba0a348614b07907246d2341cbff16322a1464f8ca90d063282546ca8d03b2075c632493b9bb62c1c1ec893a96b3383c7ee83d91fb523664f18a2b07722832196c287026a236419647e9a69e513433242fd85fa467a1b9c7e906e529163038a44967b41ec20d9082966725ac1e7944d1b3125064a0893b07aa2c1e7578fc91d5e3a747884aefa99646d256cd46f04b220f405f8e1e8ddf1bbc7344a9395260db2377c6ef07b20f6c884460b8c163e9422c4ad3850e5392565cded1c3d1fde26e87f6874f20f41d382589593052c40c4ac78c5a3de2184c22706111fde30f941f0fee4db2107c20f04911e1612c964509cd065e8ce819683bb07743198784954b2ee40968a5a95274b141b54a8f8b6a5192544cb0b072e2c1a145c00305160a347a54a7d8c9656724c9c22f045a264a4a8c02d05f6254253ad4b1075a3dea539c00d232a055a10bc2f9042e53aa1ccd4cf080d04c6098839894ab559cb074749872e1d22522c60f065128ee1d4847c944316d45104a2d8c963dda3b5ccb51bc51d261dc862323062b1c3b584d30f4e1d243324a21845e458250ec61d077213745634a1ba0aa415c1ec8c84942b33e41dc8d1c8e9316dc3a449ef84f20bfa2f1c0cf01a2178a4d3c0312711234646888e4934b240417489298c6e3a42480c53f11e708e4039482189b2208425548f18b6a08bc89f48d1850223c2462ca1527c63562427c22d148920860c294048fbb34c46c145078a7e141a32fc1ef1f85141e3ee808f044637740478223281204245bd85070a8a197a3eec7dd103b186c539808e8fbb023c1118a632b2a306c40e892917ce173411c8cc327aa47143ee8c0f003e131c2b3481d8446306430b95951836360c9168fbd0a8b0bc49eb4507863a3062080c051262a04d2047c073002a04046388a9d0a0e34240ef8545011e346467987e109a652c2047c54500e600540808c71153a141c684861527760be40478ba905aa2cba2a2c01502020dfe54e8c1706fe27aa283c01502022a74679933b0996) (ReplayFast.packedGroup 6 0x40647e84d3f80b638ba66ec41d047641fc06b92cc883b10748404cdb9e860c3c83e441d883a030466d93af20f1336e11d907f184b0f6c717441d847628ba187c183030e3f44086830e847708ec20cc5e521090b5e04a9084847738bc0788ebf006e03d47f980d704760b5c84184192956107403a88bd8dd205949428f42883b106483d841d05ae420c07b9071056a38bc02d80f11d7e01fc07a8ff301ae1a2c612879303623f4220cd08105ae420c28a80f720e20ad406080bd07ca4d3c8b588bd22b632ec2aa8375094641f432a841907ea1d56959875485af03d47f981b701e23afc717841f01ae03dc83882b5047641e402d91270d1e02f466d94ab05ae4e6c9cf828523c5336e7178ff3196b223437481651969309634580f720e238bc02d80f11d7e01fc07a8ff3184a336669b9076984b107420c907b299a41f211dd081079241ec20e80f720e20ad4717805b01e23afc03f80f51fe6035c1f58c250d4a489c11d82d699af1ba465ad2951e8508ee02a8551075208ec14290a51e861c1623c88b485af01fc717805b0f261c143529227006e41c4a82902905ae3c2a612c0f51fe62f6e0d881b31fa240647c641559fe638bc374816502aa3d0a5c5ccdb00292c6e0e7938695d700bc263840095270cec5494a359472048c4cc486390c63622505c451025a4c724abc631282e163c9e989568edb09dc15341978246522c0ec819688d71db423542af855e1aba4edc88927fd2686253819d251d24763258c2491e30384900484b89a6105c8944807825249323ddceb100451cae312861d18b9174e84b90c504ca399a218c4cd099610c42e9872b193e4714542472b886213342e9808f099622d421888068ba710c426684cb0ba61eec02c84310ba6132c3dd872b193d1eee45a88068e57148c21885d30e56133426587bb109622d62a883a49097201c2c18ca6900f02547ca47bb844614fc3dd839700422a1408d82390cae179c13e8aca8f7714fc1d281391ed91cb6538812d18591cae26584cd13fe132c67584c51a0a174c395876f29051cae1118fac8ba7132c218872b0ba605d41d284cd099604e44ff8f6c8ba710c43968ca10862179c29180950e5a15f426583a5098a13343dd8139100e174c45a8f5b0b2e28d458d812d109522d67a0862d0f09201e01185e317aa2c640fb91cb10723d6a3ddc1c72a72055c00d802f11591cb6218809509963ac2395c583099642742bb94cb0bce35ba2e3cb35044e2eba218c523099613342e384310272023c39591730bce0aac56585890afe03b4165946f11124b940f7833f20222682395c4c50a46132c26685c70e560fc48a585e70ae2161409c808f0a0616244ff87bf00063cb479c8f3d1bd23cdc799807f166a24445d780e31a3e0b4479880130eb110c62c28139011e16dc06084310ba23a142c4880727fe27fc2f380030f7e345c5d78d211e5a0a242f0472b8a4613344ed84cb0272171c04785e70b0a0aac2c489ff0f7e3cea2e3c4cb0b0a269c2bf925b24320fc226fc37909be462404945c587a647941e6896b005e0564730428b85163612244c01d26ed102e041936a875b407470e83d920450bb625184f684ff0774253424b827259bc4d48f5e83bb50e4037823900e60774a0b827f29d6092c2d1848905f2585443a817d0ade102c3dd943900de08e410b835f0f7e1714176906d0b8e132c1d645c7827227fc79f45c5a08212e4a9c83691fd2414c2008287196a282a244c5ed0e9a0dba176c58d061a0ff4176440bac2a382c43d88751db10ff6160841f254a196487f42ed8582163418684b92a723e2c0df83570e561cb4176841d2296417a176c2c105f21714afb82ec83bb1eeca0b824b0b461694a1c806f047215bca7582f9042e16341af830d08162054214842b07fa01cc0ee95390f7e0da424483ad20da171c82947bba82e092c2d185a5287201bc11c856f04fe09c417c961529d6085c2c6835f061a37f40bb81f108162054214842b08420b3c03984cd1b1e1efc0ce88b50b8e41b483387bb1fe122d67f49053209e1eee2828bdb11e236522e3c2c105da1eec3938357116a06d47f742ed8582171c2e286590aaa417c7e58559206107c648e81f101a9092e17c961529d6092c0bb82ed0ba20c6443a95e285db2f9c17685a684972f9c12582ed8c0a29d2125c2f917ce3f2ca1c806f04725854a7582170b4e1744125817d098e21d409c80730f7e27fc7948de91e5a099459a424b85f22f9c7e5943900de15bcb0a821705da1744a0b827f29d6278412544898472132c09c807313e227fc3df8ef71e2e058c6f442ed84720bb4971836f0cbe01cc1d68b350f7e38b2037c56f282e09fc14082f92c2a50e4a7582170a7e14c47ef8cd717ce169c7e585b70ba216142f285e706de071432f88890912154c993806f09fa32647ad8aeb171627747a38df9051a3962037c4c700de12846b744898b6e0c348f182371cba0154a708181098e12847ca8ca1194a32bc6548489193d335ea7584b92872052ca2882f9226a50947e5817e97c30be47014459826611623dfd1930f7d2db625a84f68f7f2db41138be08e3f088c00a46218d8a3f02189c62106261c7c3df4c6785e60d44a0d4c4783c6530a56ac2472b420b547824ab3825239ec54ac7110ece0c1c30093ca94eb0be47e58b6a8d4f09f41748cb7057a)))) (q (q (ReplayFast.packedGroup 6 0x3e32076c0bd017e03044448ebf1c5e00dc00486090c1e107411d907f0172043c0768119042625f41ba823d046e14fc2a8828520f24e3c39f839a823302f405f80c111123afc717803701e641c420e80d72a0a40a44b9828d25721a32076c0f320e202f405f80c111123afc717841d047641fc02880532a0a40a483c8973051a49ac9c7405d8946017408c8fd101da3afc0c381891fe63d0c079907103d20144a82902905560a3457141e98012128c02e81191fa203b475f81891e86043c263932a81db00242518119098e3f4402e818301da3fcc0c28f43021e4c4208cc23b20fe00148418411001202f483b834105f2070c83781191d7e03bc0768e2f20e23fcc6ec850506c21b840aa81ea8233002483b834120de001484181c3047641fc20880d7023241c40798ff31c5e016c2b99522823300241a0906f20ee0ae4002908303860a24717823b20fe0014841841101ae016c01b867e80bb08ec83f800521061044004841d01ae003475f807f00ba3fcc0798e2f20e2016c01b8119027a3e340f488f51fa21024048907716421a5a0f4c03700b601fc36486cb0d1e1a7405b897305a2024209ec11524fd04660029083020f070c83b405d800a420c0db823b20fe14140e8800901ae02f402e81e70dd204540ab405d800a420c11d907f083a1152006c23b20fe0014841841101ae03bc0768e2f20e23fcc02d800d20ee0d8415981e91b0a1b6a006c23b20fe001484180ed1fe6141407790711c5e107406b80c11f1a1ba434986df0db61b8c3478cd50ec6331483d8d7920f24c9c2b49084800b107411d907f020e3fcc5ed800520f238bc0068cc5007a1a34913805d1a6604f202ec05d1d7e041c7f981191fa206147a1804b0012043c10e81348233001483c841d0476041c0068e2f198a1a2c39c821d001241fc05e8119030240e4220405d800a41e420e823b020e00347178cc50d161ce410e8ff3001241fc05e818700ba3f4483e81190302128c6da421d8306001483c81071fe62f6c20e823b20fe38bc006803d214204f64988ebf01de41c41b09076800b38bc002908080bb062c1874005820e3fcc09e8f8d0366016c004823b20fe035c7f5907b081e15b4077804f20e201743478e8b20de08741ce8085010241f47e8811900090e761ce907680bb002411d907f00ba084ca14439d820e3fcc7f5907b0ada03bc838823b20fe103c09e8f8d0366003402d841d06c234dc34586db00ba07ac1f685510a06008c65d413d80120454941400d820e00243068609017a003437441078012183430480bd1c5e041c83c813d001a3e3484081610a2e3d0c23c83ed093104f608390790172030405f88a120e202f44448ebf1c5e1074446868d244e00dc00486090c1e035c05c932f0082024c14284092052060c7e8805522ba0624458839d027a3d0a083c0b9018202fc4509071017a222475f8e2f00121824307841d047641fc06b87051fa2041c850932f03120a141468f432052043c028897d22ba0dd429f954e820f1c147e880bd017e03044448ebf1c5e02e4450907100121834304800d1f1a42040b081b90a2e3d0c8b890770566041c1469029099245e2083c23b20fe107403f805b0dd642140048609017a18340068f8d006e041c739907b2a2e41f2382c0bd017e03044448ebf047641fc05c88a120e238bc20487c90d2e420439c851722e2093c220c4a308811026004860d0c12183c1448408888336d483e44099e9a41ba004c00921010c3e1878f4287eb10247e8400988823afc1fa907b001238bc2b68ff3047641fc207841d01ae482c05c80c1017e228428b803701ae024c0c1917a8adb3afc7178037047641fc207841d01ae15cc34d87530eba10ec28191710946035c05e8e190126355c66d444187ea41ec004841d047641fc06b80ef01da38bc2b6844120f21d3c02e807500723d0c1f687048e9f00241fa907b01da15b422090790d1603b47f980ef20e208ec83f840f00c210741f6874f20ed1d862a895048e9f0d8469b837111951106717907b083a035c01e80750d161a543b1823b20fe03b47f980ef20e2103c030841d01ae209c220907d0a06093c7e8808119b115b67f988bd1c5d0fd600480c107d215b49a740098182002484083f520f60fa404a83cf172e45921fac3f5210519ee2a884e187da4b0a1fac3f520fa02f405f80c1047641fc2828ff311123afc03f8e2f00b603cc8388411083a1d3c142828d051240a48378887279e42142c682b50dd619ec27093290ec11d3e05e80bf018208ec83f85051fe6222475f8e2f0822107406b920b0f910fd611d907f0a0a3fcc0799071017a02fc06088891d7e38bc208841d06f61d3c3e4869b0d2e48a439c857b09aa0fd23a7c23b20fe107406b80bf050a0a34144902920de4f3c2c6927a8ae7074420e80bd0d1e32d202ece2f2a0a15cc8144009a106002411d907f0822107405e805d0eba1d6c347922700be41c407780f31d7e3fcc7178e1919ae223202fc2b320ed017620e823b20fe035c21d4009847641fc841841100ba3afc07780ed20e21d3c717805b1fe608ec83f8411083a035c3ac800100be35c4374400180b61d743ac868f0012000403a474f883a08ec3a7907e80bb08ec83f90830822107406b807f19ba3e3402e81c12299337611d907f2106104406b8e2f00b633746c2c05f1ae3) (q (ReplayFast.packedGroup 6 0x3e340f5810b2492055c40f8b9d20ee1d141a989e2827b0034083848f027104660068503000e0462083c4cd0019017684282b520e100de44680d9251900360068183020e00dc1e98007027a3afc2f58e2f20e201743f5413da01e041a09bc5eb2a0901ee7178001a0e606dc07480070eba1d7c000868f0dc2223403d890703d63afc1699029242641c2083c1072101046678c86950ec64892083d07f1c5e0034003810720f2060c85081ab1d7d041e1f68036801b003409c409185e63754a444037a102003424c40178b1617ac3b0400d801a4202009d15b20f9003623c9079001a41fc231800700260f4c1f4907b06ee38bc01e80171e31004e23c9079001a41fc2318007002641ec8ad8e2f20fa0f6c01e8f1906f2005a009c47920f2003483f83d50025005ea9e868c8027001c4ec400d80120034009933d0896592c2139083098e4204a5589dd2b5a127a009c3ef2101003623c9080800f42040098ebf1c5e036402d807f000e41fc0068ff30012148400b81f925fe06bc0e3908320ee3e3401b83d307ca0fac83d8b3d20f212141bb83bf24521d1416082b3210a17a48384037801a3fcc004800720fe148400b87c103f1005e00b818300263afc717803701b2016c03f800720fe00347f985e50bd6421483882b5020e024434b869f0e1a0b741af92311ab606bc9999082820f0a1414685cd205104161e4907a80bb0a1414687e32051004e0068ff30352004a00bc00707de41fa009c00720fe00347f98009002607e42909080802738bc0068ff3038e3e340b08016800f38bc02e800d1fe6002400381f90a3a4202003c05d000e00347f981c700263e340fd816106d61b947a14013802641ec0068ff3038e3e340e49083090a017421a8e2f145e42040b08f430272123c650405d800e00340d48ff28027001c0068ff30026005e1978f42802700347f98e2f02c23e340e39081002641e409e927f005e0fa480c8fd102b629141ed915b26aa0f34650907d085e509484184c30046129466584dd17bd004e003800d1fe60cbc7a181611f1a42040e3813d07c2056c522916523c9001e0099079000e034484093af002641e408390811f1a00347f980070392420c21a907b145e12141f68ca0800f4204009907900ba041c7c68ebf001a3fcc0048e2f02c23d0c029811903ee1bdc00b81830a2e3f448418105000e41f41c188ac8233004c83c81071f1a38bc0b08f4308f2014c08c93f5027d04660068ff3020e3e340048e2f02c23d0ca0c81f8820f00347f98107210259cc0e38a5502b5041e0098093812641e202ed081002641e421a800d1fe6041c7c681c700ba0f4c5178381027a0f340ad8a4522c9017602e81831d7e38bc01b9071023240a4a8292ef24d6475a08cc01320f2046483e83830cf5046602e81831d7e38bc01b840d0081041e02e801320f238bc0068ff302c23d0c0cc8fd1037211e475f843507da0464517810707490466717805b20e201fc0a98e77210a40a4a828868820f41c475f8551205254141558ae08177042c464405d802641e402e809387da420202ed0810012004c83c8e2f001a3fcc02e95050aa20eac7a181611f1a071c28e81f880bb00347f9800925fe420c208801320f238bc02d90711d7e01fc21a805d145e054c84282b5020e1a6446182852052154491f405d806e037ca1b91d68083037c90580928027309475f80412c1200347f9805d01be004c142920b271d004e0068ff300ba037c0098183241634ca009c00d1fe641dc02e8e2f00b6037cad9843d0eb61d649138d33017607bc02e80df00fe10d443a8119210a0b043c98013037e06ec8418f8d1fa213aca9c411991d2147421840bb801a3fcc7848fd1210206240d38f42808338bc75f907100821cf471790711d7e02ec020c69b0ea61d743e480411ada0a141449029210a41bc108888705960a0c83e858d2be102ee8388e2f00b6010c03f800d1fe648a434789732a0a04647a1805102aa02ec83d927d00b63e3484083e9026e1bac16b4137828e328205dcf43001a3fcc1bb840f078202ec6a2839b0c46118c09b927d0e4a06647c687a51fa206e43758dae82ab3d0c02d802f021604347c690811fa206e437590850fe241ec1bb840f078202ec6a2839b0c4636bc39287a4823300347f9816121023e3408c907b07d204f493f802f022e45941e6411986ee0e6c29f8f5124fd03b693f8f8c81af1afc0b6405d8826104484288e921050036717800d068a074480c86e8801b07440b28f430dd20be49244009817202f4004860901da3fcc02e8ebf1c5e00340c180d702ca05547a1804b0659035e02e8ebf1c5e03bc8388005210603b47f9823b20fe107408c80d720dd046602d8083055d035e02e8ebf1c5e016c0779071000a420c0768ff3036e08ec83f85050822002430686090c1e035c7a68fd120ee02041b088a8801b01740068ebe80bb001484180ed1fe608ec83f85050822107406b843b0eb6489c02e8093006e38ba02ec1191e8603b47f9805d017a060c0c383f4823308ec83f8005210603b47f985050822107406b803f0316450c04940ed800a420c06080bd017e22240798ebf20e203b47a181190d9207a42048fd1037a062407f817083d3046434d80bd017e03044448ebf0f9238ba08cc0ed1e8602f405f80c111123afc7178009083a1a3c4468161027a) (ReplayFast.packedGroup 6 0x3e3403d91770d6e459c36f8691016e02ac0f28e2f01423a3205bc05f002e3e3403d800d1e8603f4000907d082e06dc042800701fe485203dc4850209005e03d83d300d2000483e805f082e06dc042800d1e86001c717805b0072038405b8fd103960f24083907b09460deca9c80ed1e1623c468884d524520f142aa80170b06395a083c07b1c5e02dc7e880e100b601a4000907d00be105c0db8085000e0f2483d81130772041c478924109ba1e1c2f285c92109044e05b8fd1020e000483e837b1c5e038402d805f082e06dc0428d110d4a1ab491487510f120f141fc84e90b721062083c1cb01db022400482ad01aa109c84282b5027d02de71780e1001a3d0c02d8069000241f402f8417036e021400384a5070e155c36592f1016e1b6c0f280a185a604fa03dc06900f63f4404480a1039638bc000907d00be105c0db800d1e86001c004805b0072038403a868b0d221d0439c80ad0dc20ab40f380d5084e108c842907b06f615ec44884d50b760fe2050c05f001a3d0c0038f8d1c5e00e407080750d163354082407b80be000483e800d1e8612940894069801a3d0c0c1818b18f23afa02fd081210601a402f8a2f210601ec004848c80bf420c03d8009091a001c0068f43210638bc01c80e100ea1a2c978868f01da01a483d80371d7e013c0838f8d0366017c0e680a0820f420c07680371d7e013c034907b000e00347a18e2f0072038403a868b0d1e073c5ed805f810e000483e841500c202140048793055a017c06a907108664214205945b20dd00de0068f43031600da07fc0e11c5d03b600480ed084a01ec07f844a81db000483e806920f60dec03d907901fe03b43ad907f01d2209a07fd079000241f400385030a2a41fc07dc0131c5d03b60068f43008e000483e800901be592c83f40df8e761d446da839b094614fc01184f680f70fb41f7907900d241ec003907f01d238bc78c8b8f0d2901a60e8800120fa001c0048feb20f201a483f80e900f60f4c7178f19011b1a543b1882680f70024034813d269e15f4217916b003e00240068069092e131c26784f92412073475f8925006d01a62178515254d00060068f43210201a47f980011d7e062c01b967900023afc0348ff3001a3d0c0c5803701fe4202000c0691fe6037c83c800701da41fc0748001085210ac83d9083020e0f540db850503ce060c03d4001800203b483f80691fe600347a180fb011a41ec8a594cd09463f44089c65b1c5d023671780ed20fe037c83c800100d23fcc0068f43000e3c6434592f1011a140c12780a1a5563f42046c00701da41fc06f90791e321a44370840f00c200040348ff301d202340068f430012054c06a82ad02263f4425f86cd0a0248bc00f83910bbe4f6c0504113810206c40c288f0800301a47f980ed20fe03a406f9079000e420c0db8505020e079c0c18e2f07b60002083c0df20f2001c36f868f1e3238ba07dc0df20f20f4c1ea915b20f503b60348ff3210259e407f4069a10204dc840907f020e001c06f90791c5e3c6434780e500b601a475f80ed1f1a49fc08981c700363f4404080fb037641da07dc40f011a00243a282ad01aa10b4842840b056a41bca2d907081db103c84080ed000e037c83c8e2f1e321a2c359868f01ca016c004820d2106145c12782551fa20ab404081b90e8903b60068f4301f603f4076406981be05b403f9081001a3d0c00381131f1a03f40349083038205c43a682ad02e641ec59e8485242a03647174173acf242020b8d08102263e340349083001a3d0c07e80df20f2001c83f8171020f041c83d417187aa103c10684850d7a1d2c9ad40dfa10200347a1800702e63afc0c3907b02e241fc01b80df031606247f98fd11c5e28bc3e6868b02263e3466a80692105044e089927e82e342040c3842107d605c20b9d08107da013c004920907065432020c4cb074900de01b9080807f103c1ea8040806f00347a1803f000e38bc0b98036830f0f848ad4173a0fe001c71790a120f2037c1e98a2f04820e0459194410d421d8c21f8503078647920b8c0ff0df63fca0b6c00d1e863f440c48e2f000e41e4850907f210204de21083ef0df503fe71780ff20f610840068f43000e002407081370d161a44370816d0306062c75f9209077a31e474f801f097e52ac201908319aa3e34a1c942082db1084004816d07de112a0b6c0070a0614540f381b7210504de070800d1e8600e40038e8d00ea52ac1c184fb22d204da07fc00d1e86001c7e880ff030a06c4717803901c205c436f86dd0d1e1b1c03a817302da52aa0b8ce2f01c200347a180391fa206c40c28421000e00240f3850308960f4c03a868f001a3d0c36492aa82db128c27d413da0fe04f41c083e322b641f48b5842f21060214520908523ca155471780e500b60556355907682a700347a18007039e07240e68f8d1fe63f440c28692827b420483c850320fe001c717801320fa041e1f4915a80273c6494d8d1e801b4204083813d001a4a4c83c400d801a004c28d907e827f17ac8384119830e137a009c13d020e38bc08c840d0025041e717907b027e41fc517840f023241e40728107001a140c0038009275a3afc9ba888c827f04f4083813f1eea41e209fc00d0a423fcc28a9083036e38bc0708b3d027a41ec0308503000e0f5c01e80750d161a443478cd50dc2))) (q (ReplayFast.packedGroup 6 0x2b4044802b820a00aa056c577000e00242698109090e02b4adb91632bda493a056c015099a56a42888019006a13bc2788dc501aa03e43808112811316142bb8019000e041c07d85e3257500ae01a836e8033031c06180b90116022400385010032133435195f4803316142c18577003200a40158661046e0312015c583018e13342c2802b0aee0f4400c808b099614447c9850f1d4e245c650884d267623aa004c009018e030c28085b70116022405640c5818a00a412c802b018e45ac00a896d127e222c11588fa8013045c2db80ff0226160c2bb8585269e3474265850f026e00242ac90e2822f045c9b94137858a0e9a08bc00701fe0ba41728117039a379208bc4cb05d20b942c2800701da37941268be88227161400380150c6e044c17484cd046604242bb855115b232cc00a8007191e03b2089c0070226119408486ed1a5e199c28041138aee041e00a91e322060414266935d000e00d42f585510996143c37c82191bae041c0e78edf231a278a083c01523c6440c287821909961be472e818105422a12082c4ef09e221d207fc5b701f714442f640e989e23714442403b98522cfcad08bb4806b00ec2c1833f007615dc01a85510a3e147428984310bda20f400384cd0996160c07440ed86860d1c1808da881d303cc0fb8139038e4044193810913e100ee28f851d0a2610c42f684cd09960da4335824a806b160c0269275009a00ec0798035099a07dc0e4866b09961474125403b8bce013201ac585006a07cc265851d002644444ff8f5e806b01340f980f30aee154c41e86050bce00d426591490cda00ec09c89ff26123492026c51f01d217b2003c4c50a6203ec076801f102a10049fb85e501d214c407d810700aa007c076881508024fdc2f2810501fe160c08b857700a201341118585079e0dbc003807b8d62148a003c5e501f216dc7ef8fb30a7e134c00384870226328403d8b9e82272ab41a789411c0a0d8454140ff8a6203ec08380550b0603b42bb8585102a0f3c07f81130bca0dbc40c8cac822703ec0768531003e2054089411781f6007c29880ed102a173c089d3f7098a100207fc51f0a62041c2c180ed0b0a15dc40a83cf1f6617b432f80ff1959041e07d8583003a03b42c285770a6200542a98249074612746b7407b9c262c6454288f70fb61cdc3eb87a70dea238c62f8caf11ce32a416a961f24c6121c03d826f100a0d4c0ed86af2a9e42ea07dc10501f6160c2c28531041e16b493b895c820b03ec08285310c6a01da082c5850b06257207dc5830b0a1ac407d40ff8aa2206207dc0ed01f6147c28984310bd903ee07684c501f603fc9fb8b710a62160c07685850aee20541e7833f14d503fe262858301da16142bb8531102a0f3c7ca855104620054a378d6e81f70dbc076d0d101da0ba42bb85e71f1e13140bf40eda1a214c42f393db08ca1314298840129b6052c19c855281d31474289843081cb179403040e1905e391206fcd1d169e0ee459240db92322b741178afe81b357545b7822717c502de56b8ad114e2325c52340adac660d2a00bc993002d02ae30f84dd089e192cace93eb145a1f9c5ee8689036a03a43bb841305824d0424540a98a6201dc11982351f760ffc01940a18b6e178204ec63f1cfa1f6204dc04b021a067c09a4093848e0002046c4650dda229203dc3bb0a5a157203ac09b054d01a67298265216501869b28e5280bf0cd4000405da52a055c08b847c80730f8c8f24017935e089c4ce4013899a023a006c6170e55001e0e686cd06324fda000d081001a0f4c7178009000241f400383e507c241fc03a9078801b003483f8009002e3fcc51f9080801b000483e805d20f20de40068f431c5e00e400380e507b63c64009954f0d161a34281853f0e72037c0118db51982420a02ec009070245ac52091e5001210bc8418e2f079241fc07290850aaa016c000907d010a0552004c009002e3fcc0e38bed02b500267c6907b000241f40068f43000e38bc01c805d0012017c2bd400980ba00347a18e2f00723e3407e800120fa41ec1bd841500c2021400383d3145e1794842800921060704106933f0d6a1af410187510e960fdc1e2858d295216ec90a80e301b241c475f829d2bf1002600b8ff3001200da02ece2f1f1a000483e907b082a005c7f98485210642040e4851700d228bc1dc9157270e128c32a85e500ba355c3aa908480d300347a18039000241f483d8415000e01a483f80e5246d01d678c80e5011901a600b8ff300120fbc01b405f8e8e1d2c8b3869501525a0a01bc5192c95005e69f805f002e41fc28280e9000241f420b81b7010a37fc00b80371d7e01a483c807500be41fc28280e9000241f420b81b7000e01ec0498c63210a0ad415d907120de02740c184368127005c517868f002e41fc074800d1e86001cb2c8e2e80f7005c02f907f0a0a03a4000907d0eba454a03ac09300d3000483e805f002e41fc282800701f5005e02f81b7000241f40068f43000e005c83c804700ba420403483d307ca38bc83d80e100ea1a3c688406980ba017c000907d001a3d0c0348ebf01b6386434b8d3f015901a600b806920f652ac02e800d1e86005c83c804700be06dc000907d000e03fc688868f00ea38ba034c009268e007c99e84cd241101762f585e500b9005e02f81b7001a3d0c0038069002e) (q (ReplayFast.packedGroup 6 0x36fc8dd4231951e344a106c8db041a4224576420d91b6472c106908917050836106822d20923d441058f5f00a2539a106c20d0416192446d914f1b2235a46d184dd21e645642639313197908ae2c483a4843b412c1318e50841b132c106420faa8a0136174804c841b133409c88db2396083c1b885eb0a4621f4106420fa60e0832105c20f0416236c673812913d9083e1058649023e181c46d91cb08fa16242c1886d02b2083680889ec8417082c324860911b6472c107820d0456087459c422b8b0616241058649023e181c46d91cb08fa21b40ac8213000240441238996841b082c324811f0c0e236c8e5820d08fa084c00082470b12160c4368f9f132d0876123821d000108361068183041e082c324860911b6472c10e8001048e28d210ed1310685083646d91cb04260874106820b0002091c51b420d841e082c46d91cb099a133c67184dd04260004123899914f6083210ec20f0416453c10e84cf04522d1210ec20b11b6453c8e5821d1491083e094820f0416453c4d1822991b6472c10ec2470002084e7b5836a841f04a4096820f0416084c10e8583156d08768a7802b140d084e46d91cb132e091c11680011dc64122107c20b0252236c8e5858913b20ee44cb82470002438c339934f2cdd08364ef90f28417160c2c4811f0c92181c8e5820b08fa21b40ac90111369082e8e58c0f0b0616241d285830b12472c5ff8c17072e4362089d1cb0afa0ba40898f5a84133b8c1e682e91c52382473584851cc5080e2f582a483ef001411c41efa9ca11f4307845b2c2a2eec5d68211068507ae64e8d0c824318c4a75941729620734090866683d307ac92187d103d207bc8c685b3197107bea038bca83d756dc5e489c71ae507a626e84d925ea22ec6ac41b382ca005a097c8011bd6099c1328f28808f38dc72f8dfb1c12378402381b3275204bc123867683cf01c45a941e585e646f41a8951904c20c4a0eac6472a09072e1cb880683374e6472140c38186066c74241c98a4e28820e3c527067a08b4a4841c1838235342d892530e221e5c04789eb104a25fc1118233248647146ee83050f9e27944da82f12272182ca1289ed0b72372c26389e6838335342d886370caa3f7c4f541bf899613344ec89971df225fc4f2812d037b08b418582c708d61c5a0ddc129146906e63d48123152d06d60a89505132d06c60298287026a569c2a6811080f71fb403d41af819a129a08dc64f023506662c48b18830f2c9c316949f239615f42c48b190332061c59b81af188e26720d7c4dd26960e5c3b38a1d0f1a1e8c4cf4199889e2d7c4cd879f2b5e1cc4ae8854516c5061e58c8b0b15122c445898749143a2c5a0bdca4316023a9459f40dd83be04b4a08876f0e6e1b6438c836706ca541c06e830a81533ecc05440c3838a030a0b9cee31771045621582088033045400c403781ea00da0b8c1f302f505b605e82e080870774161403f808600fa0b1c28d051e180a0aac1230f59054e2e290e2827f179460c8664827b329c4d98c0d0b063f7c6058a6102461c7c7fd41379ea2060208cd4751899045e8e28ce282273b8c8988cb6820f11d41d241058666082a07fce351c4103ee171876c81db2f945b540a981521882063c223011d03163988ce28187066c2d740adacbe593a03dc63114e901ae0ee89a4807b4c1c1b740358c4e282a015c5831fbd00162628004801f471452740078aa20052002c007099600f4266800f000a00ac00a822302120be431f8d631b7634b40968aa0805700d400384cb007a005411184cd001e00149478aa1005647146a7402ba31a3fec096962e800b001c01a800500d600f2007c03d099615dc2c2802b001e18fc3e78771238a33b46738ce1193e515c66f406ba96204241b7805b8bce19aa015c03d002a088c2658005001e52c43d992e8801f15dc2668a9f0b0a15dc01e802b099a132c00786790c9a016c035852b001e0ee401e84cd0c2e18e455a87cf08a256d4531406b95162a4468a8a6080b70014a58402b8b063f7c00785770b0a2a140158a9e807b003c2bb85830b0a2854656400f806a0014007803d0bd616142c1807a807b00f42c2857712d617b201ec5850129003e2c18585000a00d4003853f0a0602b429184050bca17ac26680c3002a1544976800f1cc6445c4ec9399010a3a2402d91071dca447c80e9121007a06dc42582b51e1619fc16a89f2801f398c88b8e89001e01ac63291071dca447c08c81631fca54e47d8400fa22e021402d9107223e407489090c3007a0de40db884b03aa003a061c9f11cc632b40388b34815b16142c186b080570ee454c401986360562004c0590b2a0ee478940058a1e001427880070aee178c07d8583000a13c42bb80070bc616149a780190012044c68e802b19f100162bb8585269e160c00c8009000a4aec05681131a3a33e4287802b995a0ee489040058aee160c0158019000e13bc44d85110bda23b433182e1000a0cfc4a894cb044902e617c8228800b042419b8839000a347460e8089848e2cd2015c583005602242698c771a0a15dc68e800719f2188caf395fb08a62cd46908baf0b8e14ac16a84cd154602e4185812313e102e638a870f0e0646b433e82972b8a12aa056d2bb257a17b2015c583000e00ac7ef803506de0b946f281cd030203b401695f88057006401540898032) (ReplayFast.packedGroup 6 0x4362c1810d02a6472c924803d2a9a043c7ad809f05d20662087c48923963d8a086c489013e051a012c0250742083409a810f021a0d12106d1cb01b208341258369007a00941d082f702a6131c0ff857d0b0e027c141824f04a225340b78a19072a097c3be826504ae1c543ce8fc51422365c5094265813e054c8e595fd1829097e8cd879b04ae26f46cb89be84af568419e82e9135d09464c48991130a262c4bc864b180500962be91cb041a092c0ff8173098e009414385832b4d009604f802484973dac92885790b023a52106c20d0afa472c12580d8841b3d6c01e420597ae005c0ec880e83ff47ec0b9c09f098e45c48a4836f013e131caac84f682cf059c9a4409f8996027a0a1c57d04b9027e26691cb013e4c1c43e8523025f17ac1b7409f8afa162401e81532396027c10691e512d604bc4ec8eef1c4504be09c86830eae46c442240f1827203c204fc1390b1200f40a991cb013e03c62ca89ed0eae32c41298c06813f036409c8589007a054c8e5809f086a03c40b989d9025e0ee41ca962d136a050c12d824713023d147198ec1116a21fc0c583691fe905ce04f81390a3e3b7a097c0d90b1200f48e589d9136a091c125870881e3036409c803d23964bb40788c792412007412d824f13b21c2412389b4813f036409c8589007a472c0b981ff0432276402c8edf06d2027c097857083ff58b49d6825b01de22d47ad417381b204e42c4803d02a6472c0b991812c5a096c12889d907720b7c45a820518120da44a681ff0a45094606c803d116a093a0b9c58904a205cc06c8139007a472c77182191dbe0da40a0417381b204e41288589007a054c8e58219049e016442d8f6b02e60a2c5ca825316f109462c4821913b107fe0e68da882f33cec0bc89a88333203c00b89190de22f5a0a0c9d900b208046fd4025807a054c06c91cb1eb60da40128a1904a2277476f83b900e205042e28e6282cf16049a84147807a03648e5836919a2095c7ad40f582923954704403d807a0a3408f8289132e054c8e580f515ea1bc4a448b530e1e114c3b881ff14fe134c8fd8b6681eb132c0b3403d8512066401e8289132e054c14b828902ce265c0a991cb02463c0c0a380f51e4607642658bb281eb03644cb8289024603d4142835f06d23d9c7a982b306ae1c9c38582d881eb0a240b38199132e054c8e580f504ca0a94091825f0af2161c5808b1904de4c92152d1cb02a606640b3828901ea09944cb82978292048c7814265acc605649838b1f21ce11f207ac28902ce06644cb81532396492424487c301ea09940a48f890de2132c5eb40f5823e15e42c38b1915ea03d4598428d898e059a144c199146d059e0a991cb0332059c4cb94f30ede1c640dd948915e900f68e58159260e00f458f4167932e06ec09c8a3914f62bdc0b38f0303a205640ad8b1f00364a7a141d42100320d120ccc57d166209944cb81532396133c593812901ea066205ac159048a02d2132d1cb15e902d600d80b484bf08e47818f3b0292036a0a9cb290afa054a127cedf06d23d6a0a9c58902a500f60ac803d00360bda126c22d13d504be097825b04ba05cc00e8dbc8417000c11c8f3b101e2464123893883130ba411c415381b2472c6508cf5049a26dc123824b031247940a94189a396036412689b719ea091c1258ca10e12093410591cb136e0624a4487150f4e1e7467a8247072a365c503824f160e29e450689c51411093e06c824f1e91062667a91cb049a26dc123820b1306328408f812d13ea09bc132825f18f20a0c761818b03123fe47e981c504a90a0e8988ee31ed605cc62889aa84df0f348f294e484cb472c06c8ca104960b7a12fc70909962e8412e4255898e060489a801b005e160c51d424d994233d410591cb00e2093412a824701b2472c1258e3684ab048c533424d994201c467a820b01b2472c1268757050e0f34244825b04aa091c5338c3303b2092470e86bf06d21c44ac08f5a84ab3284384824f8c8606c2126cca100e2082c26581391bf5092e8988f01068509260ec91448417082c2be8cf484171624105424194824e0c9ea420b8aaa082c120820b23961554018825b194247944b58e23048e3042120cca1239600c412d84cf045208de2c183a4845308642c185eb134e3d6a105c4c90b0603642aa8ca1079a133c26691cb1cae086432185eb174200f43c287091c52091c72f8e091dfa30d20a9c96b1c4503d60a483b90b8a3ec49248f7281b30364114822d0b06162407a820b11b6453c0a984cd0996083c09c82391e75054e11681530b563d7c82484c71ea250ea114c58901ea236c58c815394d625ac9cb40d98b06162406c88db2396329c1148aff1696265c1dc814902a508a62c18589194e03d406c820b11b608a426684cb041e04e411b896b29d108a62c18589194e036446d914f239608a461a8c5518920ee426e823ba1c64d3c87942298452036207ac58301ea162465388db23ca03648448237847208dc5038b4b2b962f0211bc3b921c503d6844836b239603d42c4914f11b6479429f823901b6082c2f58f47181a08c65478b7881eb0bcc06c8527072a082c18382c70e2a1e742a3854b044614fc46d8589163247944aa831f2a8a4ffc72b80f5275908361e683cf0062097a06cc5830416236c8a791cb041a0a1411c823118ae368c06c82f30b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x505c267807d0006533c0884003a9d603c4053808500fe047c0018131033a3ab2098c08500fe1f8c2c18ddf03663ae208fc1a329d504462d284612b3501f605384a700fa006c01788d0820b18b453a40f1814e129ca0b828105f218b403e80f108b204cc09840f1814e129ca0b828102f21f0c3f7862d01e2047c0408085033e599c9398fd71c223f3408882670a6204120bcc0a7094e505c14082f90c5a132403e94cf0b4a566c088845908c103be0948ce2811b03bc046410580fe020c4358299110503662be890c814f1324053817901b2063cb0640d9814e13240bc8189229601fc06c8003031e0d6c203922f099e0e3c21694dd1236566c0d6819906820e64315890d2262041450c81291a51066603f80831d9e3b3432c8ec6831f0aa436292710b3e14ca0c4c08100fe020cb2d887b04fa3a4a0bcc0a700fe1324042847702ee3b749af817929ba3ab448d818916da3baa0c4c08500fe196477684271dd214144844179814e01fc04284771dba05dc264807d09fa3bac44d891b033a3b4c756836111aa136446b40d9814e0364078c1a108ed036626480a701b203c420384cf2aed03c615486c507f6014407840d9a45e0aa406c86c5275502be9dc8922814f068c0bc8655050a029c0578081010a020c26480632c1a06a47ea8fc7053a3f5c6b08fe082f3068c04080850992246c2c1890b1212233448293ef09b21dfc3c087af0ff24f34809890f11560be49fc41059d8a3bd42ac8ee6815b02b42668105010201fc4288823120637cc9ef4105815a041400c8491010201fc4148855042e3f8c4574125810201fc9ef4105820a02b4265892b098a2194040808500fe253c9dc87830db24f7a082c4cd015b041409280ad107e049408280ad129e05cc495817903b2133c4324179820a0494056894f010a519c49e417382524fb2056c905104605e400c80ad0312124c0b94189810a020405684ad09a644bc9f7801900fe12644a184cf2962062442c40ad81021df43c187750db205540c7890d03da0664042845309aa02b48e78217114d07b600c80850926247c10b81f0831f07b42c0818e83e302b4457418f831e32820f6c3d3031e066648f84cf10b1063e00c8085015a126410b84cf108d05e6042808127721df43b49639104505ce0408085277244bc48f4125820a257c4a389350102085c0b988b90c5219a4269812482e7258c10b88b9126a02042718125979a20ca082c105122a04940b984c9101905ce2638829010201fc09693df0daa1da4a08882c824b085c0b984c902f2049443388592c2e211a092c08100fe0764092818f0daa1da4a088189832e22ca0bcc08100fe22e47f1885e82e705cc2638ce282e7085c263807f115e065c264885482b7065c4214105922a01f4264815b020a131c4238855101a18a433484d3234621620adc4c7010201fc0b9819502b61b520b9c123025a20a20adc769233601f4a4483070c02119c08288ae82a7078ca024143934a050c0a9940917e21f440ad8b890ef62f1428389a509920504636415b828626946374141a78205048974153934a31ac0a1c143028f133c2834143828618fc3e887112812051c5bd833d15c5051e1a48bc4828718fc3e887670a0e13240a18c1f19da33ec68382f32306172c62141438c7e50243e791390286463428384c90c7e1f6c39b87d1028e54846ee82f118222dfc60941478c9638345e289a5044615043fe93d7059e0bc48e990910f8e37dc2278c0e82872ec45d38b7b2ba62e8a0a0c16f07e61daa09ac3b322e9009601281f082270544089412781b208f2089c95513b1043e6c98a2710122b3a086c33701eb347459a809318390366018853b01b103c611e821501b309ec05240b5943632141ed8f7c814b16a473c85ac813f2c5452381df16c9011e4ff8f1a807f27544c7402d803600b492f403d93de129a012c1ed06dd00662be8583004a08ac012809f007a054c8e58019007e16245d087c112d6097405280b51ea208e4a3c943b05d2011c76f8201006e23bc62291b50486382471b820906223032023c239050a00947a8943b2396027c5d0825d02a625ac3e0803d13b208247148037084a13e45198e1d0992011a05ad1cb013e00642c48ba104ba00f42f58f5a814b0364012803d2aee269c114824f13b100fe0ad85890f810066012803d02a603648e58589007e5084924801902b24c1c05a8245170200b400d80f1014a016412d820a807f1624012803d239603d47718f510472269c0c4943b0482174c10c89d902823b7c100818303523784731803f1cbd03d606c864302a6009401e91cb022604345c082190c1a3c049a783cd012a215c1e787e91eb600c4017801f2aee030406883692896049c7d380f502f104364ec8ca7045a3e2471581490aea058411840f5923203d400b4025899e009408680550aa2269c2c483a8821b036432185832396027c012810d0b1205cc26387e508fa324c3078edf23f6043c4ee8f7b02462a12086c58901b22b4c0128173013e27642c187e508fa190c307810f021a56b45208f94821f45b494c85d6821b03644ec80250b061f9423e860f021a15f45c0410d804a1f94263809f007a054c8e592ed0f8215f412a82a104a100960b984c7013e00f40ff8025143241a42c1824c804b009406c809f007a472c086847d2cc6093c76f8cd10285) (ReplayFast.packedGroup 6 0x42240e8862900ee1f8459640798c5218c43178d1d00fe01e45b087b916ad01fe62587b9188101e631786291a3a0bcc03c88df17b101e63dc8dd3179d01de10980771a3a2d345e18dd3186d01de00080651652091c9ca8c3280cb30e40498b4e808f52c42b2935e80172e74a6c94b1180a505c0ee800b02da3332013c33f027207ec01f80468007000c03b87d10c76185c4868577004e000c03b87d10c761864a048936804f000c03b87d10c76186444b802728720192013c0770fa2000c899802700ee1f4405a88c6804f019400180770fa2476c013890c80ef01e43bd87110102021403b8223060a180426384af120901de04680030dfe01fc041801500ee242a046c079098e019403c80030ef6240c48281410996242203cc8ff010a02043bd93b90da601fc48293df0992214203bca77112901964878065000649949e640658006019403c807712e2490c3e886d312ca00144ad93c50056218203cc00324ca01dc03c890d0aee242a03cc08501064d9c48d407780ee1c84486808d0fa21eac001806506be04243188005296253642b285b710e601e4430809d12b501e60428083013501de390890d011a1f443d5800300ca0d7c0848085010625942958cc70b3901960018065015e01dc09280c280ef000c06c80f100ca23344d28077248601e44b840d9919a000c0358003015e049406c40f1815e000c46680f1022204960018065248602bc03c89688223088c116822f0006019492188cd111e0df443540af80ca02bc00140b58006185405a40f1934a036603280c3917e186c05a40798fda01e205ac63b000502be2bb8079a3b62432032c8cd0fa2019403c84c70f561b4c48593cd00062694040807f1bfa01ac43093df124d01e63e8877b000602040428079016a030c4d280af1291030e0ee941729d6323c7a8836f038a06740c040b58fa2000c05a890b134a01e43d593cd0d9e53ac44f8f511b42133c1ef40b58fa201e4111871103ba000c4d295a3117d01e6039800280cb000c31b80b50ac2019429880030c6e030c040807f010601e406c814b01e2029425c8e9281e303640018637018601e42d1885b0aee15ac07884b902fd03c6040807f1d3221e475040d9800618dc29885a70bce3a42032c0d9000618dc061800501e2044400a8c8f279e0dbc06982cb0b0a0192088c08500fe020c76485770e8503c60a58d4281b3000c31b80c3000a0334afa8003002a56a409d8e5d08be0d04108897b096a2eb2061c005035e3f7a05ad4eb00de000c00289a1015b029c00a9417191e39049e740a7800a53ac03789a105f20ba494781c522da38ec2f6857700f6136a04dc52b0b39023631f800280ef560c1d793cc8007029c001811100ee24540468899278a077c36a86c11026048c43591450b12224a046c00300ee204c0018077000a2274088808100fe075c091818d0daa466c7bf830a80070444046800303ae2042001c111010201fc0c986d523360234001886f0222522c408408d844e0b54001811100fe020c14a808d03ae036440b408d8e061ccc9314003922a160c001822f044e220a001c91501e215f403b8239122a18b40018081010a01fc041890d011a3ad475c8e8f28de3acc04d8ebd0ab23adc2c4940e8137168c2d0855a811b01dc11c8111015a02040428083024a02d47e690330136030ca3790cf205a20440468e26816b01dc00181111d3e02d2092c589122902d603f808312de503c05a881f194e048c14c40f18b06245206cc2f300fe020c16a8227029901de001885101b203c403b807f024a251c09088b7032e20c2092c0ad01e2020403f812511ae234c26a84532972076440d412581b203c448a8081010a01fc092893508a61de40eb8832824b020404293c50da246b4b2884ac81e3132c0408085024a1b54368919b235a03c448a80d90c5201dc001885d124204b4a4488b70f1e53aca58858f097a0b34333412580ee000c040807f0262049442e93df124104c600180ad010201fc42493df119d0496001808100fe04c40c9812503ae20a2098c85502e62032078d3b9095e114c48f40d981b2000c43380ad11c201dc4a98081010a01fc4a184530ef2075c42140d981e2242406c811102661e0c36c808100fe4f7c09841338102021425889028263132c47f40f1822202b403b8081010a01fc078895311c2077c3bc8453128503c60408085014e4f1436891ad27de03664828077815a020403f80d9026201dc26388cf27be04b450f407781b203c448a8077026202b40408085278a077c36a86d723361cd4ad1836704460b3c8fd82ab096a12cc85e8fc680ef04c406c8077026613144b1413380fe056a098c077026202b447080d9098a258c9e284c70daa24bc3b4812d2822250a098c4c50262047c45c4131898e0364056811f114622bc9e2812d0daa1da4a0888b281b3131c06c411fa9d612d4a5840d9815a000c424807710ce131442f89150c522154559880c80ef029c07880d9122a04449e286d12272491c9ed80770b6e12dc32e959b11550446001885081b3029c48780d901e3131448440d98006192c48a808501e2044442c84dd23e20362088d3f3278903c648a85b10b06242a053c0ad1199000e48a80ad099a132448280031156029c26788ff010202149dc877d23362254ad0887680fb04a463340038992029c253862d05f2)) (q (ReplayFast.packedGroup 6 0x113c675410d8c5233e2074c5f90ca2071a040c6290101016e02d81f301d209ca02dc0e9021a52c402d8668821b01ec074810d02e2199c02dc05b1d2104367658a9281db461c284405b86d2016a06fd6090c6e01dc06f866706760774a0b82f916d603b413c92e681bf01dc2fb40dd86be0cdc06e84c9000a133c5ad8b65169e125c06f84d504750376582800516ca291c0868b77022a2d0c06e8b4e822b03d4036410d830a1f5207ac0a70aee160c07a80a9012a0444771810c812b02a407a85510a9e08cc11a85850aee00140c4818f218e0be422e811512260d0c1c9829b12d602542f64115822a13fc2ad418f81ea02a405385770aa208cc0158ad90b0615dc08641898aee03d42a8823300562b640548583014e0624086418d98f638520c4c57701ea08cc2a8802b15b2029c2c1829129d502a607a86c50152361c7dd9323017a21c204fc189013d03d62c2858301ea06340888098831b160c00a80051a1e160c00a8585195a160c00a80f5031a33e4a5884d329b216dc00285771a3a029c1dc86450f1600fc284418d8b06005469280050b06005468785770b06005468e8585195a33e43fb86211a4103d62c180a7066e03d20c4cd1d0232091c5fd81df14e103d600285770b0a3cd400a85830aee03d20c2c4dd169d029e05385830ac105fe19d837282671974809841f06a20bcc39b87190d0e0d8c1b295a3230a039c0db8132808f08bc02341798a4e120c3d296611e1905ce31381490ee259442454065866e01920adc00502da129c286406d8b0a05e42c1815b00da05b40028577166605fc263813f0bda06140b9410d821204320c2c49f1f2905fe036858302f205fc0c284cf21cd06162bb8b331f0200546568d1d175e33e41dc8b5c82ff160c002849e82f3056c03680050bce1194376953b0cc905ce65080211bae5274656415b82da01b431786310c52161459983370212056c771810c82b7347467c8cad166a0ee48228e4904c6099c0008f6b215501b62c1806d073e15dc7c0801513e2056c26784750a1a0cec754901082b711ec036c4c7000a056c0b6806d0bb22fa41a186090d0101b60b6800502b62fa4036416d800a03320adc0cf01a6176ca4c414f94b247145db414d8aee08e40a5c4c9011d050631f87d120061ed2090c35d0e520482055c239011d000e00180aa823b000c08e413b8006263209bc00309c904ce00184388263000c0fe41258006487a090c00324810446002811f024101960328d1c81ff13642718c32808f16d435d400b8a7e011c11c857d1a62044432a8c1b0016049407f8c1b0c8e3d1a092c65500160f4c55341118caa002c1e9857d008e34c40888125154e14fc11c80e91e3a04cc098905c8267011c29f8655047234c478e800b07a615f40888125154e03a4323904502630ee45a382d5190104960238125135a191c32a804715d234c429f82390be2002a092c655008e2ba4698853f0472002c4d680711c5504462be80e9008e14fc6458bcf045e08e45ab82d51e3903ce2da967081d318a407989d2811732ac9474089811207640eb8c868113272c0ef8a0e810f191c4404047810e1954023808b0112002c29f857d07a62a9c32384cb0f75022e02380f3041d011e31487b11956022c04480470669022e0799544810f195400583d30a7e021c1d2808b0f8204942be83d312d60442045c5110115021e04389c30111021e32a800b0a7e03cc19a83d3010e022e2f295ac810f3064074808b010e51e410141258896592ca09411187a6030422484f909323e54ad64089811217948da40898caa002c2be83d30c5204440448b07000232ac05e91fb269e13c40e681cf024a133c4408dcf03624eb44ca8ed512763022044c57d011104468a786550afa002c1e981110b9e56b49a7812508ea2202088c53f0222049632a800b07a614fc1d2857d154e33bc67094ff1a01044632a800b0afa0f4c314914f0922133c5398aa703f622041e9886d036206044ac8ed51b9e2d640c2898481e7191c00c40f1867a2cea061c499016b0064a2240af8c8e398a011c4910031002e683800b015e008c059c5891a0902be2c285831991002e31b80af016602d400580a70ac1002e5cc8b19044e37740058c00816b02bc2c280b3816633fc4d286311b8a15bc3f680b505d232fc05c40b5a8122ba4acb8bd08167158c4d28c3f1422355405984cf1a6902be0578ca30b0a02d408486370afe08e419b821b011e030c06cc4cd0285030e61f8d7f01262d5205ac56f2cda1f7467f40af829e018c084409b826e53aa005c00b04fe1432046ccef1826279c1298ce0811318a4334895115de0892041c247090608b4135407f82522a5203bc6310c520cec02dd6090c0e0db41b580f300b601dc172813b00fe19ac26185d913c101de3178631042600043148077211208e403980891a3901fe27988a080ef016c3048bd300b618c4314807718a62c1461c822d098e023203bc631134a29b48e284c7184d016e1b5836d2c12164c03b836b09a6016a03ccd1d0fea046426a806480ef18a403f8b350c5e18c4314821300020db40e8908900ee01e41238082811b30b4042c085025227c2042c3150615020e314807f010318c460e407f86da07443178631211218a403b87e106da0744317863104264224314807700f201fc0008247182901fe1b6862f0c62) (q (ReplayFast.packedGroup 6 0x2246bb8b5305f208b418587170dae0d140b78c94811305a40c38043011206840d280211656048c116967d049106962c481688343048c2c18b5505f206848a281a38b1200820d0c6bf0da654440aa4187833e05a42c18187001618a455e8d77142230fc73f948a830f067c6838187157629a44c282f306a2078455a41879a0e061c61e89b91862048c0d7418780860224683819f0e2628644b340cb8b06061c5a34059819601620b4c169033f010c636416999fa34140b4819f0086045c68381a303422af4a04943914a5068631f87d90f22077ca1c94011aaa50245de419f82d205b468392430fb21e4454d81df280233ba0b4c1691a0614fc31f87d1117606620b4c043022e56dc31f87d10f6a341c0b485b11582077c96780ec82d318fc3ec8791157a077ca008d548087010c67e81a10b1a067c0b481a51a0a18fc3e88711011e088c18282f1282e084472e8bac8343067c0d28d0502d2037c683800503ba2f446ae8d80833f05a40cf94eb034a34140478da1038a001404d419f80862aec0e381a51a0a029c6bb80df1a0e067c0d08a18838f010c0d28d0501be341c24385b7014e4a3c9ea851f157635dc5a98a0f0343048c8064043834a341406f8d0700861374677404380860694682863f0fb21e4406f8d07090e16dc94793d503a210d428540438a0605a40d28d050c7e1f643c887cf2272037c68381c703d2010c0d081c1283e202455f41c783ba05a20d9c07f0f19069610b81688347141c40e8c3e82d3068c0b48d048347023c1118ddd182505a600c81690922068c01081a518622ad469382f30b0637d41cb8d54834b05a40d181a50b0606fc50841a5834a068c01082530b0630fc57d81ad845a072a0d2c01902d212440d180211552308c4fb855f0292522c38b81c7167505a60d18021035a05a40d981a4838f1b0c54341b39a0e002c0d98583142106ce683800b0366160c61f41b39a0e002c37881b18b062af20d6c1a3004230c46a98ab51406522c0ec81230e2e1b0c8a28b4682d306b40b489e702462a6a0b4c9e7034600840d78a690292522438b86c302d201c451e41afa7c61e3436987110f5a5a2418341ad834600840d2cabb187a283c091948b02921c5c36181e702d1068e00c84930119068656088c51af5067eae68b5283332e940c9c0f519fd04f67038a9c8267045c0a080ab022e023c111863f0f9e44e43e887990fa60be4099813d03d6064c0a2821f1b96164467b41939a32560c691413da87202aa099d43906aa33fa08bc117011e1c846e294610b1d045e0478109013a08e4265834882074c145824021827a15f40108ca880b31ed432987f30265008609e8583194e2c6402c80210cae1b9a02cc13d0b060164081805fa91a1a9a02cc05900be317a02ccb1900b2040c2aa8c5f027a00641748cb728de075202ccb1900b2328409e8583194e040c0c9822d022e13344ec87310a6a327a08bc11706be27640fd8a8d1fd9045e26489dd09ee41a202cc13d0b06329c1168059022e065e2678498822f04f402c835f13b207ec54686471fcd016609e84cd092204e402c811680bf2c641af8555032e0c341238ee300bd065e5ff9439020704f42c18ca700422c6434286e68197194c38c87b50fe61c7430e852701961974a448351171a404c958891d0206170c2e0815f090204c20c9cd3b0279063e3239042827b32b409e8221031e03d4653418f995a04f431f87d10a7e008432b87b4827b04f4656818f195a04f40c994391725064e31f87d10d9e329a09eccad027a18fc3ed8737032605b4002809916322a14652806f1c7e317a0c9c16d01320014656813d01ea2e6c5cf8a4d00de2e1c58e8ca0827b32b429f816d171604f20c7cca7022b04540a141178c8e3cba05cd49f0031027631f87d10e221d9c05c809d022e05c609685252229045e08680b9031e045c326884f02e1045e08680b9031e18fc3e887b50b622a8204ec0b9031e18fc3e8810d013a20ac55740b9831e02e4088c111030902e60c7863f0fa2043408b409d81be02e4040809d19c5045e08b8acf0c9a1fec3da411781be02e40408117238a027604e8c6882e319442fa410d82e204320c7c08127a50626264806282e32e1405cc4cd0171021628380848173023c0fb810d218e04346e28081217e2e74262889b01aa36342ea808f28c202e2086c08127a60612042ca6d267630d2040c085021a05c404086310312063c6ee8c16831f18c404081891bba3ef42fa41898102009c074c223002502060138005010102163148631030a05c40748c53010a08b458240e9804e13343148631030a13143178d1d02e201dcafd854301d256d43878359016d02163148631030a03a40428c38830b037c0844171800a009a074c027000a009c26286290c6218bc0b88d1d0a8630b46a380e9168505c667280270c6204562668506804f009c06f81710c2618f43e887110c62050c08a8c272b46088c695877b19c60424302808f0b9e169c1f9912f099234d20b8c0270c62050c0b88613238a18f43e88711022a33fc264808f251229b20b8c63101be0424309863d0fa21dec22886050b9e169c1f981a509510456013863101be05b4084410d8c124f5a03bc5270a563692013c08101ea05b425380770c52009a040c0810c52345a040c081021a18a459a410d8c5218bc68e80e9021a) (ReplayFast.packedGroup 6 0x1e64ac1806b287231d2035c0ed022a141c04782230c7e1f443cc95830996131c03594eb001633dc6c58d0c822b133c07640f181da132c078835f021203b429f84c7099e04ca078c0ed001e50e40a340ed822a03c408e80ed099a18fc3e887990446048208ec0ed044618fc3e88799013a560c007811d2872348a08ec0ed023a03b4111863f0fa21e640788121ab06003c3b3871102e250e4550411d84460be431f87d10e220c1430084c9001605146d684d919e103c631f87d10f3203b41119583001e50e467440ed811e13340a5800b01e216c4007863f013a14fc17c943903d6348c26c900119d1003e480800e81d7131c005400f8a7e502408e80eb001e18fc3ec8791022e04f45d8812b27c62e8a007c00f28122e9a075c00f28122e9c08e853f0256047409a800b001e050c31f87db0e6e1f643c886c3061a2a049f394c72a4a078c0a980eb056603b40b581c309ae048209ac00f1bfa050a08ec00f028618fc3e887b51b06193c111800b1bfa023a007c4cd001e131c005864f0c7e1f44388853f011e088c3da830b0256048c09e410d8f9e1dc489c87d10ef6576c271810d05824762007c63f0fa21b3c0478223059214fc0078f9722f9043622985ef239e04d4a7640ff801636ac5e440f1813a0502074d0212249039e24a801880e7088c0398d17045a2cd2065c0cb05ce180a06cc64f08a63f1431191a681970a4ca8386d50dae466c39a830b02c60d9a04ac05b251d010686d90d5094a3f6201dc03b0b0616240208589004215f45538f95236902360dd922280db08641f880208077143c8fd4007811a18dc036809d0132025407a80070a5e027431f87d70f4e1f4438880cb238a00ec8c78b41138e2b92065c09d1d0645f40658a6f0bfa053a065c5b301b228c2003c08d0aee023431b809501ea01b404e8099000e154c111809d2c2218e43e8871101ce568c0658b0281cf0274b0886390fae1e9c073814f01b200ee8e2803a81cf0274b0886390fa21c44ad0830b18b6039c8be812d0b6629ba003c0070119036652e8a57138a292a01dc7d10e2200ec06c80e7985622ec5be40d98fae1e9c3e88711013a091c4ba8de72b421c1c4e44095811a01b400a88b5011a15dc00a806d013a02548f18f6f0c6e00140108497067629aa036c08d0c6e008406c857700da00548f18f6f0aa2478c26380c906762202064c5e50ace4fda036c08d000a036431b806d013215dc00a84c70aa23b8c72e91e301ce002c01095390302073406887c10796381410c80c9142e1bbc1db831101fd039e046800501b218dc0368099002a131c2a8854f265a532424f81ee81b303d404640cb91762b72059cb7b14c638fc60a408d822a019e0338c17099e2072041c10908da575a033c067013a020c3e7871b0fa21c4405980cb050a03640468c271b9a31a206cc0830fb61cdc3e7871b22721f4438889bd106a3a5c4e790132b46588484882b104c20472065c09d0166185432580830fa21c443ed8737019626f474b89af139e568c1b1828f249d032e04e80830fb61cdc3e7871b0fa21c440468c69184e2e34a56815f2911023604e80830fa21c4404640b3813a31545148dd11a9102363b98c168107490c63f406791e6020c4d2808d016618dc19d84cf24861f3c89c863700420e9425090d900ce0ec2059c4cd0105023606f8d18810726941bf406785d213b402cc4c90017019c2c1808d00163224005808d161a002c04689cb01d20084038805917e6019c041857d19150236033801900b202cc248808c818f220401040b3818e019c00c80e9093101660338217001603a40108067161a272c063819f18d1010e32580588017002c078804301d2065a005c0f10166279c0058d771aa62d4c11680c70189002e07880cb018e002c4f380e71846311c61840cb8016195407884f713ce019c06c80c70b12032c0108071035a34a473540f1899a010a074c58900cd002e0338d0700160362073c0e713ce0d440338c67238604a439787110b0603c469a40e786a225146718a0f04a61dcc094870f0e22024489c872f0cba404c1b18365057e06dc20f80e7026d036667f80b38b06019e02180671a0e3414057c4cf0219019e05780b30086195468280671fbe322461f8351099a35dc2cd8d548167341403380d90085019e68280b31aba341403380b3050a16340578043094e00146448a11069a2d52059c067277e16c40cc4067808602cc682863f0fa219543258fdf00ce1ed2063c4cf008502cea1c8d02815f02cc682806b015d02ce68280af0c7e1f443cc80730446560c68140af9a0a037c0578fdf008502be682819311e502261cb80208087279c54d80430c7e1f443888123018e0c2a021c04301660082021c089099605a42af80af008603a46468d3903ae01fc35f8ab081d305a42af8089056e03a4ac74169815e022456182b70c7a1f443b381a104ea2aa4a4a860102d211a20d0c4cb011105a61cb8005157902be0b481a1156a010c04483d30afa2efc55f83b921c628f403880ae834302242658139024605a43ab85830272048c0b483d316762d540c3c397074a3db20b4c089008612440b4818703ae31a4586819f835a160c64441878112124451e8aa9035a06c20b4c0430112124409c82750c8e3c6c74293011bde0f4ca27933712b1022654d89e702d2061c0cf85830246)))) (q (q (ReplayFast.packedGroup 6 0x1cc26887df010e24b45658271012a03d439086670cd2179485e82ab0446269c92d806707a2018c0d14073806a131c053807301161ec2039c035002a131c0538589027e00843908aa701ea041c039411b88e20e1429e4107820e5112053c4c701ea1c8401a858b0cce19a42f380a722e209c470f40b1a00e191c80e40a78b6e1c842c48143002601dc02f8f0e81430504aca408781ea524a039c08700d9018e0438f94806b132c01d8005029a00d407f822f00c601cc26680b280e700ec262810d002616c408d800a806b00ec002814d00c6004c29484c50016193c26680b301f6132c0868035002a0422031c073098a018a039c4cb01023a04262803b026e002c3278005029a049c07d856f01fe042411780b10c4e0bcc29c91f70285019e00980f50bda02840a64025822e01ac0128021014e05340a584a100e6048409c8dfb00e2061c033407380d60094250814b0042029c72b813d1cbe01c4041406b899e01cc265806a80e70ba40bf404d824602ca012c0250026523405386a6804b42242bf802505d223749ea844706765364947804d03f20714a75404da51e050c05382e903520a9c138804d0b720292026c14d00e61782012c58d0afe4a3c012805b17a90096844928f0b1a15fc01280d1009a07e40ce8d7c804b4a3ca4682e902c600940d482cb054d058e70f805b0d5101ae053941729d609dc947806b22da07144ed415f86be004c07a814d0b62133c0aac0a5007e03b453e80fa829f077c0654007800e35020a6c0071a2d040e003810280ef001c03b409f800e027a032c00700c9037600380dc8297001c4f84079800e01e208cc007023100fe003803e828f001c55240b7800e02da0a2c0070e59050e0038d1c8283001c3df413d800e05d209bc0070a8504d600387228267001c1ee4127800e17ca090c00713fd047e0038a50823b001cb1f4115800e57ea088c0072bcd043e0038d64821b001c6754109800e307207fc007175d03ee0038cf881e3001c63b40ed800e343a06fc007122103260038a468167001c55140af800e296a056c00716ed02ae0038b908153001c5f540a5800e349204ec0071ae9026e0038d9e8133001c62e408f800e3542042c00715b5020e0038b3480eb001c5e3406f800e2ae2033c0071685017e0038c7c802b18c4a5885650e420be41a280f5097a047c17e818080273484003c05f015e001c31b8fdf00bd003e42d82ff04b5001e03780670026001c31b800f11e608e419b801528de541200ac06f001e23cc31b8067066e08e400980070686183c304866f2a09003e03788f3002a017c033806f0fc646a431b800f000e0cdc6618fae80df017c00a827d00de0d0c30685e727b501be13e87fd00ea1324093406781da017e02f80670152005202fc08300de005402f80df103a004c0078bf714da313c62491db0fb21e44177406f80be132c04e405f802a019c02f806e8107020c00a406f802a01bc041d43900cd01be007881d00ce30d40428c55184e020c2658c4880cf02ac033806f0132023c8f18637002a05b40098007076a0b5408a800507a63dbc9ab8497033617ac0364099898e023c8f18015002616147b780210a6218dc03780a524ee0154064881880df0054037809a80cf00140478223002a004c0b6915f0fa21c441858977002600548f185851ede131c2c2802102da478c29880a501fe13dc93b83a301921bba016c0b317dd004e0098577001e15fc033401385f200b42bb8015013208e400940998c6614dc3088be709763a04226863f029a02b2016c099002a14dc3198611099a2f9c04794cf005a3a6a04cc0150aee18fc29b86330c22113404c809d015a2f9c26093f8815b1f443bd800f00161edc2ee84a8813314dc3198611089a18fc3e8877b001e115c0058be707120fcc3db84a8802b005404d80f0802b03c400a8109015a029c13f4015821a005407880f501323c9c0968dc8813303c407a810d002a18fc04c810904da58bc2c28021098e57b4b1387d90f2207a4005903501f62a62086c099005603c200ac0f1002a088c2fa4109800a03c207dc7cf22721f443bd811d021903c60788111015503c604c80f10222003c07d81091b2635ac26e810e8213003c07d924302120be42628f06823b138ca7685912bb503ee07d92430fa21c4408884cb0026088c2fa830b0ff604b4acf41098212045e026928e81f7003c684811701f6490c3e886d329d605bc0aa81c081f704240078067022218dc047811d0b6e4f54221844725da03ec947908913c235f208ec111011e088c00792430fa21c44aeb95a31869045e08887fb2319044626684a70222042417489290211044604c80ed8c7e0be407880ed00b103c60078d1881db003c0a28cf281330274267811101be045a003c0f10242001c04c8121000e04745ba8af31176544a04cc15b0309001e078816d02660474076802101e2163431b8099000e2924186863f00de00543eb87d90fb62c5c111857716a21e9c3c887372a4247045b99163206a17fc1dc83fd0ab904ce2c280f0824303d4078411d81e2195431b8fdf146e185407880ed002a088c31f87d10fb21c443bd8791238a563c1828b270c02131c410800a822b161401040ed81da03c60078b2e81db0014596409b8b0a001a035d4eb098e36840e2809a801f003c07881150a0e023c31f82230fa2) (q (ReplayFast.packedGroup 6 0x3a5400d823d00060134324862d0c5621b4815847100363a540198381099e011c00c84cb03f63e4c898804f836a17ac089404d80063a5432180770afa0132025c47d099e006c025803f07ce17ac35c404b8006007c23e84cf009618ac03682870799012e00f806d009645941e3404b88fa006c267860d11f1007e2c480028037000c2c48003003e006c23e804b0afa0f3200dc04f00aa0aac2f580030afa006a021c0e920d212947e7401b80aa006c00e84cb099e0e8c021804d80060064324833505f2133c52f811a8087000c00c862b0c5a190c8f280428097014c028804b00da17ac155404780060ea443681590c5a03e418d8648807f160c0014025800615f4012402b88e21f0403640258006181c22280b4800b000c00c81fb0ce1000e03d800301e200940028011014a03fc023800301f603b401f80b319a61e5439b92630105009603d80ff029a027c02f40038022000a005ce4f21b200848714003800601ac00580a10299002e2bb800301d60094008800b000a0bb405385850106052c0388e6a804b002c0028c988017002c001806b024d002e005800300d605040a1814d0a4e15243d087192b460422005c1dd000601ac0998141029a052c001806b0286149c2a487a10e3203fc023804c800f033c8e64003808e04e4001802b0242126c6db95330219000e0018025002200ac00280c30282502c052400381e2011c008802b00160434031800700b6000c03293f1029e089c06440658c9617ec03280ad06120212001c0110056023c32587b50fe6000a02dc0110152051c02d90ad00e9000eb43807900de0214ae9800280c7002c0028141024200ac03193f080cb192c04e40078022026c325802b000e54ca005c011001500ae03d8127005601ec093800501fe0434088812100ca077407d9531021101ee0088025001501e6096814e80af02dc024c04101162b22021c15903f6044a009d0e51fb6129486f400d81aa3d5a005c04300f203d40a6800b002616c400681548087010c17c834304e201ec0b780f5029a002c00985b1023a003414280a501e2194c3e283250db21da42de85bf0092132c0af404981be02cc090810d064206440ca93f10092074c0ed867e808703d40a6800b002616c408e800d0102010c29485b10ca61f1404c871927f6015a040c0f5029a002c00985290b62132c079815f18d501ee005801301ea0534a7580dc8087051408f8043011d002e07a800d04fa0c8c93883470ba201ec04080cd0015020693885d12c120c6444d8081057901ee2e8827d05460aa4175807b2412007c23f408184fa0d0c1808347064602f404b88c1010222c204cd2fb0131023e065808e820f432401090ca8207264c09586ba81fb1cdca9240f9870a2b4a026c04d1ff9011e0088fdf01f2053402c864f008d03e600680fe81e7193422992ad0211037629485b10c9a1f14084957301f5003600884cd0019015e3de8108801b0164006805704fa0d1a02bc00d014a03d40a68135004a53ac0788043021100360b780a501ea053407684d9001a04d426780570219003626c831d064649c4a1c814307e616dc006956327dd02de05b90e881b31ea44f540d59bde00847ac40cb825a0212061c4cd0186032c08b84cd018600140908019066208e4a5f8121074a063c04481b8819b269c23f40cb81ce0482061c4cd0046052c0918023016502de87884a51fb902be26e82f30292200a055c42108fd029e087809b09aa0272050c0ff014a027e325804680430f5c010409587b20082045c3db004101c60388020810f0ee4010400b82fa002a040c3ff001501ee25c800a80f3131400540778aa234f2039c625237100ae008802a80cf04e44a5406581da02cc078803f0196018e325805f8022029202dc0af03be02aa016ccf515ce07245a540159e3a41147978f851fce412c20d80fd090a04c2008c0150b1218a4008803500f6133c06140158022133c040801501ea13240c4814d022a199c009805f0b6e179c40587ca802b004401a87210286129c4ab816d029a149c0334011805a018c00a805b00221c8403280730b06050c07f8ad5021101ce6898ba915aa305a032c0f10b0631c2016c06500c6005402d80110e4214fc2c58073005a31cc0bc8bee80e72eac0bc8b7a805b018c3908011002a016c11680350d9e0b54379872f0f1a09a40168247192e342c54f82ef1a35019600a801100b61c842c28589024e08e40a1814d02820cdc2938dbf22c1018e031805b1611018e00a872100c601942c280dc80cb004400a806300b6049c032406781fe03cc084406582820cdc11c8dbf0205018e03180150022160c57a8b2f0a4e03cc57140638e422cc202dc011006a0334afa805b06de179c333866b096a18240e682f51ed100562b7801102b600542c480130142053200ac56f0022056c39080150b16191c62c40158c621c843f4801102b600d4a6c85e50042162c00c81fb047200541d64027827207ec56294bf1e4500561028f468023004401a8348802303d439080350022182431880270c52050c0098025029a01dc1a28343098e05bc898800b00ca0cdc05b8001023201e404f922b01b239c43be83030f36560a008c0150e42166412e8087006a01cc26887df012a018c33386690bca179c27a84b501aa0d141a380f906020a7c0ae83352a0a00444cb4063806a) (ReplayFast.packedGroup 6 0x2c04785e7015a0004063800d01320f3402c800b269e503c1c5805504c62b241a09058801b4d3ca0783cb071a01642d38fa7113605dc024400784ba096c0698ba100623a540274003801600ac0238003017e0974000800900f2004401f8cbb001a3b54003899704720bac0c680e1216200e41db400d8016021406083cf00f211e43f280c70042015403080f7013e098c01e4003808e002c015800900f2021401f800309120a1c23c87e504b60f34063802100aa000404f801904c60392001c03f0022011c015800b010a002403c8ed5132e000c0008c09000e269c1e680eb08ea4c8c00b82ed001a00840c58eda800f00ac0018001001201e476a8011009a03aa001c00900f23b544cb803f0022011c0148f6b04ba3b8c01282ad000e029411680028057007c004802a806b3dac7718024805f3124a988d5e805712640054009808e00bc0058097001200ac7224009801601742668035005e025c03180092195018e005805d099a04e437e40358016017426681391eaa00be005805d099a04e404b803500d237bc03180350016017426680690272025c77d8def1eb20034017803b0a2a148463c8f611daa3c6c71884850836236402989b7024a0242034c9a9108a0d440504061820e391201ece011ca238e47248361090a014a01cc09b01510076000806900c21564a7e400b808e007c00e803b12d6002c002801a8053096c12e80311b850076014801d0072438a014d0d90116393a00ec0951c9d00560188029003a00f2001c015000502d60b980028033006443140b38b0e000a058c105000502b600c8c82815300644e640a7958e000a052c0191d2d028e58380028143006433a409f8032265204ec01915bd026e00c8840813300642324097892a000a047c641000502363168002810f18a400140858926000a041c0191921020600c8c6880f700646394079803207ea03bc01913ad01d600c89d080e700645fc406f803226c2036c019161d01ae323800280cf00645fa406580322ff202fc01919350176248800280b7008c555403d91a200f2029c01918d500ee0018589007501160088b36807743bc001858300a6435c022803b01b1014e0018237008b011c022804b88ea031a022c003092200ec9a78aa71f4243c201dc019000600ec80490ef008a124426781fa808b00ec804801f0a3a126201dc01f1c9a059463090ef1eba02ec08580c72506456c80c9295016e0344075957722d500860018647016229940109004804f006419a402399be009c01d80450032338c63487ff19a61e2c3ca91390e6e378c2db8af70032000c63481df24c62df42c192710046309a022c011004e30bc01d8ce319be1bc4500403b800600ec0258b45008a000a025c0030096014c2c1801918d21c4c4fc405380962c9c00c800318d21c4c2be801918d20d4419e870f0e3601cc4fd404b981e009e5938003004e338c022c58319ca00640018589009631a40eb81230089012e0018583037e27e2022c22d008a06fa013c0030032337c634850303be007c09c81fb09323c8c00885831352009c53e85b103ea50e44fe404580e246cc1854023ab2e30aa00cc0030032191c0114041932e2bf41298b488047000c01180190082030ca4f4041800616240018041008a016c02580230272011c00c8def00c63d6406a808702f50116001804b004604e4029800300b6017422780470022012c02284670eca1dbc89c87710e32085c109800118120d64a4089bf138226ec6f184dd0ab22582022c00300b6113c02580230272011c00c80e71bde018c7ac80d5010e262c10b8045137d0176001805b0096008c09c8047003201744fd805f01ce021c6f78f5900c700e441d8f5701163d7202fc003004602e202ec0030046012c09c805280b7000c02580230272016c02e89f51672014e2c4805280bb016c02580231e3e27d202dc0030b12000c02d8023009604e400c8499018637bc03880570b06281a02dc0030022160c844804b0046019c011808d063e54ca02ad043072a388402a808b1076411a02bc08903790156822904300423882029c0711bdd013e1e580c6809b0bb44cb80170439012e001801f004600642668498805f37bc04a8f588047000c01184750031008e00180eb0afa006432384cf0926008c00882ed0096031c8ad83cf079a034401788c100ad012e00180230032124c2678af1025d010610b80028027004c0204043879a031a019c12900fe035a015d1e512d6432404590cc802f005cae78a22802f138c00b40259c8a410413390a6803708dc001401395920084009401789b22812002c0030b12000c2c18003004a0014324860708fa18b4924862b0036006426784cb03f63cd4599815100da265c2f582391eb5001600180250036006426784cb03f603ac569800508fa00ac429939b22d6059c06080d101463d3c02e8edf002d001600184cf004a2b4c00d84cb25b2040423984890afa0f34021806d0bd61794002402b804a006c0154017800608e400c81fb002e00ca015c003047211f42678019099607ec075864f00da00ac74f8f4f00ba3b7c00b8ea302062622023c57d0005009600180250c8615f408280b48087132c47e8ccf25ce3bca019c2a10086261a012c0031d2a21b400d8019099e132c0fd86490c5618b401c8159047e3cd4027401b80360094025401b88e2))) (q (ReplayFast.packedGroup 5 0x440058003012e001c000851b018d000600180010016025c053801a800f0004001800b012e011c04682f9078d000e023801f0006002c23a84988007002c001883b0932001c80c8b1b01d6004c210800915d6055a004c00b000620ec0038b1b203212640758013017a081a003c001011a0be419540038002002c24c808d000e000c01882fb079a0ca4063846f09cd001e005849901a60f3c025400384b22f84000c0012842546c0ac4001808e00240058007010a000c006801500a6020400091a3132e007403a400180e601bc31194f30eca003c89c8771000225842ac8de3005900560048007000600340058085002a265c0f185090f1a1d9c00b8af929e62bda00bc99703c614243c591392026011200ac009000e00340058085002e006400a89fb19ea02bc01240198016021460740178012001c001800d003233d400a89b703661e8a00ac009000e003400a8016803300240038003001a00640f2801680330024003800d003226d2006c00b010a338c0148041001a00844dd80ef018a08b401f802e8043094c4f4400d99ea30cc00a802a800700240058007010a000c0068ce3004200a4020803519ea0054619403589c60162014c08300da00740334021801602146718041005600a401089ba8057359c67a802b186500a6005808501de338c062822d016600ba006c00b000e02140068045002f002c0038085002e014c0408029005b00440324029805201dc03a802b8146024a014c2f30c4e113c0a494f3106e1d9438e80b5062e091c02f4017800e005c01080258016001c0428025010e02cc5598e7b09063392012c00b000e021400e8cf504a6352a010c011145600760078092802f005c00889c0802f002c042801d0032005a00ec011185d00660f194f30e6200cc3b7826701f9005e61d8c21136e021c559400d89ba014c67a800d182200561238351006a0002006c053132e2be403e8b38800f000c0048011007e003459b864b000e005418f8017099e165c3da90430fe62f5c06d809d2ba600b200bc03f1cae000a00ac03f0306002c14284cf074a165c7238015034e06acaba89331dad00567ce8e471eae05844cb4007801a0024001803f000e00040c1800b0472269c7a88285099e13842cb80591c8e3e7400a935d1dae24cc0b0943b1ead005672390a90562038c16d870d00324e0c055806121a6435420a813a801b0024001803f000e002c00689a709c2005c00a8019818e53842f6401580b2002c01f84e128f200249c180ab0bca007400a88e500a2006401b819d0025006676a89ec802f002c01f84e10bd6010a006c003007e395c0048003007e001ca8285eb0076) (q (ReplayFast.packedGroup 2 0xcc0f184cd1b2100160028ce68003001400383a50272002c0118089000a008c09680008017000c0238a9e800f000c00380471599001e0018007008e2892003c00500b600240018007008e2da2004c003008e01ea000c0011ed9000e2aa80b10005001e03881d700650016002800180d60002001c0270003) (ReplayFast.packedGroup 1 0x3e00fc0238003000a004400189ed00020164094800700020024001805700fe2cdc3c684cd02a62d82003c0010012000c5128b6900e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37252 : (runProg 6 (evenMask 217) (s37252,get4 s37252 0) p37252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h93 h95 h102 h107 h110 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37252 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3935,Z7437,(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R Z4867 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1919 u102 102),Z5446,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2947 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4166 u84 84),(R (R Z7593 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),Z4989,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2202,(R Z5617 u107 107),Z2202,Z2202⟩,⟨Z3331,Z6893,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4518 u38 38) u102 102) u107 107),(R (R Z7787 u44 44) u95 95),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5097 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2453 u107 107),(R (R Z5727 u38 38) u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3530,Z7048,Z3530,Z3530⟩⟩,⟨⟨Z647,(R Z4741 u76 76),Z647,Z647⟩,⟨(R u65 Z1689 65),Z5216,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2700 116),Z5824,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3739,(R Z7198 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4006 u38 38) u76 76) u102 102),(R Z7475 u44 44),(R u65 Z25 65)⟩,⟨Z859,(R Z4887 u76 76),Z859,Z859⟩,⟨(R u71 Z2007 71),(R Z5464 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),(R (R Z6796 u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4318,(R Z7644 u28 28),(R Z296 u102 102)⟩,⟨Z1114,(R (R Z5008 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z2294 u76 76),(R (R (R Z5654 u38 38) u102 102) u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,Z6931,Z3380,Z3380⟩⟩,⟨⟨(R u26 Z446 26),Z4559,(R Z7829 u44 44),(R u26 Z446 26)⟩,⟨Z1377,(R Z5131 u84 84),Z1377,Z1377⟩,⟨Z2498,(R (R Z5748 u38 38) u102 102),Z2498,Z2498⟩,⟨Z3579,Z7077,Z3579,Z3579⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4766 u76 76) u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1753,(R (R Z5258 u38 38) u102 102),Z1753,Z1753⟩,⟨Z2758,Z5855,Z2758,Z2758⟩,⟨Z3783,(R Z7252 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4046 u76 76),(R (R Z7522 u28 28) u95 95),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4915 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2055 u56 56),Z5483,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3105 116),(R Z6834 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,Z7713,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5032,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2339,(R Z5679 u107 107),Z2339,Z2339⟩,⟨Z3434,Z6964,Z3434,Z3434⟩⟩,⟨⟨Z493,(R Z4618 u107 107),Z493,Z493⟩,⟨(R u93 Z1490 93),(R Z5153 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2567,Z5772,Z2567,Z2567⟩,⟨Z3642,Z7096,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),(R Z4812 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5279 u107 107),Z1788,Z1788⟩,⟨Z2842,(R Z6415 u95 95),Z2842,Z2842⟩,⟨Z3825,(R Z7297 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,(R Z7553 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,Z4954,Z971,Z971⟩,⟨(R Z2131 u107 107),(R Z5589 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3235 u64 64),(R Z6860 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4467,(R Z7749 u28 28),(R u7 Z339 7)⟩,⟨Z1210,(R Z5061 u84 84),Z1210,Z1210⟩,⟨Z2411,(R (R Z5709 u38 38) u102 102),Z2411,Z2411⟩,⟨Z3472,Z7009,Z3472,Z3472⟩⟩,⟨⟨Z548,Z4670,Z548,Z548⟩,⟨Z1614,(R Z5173 u84 84),Z1614,Z1614⟩,⟨(R Z2637 u52 52),(R Z5797 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3694,(R Z7134 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z776,(R Z4845 u76 76),Z776,Z776⟩,⟨Z1846,Z5301,Z1846,Z1846⟩,⟨Z2866,(R (R Z6727 u44 44) u68 68),Z2866,Z2866⟩,⟨Z3873,(R Z7364 u95 95),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3971,(R Z7448 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z4872 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z5450,Z1923,Z1923⟩,⟨(R u121 Z2957 121),(R (R Z6760 u44 44) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4182 u84 84),(R Z7602 u95 95),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z4993 u107 107),Z1079,Z1079⟩,⟨(R Z2210 u44 44),Z5626,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3341,(R Z6897 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4527 u38 38) u102 102),Z7800,(R u1 Z402 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5116 u38 38) u84 84) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5732 u38 38) u102 102),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7055,Z3547,Z3547⟩⟩,⟨⟨Z657,(R Z4745 u76 76),Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R Z5236 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z5831,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3757,(R Z7211 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4011 u76 76),(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨Z877,(R Z4893 u76 76),Z877,Z877⟩,⟨(R u71 Z2016 71),Z5468,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),(R Z6801 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4326 u38 38) u102 102),(R Z7689 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5013,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2316 u46 46),(R (R Z5658 u38 38) u102 102),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,Z6938,Z3386,Z3386⟩⟩,⟨⟨(R u26 Z456 26),Z4582,(R Z7839 u44 44),(R u26 Z456 26)⟩,⟨(R Z1389 u95 95),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2512 57),(R Z5754 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z7082,Z3611,Z3611⟩⟩,⟨⟨(R u110 Z693 110),(R Z4774 u76 76),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R Z1761 u102 102),(R (R Z5262 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5862,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3801,Z7267,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R (R Z7527 u28 28) u44 44),(R u1 Z45 1)⟩,⟨Z928,(R Z4920 u84 84),Z928,Z928⟩,⟨(R u120 Z2076 120),Z5488,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z6841 u28 28) u68 68),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4422,(R (R Z7733 u28 28) u95 95),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5038,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5685,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨Z503,Z4627,Z503,Z503⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5158 u84 84) u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2582 u52 52) u58 58),Z5778,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3649,(R Z7103 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4829 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u107 107),(R Z5284 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2850 u56 56),Z6447,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3837,Z7302,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z155,(R Z4122 u84 84),(R Z7561 u44 44),Z155⟩,⟨(R (R Z992 u28 28) u52 52),Z4958,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5598 u38 38) u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z6875 u68 68),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4474,(R Z7754 u28 28),(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),(R Z5065 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2427,(R (R Z5713 u38 38) u102 102),Z2427,Z2427⟩,⟨Z3500,Z7022,Z3500,Z3500⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4691,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1649,(R Z5178 u84 84),Z1649,Z1649⟩,⟨(R u116 Z2645 116),(R Z5802 u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3710,Z7145,Z3710,Z3710⟩⟩,⟨⟨Z782,(R (R (R Z4852 u38 38) u76 76) u102 102),Z782,Z782⟩,⟨(R u116 Z1852 116),Z5309,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 Z2914 120),(R Z6734 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3877,(R Z7402 u95 95),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3979 u76 76) u84 84),(R (R Z7457 u44 44) u95 95),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4877 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6773 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z268,Z4206,Z7609,Z268⟩,⟨Z1092,Z4997,Z1092,Z1092⟩,⟨Z2280,Z5633,Z2280,Z2280⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4545 u38 38) u102 102),(R Z7812 u44 44),(R u65 Z422 65)⟩,⟨Z1358,(R Z5121 u84 84),Z1358,Z1358⟩,⟨(R u110 Z2482 110),(R (R Z5737 u38 38) u102 102),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3564,Z7063,Z3564,Z3564⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4750 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5245,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2722,Z5838,Z2722,Z2722⟩,⟨Z3762,(R Z7223 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4019 u76 76),Z7498,(R u65 Z33 65)⟩,⟨Z887,(R Z4904 u84 84),Z887,Z887⟩,⟨(R u71 Z2022 71),(R Z5473 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3057 121),(R Z6810 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4334 u107 107),(R Z7694 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2321,Z5667,Z2321,Z2321⟩,⟨Z3415,(R Z6942 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z473,(R Z4590 u107 107),Z473,Z473⟩,⟨(R Z1393 u95 95),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2538 121),(R Z5760 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,(R Z7086 u95 95),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),(R Z4800 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R (R Z5267 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u62 Z2777 62),(R Z5963 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3808,(R Z7274 u44 44),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4079 u38 38) u102 102),(R (R Z7535 u44 44) u95 95),(R u65 Z69 65)⟩,⟨Z942,Z4927,Z942,Z942⟩,⟨(R u57 Z2089 57),Z5495,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),(R (R Z6845 u28 28) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4434 u107 107),(R (R Z7738 u28 28) u95 95),(R u71 Z331 71)⟩,⟨Z1183,Z5045,Z1183,Z1183⟩,⟨(R u110 (R Z2396 u102 102) 110),Z5692,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3451,(R Z6982 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z518,Z4646,Z518,Z518⟩,⟨Z1560,(R (R Z5164 u84 84) u107 107),Z1560,Z1560⟩,⟨(R u116 Z2602 116),Z5788,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3663,Z7121,Z3663,Z3663⟩⟩,⟨⟨Z758,(R Z4833 u76 76),Z758,Z758⟩,⟨(R Z1817 u107 107),Z5288,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2854 120),(R Z6639 u44 44),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3859,(R Z7322 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z161,(R Z4138 u84 84),(R Z7578 u28 28),Z161⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u110 Z2167 110),(R (R Z5602 u38 38) u102 102),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3318,Z6885,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),Z4483,(R Z7760 u28 28),(R u71 Z364 71)⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨Z2437,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2437,Z2437⟩,⟨Z3506,(R Z7031 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R Z620 u29 29),Z4719,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5185 u84 84),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u116 Z2649 116),(R Z5810 u107 107),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3716,Z7153,Z3716,Z3716⟩⟩,⟨⟨Z798,(R (R (R Z4857 u38 38) u76 76) u102 102),Z798,Z798⟩,⟨(R Z1866 u68 68),(R Z5434 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z2939 57),(R (R Z6739 u68 68) u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,Z7410,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3998 u76 76),Z7465,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4882 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R (R Z5459 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6786 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z287,Z4227,Z7624,Z287⟩,⟨(R Z1101 u30 30),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5642,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4550 u38 38) u102 102),(R Z7823 u44 44),(R u65 Z430 65)⟩,⟨Z1369,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1369,Z1369⟩,⟨Z2489,(R (R Z5742 u38 38) u102 102),Z2489,Z2489⟩,⟨Z3570,Z7069,Z3570,Z3570⟩⟩,⟨⟨Z679,(R (R Z4758 u76 76) u84 84),Z679,Z679⟩,⟨(R Z1734 u38 38),Z5250,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2741,Z5845,Z2741,Z2741⟩,⟨Z3776,Z7245,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u76 76),Z7515,(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4911 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2048,(R Z5479 u107 107),Z2048,Z2048⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6829 u28 28) u68 68),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4343,Z7705,(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5027 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2330 110),(R Z5673 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4602 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5148 u84 84) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2550 121),Z5766,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R Z4805 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5275,Z1773,Z1773⟩,⟨Z2836,(R Z6219 u44 44),Z2836,Z2836⟩,⟨Z3821,(R Z7287 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z88,(R Z4087 u107 107),Z7543,Z88⟩,⟨(R Z966 u84 84),Z4933,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),Z5504,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R (R Z6851 u68 68) u95 95),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),Z4446,(R (R Z7744 u28 28) u44 44),(R u7 Z335 7)⟩,⟨(R Z1204 u56 56),Z5053,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2404,Z5701,Z2404,Z2404⟩,⟨Z3458,(R (R Z6997 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4658,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1577 u29 29),(R Z5168 u84 84),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2632,(R Z5792 u107 107),Z2632,Z2632⟩,⟨Z3689,(R Z7130 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z771,(R (R (R Z4838 u38 38) u76 76) u102 102),Z771,Z771⟩,⟨Z1825,Z5293,Z1825,Z1825⟩,⟨(R u120 Z2859 120),(R Z6713 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3863,(R Z7354 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z165,(R Z4150 u84 84),(R Z7589 u28 28),Z165⟩,⟨(R u93 Z1054 93),(R Z4982 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2177,(R (R Z5607 u38 38) u102 102),Z2177,Z2177⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩,⟨⟨(R Z386 u68 68),Z4506,(R Z7771 u95 95),(R Z386 u68 68)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5093 u84 84) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2449 u107 107),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,Z7040,Z3521,Z3521⟩⟩,⟨⟨(R u93 Z631 93),(R Z4736 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1666 1),Z5210,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2694 116),Z5818,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3733,Z7164,Z3733,Z3733⟩⟩,⟨⟨(R Z806 u76 76),(R Z4862 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1897,Z5438,Z1897,Z1897⟩,⟨(R u57 Z2943 57),(R Z6743 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3885,(R Z7419 u44 44),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u107 107),(R Z7440 u44 44),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4868 u76 76) u107 107),Z811,Z811⟩,⟨(R Z1920 u102 102),Z5447,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6756 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4167 u84 84),(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z4990,Z1072,Z1072⟩,⟨Z2204,(R Z5618 u107 107),Z2204,Z2204⟩,⟨Z3333,Z6894,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4519 u38 38) u102 102) u107 107),(R (R Z7791 u44 44) u95 95),(R u1 Z396 1)⟩,⟨(R u26 Z1296 26),(R Z5098 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2454,(R (R Z5728 u38 38) u102 102),Z2454,Z2454⟩,⟨Z3531,(R Z7049 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z652,(R (R Z4742 u76 76) u107 107),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5217,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5826,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3741,Z7199,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4007 u38 38) u76 76) u102 102),(R Z7479 u44 44),(R u65 Z26 65)⟩,⟨Z864,(R Z4888 u76 76),Z864,Z864⟩,⟨(R u71 Z2010 71),Z5465,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R Z6798 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4319,(R (R Z7648 u28 28) u44 44),(R Z297 u102 102)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5010 u38 38) u102 102),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2295,(R (R Z5655 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3382,Z6932,Z3382,Z3382⟩⟩,⟨⟨(R u26 Z452 26),Z4567,Z7831,(R u26 Z452 26)⟩,⟨Z1381,(R Z5134 u84 84),Z1381,Z1381⟩,⟨(R Z2505 u128 128),(R (R Z5749 u38 38) u102 102),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3606,(R Z7078 u44 44),Z3606,Z3606⟩⟩,⟨⟨(R u110 Z687 110),(R (R Z4767 u76 76) u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1758,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1758,Z1758⟩,⟨Z2761,Z5856,Z2761,Z2761⟩,⟨Z3784,(R (R Z7253 u28 28) u44 44),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4047 u76 76),(R Z7523 u28 28),(R u1 Z42 1)⟩,⟨Z921,(R Z4916 u84 84),Z921,Z921⟩,⟨(R u120 Z2062 120),Z5484,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u116 Z3106 116),(R (R Z6835 u44 44) u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4362,(R Z7714 u44 44),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),Z5680,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,(R Z6967 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z497,(R Z4619 u107 107),Z497,Z497⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5155 u84 84),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2570,Z5774,Z2570,Z2570⟩,⟨Z3644,(R Z7097 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),(R Z4826 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,(R Z5280 u107 107),Z1790,Z1790⟩,⟨Z2843,Z6423,Z2843,Z2843⟩,⟨Z3830,Z7299,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R Z7557 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R Z4955 u38 38) u102 102),Z973,Z973⟩,⟨Z2136,Z5590,Z2136,Z2136⟩,⟨Z3254,(R (R Z6865 u44 44) u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4469 u38 38) u102 102),(R (R Z7750 u28 28) u44 44),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2413,(R (R Z5710 u38 38) u102 102),Z2413,Z2413⟩,⟨Z3475,Z7017,Z3475,Z3475⟩⟩,⟨⟨Z551,Z4671,Z551,Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5174 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2638 u52 52),(R Z5798 u107 107),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3696,(R Z7136 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z777,(R Z4848 u76 76),Z777,Z777⟩,⟨(R u116 Z1847 116),Z5302,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2877,(R Z6731 u68 68),Z2877,Z2877⟩,⟨Z3874,Z7378,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u76 76),(R (R Z7449 u28 28) u44 44),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R (R Z4874 u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6761 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4184 u84 84),Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z4994,Z1082,Z1082⟩,⟨(R Z2212 u44 44),Z5627,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4531 u38 38) u102 102),Z7802,(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5117 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5733 u38 38) u102 102),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3548,(R Z7058 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z663,(R Z4746 u76 76),Z663,Z663⟩,⟨(R u65 Z1700 65),Z5239,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5833,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3758,Z7212,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u76 76) u107 107),Z7494,(R u65 Z30 65)⟩,⟨(R u26 Z878 26),(R Z4897 u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u71 Z2018 71),Z5469,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R (R Z6802 u44 44) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4327 u38 38) u102 102),(R Z7690 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5015,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2318 u46 46),(R (R Z5659 u38 38) u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3388,Z6939,Z3388,Z3388⟩⟩,⟨⟨(R u26 Z457 26),Z4583,(R Z7843 u44 44),(R u26 Z457 26)⟩,⟨(R Z1390 u95 95),(R (R (R Z5140 u38 38) u84 84) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2518 57),(R Z5755 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3612,Z7083,Z3612,Z3612⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4775 u76 76) u107 107),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1762,(R (R Z5263 u38 38) u102 102),Z1762,Z1762⟩,⟨(R (R Z2769 u118 118) u125 125),Z5868,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3803,(R Z7268 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R Z7528 u28 28),(R u65 Z66 65)⟩,⟨Z935,Z4922,Z935,Z935⟩,⟨(R Z2078 u102 102),Z5489,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6842 u28 28) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4423,(R (R Z7734 u28 28) u95 95),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5686,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3446,(R Z6978 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z512,Z4630,Z512,Z512⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z5159 u84 84) u107 107),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5782,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R Z4830 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,Z5285,Z1814,Z1814⟩,⟨Z2851,(R Z6559 u28 28),Z2851,Z2851⟩,⟨Z3840,(R Z7303 u44 44),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z156,(R Z4123 u84 84),(R Z7563 u44 44),Z156⟩,⟨(R (R Z994 u28 28) u52 52),Z4959,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5599 u38 38) u102 102) u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z6878 u44 44) u68 68),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4476,(R (R Z7755 u28 28) u44 44),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),(R Z5066 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2429,(R (R Z5715 u38 38) u102 102),Z2429,Z2429⟩,⟨Z3501,Z7024,Z3501,Z3501⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4702,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5179 u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2646 116),(R Z5803 u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3712,Z7147,Z3712,Z3712⟩⟩,⟨⟨Z783,(R (R (R Z4853 u38 38) u76 76) u102 102),Z783,Z783⟩,⟨Z1855,Z5312,Z1855,Z1855⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6735 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3878,Z7404,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3983 u76 76),Z7461,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4878 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R (R Z5456 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R (R Z6775 u44 44) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z269 u38 38),Z4207,Z7613,(R Z269 u38 38)⟩,⟨Z1095,Z4998,Z1095,Z1095⟩,⟨Z2282,Z5634,Z2282,Z2282⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4546 u38 38) u102 102),(R Z7814 u44 44),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5122 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 Z2484 110),(R (R Z5738 u38 38) u102 102),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3566,(R Z7064 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4751 u76 76) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1706,(R (R Z5247 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2731,Z5839,Z2731,Z2731⟩,⟨Z3763,Z7224,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4023 u76 76),Z7506,(R u65 Z34 65)⟩,⟨Z897,(R Z4908 u84 84),Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z5474 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z6811 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4335 u107 107),(R Z7696 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5020,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z2323 110),Z5668,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3422,Z6946,Z3422,Z3422⟩⟩,⟨⟨Z484,(R Z4594 u107 107),Z484,Z484⟩,⟨Z1427,(R (R (R Z5144 u38 38) u84 84) u102 102),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z5761,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,Z7087,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z710 7),(R Z4801 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,Z5271,Z1767,Z1767⟩,⟨(R u62 Z2781 62),(R Z6131 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3809,Z7275,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R Z7536 u95 95),(R u65 Z70 65)⟩,⟨Z943,Z4929,Z943,Z943⟩,⟨(R u57 Z2095 57),Z5497,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z6847 u28 28) u68 68),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4435 u107 107),(R Z7741 u28 28),(R u71 Z332 71)⟩,⟨Z1187,Z5046,Z1187,Z1187⟩,⟨Z2401,Z5696,Z2401,Z2401⟩,⟨Z3452,Z6986,Z3452,Z3452⟩⟩,⟨⟨Z519,Z4647,Z519,Z519⟩,⟨Z1562,(R Z5165 u84 84),Z1562,Z1562⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5789 u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3665,(R Z7124 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z761,(R Z4834 u76 76),Z761,Z761⟩,⟨Z1818,Z5290,Z1818,Z1818⟩,⟨(R u120 Z2855 120),(R Z6659 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3860,(R Z7328 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z162,(R Z4142 u84 84),Z7581,Z162⟩,⟨(R Z1044 u29 29),Z4979,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u110 Z2169 110),(R (R Z5603 u38 38) u102 102),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3319,Z6886,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z368 71),Z4484,(R (R Z7763 u28 28) u44 44),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5072 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2441,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2441,Z2441⟩,⟨Z3509,(R Z7033 u44 44),Z3509,Z3509⟩⟩,⟨⟨Z621,Z4730,Z621,Z621⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5186 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2658,(R Z5813 u107 107),Z2658,Z2658⟩,⟨Z3718,(R Z7154 u44 44),Z3718,Z3718⟩⟩,⟨⟨Z800,(R (R (R Z4858 u38 38) u76 76) u102 102),Z800,Z800⟩,⟨Z1871,Z5435,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6740 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,(R Z7413 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3999 u76 76),Z7469,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4883 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R (R Z5460 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z6788 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,Z4230,(R Z7627 u44 44),Z290⟩,⟨Z1103,(R (R Z5004 u38 38) u102 102),Z1103,Z1103⟩,⟨(R (R Z2291 u76 76) u107 107),Z5646,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4551 u38 38) u102 102),Z7824,(R u65 Z431 65)⟩,⟨Z1370,(R Z5128 u84 84),Z1370,Z1370⟩,⟨(R u110 Z2491 110),(R (R Z5743 u38 38) u102 102),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3572,(R Z7072 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z680,(R (R Z4761 u76 76) u84 84),Z680,Z680⟩,⟨(R Z1735 u38 38),Z5251,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2744,Z5846,Z2744,Z2744⟩,⟨Z3778,(R (R Z7248 u28 28) u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u76 76),Z7516,(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z4912 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2052 u38 38),(R Z5480 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6831 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4345,Z7707,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5029,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,(R Z5674 u107 107),Z2332,Z2332⟩,⟨Z3428,(R Z6955 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4614 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5149 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z5767,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,(R Z7091 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z719 7),(R Z4806 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,Z5276,Z1779,Z1779⟩,⟨Z2838,(R Z6279 u44 44),Z2838,Z2838⟩,⟨Z3822,Z7291,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4090,Z7547,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z4935,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),Z5505,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),(R (R (R Z6852 u44 44) u68 68) u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4450,(R Z7745 u28 28),(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),Z5056,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2406,Z5703,Z2406,Z2406⟩,⟨Z3469,(R Z6998 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4659,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1578,(R Z5170 u84 84),Z1578,Z1578⟩,⟨Z2633,(R Z5794 u107 107),Z2633,Z2633⟩,⟨Z3690,(R Z7131 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z772,(R Z4841 u76 76),Z772,Z772⟩,⟨Z1831,Z5296,Z1831,Z1831⟩,⟨(R u120 Z2860 120),(R Z6715 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3864,(R Z7355 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4154 u84 84) u107 107),(R Z7590 u28 28),Z166⟩,⟨Z1056,Z4985,Z1056,Z1056⟩,⟨(R u110 Z2180 110),Z5611,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3326,Z6890,Z3326,Z3326⟩⟩,⟨⟨Z387,Z4508,(R Z7777 u95 95),Z387⟩,⟨(R u121 Z1276 121),(R Z5094 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2450 u107 107),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3524,(R Z7043 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u93 Z635 93),(R Z4738 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1672 1),(R (R Z5211 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2695 116),Z5819,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3735,(R Z7167 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R Z807 u76 76),(R Z4863 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1909,Z5441,Z1909,Z1909⟩,⟨(R u57 Z2944 57),(R (R Z6744 u44 44) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3886,Z7420,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R Z7445 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4869 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u102 102),Z5448,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2955 121),(R Z6757 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4172 u84 84),(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z4991 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2207,(R Z5619 u107 107),Z2207,Z2207⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4523 u38 38) u102 102),(R Z7795 u95 95),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5100 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2463,(R (R Z5730 u38 38) u102 102),Z2463,Z2463⟩,⟨Z3545,Z7050,Z3545,Z3545⟩⟩,⟨⟨Z653,(R Z4743 u76 76),Z653,Z653⟩,⟨(R u65 Z1694 65),Z5220,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z5827,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3754,(R Z7205 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4008 u38 38) u76 76) u102 102),(R Z7483 u44 44),(R u65 Z27 65)⟩,⟨(R u26 Z866 26),(R Z4889 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u71 Z2012 71),Z5466,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z6799 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4322,Z7668,(R Z298 u102 102)⟩,⟨(R Z1125 u118 118),(R (R Z5011 u38 38) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2310,(R (R Z5656 u38 38) u102 102),Z2310,Z2310⟩,⟨Z3384,Z6933,Z3384,Z3384⟩⟩,⟨⟨Z453,Z4570,(R Z7833 u44 44),Z453⟩,⟨Z1387,(R Z5136 u84 84),Z1387,Z1387⟩,⟨Z2507,(R (R Z5752 u38 38) u102 102),Z2507,Z2507⟩,⟨Z3609,Z7079,Z3609,Z3609⟩⟩,⟨⟨Z689,(R Z4772 u76 76),Z689,Z689⟩,⟨(R Z1759 u102 102),(R (R Z5260 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2764,Z5858,Z2764,Z2764⟩,⟨Z3786,(R Z7254 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,(R Z7524 u28 28),(R u1 Z43 1)⟩,⟨Z924,(R Z4917 u84 84),Z924,Z924⟩,⟨(R u120 Z2073 120),Z5486,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3107,(R (R (R Z6839 u28 28) u68 68) u95 95),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z325 71),Z4366,(R Z7723 u44 44),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5682,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3441,Z6968,Z3441,Z3441⟩⟩,⟨⟨Z499,Z4621,Z499,Z499⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z5156 u84 84),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2579,Z5775,Z2579,Z2579⟩,⟨Z3645,Z7100,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,(R Z5281 u107 107),Z1791,Z1791⟩,⟨(R Z2848 u56 56),Z6431,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3833,Z7300,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,Z7558,(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z4956,Z976,Z976⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5591,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6866 u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4470 u38 38) u102 102),(R Z7751 u28 28),(R u7 Z341 7)⟩,⟨(R u120 Z1217 120),(R Z5063 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2423,(R (R Z5711 u38 38) u102 102),Z2423,Z2423⟩,⟨Z3495,(R Z7018 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z557,Z4679,Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5176 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R Z5800 u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3707,(R Z7140 u95 95),Z3707,Z3707⟩⟩,⟨⟨Z779,(R (R (R Z4849 u38 38) u76 76) u102 102),Z779,Z779⟩,⟨Z1849,Z5306,Z1849,Z1849⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6732 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3875,(R Z7379 u44 44),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3975 u76 76),(R Z7450 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),(R (R Z4875 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z5453,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6764 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4186 u84 84),Z7607,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z4995,Z1088,Z1088⟩,⟨(R Z2213 u44 44),Z5630,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4535 u38 38) u102 102),(R Z7808 u44 44),(R u65 Z418 65)⟩,⟨Z1341,(R Z5119 u84 84),Z1341,Z1341⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5734 u38 38) u102 102),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3550,Z7060,Z3550,Z3550⟩⟩,⟨⟨(R Z673 u30 30),(R Z4747 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1701 65),Z5240,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z5834,Z2719,Z2719⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4015 u76 76) u107 107),Z7495,(R u65 Z31 65)⟩,⟨(R u26 Z879 26),(R Z4900 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2019 71),Z5471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6803 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4330,(R Z7692 u28 28),(R u7 Z306 7)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨(R Z2319 u46 46),(R (R Z5661 u38 38) u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,Z6940,Z3390,Z3390⟩⟩,⟨⟨(R u26 Z459 26),Z4586,Z7847,(R u26 Z459 26)⟩,⟨Z1391,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1391,Z1391⟩,⟨(R u57 Z2521 57),(R Z5757 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩,⟨⟨(R Z699 u94 94),(R Z4776 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1763 u102 102),(R (R Z5264 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5871,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3805,Z7269,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R Z7530 u28 28),(R u65 Z67 65)⟩,⟨Z938,Z4925,Z938,Z938⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6843 u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4427 u38 38) u102 102),(R (R Z7736 u28 28) u95 95),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5042,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5687,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3447,Z6979,Z3447,Z3447⟩⟩,⟨⟨Z514,Z4642,Z514,Z514⟩,⟨Z1558,(R (R Z5160 u84 84) u107 107),Z1558,Z1558⟩,⟨(R u116 Z2589 116),Z5784,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,(R Z7108 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z746 71),(R Z4831 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),Z5286,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2852 120),(R Z6615 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3854,Z7314,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z158,(R Z4130 u84 84),Z7565,Z158⟩,⟨(R (R Z995 u28 28) u52 52),Z4960,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5600 u38 38) u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z6880 u44 44) u68 68),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u107 107),(R Z7758 u28 28),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),(R Z5068 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2430,(R (R Z5716 u38 38) u102 102),Z2430,Z2430⟩,⟨Z3503,Z7026,Z3503,Z3503⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4704,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5181 u84 84),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2647 116),(R Z5805 u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3713,(R Z7148 u44 44),Z3713,Z3713⟩⟩,⟨⟨Z787,(R (R (R Z4854 u38 38) u76 76) u102 102),Z787,Z787⟩,⟨(R u116 Z1858 116),Z5431,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6737 u68 68),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨Z3879,(R Z7407 u44 44),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u76 76),Z7463,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4879 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R (R Z5457 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R (R Z6783 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4211 u38 38) u102 102),(R Z7614 u44 44),(R Z270 u38 38)⟩,⟨(R Z1097 u30 30),Z5000,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2285,Z5636,Z2285,Z2285⟩,⟨Z3359,(R Z6922 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4547 u38 38) u102 102),Z7816,(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5125 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2485,(R (R Z5739 u38 38) u102 102),Z2485,Z2485⟩,⟨Z3568,Z7067,Z3568,Z3568⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4755 u76 76) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z5248,Z1712,Z1712⟩,⟨Z2735,Z5841,Z2735,Z2735⟩,⟨Z3764,Z7241,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,(R Z4025 u76 76),(R Z7508 u44 44),Z35⟩,⟨Z909,(R Z4909 u84 84),Z909,Z909⟩,⟨Z2030,(R Z5475 u107 107),Z2030,Z2030⟩,⟨(R Z3069 u107 107),(R Z6813 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z316 7),Z4338,(R Z7698 u95 95),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5021 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z2325 110),Z5670,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3424,Z6947,Z3424,Z3424⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4595 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5146 u38 38) u84 84) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),Z5762,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z7088,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1768,Z5272,Z1768,Z1768⟩,⟨(R u62 Z2790 62),Z6151,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3818,(R Z7283 u44 44),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,Z7539,(R u65 Z71 65)⟩,⟨Z956,Z4931,Z956,Z956⟩,⟨(R u57 Z2097 57),Z5498,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3211,(R (R Z6848 u68 68) u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z333 71),Z4439,(R Z7742 u28 28),(R u71 Z333 71)⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨Z2402,Z5697,Z2402,Z2402⟩,⟨Z3454,(R Z6988 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R Z540 u76 76),Z4650,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1563,(R Z5166 u84 84),Z1563,Z1563⟩,⟨Z2613,(R Z5790 u107 107),Z2613,Z2613⟩,⟨Z3668,(R (R Z7128 u28 28) u95 95),Z3668,Z3668⟩⟩,⟨⟨Z765,(R Z4836 u76 76),Z765,Z765⟩,⟨Z1819,Z5291,Z1819,Z1819⟩,⟨(R u120 Z2856 120),(R Z6691 u44 44),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3861,Z7337,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7584 u44 44),Z163⟩,⟨Z1046,(R (R Z4980 u38 38) u102 102),Z1046,Z1046⟩,⟨(R u110 Z2173 110),(R (R Z5604 u38 38) u102 102),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3322,Z6887,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z369 71),Z4486,(R (R Z7765 u28 28) u44 44),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2443,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2443,Z2443⟩,⟨Z3512,Z7035,Z3512,Z3512⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4733 u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1659,(R Z5189 u84 84),Z1659,Z1659⟩,⟨Z2665,(R Z5816 u107 107),Z2665,Z2665⟩,⟨Z3719,Z7155,Z3719,Z3719⟩⟩,⟨⟨Z804,(R (R Z4859 u76 76) u107 107),Z804,Z804⟩,⟨(R Z1893 u38 38),Z5436,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2941 57),(R Z6741 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z7416,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u76 76),(R Z7470 u44 44),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4884 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R (R Z5462 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),(R (R Z6789 u44 44) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,Z4231,(R Z7629 u44 44),Z294⟩,⟨Z1105,(R (R Z5006 u38 38) u102 102),Z1105,Z1105⟩,⟨(R (R Z2292 u76 76) u107 107),Z5649,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3376,Z6927,Z3376,Z3376⟩⟩,⟨⟨Z436,(R Z4554 u107 107),Z7826,Z436⟩,⟨Z1375,(R (R Z5129 u84 84) u107 107),Z1375,Z1375⟩,⟨(R u110 Z2493 110),(R (R Z5745 u38 38) u102 102),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3574,Z7074,Z3574,Z3574⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4762 u76 76) u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1746,Z5254,Z1746,Z1746⟩,⟨Z2745,Z5849,Z2745,Z2745⟩,⟨Z3780,(R Z7249 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4042 u76 76),(R Z7518 u44 44),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4913 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5481,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6832 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4346,(R Z7708 u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5030,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,(R Z5675 u107 107),Z2334,Z2334⟩,⟨Z3430,Z6958,Z3430,Z3430⟩⟩,⟨⟨(R Z491 u90 90),(R Z4615 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5150 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2556,Z5768,Z2556,Z2556⟩,⟨Z3635,Z7092,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z720 7),(R Z4807 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1782,(R Z5277 u107 107),Z1782,Z1782⟩,⟨Z2839,Z6299,Z2839,Z2839⟩,⟨Z3823,Z7293,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R Z7548 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z4936,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2126 121),Z5508,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R (R Z6853 u68 68) u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4462,(R Z7747 u28 28),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z5058 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2407,Z5707,Z2407,Z2407⟩,⟨Z3470,(R Z7003 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R Z545 u107 107),Z4666,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1579 u29 29),(R Z5171 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2634 u52 52),(R Z5795 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R Z7132 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z773,(R Z4842 u76 76),Z773,Z773⟩,⟨(R (R Z1839 u44 44) u52 52),Z5297,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2862,(R Z6716 u68 68),Z2862,Z2862⟩,⟨Z3866,(R Z7357 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z194,(R Z4158 u84 84),(R Z7591 u28 28),Z194⟩,⟨(R u93 Z1058 93),Z4986,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2186 u122 122),Z5613,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3327,(R Z6891 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z389 1),Z4510,(R (R Z7778 u44 44) u95 95),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5095 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2451,(R (R Z5725 u38 38) u102 102),Z2451,Z2451⟩,⟨Z3525,Z7045,Z3525,Z3525⟩⟩,⟨⟨(R u93 Z641 93),(R Z4739 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1674 1),Z5212,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5821,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3737,(R Z7192 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z808,(R Z4864 u76 76),Z808,Z808⟩,⟨Z1911,Z5442,Z1911,Z1911⟩,⟨(R u57 Z2945 57),(R Z6745 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3895 u76 76),Z7427,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3967,(R Z7446 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z4870 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u102 102),Z5449,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2956 121),(R Z6759 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4176 u84 84),(R (R Z7601 u44 44) u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z4992,Z1077,Z1077⟩,⟨Z2209,Z5625,Z2209,Z2209⟩,⟨Z3339,Z6896,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4526 u38 38) u102 102),(R Z7799 u44 44),(R u1 Z401 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5115 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5731 u38 38) u102 102),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z7054,Z3546,Z3546⟩⟩,⟨⟨Z654,(R Z4744 u76 76),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5235,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2706 116),Z5830,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3756,(R Z7206 u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u76 76),(R Z7485 u44 44),(R u65 Z28 65)⟩,⟨(R u26 Z875 26),(R Z4890 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2013 71),Z5467,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R Z6800 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4323,(R (R Z7688 u28 28) u95 95),(R u7 Z302 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5012 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2313,(R (R Z5657 u38 38) u102 102),Z2313,Z2313⟩,⟨Z3385,(R Z6936 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u26 Z454 26),Z4575,(R Z7837 u44 44),(R u26 Z454 26)⟩,⟨(R Z1388 u95 95),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2509 57),(R Z5753 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7081,Z3610,Z3610⟩⟩,⟨⟨(R u110 Z691 110),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R Z1760 u102 102),(R (R Z5261 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5859,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3789,Z7265,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4063,(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨Z926,(R Z4919 u84 84),Z926,Z926⟩,⟨(R u120 Z2075 120),Z5487,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u116 Z3117 116),(R (R Z6840 u28 28) u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4367,(R Z7727 u44 44),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5683,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3443,(R Z6973 u95 95),Z3443,Z3443⟩⟩,⟨⟨Z500,Z4623,Z500,Z500⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5157 u84 84) u107 107),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R (R Z2581 u52 52) u58 58),Z5777,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3647,Z7102,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z736 71),(R Z4828 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,(R Z5283 u107 107),Z1797,Z1797⟩,⟨(R Z2849 u56 56),(R Z6435 u44 44),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3835,Z7301,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,Z7560,(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z4957 u107 107),Z982,Z982⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5596,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z6874 u44 44) u68 68),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4471 u38 38) u102 102),(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨Z1222,(R (R Z5064 u84 84) u107 107),Z1222,Z1222⟩,⟨Z2425,(R (R Z5712 u38 38) u102 102),Z2425,Z2425⟩,⟨Z3498,Z7019,Z3498,Z3498⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4686,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5177 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),(R Z5801 u107 107),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3708,(R (R Z7141 u44 44) u95 95),Z3708,Z3708⟩⟩,⟨⟨Z780,(R (R (R Z4851 u38 38) u76 76) u102 102),Z780,Z780⟩,⟨(R u116 Z1850 116),Z5308,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6733 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3876,(R Z7401 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u76 76) u84 84),(R Z7454 u95 95),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4876 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R (R Z5454 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R Z4187 u84 84),(R Z7608 u44 44),Z247⟩,⟨Z1089,Z4996,Z1089,Z1089⟩,⟨Z2279,Z5632,Z2279,Z2279⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4539 u38 38) u102 102),Z7809,(R u65 Z421 65)⟩,⟨Z1355,(R Z5120 u84 84),Z1355,Z1355⟩,⟨(R u110 Z2481 110),(R (R Z5736 u38 38) u102 102),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3563,Z7061,Z3563,Z3563⟩⟩,⟨⟨(R Z674 u46 46),(R Z4749 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1703 65),Z5241,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2720,Z5837,Z2720,Z2720⟩,⟨Z3760,Z7220,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4018 u76 76),(R Z7497 u44 44),(R u65 Z32 65)⟩,⟨(R u26 Z882 26),(R Z4903 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2021 71),Z5472,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),(R (R Z6808 u28 28) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4331,(R (R Z7693 u28 28) u44 44),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z5017,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2320 u46 46),(R (R Z5662 u38 38) u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3413,Z6941,Z3413,Z3413⟩⟩,⟨⟨Z462,Z4587,Z462,Z462⟩,⟨(R Z1392 u95 95),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2535 121),(R Z5759 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7085 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z705,(R Z4778 u76 76),Z705,Z705⟩,⟨(R Z1764 u102 102),(R (R Z5266 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2771 u125 125),(R Z5959 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3806,Z7273,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4077 u38 38) u102 102),(R Z7534 u95 95),(R u65 Z68 65)⟩,⟨Z940,(R (R Z4926 u38 38) u102 102),Z940,Z940⟩,⟨(R u57 Z2086 57),Z5494,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4431,(R (R (R Z7737 u28 28) u44 44) u95 95),(R u71 Z330 71)⟩,⟨Z1182,Z5043,Z1182,Z1182⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5689,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3449,Z6981,Z3449,Z3449⟩⟩,⟨⟨Z515,Z4643,Z515,Z515⟩,⟨Z1559,(R (R Z5163 u84 84) u107 107),Z1559,Z1559⟩,⟨(R u116 Z2590 116),Z5785,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3661,(R Z7118 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),(R Z4832 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u107 107),Z5287,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2853 120),Z6619,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3858,(R Z7316 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z160,(R Z4131 u84 84),(R Z7568 u28 28),Z160⟩,⟨(R (R Z996 u28 28) u52 52),Z4962,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2164,(R (R Z5601 u38 38) u102 102),Z2164,Z2164⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),Z4481,(R (R Z7759 u28 28) u44 44),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5069 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2435,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2435,Z2435⟩,⟨Z3505,(R Z7027 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5182 u84 84),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2648 116),(R Z5806 u107 107),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3715,Z7149,Z3715,Z3715⟩⟩,⟨⟨Z794,(R (R (R Z4855 u38 38) u76 76) u102 102),Z794,Z794⟩,⟨(R u116 Z1861 116),(R (R Z5432 u38 38) u102 102),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z2938 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3880,Z7408,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3991 u76 76),(R Z7464 u44 44),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4881 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R (R Z5458 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6785 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z285,(R Z4219 u107 107),(R Z7623 u44 44),Z285⟩,⟨(R Z1098 u30 30),(R (R Z5002 u38 38) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2289 u107 107),Z5639,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,Z6924,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4548 u38 38) u102 102),(R Z7819 u44 44),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5126 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2487,(R (R Z5741 u38 38) u102 102),Z2487,Z2487⟩,⟨Z3569,Z7068,Z3569,Z3569⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1726,(R Z5249 u107 107),Z1726,Z1726⟩,⟨Z2740,Z5842,Z2740,Z2740⟩,⟨Z3775,(R Z7244 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4026 u76 76),(R Z7512 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2035,(R Z5476 u107 107),Z2035,Z2035⟩,⟨Z3071,(R (R Z6814 u44 44) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4339,(R (R Z7701 u44 44) u95 95),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5023 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 Z2326 110),(R Z5672 u107 107),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3425,Z6952,Z3425,Z3425⟩⟩,⟨⟨(R Z488 u76 76),(R Z4599 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5147 u38 38) u84 84) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2544 121),Z5764,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,Z7089,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4804 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,Z5273,Z1770,Z1770⟩,⟨Z2825,(R Z6155 u44 44),Z2825,Z2825⟩,⟨Z3820,Z7284,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4086 u107 107),Z7541,(R Z87 u68 68)⟩,⟨(R Z964 u84 84),Z4932,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2115 121),Z5502,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3228,(R (R Z6849 u68 68) u95 95),Z3228,Z3228⟩⟩,⟨⟨Z334,Z4443,(R Z7743 u28 28),Z334⟩,⟨Z1203,Z5052,Z1203,Z1203⟩,⟨Z2403,Z5700,Z2403,Z2403⟩,⟨Z3456,(R Z6993 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4654,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1574 u29 29),(R Z5167 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2629,(R Z5791 u107 107),Z2629,Z2629⟩,⟨Z3670,(R Z7129 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z770,(R Z4837 u76 76),Z770,Z770⟩,⟨Z1822,Z5292,Z1822,Z1822⟩,⟨(R u120 Z2858 120),(R Z6699 u44 44),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3862,Z7347,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4147 u38 38) u84 84) u102 102),(R (R Z7588 u28 28) u95 95),Z164⟩,⟨(R u93 Z1051 93),Z4981,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u110 Z2175 110),(R (R Z5606 u38 38) u102 102),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z370 71),Z4494,(R Z7769 u95 95),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5092 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2448 u107 107),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3519,Z7039,Z3519,Z3519⟩⟩,⟨⟨(R u93 Z628 93),(R Z4734 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1663 1),(R Z5192 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5817,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3722,(R Z7163 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R Z805 u76 76),(R Z4860 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1894 u38 38),Z5437,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2942 57),(R Z6742 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3884,Z7418,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4003 u76 76),Z7471,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4885 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R (R Z5463 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),(R Z6790 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4239,(R Z7639 u44 44),(R Z295 u102 102)⟩,⟨Z1108,(R (R Z5007 u38 38) u102 102),Z1108,Z1108⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5653 u38 38) u102 102),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3378,(R Z6928 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4555 u107 107),(R Z7827 u44 44),Z440⟩,⟨Z1376,(R Z5130 u84 84),Z1376,Z1376⟩,⟨(R u110 Z2495 110),(R (R Z5746 u38 38) u102 102),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3575,Z7075,Z3575,Z3575⟩⟩,⟨⟨Z683,(R (R Z4763 u76 76) u84 84),Z683,Z683⟩,⟨Z1752,Z5257,Z1752,Z1752⟩,⟨Z2757,Z5852,Z2757,Z2757⟩,⟨Z3782,(R Z7250 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4043 u76 76),Z7519,(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R Z4914 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5482,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6833 u68 68),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4347,Z7709,(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5031,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z5676 u107 107),Z2336,Z2336⟩,⟨Z3433,(R Z6961 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4616 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5152 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2560,Z5770,Z2560,Z2560⟩,⟨Z3641,Z7094,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z722 7),(R Z4808 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R Z5278 u107 107),Z1787,Z1787⟩,⟨Z2840,(R Z6363 u28 28),Z2840,Z2840⟩,⟨Z3824,Z7294,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,Z7549,(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4953,Z969,Z969⟩,⟨(R u121 Z2128 121),(R (R Z5587 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),(R (R Z6859 u44 44) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4466,(R Z7748 u28 28),(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),(R Z5060 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2408,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2408,Z2408⟩,⟨Z3471,(R (R Z7005 u44 44) u95 95),Z3471,Z3471⟩⟩,⟨⟨Z547,Z4667,Z547,Z547⟩,⟨Z1606,(R Z5172 u84 84),Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z5796 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3692,(R (R Z7133 u28 28) u44 44),Z3692,Z3692⟩⟩,⟨⟨Z774,(R Z4843 u76 76),Z774,Z774⟩,⟨Z1845,Z5299,Z1845,Z1845⟩,⟨Z2865,(R Z6725 u68 68),Z2865,Z2865⟩,⟨Z3868,(R (R Z7358 u28 28) u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4162 u84 84),(R Z7592 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1064 93),Z4987,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2200,Z5615,Z2200,Z2200⟩,⟨Z3328,(R Z6892 u95 95),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4515 u38 38) u102 102),(R Z7779 u95 95),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5096 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2452 u107 107),(R (R Z5726 u38 38) u102 102),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3528,Z7046,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4740 u38 38) u76 76) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1675 1),(R Z5213 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z5823,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3738,Z7195,Z3738,Z3738⟩⟩,⟨⟨(R Z809 u76 76),(R Z4866 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1914,(R (R Z5443 u38 38) u102 102),Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R Z6747 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3903 u84 84),(R Z7434 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37252 ok37252)
