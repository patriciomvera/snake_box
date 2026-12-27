import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s39027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 828750302701420570) (lf 57349)) (node (lf 4362346525) (lf 8633941012189639344172) (lf 108864402489414) (lf 4362346525)) (node (lf 56629748359235) (lf 1103473178237517846) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643271) (lf 6125039683181291503624) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1138699) (lf 3359103) (lf 972878685319921696) (lf 1138699)) (node (lf 1333122667527831560) (lf 136354072559706) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15772377291) (lf 1130525562998865952) (lf 15772377291) (lf 15772377291)) (node (lf 13503516619794991923246) (lf 882780299124572168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1543675923) (lf 15704612970) (lf 999889283538616356) (lf 1543675923)) (node (lf 4362477615) (lf 8634031099575349706824) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587159) (lf 1130531061228175402) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 7305649320498383061004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 8781650071668893925418) (lf 50029725442067)) (node (lf 105565935550622) (lf 1130522262853320712) (lf 105565935550622) (lf 105565935550622)) (node (lf 778271) (lf 1130525565817438282) (lf 778271) (lf 778271)) (node (lf 3195163) (lf 7453232284685629177876) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335429) (lf 3318163) (lf 828755800259641370) (lf 1335429)) (node (lf 11208532131) (lf 9150638997438796218412) (lf 891820483728162884) (lf 11208532131)) (node (lf 1035941177349128326) (lf 1103500666028621846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 7453223270889304653832) (lf 1908841) (lf 1908841))) (node (node (lf 11611021453) (lf 85771235803164) (lf 8191264183819008819232) (lf 11611021453)) (node (lf 1053936882281627786) (lf 8633977046484216512566) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449747535) (lf 1103490771363348516) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 999873890375827464) (lf 974931) (lf 974931))) (node (node (lf 1243039678052057092) (lf 1116992772475125814) (lf 891813892429758502) (lf 1243039678052057092)) (node (lf 3691405331) (lf 9150611997831264501844) (lf 3691405331) (lf 3691405331)) (node (lf 8120901719) (lf 1130534360165761072) (lf 8120901719) (lf 8120901719)) (node (lf 1810621) (lf 855780695619272716) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236557) (lf 128653330300956) (lf 8191246178216592326704) (lf 18143888236557)) (node (lf 106115557171361) (lf 1103473177566429196) (lf 106115557171361) (lf 106115557171361)) (node (lf 5973352481) (lf 1130534363252768862) (lf 5973352481) (lf 5973352481)) (node (lf 3457321) (lf 7969885233938512265236) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483101701) (lf 3539303) (lf 7305793443383040573466) (lf 2483101701)) (node (lf 125905692565637) (lf 15435874362) (lf 8781623065464292442182) (lf 125905692565637)) (node (lf 48933166948361) (lf 138001461231642) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016101) (lf 6494019600652427411464) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302673) (lf 1035922481624170540) (lf 855777398694952996) (lf 1302673)) (node (lf 97318390292621) (lf 1035937872303685690) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252492816) (lf 101166210785318) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056403) (lf 855765302456254476) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 1116998269764829248) (lf 7453376409769309945894) (lf 10671546515)) (node (lf 105015777091751) (lf 138004682154094) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 138004682702958) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3449251) (lf 7969885229540465754124) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682637) (lf 8486457122796149047324) (lf 130854635896942) (lf 121506840682637)) (node (lf 15235326147) (lf 1130525561656688652) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 5682263782215928414216) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 7453205264187376533526) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 7969732118148251156512) (lf 13221666949)) (node (lf 1035923583015338118) (lf 128656283091016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 1130494776672829472) (lf 128107668906121) (lf 128107668906121)) (node (lf 129207851638955) (lf 891813890416492552) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 1106006) (lf 972878685588357156) (lf 3288473613)) (node (lf 7449485359) (lf 954868679890862144) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1103512761730449446) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 855768600991186956) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942549) (lf 119852807929867) (lf 855780697632538666) (lf 14563942549)) (node (lf 16711622839) (lf 1130496974085505032) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 138001863278660) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 855768601528057876) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 125355869110316) (lf 1044946176573243466) (lf 10805829787)) (node (lf 14295802051) (lf 134702926299156) (lf 14295802051) (lf 14295802051)) (node (lf 128108474425509) (lf 7453160220494521352200) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211591) (lf 972878684648833046) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3473749) (lf 7969714100451206758426) (lf 548869)) (node (lf 12953329823) (lf 8043681230626878980140) (lf 111063425744970) (lf 12953329823)) (node (lf 56630687883331) (lf 1130500273559961622) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 7305631303900850290696) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 614411) (lf 3473791) (lf 972881983854805024) (lf 614411)) (node (lf 58827831877675) (lf 128658296356966) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832722061) (lf 1103473179177041956) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 8781532959386884407304) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 100064886734902) (lf 6494019617145101828134) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 1117002666804428872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 138001461411888) (lf 52232641470535) (lf 52232641470535)) (node (lf 1121531563521933496) (lf 6272640659568023879692) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85232590831888008332066826) (lf 7822194192156302082076) (lf 101166881570864) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1130531058946473992) (lf 1581121) (lf 1581121)) (node (lf 122610177917086) (lf 138003608223824) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375389) (lf 7305703368091958116372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3490145) (lf 8191120065332397817882) (lf 1335431)) (node (lf 11476983971) (lf 12214517814) (lf 972885277557784644) (lf 11476983971)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032807) (lf 8560027915313891016712) (lf 8121032807) (lf 8121032807))) (node (node (lf 11611119757) (lf 1053928084040663068) (lf 6272640672762163413028) (lf 11611119757)) (node (lf 26941055131661) (lf 1026920777310191670) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 134701180911652) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 8560262102494514708488) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 5771837451) (lf 999900283486847014) (lf 10537312389)) (node (lf 12282388627) (lf 1053962166686400598) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 134703463465030) (lf 66526426865737) (lf 66526426865737)) (node (lf 25636552798) (lf 891813890684928012) (lf 25636552798) (lf 25636552798))) (node (node (lf 10478164982626875818004) (lf 8043600157037493141532) (lf 8560199074089963962416) (lf 10478164982626875818004)) (node (lf 869299194305052832) (lf 1130500272888872972) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585317652275527712) (lf 5682227753418909384712) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3244331) (lf 8191264177221939052564) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 8191246166121964421146) (lf 4630618117)) (node (lf 125355399856260) (lf 116561118134336) (lf 1044946171204337738) (lf 125355399856260)) (node (lf 57729796874249) (lf 1130512368456482842) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 7969759126551875895304) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433739) (lf 12214255627) (lf 8781415881189735350308) (lf 1433739)) (node (lf 103915728511141) (lf 119852807929914) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933443) (lf 1130511269750145062) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 666609716033650700) (lf 1728691) (lf 1728691))) (node (node (lf 10805764245) (lf 1035937874518523976) (lf 8560181054193896308774) (lf 10805764245)) (node (lf 135802102669479) (lf 1130484879457419272) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 134703731949642) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 8191264172823892541452) (lf 3178761) (lf 3178761))) (node (node (lf 8117288054694580748428) (lf 1116978477548617756) (lf 972885284000301124) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 1130534357749841932) (lf 14161633475) (lf 14161633475)) (node (lf 59930430972003) (lf 7305577260705321746440) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 738672807629848598) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3473785) (lf 7305658338692754096160) (lf 188423)) (node (lf 3288653861) (lf 125358553464916) (lf 3288653861) (lf 3288653861)) (node (lf 8560262138234951729288) (lf 134702523744288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1126029114627145898) (lf 999900281473581064) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 5435957257) (lf 14630871130) (lf 909831589339938852) (lf 5435957257)) (node (lf 11879702699) (lf 9150539929242110165056) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400518164) (lf 138001058709546) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 7969687071156861091852) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458889) (lf 128649974693899) (lf 909828291207708714) (lf 12416458889)) (node (lf 172627285393450) (lf 138001058430984) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832853205) (lf 1130514570432561222) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 7969687075554907602964) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 7379517379178834346028) (lf 127555697705040) (lf 10671579287)) (node (lf 15369576645) (lf 1130514567077117972) (lf 15369576645) (lf 15369576645)) (node (lf 1099005867797004452) (lf 5903651732698609958920) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342663) (lf 972881983183716374) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 855774099488931866) (lf 548875)) (node (lf 12953329809) (lf 8634031084182186917932) (lf 1071967774740168778) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 138001461198870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 8191075019440519381000) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 9060401163) (lf 882793493264105504) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 1026920777309962294) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13557596300) (lf 1103478676735262756) (lf 13557596300) (lf 13557596300)) (node (lf 16040927409) (lf 8191246156226359771144) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013723795) (lf 954863185889493046) (lf 828759099599880230) (lf 12013723795)) (node (lf 106114751766673) (lf 9150611991234194735176) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 1130514568956166192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 747674509326467084) (lf 2056427) (lf 2056427))) (node (node (lf 120407194820755) (lf 10469457948) (lf 104465416454192) (lf 120407194820755)) (node (lf 175926222913568) (lf 1130484879725854732) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610177917086) (lf 138004682096720) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211553) (lf 909828289731313684) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3391845) (lf 882806692369694746) (lf 1597579)) (node (lf 15235113123) (lf 128655075131446) (lf 8560262135479863541828) (lf 15235113123)) (node (lf 44535120453641) (lf 1130493676758532122) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 855775197792616456) (lf 7047258185) (lf 7047258185))) (node (node (lf 385041) (lf 11543085067) (lf 7305658340891777351716) (lf 385041)) (node (lf 26941055082509) (lf 8634058111277509328950) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1103509463061299236) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 5534689831825006821388) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 125351036928011) (lf 909831589474156582) (lf 954848892909928580)) (node (lf 1396146124410372118) (lf 1117019159478976598) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16711885013) (lf 16443179088) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 909831587729326092) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 7822284264148849655836) (lf 8191327243009885143088) (lf 103914654638235)) (node (lf 4765294659) (lf 138001461116940) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 855760904141242376) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 1044916484390387732) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 8560199061995336056858) (lf 9463472261)) (node (lf 3691372583) (lf 126456722931776) (lf 999917870841004112) (lf 3691372583)) (node (lf 128106595147973) (lf 1130522264061280282) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076801099) (lf 7305703361494888349704) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 12886007872) (lf 7453277329477995986980) (lf 1695879)) (node (lf 846773498580123812) (lf 1117018059967332410) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107586627) (lf 1103492970520854566) (lf 6107586627) (lf 6107586627)) (node (lf 958549) (lf 8781316788803793485836) (lf 958549) (lf 958549))) (node (node (lf 10805764233) (lf 116554004594699) (lf 8560199068592405823526) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 1130488177992351752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 134704671473752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 1044912086343876620) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 9150611967044938924060) (lf 108863999836230) (lf 8117414157133615890572)) (node (lf 46734143692867) (lf 1103472078591655956) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731139018789) (lf 8191020976244990836744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 7453232285785140805654) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1237127) (lf 3219847) (lf 7453250305681208459296) (lf 1237127)) (node (lf 7046832167) (lf 14630469718) (lf 7046832167) (lf 7046832167)) (node (lf 12175256455500754599946) (lf 1103489671583268896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693613) (lf 891817188951375880) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940489) (lf 15301959780) (lf 1044939578161299492) (lf 9731940489)) (node (lf 11745452199) (lf 8634058116775067467840) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 1130512369530224682) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130743) (lf 855771899526119436) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302433935496) (lf 1026940571136852058) (lf 909831589742592042) (lf 828750302433935496)) (node (lf 12953559213) (lf 1130511267736879112) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1103500669249847366) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 7305631310497920057364) (lf 3326229) (lf 3326229))) (node (node (lf 14966579351) (lf 864785690750566444) (lf 1044957171689521246) (lf 14966579351)) (node (lf 125907571875973) (lf 1103509461987557396) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 855768600722751496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 891795194960723990) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 855775199000576026) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8634058105779951190060) (lf 999917877283504216) (lf 2885984291)) (node (lf 927851487757353094) (lf 1130512368188047382) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8781695141208057757862) (lf 6493992579054663139336) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887652990688889487364) (lf 85765799510027) (lf 8191246169420499304480) (lf 9887652990688889487364)) (node (lf 129204227498147) (lf 900819986804178998) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 134702926430244) (lf 1695823) (lf 1695823)) (node (lf 15973810352) (lf 8191264170624869285896) (lf 15973810352) (lf 15973810352))) (node (node (lf 7748434236364146507923) (lf 1026920779927552054) (lf 7969786164642314584102) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 1117009263874195540) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401685) (lf 1130522265537675312) (lf 5973401685) (lf 5973401685)) (node (lf 2056413) (lf 7453250294686092181516) (lf 2056413) (lf 2056413))) (node (node (lf 981870491076804746) (lf 10469687324) (lf 882802289357127728) (lf 981870491076804746)) (node (lf 106115691389105) (lf 1103469879031496716) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376071201) (lf 1103512765085892696) (lf 6376071201) (lf 6376071201)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 972878684917268506) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 14227767354) (lf 999907975236288582) (lf 6778298403)) (node (lf 48933703852101) (lf 1130496975293464602) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608659657) (lf 747672310303211528) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647215) (lf 900814492534374444) (lf 8191102056431446442020) (lf 647215)) (node (lf 11068532859376786292748) (lf 954868679756480570) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 1103475378334548006) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 136348770959418) (lf 1044939578295517222) (lf 10256777031044682629126)) (node (lf 1396180759362191382) (lf 9150639022727563657306) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 51133398212635) (lf 138003608961118) (lf 51133398212635) (lf 51133398212635)) (node (lf 3252619) (lf 7453367388276404027404) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 8412616103305648078876) (lf 12752191568) (lf 103914386186381)) (node (lf 6644392003) (lf 134699570298892) (lf 6644392003) (lf 6644392003)) (node (lf 15369789635) (lf 630578719991365640) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 855768601662275606) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 6272631663363885400096) (lf 10000375941)) (node (lf 56628540137507) (lf 13422477384) (lf 8560289168072744091736) (lf 56628540137507)) (node (lf 128106595147913) (lf 1130534358689366042) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355938164705535475754) (lf 8191147077034557440008) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7600842271574581133446) (lf 13422362635) (lf 104465954013220) (lf 7600842271574581133446)) (node (lf 846773498580074636) (lf 8412616123096857378880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 1103500667102363686) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 1053958870366240852) (lf 1044926379995037734) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 1130493675550572552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 138004682752110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 7453160227091591118868) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 109962706092076) (lf 1071965575314260038) (lf 6375612447)) (node (lf 11953940565910847266820) (lf 1103478675661520916) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 107598678058756990325784612) (lf 828744803935240200) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 7453277321781414592534) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 882806692772347936) (lf 9740205138888510980100)) (node (lf 7046733833) (lf 16643981398) (lf 7046733833) (lf 7046733833)) (node (lf 14698537163) (lf 134700912476192) (lf 14698537163) (lf 14698537163)) (node (lf 7449960527) (lf 999903580008464392) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456905) (lf 15436177510) (lf 909817290051633188) (lf 11879456905)) (node (lf 16040452263) (lf 954873077937373256) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1103500667370799146) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 6125057699778824273932) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972878685320429704) (lf 1035953267949748324) (lf 7453367404769078444074) (lf 972878685320429704)) (node (lf 106115691372719) (lf 1130514566271811592) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087631) (lf 1103512763877933126) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079))) (node (node (lf 2214846493) (lf 7822284272944942678060) (lf 107764890861636) (lf 2214846493)) (node (lf 8412670170696942895236) (lf 1103469879702585366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 693629114774667272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 972859988790345750) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 855771900465643546) (lf 90117)) (node (lf 10625612834976808796176) (lf 9150449846254446313516) (lf 972886383914582086) (lf 10625612834976808796176)) (node (lf 47834058006599) (lf 1130494776001740822) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 6493974564656153624584) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 106507) (lf 3383707) (lf 999900283084193824) (lf 106507)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1103509462792863776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 7969876220142187741192) (lf 16040943847) (lf 16040943847))) (node (node (lf 1812111379) (lf 16644104312) (lf 1044925280483409956) (lf 1812111379)) (node (lf 4362477613) (lf 9150539933640156676168) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 1103512761998884906) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775325369) (lf 7453223273088327909388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 104465954111536) (lf 50031738724379)) (node (lf 105565935485086) (lf 1103503963624030216) (lf 105565935485086) (lf 105565935485086)) (node (lf 52232909938767) (lf 1130534361910591562) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 747678907372978196) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3375457) (lf 855777398023864346) (lf 1597573)) (node (lf 11476967587) (lf 105565330604086) (lf 7969885260326791331908) (lf 11476967587)) (node (lf 1646665) (lf 1130525562327777302) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 738665111048454152) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293049477) (lf 1026906486007955484) (lf 8560199065293870940192) (lf 95118293049477)) (node (lf 1053937981793255562) (lf 8412670160794827784246) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 1130512369127571492) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1044909887320621064) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 116557292929082) (lf 909828290939273254) (lf 10537312403)) (node (lf 3959840803) (lf 9150639019429028773972) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882121) (lf 16443228344) (lf 66526426882121) (lf 66526426882121)) (node (lf 137455329837244) (lf 7453277316283856453644) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 909823887121399856) (lf 15944730714125)) (node (lf 106115288670369) (lf 1130494775330652172) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585318752055656528) (lf 1130534363923857512) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3522857) (lf 8191246162823429537812) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 7453367395972985421850) (lf 4630585349)) (node (lf 94569074278532) (lf 15704342586) (lf 8560289158177139441734) (lf 94569074278532)) (node (lf 57729259970569) (lf 1103489671180615706) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 855777396815904776) (lf 15638241481) (lf 15638241481))) (node (node (lf 1433745) (lf 1053936880133685292) (lf 7453250307880231714852) (lf 1433745)) (node (lf 103915460059301) (lf 1117002666804314170) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 134702523793446) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 12282159251) (lf 1116998270033264704) (lf 891803991053746214) (lf 12282159251)) (node (lf 105015777091735) (lf 1103458883646619656) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 138001864179780) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 8191246158425383026700) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 9150539909450900865052) (lf 891820490707484740) (lf 103914386137229)) (node (lf 13624729795) (lf 1103509461450686476) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 5903624711100845686792) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 8191075027137100775446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 8191093047033168429088) (lf 13221798021)) (node (lf 1035927981061849222) (lf 136352864600136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874296258756) (lf 1103475377931894816) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1126030764498763978) (lf 909828288926007304) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 5435957261) (lf 704523) (lf 999900283352629284) (lf 5435957261)) (node (lf 3154468903) (lf 8043735284817523802176) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1130534359494672422) (lf 48933972254741) (lf 48933972254741)) (node (lf 974951) (lf 7305604284502109274124) (lf 974951) (lf 974951))) (node (node (lf 12416360585) (lf 119856096297046) (lf 7453277332776530870314) (lf 12416360585)) (node (lf 16711688377) (lf 1103478674856214536) (lf 16711688377) (lf 16711688377)) (node (lf 761941) (lf 1103500669115629636) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 7305604288900155785236) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 126455380754476) (lf 1071967774337515594) (lf 10805829783)) (node (lf 15369543875) (lf 138001461182484) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 675614716265152520) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 999900282413105174) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3490133) (lf 8191075029336124031002) (lf 548871)) (node (lf 10805813393) (lf 9150485875051465343020) (lf 972888582937837642) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 134702523662358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 7453205256490795139080) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155211) (lf 3506559) (lf 999903581619077152) (lf 1155211)) (node (lf 58827831894059) (lf 136354877866086) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832672909) (lf 1130494776941264932) (lf 14832672909) (lf 14832672909)) (node (lf 16040911023) (lf 7453376393276635529224) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 828755801064947750) (lf 12013707411)) (node (lf 106114751783085) (lf 8412697192288196706376) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 1103490772168654896) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521802424) (lf 828753600296828940) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87421711769747) (lf 8043555121041219354652) (lf 972878686393663536) (lf 87421711769747)) (node (lf 21475369008) (lf 1103512759717183496) (lf 21475369008) (lf 21475369008)) (node (lf 14967062686) (lf 134705744511056) (lf 14967062686) (lf 14967062686)) (node (lf 3391773) (lf 7453277320681902964756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3514795) (lf 7305703371390492999706) (lf 1597575)) (node (lf 12013854883) (lf 119858981978166) (lf 999906875724660804) (lf 12013854883)) (node (lf 40136939708425) (lf 1103469879971020826) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 6272640657369000624136) (lf 7047274569) (lf 7047274569))) (node (node (lf 6346382602072256233604) (lf 1116978478555529244) (lf 6494001601647080685604) (lf 6346382602072256233604)) (node (lf 59926672416811) (lf 1053942375477067830) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731143) (lf 1103500666968145956) (lf 7449731143) (lf 7449731143)) (node (lf 13651122103079349665842) (lf 8781623031379431981064) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295474325) (lf 9328836666) (lf 1044936279760633894) (lf 14295474325)) (node (lf 100067571941522) (lf 1117012562409111638) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901705) (lf 138001998348358) (lf 8120901705) (lf 8120901705)) (node (lf 25636487262) (lf 909828289194442764) (lf 25636487262) (lf 25636487262))) (node (node (lf 10478164982626875817996) (lf 8412535038512355262492) (lf 8781560002974881234992) (lf 10478164982626875817996)) (node (lf 869299194036617376) (lf 134702523580428) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 5903588682303826657288) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 8781559987581718446100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 909811792493494298) (lf 2483200005)) (node (lf 125355869642884) (lf 12885606464) (lf 1071967769371213898) (lf 125355869642884)) (node (lf 57730333745161) (lf 1130514567479771162) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 8191120055436793167880) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 12214951990) (lf 828759099465662500) (lf 1695883)) (node (lf 97318390243469) (lf 136347495612474) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1103490771497566246) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 7969660049559096819724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659209) (lf 1053952273028038728) (lf 909818389563260966) (lf 10134659209)) (node (lf 135802102669463) (lf 1103464381204840456) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 138002266832970) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8560199054298754662412) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939732) (lf 8412697168098940895260) (lf 999906881764573252) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 1103466581033435156) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264581) (lf 7453151213295266594824) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375425) (lf 7969732112650693017622) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3506553) (lf 7453232291282698944544) (lf 319495)) (node (lf 2617548809) (lf 126458065109076) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874296258696) (lf 138001058627616) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444022773874507946) (lf 1044936277747367944) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288604689) (lf 15301640199) (lf 104464611147812) (lf 3288604689)) (node (lf 11879702695) (lf 981890277923536960) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 138001461362730) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 8191048000041778364428) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563942537) (lf 128652189450326) (lf 972878685991010346) (lf 14563942537)) (node (lf 172627285393434) (lf 134702926200840) (lf 172627285393434) (lf 172627285393434)) (node (lf 1810651) (lf 134703462613062) (lf 1810651) (lf 1810651)) (node (lf 3178773) (lf 6272613642368306118676) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 7822239236948668891180) (lf 130854232637520) (lf 12819095707)) (node (lf 13490495621) (lf 134700107169812) (lf 13490495621) (lf 13490495621)) (node (lf 1099004218327990436) (lf 6125012661583527231496) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 999903580947988502) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 7453223280784909303834) (lf 286739)) (node (lf 864779649745649808) (lf 9150539918246993887276) (lf 118760007204944) (lf 864779649745649808)) (node (lf 113812943986883) (lf 1103489670912180246) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 8560009900915381501960) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 10470088732) (lf 7453376406470775062560) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 7379562420672666271798) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14765605004) (lf 1130500274499485732) (lf 14765605004) (lf 14765605004)) (node (lf 1949928) (lf 8560181037701221892104) (lf 1949928) (lf 1949928))) (node (node (lf 14161207443) (lf 100064618528822) (lf 7305703377987562766374) (lf 14161207443)) (node (lf 12953460909) (lf 9150620998433449492552) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 134701986218032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 828755799320117260) (lf 2056411) (lf 2056411))) (node (node (lf 711654513434574986) (lf 105563585773596) (lf 972881984928546864) (lf 711654513434574986)) (node (lf 106115691421881) (lf 1103464381473275916) (lf 106115691421881) (lf 106115691421881)) (node (lf 6376104025) (lf 1103503968992739416) (lf 6376104025) (lf 6376104025)) (node (lf 3244321) (lf 101165002522644) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3424613) (lf 891813891624452122) (lf 1335443)) (node (lf 8338730055520019054755) (lf 136351656640566) (lf 909835981749305414) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 1103473178505953306) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 7231871349203642138632) (lf 8121032777) (lf 8121032777))) (node (node (lf 647185) (lf 11543863340) (lf 7453232293481722200100) (lf 647185)) (node (lf 59926672416805) (lf 8634103147273783115830) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 1130531060825522212) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 125353654517818) (lf 104464745365542) (lf 1237015)) (node (lf 1396180759362289702) (lf 9150612001129799385178) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 16711885001) (lf 16845832272) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 999903580276899852) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 7822320292945868685340) (lf 107764891713604) (lf 121506840682651)) (node (lf 5033730115) (lf 1103489670241091596) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 7231754255613330292744) (lf 6913024035) (lf 6913024035)) (node (lf 3522861) (lf 1071938082557263892) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 8781559990880253329434) (lf 10000343173)) (node (lf 6912598055) (lf 128655746220096) (lf 1044953867785797712) (lf 6912598055)) (node (lf 110514274869385) (lf 1130525562596212762) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 7453277314084833198088) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 12885426187) (lf 792723699739787300) (lf 1433759)) (node (lf 792728653582860428) (lf 7822320312737077985344) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 1130514568285077542) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 855766401967898636) (lf 2040053) (lf 2040053))) (node (node (lf 12416458903) (lf 116557561380948) (lf 8781559997477323096102) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 1103469878763061256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 138003609010270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 8191327223218675843084) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 100067101294636) (lf 972886383511928902) (lf 1302559)) (node (lf 55531042054213) (lf 1130493676355878932) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 5682272789415183171592) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 747680006884605974) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3375485) (lf 7305703374689027883040) (lf 1368199)) (node (lf 7046750217) (lf 15301640278) (lf 7046750217) (lf 7046750217)) (node (lf 12175328513094792527882) (lf 1103490771094913056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 909831587460890632) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 15435874311) (lf 891802891542118436) (lf 10805715085)) (node (lf 12819226795) (lf 9150566950839874437184) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130514568553513002) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 7305631306099873546252) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490509791368) (lf 1053962168901124186) (lf 972881984525893674) (lf 972865490509791368)) (node (lf 12953559197) (lf 1103490769484300296) (lf 12953559197) (lf 12953559197)) (node (lf 1810589) (lf 1103503967784779846) (lf 1810589) (lf 1810589)) (node (lf 3162391) (lf 7453205263087864905748) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 900814488306401324) (lf 1071978769453793374) (lf 14966841503)) (node (lf 15369674949) (lf 1130531059751780372) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 7231817306008113594376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 8191246163922941165590) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 7305658335394219212826) (lf 1106053)) (node (lf 2886000675) (lf 9150566939844758159404) (lf 1044953873557291096) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1130514567211335702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 828752500516749320) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652997286160605194) (lf 85771235573788) (lf 8560181050895361425440) (lf 9887652997286160605194)) (node (lf 783720904639398026) (lf 8043681236124437119030) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 138001461313572) (lf 5436465227) (lf 5436465227)) (node (lf 1900720) (lf 8560199052099731406856) (lf 1900720) (lf 1900720))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 8560081975002093977638) (lf 1220629)) (node (lf 1466419) (lf 8412697198885266473044) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 1103503966308384816) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056381) (lf 7969759128750899150860) (lf 2056381) (lf 2056381))) (node (node (lf 981871590588432522) (lf 119857237147676) (lf 7453376415266868084784) (lf 981871590588432522)) (node (lf 106115691389089) (lf 1130491476795719692) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376005665) (lf 1130534362850115672) (lf 6376005665) (lf 6376005665)) (node (lf 3309863) (lf 882786896194338836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3359079) (lf 999900282681540634) (lf 1089541)) (node (lf 3020201989) (lf 704570) (lf 1044943972181082182) (lf 3020201989)) (node (lf 57729796874309) (lf 1130500273828397082) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 7969741112153366380552) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 94563771711499) (lf 8560036937906308562980) (lf 81605370723245044590002182)) (node (lf 11068532859376786243596) (lf 109956934729786) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071978770998051014) (lf 1130496976098770982) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 10256777044238822162438) (lf 900825487650652224) (lf 7305793449980110340134) (lf 10256777044238822162438)) (node (lf 105015777091763) (lf 9150621013826612281444) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 134705745166440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 882782498147827724) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 8633977032190565351452) (lf 118760007991384) (lf 121506572230797)) (node (lf 13356277955) (lf 137998105182220) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 7969624018563054534664) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7453178242589612261398) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 7305649331493499338784) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 119860189937736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 1103472079396962336) (lf 128107668906181) (lf 128107668906181)) (node (lf 13355938164705535279146) (lf 8560081958509419560968) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187857) (lf 13422911560) (lf 891813892295540772) (lf 1187857)) (node (lf 1433647) (lf 8486403099391829803072) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1103503965637296166) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 6272586616372495335436) (lf 991351) (lf 991351))) (node (node (lf 14564139159) (lf 1117009264881107028) (lf 8191327237512327004198) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 1103473177297993736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1103490773510832196) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 675621313334919188) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 116559775957036) (lf 111063023091786) (lf 2080595991)) (node (lf 13490495683) (lf 1130500273425743892) (lf 13490495683) (lf 13490495683)) (node (lf 107598678076771388835266596) (lf 855766401699463176) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 891813891356016662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004101) (lf 3473789) (lf 891813892027105312) (lf 13490004101)) (node (lf 7046832137) (lf 125358956118106) (lf 7046832137) (lf 7046832137)) (node (lf 15772278987) (lf 137999447359520) (lf 15772278987) (lf 15772278987)) (node (lf 7449960495) (lf 1044939576282251272) (lf 7449960495) (lf 7449960495))) (node (node (lf 11879587985) (lf 15704342535) (lf 8560199067492894195748) (lf 11879587985)) (node (lf 16040583343) (lf 8043735289215570313288) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1130522265135022122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264583272) (lf 6272631652368769122316) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 972878685320413320) (lf 1053967666459263076) (lf 909820588586516522) (lf 972878685320413320)) (node (lf 106115691372703) (lf 134699301863432) (lf 106115691372703) (lf 106115691372703)) (node (lf 778331) (lf 1130534361642156102) (lf 778331) (lf 778331)) (node (lf 3293463) (lf 738671708118220820) (lf 3293463) (lf 3293463))) (node (node (lf 4362346527) (lf 864785692227010604) (lf 972885284402954308) (lf 4362346527)) (node (lf 1630279) (lf 1130491477466808342) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 7969687068957837836296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 1044917583902015510) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 7305631313796454940698) (lf 155653)) (node (lf 10805829789) (lf 7822320301741961707564) (lf 999907981678854214) (lf 10805829789)) (node (lf 56630687899719) (lf 1103475377260806166) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 828750301493461000) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 221195) (lf 3408255) (lf 909831589071503392) (lf 221195)) (node (lf 58827026571307) (lf 128658162139236) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832722117) (lf 1130531060557086752) (lf 14832722117) (lf 14832722117)) (node (lf 16040943823) (lf 8191237149027105013768) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 16643981323) (lf 8191327236412815376420) (lf 1812127763)) (node (lf 3288702993) (lf 981894675970048072) (lf 3288702993) (lf 3288702993)) (node (lf 52232775720983) (lf 1130534359763107882) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904835801273) (lf 738667310071709708) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738707987) (lf 94568469331996) (lf 891813893100847152) (lf 50031738707987)) (node (lf 864796144030826654) (lf 1130525561388253192) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087639) (lf 134704670638160) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 7453250299084138692628) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3408225) (lf 7453250302382673575962) (lf 1138823)) (node (lf 12013838499) (lf 109963377180726) (lf 8191246189211708604484) (lf 12013838499)) (node (lf 44535120453701) (lf 1103509462121775126) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498697) (lf 7969732104954111623176) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10537246853) (lf 1026906486276390940) (lf 972865486348484640) (lf 10537246853)) (node (lf 1417261) (lf 8486457137089800208438) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1103492970386636836) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1071931485487497224) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 116557561364538) (lf 101166210482214) (lf 14295408787)) (node (lf 3959840787) (lf 1026940568519524438) (lf 3959840787) (lf 3959840787)) (node (lf 5973385289) (lf 16845881528) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652382) (lf 7969786150348663422988) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888187405) (lf 7379517370382741323804) (lf 7969903263730184568880) (lf 18143888187405)) (node (lf 869299194305118384) (lf 1103475376589717516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585318752055656480) (lf 5460866824533992112136) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3162411) (lf 8560181044298291658772) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 7453376403172240179226) (lf 1409392645)) (node (lf 125355869642914) (lf 16643981370) (lf 972888576092667978) (lf 125355869642914)) (node (lf 57730333810761) (lf 1130511268944838682) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899593) (lf 7453250292487068925960) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 1116987274648551468) (lf 7969759141945038684196) (lf 1695889)) (node (lf 95119232770189) (lf 1026937269984591930) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 138001058676774) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795))) (node (node (lf 12282224791) (lf 954873081225707592) (lf 7969885243834116915238) (lf 12282224791)) (node (lf 135802505339063) (lf 1130480481410842632) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765561280206010400794) (lf 138001998397510) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3547567) (lf 909804095912099852) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 981870486714236956) (lf 909834889216999492) (lf 121506572181645)) (node (lf 14161600707) (lf 1130531059214909452) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 828743704423596040) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 7305649325995941199894) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3424633) (lf 8560027928508030550048) (lf 1105927)) (node (lf 1035927981531652230) (lf 14227783764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 1130496975696117792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1126030764498763946) (lf 101164197216264) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 2214731785) (lf 14630838362) (lf 1044936279626416164) (lf 2214731785)) (node (lf 7449468971) (lf 8412670166292385923136) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 1130500274902138922) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974935) (lf 7453178237092054122508) (lf 974935) (lf 974935))) (node (node (lf 14563844233) (lf 125353654517846) (lf 7969786166841337839658) (lf 14563844233)) (node (lf 136352328261814) (lf 1130500272620437512) (lf 136352328261814) (lf 136352328261814)) (node (lf 761885) (lf 1130525565414785092) (lf 761885) (lf 761885)) (node (lf 3260687) (lf 7453178241490100633620) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 128654404042796) (lf 118759604551760) (lf 12819112095)) (node (lf 125908377182403) (lf 1103489670777962516) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 7969669054559328321544) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 891817189890899990) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 6272631660065350516762) (lf 155659)) (node (lf 12953329821) (lf 954857684774584364) (lf 999910180702109770) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 138001058545686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 720650712538939400) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1269899) (lf 3539327) (lf 7305793446681575456800) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 136355146301546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14765605060) (lf 1103475378200330276) (lf 14765605060) (lf 14765605060)) (node (lf 131407411994831) (lf 891787498379329544) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 900819990360948790) (lf 855777398829170726) (lf 14161191059)) (node (lf 11879702701) (lf 9150566955237920948296) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1130512369932877872) (lf 52232641372183) (lf 52232641372183)) (node (lf 9187586568371679461560) (lf 855775198061051916) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120407194837147) (lf 8412490002516081475612) (lf 1044936280431722544) (lf 120407194837147)) (node (lf 21475368992) (lf 1130534357481406472) (lf 21475368992) (lf 21475368992)) (node (lf 122610177917086) (lf 138004279394384) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473693) (lf 792714903646765076) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3539297) (lf 7453277323980437848090) (lf 1204363)) (node (lf 15235080355) (lf 125356540198966) (lf 1044942872669454404) (lf 15235080355)) (node (lf 48933703852103) (lf 1130491477735243802) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 6494001586253917896712) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 139275) (lf 1116978478823964700) (lf 828753601907441700) (lf 139275)) (node (lf 24741897609229) (lf 1116992771199778870) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1103503965503078436) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8560289124092278980616) (lf 2023669) (lf 2023669))) (node (node (lf 14295408773) (lf 119852807700491) (lf 1071957877524906022) (lf 14295408773)) (node (lf 1499191) (lf 1035953265466703958) (lf 1499191) (lf 1499191)) (node (lf 136903762026697) (lf 134703731900490) (lf 136903762026697) (lf 136903762026697)) (node (lf 210014640652382) (lf 101164465651724) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88521223397525) (lf 900805692213379100) (lf 972874282441506864) (lf 88521223397525)) (node (lf 869298094524989600) (lf 138001058463756) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6913040483) (lf 6272523563778688778248) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 972858889278717972) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 7969903251635556663322) (lf 4630683653)) (node (lf 1368103) (lf 119859653066816) (lf 8191327257303536304202) (lf 1368103)) (node (lf 99135754527523827993837576) (lf 137999044706330) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030211084331) (lf 828759097586614280) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302663) (lf 1105978) (lf 855780697229885476) (lf 1302663)) (node (lf 103915728511117) (lf 1035947767908483130) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1130512369261789222) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 8191020978444014092300) (lf 991349) (lf 991349))) (node (node (lf 12416376981) (lf 1117002667811340360) (lf 7969903258232626429990) (lf 12416376981)) (node (lf 105015642742935) (lf 1130485978969063432) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 16443228240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 8781559983183671934988) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939724) (lf 8634058096983858167836) (lf 1071964475802632260) (lf 8117414157133615939724)) (node (lf 8338874188302428700867) (lf 1130488178797658132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162520133) (lf 666607517010395144) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408193) (lf 828753600967917590) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3539321) (lf 747685504442744864) (lf 581639)) (node (lf 7046750245) (lf 128657088397396) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874296242312) (lf 134702926397472) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742821) (lf 1071957875511640072) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436088337) (lf 15301927012) (lf 972881984123240484) (lf 5436088337)) (node (lf 12819243183) (lf 1026926274868330560) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 1130511270018580522) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 6272613637970259607564) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139169) (lf 136348502523990) (lf 999900283755282474) (lf 14564139169)) (node (lf 172627285327898) (lf 138001461084168) (lf 172627285327898) (lf 172627285327898)) (node (lf 14832853149) (lf 138001997496390) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 828750302298767380) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 8412535047308448284716) (lf 999917876880851032) (lf 14966579355)) (node (lf 125908377215173) (lf 1103500665894404116) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099005867796758692) (lf 6272586614173472079880) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490121) (lf 7305793441184017317910) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 8560027925209495666714) (lf 548883)) (node (lf 1335331) (lf 981879282807259180) (lf 122058542137424) (lf 1335331)) (node (lf 127007083520195) (lf 1130511268676403222) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 6125057697579801018376) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 891800692518862880) (lf 80999653353768227677749252)) (node (lf 96218878664867) (lf 8043645207327418089526) (lf 96218878664867) (lf 96218878664867)) (node (lf 120959836651660) (lf 134702523777060) (lf 120959836651660) (lf 120959836651660)) (node (lf 15973810352) (lf 909801896888844296) (lf 15973810352) (lf 15973810352))) (node (node (lf 12013756563) (lf 100064886964278) (lf 7453277330577507614758) (lf 12013756563)) (node (lf 11879686289) (lf 1026937269984608340) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 138000521101360) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 893021) (lf 855777397084340236) (lf 893021) (lf 893021))) (node (node (lf 8043492070650799079562) (lf 109961632350236) (lf 7305793455477668479024) (lf 8043492070650799079562)) (node (lf 106115691421873) (lf 1103466580496564236) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376103969) (lf 1103509466550960216) (lf 6376103969) (lf 6376103969)) (node (lf 3277089) (lf 909831588266197012) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3457381) (lf 909828290133966874) (lf 1597587)) (node (lf 1351717) (lf 12885426234) (lf 8191264204709729747014) (lf 1351717)) (node (lf 48933166964745) (lf 1130494776270176282) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257893) (lf 7305658325498614562824) (lf 15638257893) (lf 15638257893))) (node (node (lf 253963) (lf 94561892663307) (lf 747687703466000420) (lf 253963)) (node (lf 59926403915789) (lf 9150620988537844842550) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1103512761596231716) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 5903624713299868942348) (lf 2007219) (lf 2007219))) (node (node (lf 47832447049751) (lf 126453166161978) (lf 972881984257458214) (lf 47832447049751)) (node (lf 1396180759362289686) (lf 8634112174264247173210) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136354006204616) (lf 134704671424600) (lf 136354006204616) (lf 136354006204616)) (node (lf 3219847) (lf 1044939576550686732) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 900805693153017884) (lf 108864403341382) (lf 86322065875085)) (node (lf 5033746499) (lf 1103490769752735756) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 8560289130689348747284) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 8191327230915257237530) (lf 11074084997)) (node (lf 6912663591) (lf 136352327729216) (lf 1071975465952673872) (lf 6912663591)) (node (lf 128107668906183) (lf 1103509462390210586) (lf 128107668906183) (lf 128107668906183)) (node (lf 58830516477995) (lf 792708306576998408) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 12886040640) (lf 7969786163542802956324) (lf 1695903)) (node (lf 846773498580123788) (lf 900825484362317888) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698586323) (lf 134701315129382) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 7453160222693544607756) (lf 2007269) (lf 2007269))) (node (node (lf 14563942551) (lf 1026937272601968724) (lf 972868784883367974) (lf 14563942551)) (node (lf 9076653869361651925142) (lf 1130491476527284232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 134705745215592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 8781623033578455236620) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 11543199788) (lf 999907981276201030) (lf 2214846491)) (node (lf 11953868501719538221060) (lf 1103473178103300116) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 107598678076773038304280644) (lf 5903633718300100444168) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 8191102048734865047574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3391869) (lf 7453277327278972731424) (lf 1630343)) (node (lf 3288637449) (lf 15435874390) (lf 3288637449) (lf 3288637449)) (node (lf 12175328519692063694858) (lf 1130512368859136032) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449960551) (lf 104462732099592) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456909) (lf 15436144742) (lf 7969885242734605287460) (lf 11879456909)) (node (lf 16040452267) (lf 8634112159970596012096) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 134701583564842) (lf 121510330671253) (lf 121510330671253)) (node (lf 136356019617974) (lf 7453205258689818394636) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 972878685320429716) (lf 1117012563415990362) (lf 999903582290165802) (lf 972878685320429716)) (node (lf 12684992669) (lf 1130512367248523272) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1130525565549002822) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 720657309608706068) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104918) (lf 954857684640153644) (lf 891820491110137924) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 1130534358286712852) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 7305604282303086018568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260747) (lf 909809593470238742) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 7453232287984164061210) (lf 1138821)) (node (lf 3422904355) (lf 9150611975841031946284) (lf 1044957172092174430) (lf 3422904355)) (node (lf 1035937878814244998) (lf 134700241387542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 855774098280972296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652997285959254020) (lf 85770967367708) (lf 909815091028377632) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 8412616117599299239990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 1103489671851704356) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 8781559980984648679432) (lf 958563) (lf 958563))) (node (node (lf 1243008891726479364) (lf 1035927979182309430) (lf 104465954029606) (lf 1243008891726479364)) (node (lf 3959873587) (lf 8486529211176512684116) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1130525564072607792) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007261) (lf 8191120057635816423436) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 125354795368476) (lf 891809488611885104) (lf 1286173)) (node (lf 106115691323553) (lf 1103472078054785036) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241853473) (lf 1103509466953613406) (lf 6241853473) (lf 6241853473)) (node (lf 3326247) (lf 7453376399873705295892) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3424615) (lf 909831588668850202) (lf 872488965)) (node (lf 6778363941) (lf 14630469690) (lf 8191327255104513048646) (lf 6778363941)) (node (lf 44535120437257) (lf 134702523695130) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8191102041038283653128) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187979) (lf 981879282806915079) (lf 6494019616045590200356) (lf 1187979)) (node (lf 97318390292645) (lf 981894675969933370) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 1103478676869480486) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044239291965446) (lf 105562176667712) (lf 7453367402570055188518) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 137998776573974) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 138004280049768) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 7453376395475658784780) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 9150485866255372320796) (lf 122058542874718) (lf 88521223348365)) (node (lf 13624713411) (lf 1103500665357533196) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 8190984947447971807240) (lf 15772475619) (lf 15772475619)) (node (lf 3473719) (lf 6125039690877872898070) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3539315) (lf 7453223284083444187168) (lf 13221601413)) (node (lf 127005875298467) (lf 125357748158536) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 1130493677161185312) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355929156955920744490) (lf 104465953783816) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1140957193) (lf 14228185172) (lf 909828290805055524) (lf 1140957193)) (node (lf 3288719403) (lf 8633977051981774651456) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1130525563401519142) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 6493947545257412608012) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747849) (lf 1117009265149542484) (lf 8560289140584953397286) (lf 10805747849)) (node (lf 12953526455) (lf 1130494775062216712) (lf 12953526455) (lf 12953526455)) (node (lf 761947) (lf 1130512371275055172) (lf 761947) (lf 761947)) (node (lf 3326221) (lf 6272586620770541846548) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 11543429164) (lf 972888582535184458) (lf 6375596059)) (node (lf 117111478853827) (lf 134702523645972) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304034852) (lf 7231799291609604079624) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342661) (lf 909828289865531414) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490069641) (lf 3506557) (lf 909828290536620064) (lf 13490069641)) (node (lf 1333122667527847972) (lf 126458467762266) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14698504387) (lf 1103500666699710496) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 1071961174046523400) (lf 7449927759) (lf 7449927759))) (node (node (lf 792721505079361672) (lf 15704580202) (lf 8781559996377811468324) (lf 792721505079361672)) (node (lf 1450033) (lf 8412670170690432434248) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1130525563669954602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583256) (lf 828752500785184780) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 1117018061242564708) (lf 7969903260431649685546) (lf 1269787)) (node (lf 864796144030826654) (lf 137997836746760) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 778327) (lf 134703731048522) (lf 778327) (lf 778327)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732817) (lf 8043645201829859950636) (lf 999906882167226436) (lf 35736342732817)) (node (lf 43435608825923) (lf 1103472078725873686) (lf 43435608825923) (lf 43435608825923)) (node (lf 108203214755541699262988326) (lf 8191047997842755108872) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211601) (lf 8560289131788860375062) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 7453205266386399789082) (lf 286725)) (node (lf 106113677910173) (lf 900814489246040108) (lf 1044943977952641094) (lf 106113677910173)) (node (lf 47834057990211) (lf 1130496975025029142) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777095) (lf 7231844327605877866504) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 352267) (lf 3441023) (lf 104464342712352) (lf 352267)) (node (lf 32438613270563) (lf 136354743648356) (lf 32438613270563) (lf 32438613270563)) (node (lf 13624713357) (lf 1130534359092019232) (lf 13624713357) (lf 13624713357)) (node (lf 16040943791) (lf 8560172030501967134728) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 16644137080) (lf 8560289139485441769508) (lf 10134659219)) (node (lf 4362477585) (lf 1026930672914841672) (lf 4362477585) (lf 4362477585)) (node (lf 48934106488855) (lf 138001058758704) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521933528) (lf 7969732107153134878732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85231410240267290920763402) (lf 7379472334386467536924) (lf 909828291610361904) (lf 85231410240267290920763402)) (node (lf 105015575691422) (lf 1103509461182251016) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967062734) (lf 134705073340496) (lf 14967062734) (lf 14967062734)) (node (lf 3293467) (lf 8191120062033862934548) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3440993) (lf 765696604417376282) (lf 1204359)) (node (lf 15235063971) (lf 116560447045686) (lf 8560181070686570725444) (lf 15235063971)) (node (lf 48933166964805) (lf 1130531059885998102) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274597) (lf 8191093033839028895752) (lf 7047274597) (lf 7047274597))) (node (node (lf 11610988677) (lf 1053928083772227612) (lf 1044923081460154400) (lf 11610988677)) (node (lf 26941055131685) (lf 981884780365398070) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1130514568150859812) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 9060401210) (lf 972878685722574886) (lf 117108525670547)) (node (lf 12282388643) (lf 1035947767908483158) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 134703329247300) (lf 8120901717) (lf 8120901717)) (node (lf 25636552814) (lf 104465953816588) (lf 25636552814) (lf 25636552814))) (node (node (lf 51129505521685) (lf 7822239228152575868956) (lf 8191264192615101841456) (lf 51129505521685)) (node (lf 869299194305118368) (lf 1130496974353940492) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585318751787155488) (lf 5534653800828964536328) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3195179) (lf 909808493958610964) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 891797393983979546) (lf 2483134469)) (node (lf 1026915284114751620) (lf 109964048269376) (lf 999910174259544138) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 1103490770692259866) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016073) (lf 765686708812726280) (lf 16712016073) (lf 16712016073))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 8560054952304818077732) (lf 1302667)) (node (lf 103915460059277) (lf 1117009263874179130) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 138001461329958) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 109960223178824) (lf 8191246172719034187814) (lf 819742003734659206)) (node (lf 101717107859607) (lf 1103463281693196296) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 111063426048074) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 7969903243938975268876) (lf 3383707) (lf 3383707))) (node (node (lf 6936696433977169445004) (lf 1035913683047989276) (lf 107764488208452) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 1103512759985618956) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7453223278585886048278) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3449251) (lf 828753601639006240) (lf 73735)) (node (lf 8486322024707295297670) (lf 119860995244116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 1130500274231050272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1126030764498567338) (lf 972878683709308936) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3288473609) (lf 14630469643) (lf 891817190830424100) (lf 3288473609)) (node (lf 7449468967) (lf 8634031095177303195712) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 134702523826218) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974903) (lf 693631313797922828) (lf 974903) (lf 974903))) (node (node (lf 14564139157) (lf 126452897726550) (lf 104465954062378) (lf 14564139157)) (node (lf 32439015923739) (lf 134702523547656) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 1103509465208782916) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 693635711844433940) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 136350985551916) (lf 122058139484240) (lf 14966595743)) (node (lf 14295834821) (lf 1103490770289606676) (lf 14295834821) (lf 14295834821)) (node (lf 1099005867797004484) (lf 8191029983444245594120) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293511) (lf 909831588400414742) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 6493992588950267789338) (lf 286731)) (node (lf 106113677893777) (lf 8043735273822407524396) (lf 1044946176975896650) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 134702926315542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 7969714090555602108424) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1400971) (lf 105562176487435) (lf 7453367399271520305184) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 900819985864540214) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120959836651660) (lf 1130496975964553252) (lf 120959836651660) (lf 120959836651660)) (node (lf 1076488969238724782) (lf 7969885227341442498568) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 7453250308979743342630) (lf 10403111059)) (node (lf 12953460911) (lf 8486529204579442917448) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 1103492971191943216) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121530463204868280) (lf 7453232280287582666764) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 120407060603027) (lf 100066027552796) (lf 909831590145245232) (lf 120407060603027)) (node (lf 175926222913568) (lf 1103463281961631756) (lf 175926222913568) (lf 175926222913568)) (node (lf 14966964382) (lf 134706147213392) (lf 14966964382) (lf 14966964382)) (node (lf 3178785) (lf 891813891221798932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3375461) (lf 104465953931290) (lf 1335435)) (node (lf 12013887651) (lf 126456051843126) (lf 8191327254005001420868) (lf 12013887651)) (node (lf 57729796874311) (lf 1103472078994309146) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032805) (lf 828753600028393480) (lf 8121032805) (lf 8121032805))) (node (node (lf 253969) (lf 11543830572) (lf 7231871364596804927524) (lf 253969)) (node (lf 59926403964941) (lf 8412697182392592056374) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 1130525563267301412) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 8781650052977196253192) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 119856096297018) (lf 891817190964641830) (lf 117108525670533)) (node (lf 30239992635415) (lf 1117018059967332438) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 138002266783818) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 891817189219811340) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 981870486714007580) (lf 1044931877553176624) (lf 88521223397517)) (node (lf 1597507) (lf 134702926233612) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 828739306377019400) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 999880487445594132) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 8191264180520473935898) (lf 4630814725)) (node (lf 3691307043) (lf 125357211287616) (lf 8781623067663315697738) (lf 3691307043)) (node (lf 119310502125765) (lf 1103500666297057306) (lf 119310502125765) (lf 119310502125765)) (node (lf 59930564976683) (lf 7231916385199915925512) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433735) (lf 475147) (lf 7305703376888051138596) (lf 1433735)) (node (lf 103915460010125) (lf 1053962166686400570) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151123) (lf 909818392046288934) (lf 5839151123) (lf 5839151123)) (node (lf 958565) (lf 8559955859918876213260) (lf 958565) (lf 958565))) (node (node (lf 14563860629) (lf 116557292945492) (lf 8191264187117543702566) (lf 14563860629)) (node (lf 135802505322663) (lf 1103466580228128776) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 16845881424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 972854491232206860) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 9150566931048665137180) (lf 909835988728627270) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1130491477332590612) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 7969660047360073564168) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440961) (lf 855775198732140566) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 3187075) (lf 8560036935707285307424) (lf 1122439)) (node (lf 3288653833) (lf 136353669906516) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 138001461280800) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 882809989696618504) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436219409) (lf 15301640203) (lf 999903581887512612) (lf 5436219409)) (node (lf 16040468655) (lf 1035933474257289280) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1103490771766001706) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 828750301761896460) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139145) (lf 136348770959446) (lf 1044936280029069354) (lf 14564139145)) (node (lf 1414162721943142426) (lf 1103489669972656136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810645) (lf 972886379015635014) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 855771900062990356) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 8633895976193365557292) (lf 1044953873154637912) (lf 12819095703)) (node (lf 117111478853765) (lf 1130525562193559572) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 828747002958528520) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 882787995705966614) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 828753601236353050) (lf 548899)) (node (lf 2617548835) (lf 1035922479141011500) (lf 127556100358224) (lf 2617548835)) (node (lf 127007486189767) (lf 1103490770423824406) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394278) (lf 6272631650169745866760) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887580933094851559428) (lf 10470121500) (lf 7969885240535582031904) (lf 9887580933094851559428)) (node (lf 129204361732267) (lf 8412580088802280210486) (lf 129204361732267) (lf 129204361732267)) (node (lf 14765555852) (lf 138001058660388) (lf 14765555852) (lf 14765555852)) (node (lf 1949872) (lf 7969903241739952013320) (lf 1949872) (lf 1949872))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 792724799251415078) (lf 14161240211)) (node (lf 12953460881) (lf 1035944469373567060) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 1103500667773452336) (lf 1777753) (lf 1777753)) (node (lf 208914994790492) (lf 7305676342096147333132) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 981871590655615114) (lf 116558702215196) (lf 7453367408067613327408) (lf 981871590655615114)) (node (lf 106115691421857) (lf 1130488178260787212) (lf 106115691421857) (lf 106115691421857)) (node (lf 6376071249) (lf 1130531064315183192) (lf 6376071249) (lf 6376071249)) (node (lf 3227943) (lf 972881983049498644) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3506533) (lf 101165405175834) (lf 1597603)) (node (lf 3020202019) (lf 13422362682) (lf 972886377069412422) (lf 3020202019)) (node (lf 57729259986953) (lf 765696606900404250) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 7453232278088559411208) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 94567328596012) (lf 7969741127546529169444) (lf 647199)) (node (lf 11068532859376786292772) (lf 900825483422728250) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 1130534359360454692) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 10256632915856606773254) (lf 128652189450298) (lf 999903582021730342) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 9150621008329054142554) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 134705074077790) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1071961174314958860) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 8043681221830785957916) (lf 111063426596938) (lf 121506572230805)) (node (lf 5570650179) (lf 1130514566540247052) (lf 5570650179) (lf 5570650179)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 828747003898052630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 6125057710773940551712) (lf 13221568645)) (node (lf 30239724199971) (lf 116561655005256) (lf 1044957166320730192) (lf 30239724199971)) (node (lf 119310502125705) (lf 1130531060154433562) (lf 119310502125705) (lf 119310502125705)) (node (lf 13355938164705535475786) (lf 7969786148149640167432) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695919) (lf 13422878792) (lf 8560081973902582349860) (lf 1695919)) (node (lf 846771849111306380) (lf 8043681241621995257920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916739) (lf 137999850012710) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 5903651734897633214476) (lf 2007253) (lf 2007253))) (node (node (lf 12416376969) (lf 1035944471588290644) (lf 999890383050244134) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 1103472077786349576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 138004280098920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 7305586274501646270484) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 105564659515436) (lf 1044943977549987910) (lf 2214846487)) (node (lf 11953940559313576148996) (lf 1103475377126588436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280612) (lf 6272568599774962565128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 7453250300183650320406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3416479) (lf 104465953980448) (lf 1122313)) (node (lf 7046832165) (lf 15704342614) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385788735498) (lf 1130514567882424352) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 972881982244192264) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715081) (lf 15435874315) (lf 8191246171619522560036) (lf 10805715081)) (node (lf 12819226791) (lf 9150639008433912496192) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 138000118448170) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 7969714092754625363980) (lf 2039929) (lf 2039929))) (node (node (lf 972878684649324680) (lf 1117012563684425818) (lf 1071961176328224810) (lf 972878684649324680)) (node (lf 105565801250972) (lf 1103492968507588616) (lf 105565801250972) (lf 105565801250972)) (node (lf 6376087639) (lf 1103509465343000646) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 7969714097152671875092) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 981879282807029804) (lf 909834889619652676) (lf 1318945)) (node (lf 15369543813) (lf 1130488178931875862) (lf 15369543813) (lf 15369543813)) (node (lf 61029808136231) (lf 7453178234893030866952) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 7969903249436533407766) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 6494019610548032061466) (lf 1204357)) (node (lf 6644129827) (lf 9150620983040286703660) (lf 1071978769856446558) (lf 6644129827)) (node (lf 1035941177416278150) (lf 137998776270870) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 7305649318299359805448) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10537279629) (lf 85767678558219) (lf 7969903254934091546656) (lf 10537279629)) (node (lf 1053937981860438154) (lf 8486403093894271664182) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6376005711) (lf 1130511269615927332) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 972852292208951304) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 1053942377691824182) (lf 882806693175001126) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 8634103163766457532500) (lf 3691405347) (lf 3691405347)) (node (lf 5973401673) (lf 1130531061630828592) (lf 5973401673) (lf 5973401673)) (node (lf 2007229) (lf 828759097855049740) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 126454307012636) (lf 7969885249331675054128) (lf 18143888236565)) (node (lf 106115557171377) (lf 1130493675819008012) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241787937) (lf 1130531064717836382) (lf 6241787937) (lf 6241787937)) (node (lf 3424553) (lf 891794095449096212) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 999903581216423962) (lf 1409359877)) (node (lf 125905692565667) (lf 15301640250) (lf 8560262136579375169606) (lf 125905692565667)) (node (lf 57730333745221) (lf 138001058578458) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 8560036922513145774088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 981879286095626284) (lf 828755800930730020) (lf 1187975)) (node (lf 103915728511147) (lf 1026930672914726970) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416017) (lf 1130500274633703462) (lf 5436416017) (lf 5436416017)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 1035933476740448320) (lf 882796791798988838) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 137999716098084) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625001034) (lf 134706147819630) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3318163) (lf 891789697402585100) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 954848888681562140) (lf 127556101013608) (lf 103914654638221)) (node (lf 14161584323) (lf 1103503963892465676) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 5534689829625983565832) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 7305631311597431685142) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 738678305187987488) (lf 11074183301)) (node (lf 819750800901554310) (lf 126457259802696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595131529) (lf 1103473178908606496) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411765419) (lf 882806691161735176) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 14227767307) (lf 101166076264484) (lf 2214731789)) (node (lf 3288719399) (lf 9150485886046581620800) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 1130531060959739942) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 828747003226963980) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458901) (lf 119855827861590) (lf 828759099868315690) (lf 12416458901)) (node (lf 136902151184567) (lf 1103475376321282056) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 134703328395332) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 828747003763834900) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 119858310889516) (lf 999910180299456586) (lf 6375596055)) (node (lf 125907571876035) (lf 138001058529300) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425541) (lf 7305586267904576503816) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 101165136740374) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 3539325) (lf 101165807829024) (lf 900799099506311300)) (node (lf 1333122667527847944) (lf 128657491050586) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 15772246211) (lf 1103503965234642976) (lf 15772246211) (lf 15772246211)) (node (lf 7449927727) (lf 7305793433487435923464) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 15704342539) (lf 972867685371740196) (lf 1204243)) (node (lf 35737416622125) (lf 8486457146985404858440) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 1103509463463952426) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693419988130267224) (lf 855774098549407756) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 32437539397651) (lf 1053968765970890854) (lf 8560199070791429079082) (lf 32437539397651)) (node (lf 105565935550638) (lf 1103500665089097736) (lf 105565935550638) (lf 105565935550638)) (node (lf 778319) (lf 138002265931850) (lf 778319) (lf 778319)) (node (lf 3162395) (lf 7305658332095684329492) (lf 3162395) (lf 3162395))) (node (node (lf 2214830097) (lf 8486367059599694495788) (lf 909835989131280454) (lf 2214830097)) (node (lf 47833655337027) (lf 1130493676490096662) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777123) (lf 6051252706886319079432) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 6272613645666841002010) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p39027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc9bc5377816a1c6c38880bd0182030c1c1831126ee0b549bdc2d926f3088c1515377814202d29bac86f0fbd4dce0c480bb0f024dc64388760801706243c087850e6a1cf43b087f50176002c238536f83ca0bb49b6c39d070502d605a8d408e7304140348738a6d70e0c06c93698712126410180bb26821e3a9b3c71326cb02340cb5361870e0bb41d64d7b8d861adc038807306ae4cd205acd7b26ba02d4690839907064d7e0608318a6bb07941cd8382816b4d4c68280b5054e32dc1548bc900b6022c6bd8c8726ba2e349b0819d01564d7c99b536180ce03ac9a382dd010e4d840f981ef03d636846148c5926764d8e08280bb0e731d843b187350e721e043bb81890aee04e29b0c38726bf0d041378ce2a6bb016c045871b0e3203c412180ab0066058c0e5935b83d64c826bdc0c301924d4c68280b505da34841538cb705522f2402d80ab05ee338c069805b048600cc9908d7b04de058c5c6533f8ef221343cc4d7b8e361c640e5816904de2e323b6c77310de1d222fcc8710ed902d699f8d410732348405a85f9048a32dc1348ce31af64d461a08386a67f02d46bd8382816b4d4405a4d7b8bf20bdc1768ce31a4209a41228cb6816b1c4c45f88bd016a4d4c6828711018207cc0f781eb03ca36846148c59020a4cfc6c192c11af6143450a5359873635029abc88310a94d561cc8d40a6a71c449a6c08f26994a8e04892a28f371cfc3cd535183e615ec6d0484590ee21129a7c79b01761cfc3b353438e264d0a9a6c2f3053d02d69a38c87016a31640ed8c29269a3502122c2450042092a9a6c34307360dfa05ad347190e074c05a80af0e2602340cb819b035a06740d780ff17ea2f24022809526971d5c9a4c7390ede04729a3c1d30e2607540eb8c5918524d160469342a64716446d045f98bf24cd49915343821e066a9a0c86f0ebd4cfe62c8c87267e4cec04287130e2214ec50c89f7051606243c087350ec202ec0768d90a67f06740cf81a117ea2f2499ec05901554cee38987110952129499ccd7b2582360a99ac0cd019e0e1a991c5f9266e4ce417b82ed19c634841378b8d266a4c8c03f53398bf20dfc1c381f303ca4ce45c68d4107323484137827519c6285c65b53399a82321c6d0816f0b32366a99bc0c101860e1a999c07305ee285e110825e8e8301bc99b45f98bf21adc357874106c21c223a0c5f9142e1c146a045f98d26190c34993390e22288450b8a0b26762e3431a8a1f0b621b8c2fc883d0e82221c39345f98c424ccc2fc533b918a4cd499bc71b266d4ce63108a170a2e4cc299bc07f02de05ac06080c301f20eb41c153358d7e1abc02a80570bd54cce2188d90a6631b6c3939329a4da1be250bc6b70d5e366c50b932326521c1c6d18a0b088a3642994ca170e2219049948a20a65f01d41dd841ca65b008c995c03704854ca63108a172646366c5058635143e1b8c2d88727110e1d0441e85f9085a3642991c64326454c9e37193258e4e1d1e440874710e721cc38b53238d7e1abc98ec3e90bcd285e98e8a16a6431c4c5a0c08d0335285e98f8d9b0d7e1adc6148b411b46185c3898a170a0a141c6d08d7b03e612d42c84a178c52285a5a0cb410c4249c636d9270a63f0d046a0531d868635021c0c6210d250dfe1c080d306fd4c6e38882fb0d1e4c6606a83828f7f1b5c1f3856f09ed1d163a287bea62f08ac11686ca8e871d0c43553158db61ca2989c8650e821f3c1c553118e624c3e3fd84c0a61b1ba42028510a6171bc4984c6d306c21c2a983c1f325ee0e0a982c6f10da60d7c38552e38da64b8a981d2a900714c063a387caa5ff1b9c39452fd871a0cd497dc7cb0f6f220c3db52f98ae21c8a97bc0d70b1d4bd629992dea5e7191c34952f18ada1c8a977c20107194bb609581caa5d71b3437e52e98ad61c8a42cc8590d55201e4338806a5cf200c40bc883102d4b9640b888310c14b8e31d8706a5c303ec18c52df8da6191c38352dd8a22200c407c883101d4b6e18b830f01b14a0e35f86b125054b661b98722a5af0bcc14d52d585e20a72969c56f07e61232968c56b09021232967c5a3259b21944338826a5971b542f352c98dce0cca963c6d10a36131427252c584460b0c14d52c3896a4a62960c091095e0f0c24152bfa57e3a7c2178e8ea57f4adc75184331d194af606080c50b114aee25a81f10b114ae61b88722a56f11142168e92a56b01d420c400180120014000849d085a141c205813925671f94958c84d0ef14abe20d92ad8c02182c36552ab8e2e20cc4338878a553089411386caa54f01d42578418a54b02443888b85254712c424152a180ea1c1c3778420a53f1a4c34d82ef253b12e406c529b821a137a94cc1e70b114a5e05f80cd04251c3e369870ea52b034c109529380de03e403f529180de117c03f528f8fbe21bc3fd458b96f214ec5c245878b1603542c3528d8e2e0e2c43a88770f994a2e36086b3251315cc943c3750e454a1636086b325070dcc940c5730e4549fe29f8717102e49f64418872a4f70bd414f527984520a6a93bc6cd0df6175c93ac863106321dc41852738aba1502938c6fb24df1c9c936c86124d7220c44052698d9a1b8437e526789ae136401c5265863a0da2931c22905e2099a930c55d0aee133429f525f8a4214ac56a525d8a4214ac54c525b84aa09f237cc6cd0df1) (ReplayFast.packedGroup 6 0x4fd6389871127ea2b3aa10c39906fd504e38894131461507e36d86faa83b07949b7935b264600cc00f937f0485506e17d8696a8330234389819b032e1c6c38c8033003e042412182cb03a1505e442881990ee2062a09d41525fe504c44254158e261c4453f858514ed504e43b87c327dd50469c287a8a81f19cc34a540d86ba0d52a05c86710c91d9e3b380baa81331049a18c10a80f4dbc9bf53f58b0e4fd2a02cc0d28074d0c61f480590ee2012a00c4831a954ffe1518ceaa6030e6461f47c187164c043e053fd8dca15f439453f9811a1c449fc53fb83d60e1a9fcc2a1053e00cc0699320a7ef0a0c1d19323173e2ea41568c92a7eb15ec629534383d24d0a9f8c08d0e264fc29f9c08d0e2600f401f8bb117c64fc608481b503314fbe18e836aa7db220c4409314860f30e43298c4a84974f8412582fd0e361b0c35b82fb060e0e1c1c183ad27da0d5c662826f02a22da22c5c58b16a14fb617d8307070e092c6bd93530e220d349f6868f04c2126425c803326b64dcc9c18387069a0e0c1c48c0d00d233a469982dd01de0c229f6c60927d70bf434d430785f6092c9a982fd0e361c4406a81d303d607bc0f981e50d1e4dcc1d6939f0c260dfc19693eb1a5634e42548301060e303461f850d020a4f1a9f5c71313fa27ec2c28d38a71b0b7416f8cba9a8312e42c64cf180d233f4678938d03be35029e4c4a9094a4f229f4c1ef06860e1a9aec0f127552f16084935a84970bf49f4869705f64d7438d87190e224f8c06a81eb0d1e2f140e5812902c60bf434b82fb0e224f8c06a868f27d6092c13a8b890c122d72125c2fb0e224f8c06a868f27da322c66f863504954fb617d871127c6035434780cd0682182412f822119654fae13b827b16ba2d645e7c22104852f164c280d50182031c5e78163267a2f149f581a118c22d54304827b19094fae61a8b510c1209ec62b4bc597462d14304827b17894cf606080c726792f3e38c87130e222e5c055802300ba120c2464b97979e4fac5c8819f172d4fae0d281a117992f3e5e78c2d03462e6a9f4d3e127d219cc4f386cd04e249c29f4c36327cf0d841bf53e596aa2e142cd8b7ca7131c449c4868ea7c70e1c1ae8382a7c30bf434b53df98ee075c60d53bba7762fdc0ea8bfaa7bb074c63281d503ae30e49a18c06a7b704dc082810117994f6603587650f3202ec33e825aa79f0a3c05d93710f4d1e9643787a4973f4f3c5cf8ba6a7af0e241bf53d58e261c4467992c119e14f4e10d85f704b54f4642f8796a79f0ac41548c8ea79b1e4c3a6c85f0e994f2e0cf8202a793334c9608ccca78f01a405d873f027d4f1644187c0a7870ef424b53c181aa0e1a9dfc7130e224b046b653bd81d6039c5aa53bb83ae076c6164b9f854e2e7a9dcc6c30d6e07949ae8357070d35a666985f71ad11d564388754a4fb1aac38b927d10a91d1e3a38728a76f35b49d88d88a6af175c3559357105d4ed602d80aaa76721c43d353b1896a4e6a9d7c1d5034202ec04b93ad8ebe21bc3a953ab8116014405553a98296072a9d3c71b0e32014402981cea74b1d8c05d53a3817610343b193a190be1f8a9cfc71b0d861adc1ab83ad06fd4e761da850d08214e6e3898590a73300cc151539785e60a8a9cad32318cd4e4e3898711094e12ac68892c11a194e4632983b50a7611da9a1c08d26854e3e9608d74a71b03fc082935b18714e2e0828738a713126418453878e7e02ea39cc73901754e1642f87768f6b1434606473f8eee217c3b147398e721d92184c0bb0ece0c2439f87b4a7074ddc62981df17ed4dde0ed81dd18454dce042808718714d8e33a89e2a6b321bc3b9535580d24d8a9a0d3410e913506286813e993f0bdc039834104bd1e1642687848e6b341c13a8b688e63327c5ac842b194502d638d8711016a1cc404587350e7a0bdc6a082d104520a8a6a0c73d179235026d1c5ef0821366e1c4820297930e641a0837e8e7b1cd465b873126ee338c135826904da2e346908da300de014403f936f08c2321c6cd85a11b211ce639e8779026d1cd639880b5058a0b2c6828d21010e0b7439a81d303e607bc0f581e51b4230a462c8c87267601a407580bb17921ce4671531f87122fd6196837e8e7309bc5c68d410e7205a40b18c87033e2fd25e4c07305ee088498f825e8e6b1cc405a82cb1a422f245c6873504de4c7c671534783b604da991c1af26cd1cd639a8c8726b20dfa5e4c735190e05a46a047358e261cd406b8bc9171a35040b78d9b0b324c8a5e4c731016a1cd417b8ce3059609bc690473583ee1cc405a82cb0e360e1c1c1835d07591cc639880c726a91cc65e480b526fe4dbc64380df05da020c3988d0526e64d5406681f303de07ac6d08c2918b20684082806926764d1c39c80bb05c6338c12f832d026e1dd439a87810af606229aac0b526fe0bb49aa5373816a4dfc176937326ab4d541c15373979202d49bf936f190e00cc9ad8c5903421cc4682871b05ae088467182e300d600dc06f934701061c4c38880d503e607bc2418da11852360c99d81050a764dca9c0c8710f011cc65e480b526fe4dbc64380df268e0bb404182a50e261c4415e82a3196e00cc01b804726b631640d080950ea61cc43bf9381070603540f981ef090636846148d83020a14ec0c45381816a4d549bfc71b0e224df616a82d9011e)) (q (ReplayFast.packedGroup 6 0x5174069826f04d63572398d45d03a6019c38987110e6221343bc8735027a312c960858718921434629473183ee03943a78ca70e613576a1f8c3a994f1d9438d871903ee51740e680e503a6034c06380670e261c440218ca72582121c0548d5d1ac20a7c24e8ced05c602ea653c04101a6329c137932a8e631c6c38c945d039a072c069806700ee01e4137826b0e62329c995d43d1a211cc602c80d5018e1c4c38892c10906121c39880a92655332638d871903ee51740e6819d01ca074c03387130e2230d404281050e6a1dcc3bb886f10be1d243c1818928da334c9608487199a335c6648431008601e2a36c53b28d733740f98cc6a8d3021c632859b19ed519e16e8d089b43035406987110946129c6ba8da128cb184c34753c98e261c449e44ca381aa031c03380770e261c4465392c10906328c1d783bd0a1a1cc42054da381aa034c06680c70e261c446a592c10906351401b83af0a1a368c13354638bde0982a30cbfb0b36307a99dc0d501a61c44304868e990f12b499d4c85990e321262ecc6511023172a2fc0e501d231ea643c691190d51760f081ed03d6516e6378d5328b3166c6a75457910233ac06a80d3018e1c643898711287a1a446ac86531a964f0e9e18482a8ab0e24a29c2a506315146252849f09524efc6a5544f85c6086c04387110eca1e6405d825b0bde19dc347933b1b41513617693faa8970ec424e9371803202ec9b88732a6f320843d64c938e22324c672808f26f151261a19420a8830bbc347488184462202a0fc4831a211f6e42f87daa8370914124941984460b523f4c7c90fd1338e16d941519760b94671541581161c44160829e99c71a4467153ada75a02eaa03c05b058a4fd61118242a7e31d8405d53db85de1a4a64fc71327b604dc04680ff03312f4e0479432967f50d41c84af781ea0c6250bc19d03424ed45d648818e22023c15e82a090cb0c4c16a47c38442327a3d0c06701ba025403c879f8e9a1d5a39ac105026d1bf62ae84cd0aee1502357c073142d179e0f5838f85da0e0a13ec0a905ad065e03b86c30d6e4fd45e693430e6a512c59f9449071e50ec3d0888104fa0d6c0f59419032e09cc65f427da7ea1cd45e6944b167e51241c7944100ee50ec1ae87a111021f0c12486af0d7e179c36d86cd26860234388824d00e609f4319879f0dfa145c0b9810900720f7c530479f90ca219c3e7838b0f3d09f65ff827d284e21a2440c27b04de337c1a08d568f432f3459f87c327ea512412493430d861adc3108197019a034c0f5835b0c6a09820cbcbcd167e4fd4a2480770e6a512c1c7943b26861b0c35b9419032e0d6ca0d93e2832f512c59f93f5179a1cd4a24838f0e36023438981970e324c8408481d1058a03fc03b943b06ba51045ff879f10d2214c3d0832d00ce09341a0827d01ce0c046378bff10c2220c44086cd281233ac938931503ae04dc04384ad270d1e7e3888a52871f4d0c046871b0d861adc38881f703c24c849918027280e0d541ad824d28660b5417e80fb07460bac06c826117a6188431d827d0f461e7c3ea886710da1f3c5ff838f15ed2ffe366941e97a71a243494b3fa8962f340468b3f03c24c84991803328292cfe39a8b3f179a4d0c5ff944b011a4fd4196806700ee1c6c36186b7288250ec62e86db01ca075ca26835b049a50cc16b82d127e20bf40b98bd30a2e00fc08086fd026e21a43b9885310de1e843a4827d0c6601e2a26c71b03d64f8c17982ed05a1512e39a8bcd27ea01dca25944d2876326c1a081eb27c6322c176826f1925513639a944b27ea325c64d936f0682324c1378c8aa8972f349fa87c3048651269a186c30d6e00cc110935b06b54fde18183908f87023438d87190e26007c02f805b0332066c0f081d08e6b1f0c366827904ea2f349fa80770e22507c43288670f9e1cd4a1d835d0716294a39ac2790f861b34a0f886510ce1f3c13a8235179a4d0c04693f500ee1c440fb81e10e6a4c849918033282a4fe4a24839114a64fdc1d18ce4a8932f34046823503c24c8c9908033282a1c444f247c384ea2f349a193f500ee51040fb87c30e69505638d871105b20b5c17482a28f874fd43888a8d148650541af8a5307221f343e988770faa1f0c446944586d61a8c39447358d861adc1aa936f0e6951065e693f500ee1c44a1d8361151950ce3889432a8774d0c36186b702e22f141aa5439910a504e43b87c2a81b019c07281d7040604dc9c2879298a307ac17b8382979b50ec5e6940d18a22d42a06d3f5281a30ec137943898a305940ae944118a15036a229301288a4fd436186b7281a5114a1d94131799511e40087c90eb95116a22943b179a059c61f5445988231449b782ed185a0e0c0f9859918a5510e3d688210eb5510662685a1185950fe618943d81ea0b2c18c5439a87230faa1dd3f5187e50ec0b48b5118820d049b79430a8771c6c38c811b03961c444d08c2d27ea30fc1ae87110402294aa1ccc35068231029dac08b01ea0b2c9da5437a6de30eaa1ad40b0f9d50ce11482f1054550c661a826f187550be3898586a85b0bac12f542b8df650a638b886310ee21d2a13c8530f414d0605d934100f1504e38d814d02920e9a3a1c7431015285e1758a16a59b4b342d253f5a8264fd43898711159e15ec2c38d52a7eb504c9fa81eb284b0e1ca11c2ed2835) (q (ReplayFast.packedGroup 6 0x4cac33dc7130e2207d433d80b49a871dcc664945d06022f4c9b981d30ec221c43c08189020a4acc608418582fe1dcc6b08c2728ba0c045e9937303a6019c0c28d43017633b4995c1f3263f33ac1728d5899db0c045e9945d03a6035406380670e261c440fa80b505ca301c67e850d0a764f0c6798779090621341d783bd0fca102c2158cec9a871c4c2c38c158ec6217c3bb875f10de1e3c3b98cc9060251740e9806703ea2f246358c151a33080c98f8734982b1dcc6b0830101aa034c06680c70e261c44611853b1836120c99583bd18291dce6b08c2728ba0c045e9937303a6019c09981ef0ee633ac6ac82e501761d8443887f119c64e446a54ce3a8ba0c045e993731ac2074c0338c271ab233ac17280bb01aa034c06680c70e261c44241932b077a350a0bfcc2728ba0c045e9937300ce1c4c388818302fe32dc0fb81e303ca2eb46088ceb1ab214341728b290ca6346265bcbe303e6309c5f180b503de0c045e987130e22328c33dc2e5180e33f4286867b1651328e5f181ef19920c045e48d6128ba2f4c9b981d300ce02ec3b1885f0eee30349e1850d1a712f8e0ce8d61184e3324a2e830117a64dcc0e9806719d6356463782e5033e068405d8be317621d849da933d10e2326c15287330f4e338a146d45d06022f4c9b9828d0522086465b8caf0ca6328a622cd61184e0c04a2e80d501a6033406387130e224e3c241932b077a31129e1c06702714efe31a8248a727143460d538f86022f4ca2e8307832e0c1c62c533b8ca611da995c76310be1f8c1d7803700ce10aca31840c9b1b0cb412f4d61984e12ac24e8d90984f309c254849d285e3622613ccc9060251746138c41179230fa613c0d50e22034c34785ef06024cec0e9932b1aae36340f781f30862309c6b08d9ea657035438880d30d1e17bc033843726562eb49c78c6f1a9e078c608850d081e1f7e98887dea71f33241808bc903ca31aa5d6cbad1aa60794640532b8e26161c66483012656354c9c5cbc91a714cae21b80d50e22034c34785ef03a651640f7932b1ac304146b0532b83ee3324180945d03ea4ace5e48c0c9b471d343ff4d6180ce143409c92b3081d357638894649a3f4b046c04d1983a6514405d876310be1f8c38987111a96368c960832d1a8a341628693c699c70c045e98ceb28ba4dcc06a80c700ce1c4c38880410432006414783af0ca65002664ccc90d2d1dce3b98d52999333241804cdf8ebe02ea664d33b0d3532cea338cea994f12946bf4c619a3e181c68648818d22355a180c30103c607bc440945a8f071e0c6304c679ab20b9c6634c5da71e360223ac65308e90c0618088811846034c60893b928c1220618081f30ee707c4608467781a6031c388821504360a8c60343018cee0c04099945d01a62eb4398888118de3104042826f04d609cc6928d0907461dca440c0d302660c045d687310cee4ee44404bdb86264d4a440d45d185a02140e9806704de09ac1398c6b18ce31744409420975b079c0f98c6e91030cb4a2f82e3190a12b49c5477383a6030406980670ee6342464d8d5706322204a1e869128ae0a946758bb11ab20b8c06e84ad279d1e6643b88570d551cc66a993b9190119de180813301a631849dc8cc686031cc40f983010cee1e0e66e859b19ad19de0f980e528ba074c06a80c700ce1c4c38886770f061e643c9879510be213439b87770eca2eb41378251049e30ec68e8085020a02ec00c84a5075e507a5d6c0e503a6019c0018005027209bc1288d1d0176143424f84a5277e34423ccc1d301ca080c33b832d06fe1c6c0fb8783075a07cca2e826f187634740cf859917b6059c68c47838cee0cb40f994211a72166c6994677a8ba09bc3c18c3b187e0e6433b478383a609bc0728067010a041439a940d0ef206740d0884d0cee1d943cc826b0f060e645d693b5192d323e18983a89747035406987110c761a3a180c38906020cb41bf8731a8ba07dc398477381a6031c388821504364ffa398c133285e07d2180c38901ca51740e980c101a6019c3988677186a021439a87730ef221bc42687530eca30c405d83011916010413c827519be32fc18c8ce3054a34145d14301a8ba30d4042838901ca03040698301197e4ed418c8ba3054a00f46824c31a79251aa33bd45d01aa031c38c87130e22323c13786771876065c1358c31110209cc62b869118b24f0c183467783a609bc0728067010a1cd43bc884d0eca1e6433b826b0f0519de03381d30e6a1de4426877310de1d4c647867701ca0304069806704d609cc18c82a51aba33241738ca70d2234044408cb29abb021406980c70e22085400382a3174e34160d08094999302140e9879901aa034c388825b0bde1a3c9ec8ca79a0a220465b467780ce074c39a8779109a1eac3cc8765010a039406a80c101a61c4410d82e30176096c2f783190d1e0a94147944f0cee07cc6ac4c8f81ca074c06080d300ce329c04287350ef221343b287990f5609bc13582730f06505418c943d054a323c659821b05c61a4414780bb04b619dc65b478383a6035406987111926086c17180bb04b64e4c2f7868f1a411cc61c481f728ba1c6c38c81cd1992329c042871b0e3207dca2e81cd00ce074c653873504d609bc3bb885f0f0604140ce8731031214ec6ae8d1d03e634226aec0d3287a32bc0f98c9a994f) (ReplayFast.packedGroup 6 0x1c4495992c1194e36226c1c7e11ad321c43f84881811e0ba406c4475a85e2edc04280670e261c44440847518ba354c6638d4503ba01d49608d4b1ad2319c05d876110e21e043f88d8308e135a60bf82ef0d2235a46ab8ceb08920b8ca0f4c5d8e261c4424f849b18b950fe2be8ac8a83f019c6514d698e22023c14f8bb1862a036223ac881176e021403387130e22032c06b84991aa635140ee92c1096e352c6338d5901761d7c3b0886f10e21d4c3f8847100122ec423a8cea97631c446c8829f1ad22ec26c1c7110e264b045db80850e3200540c4826b033a326c9da84929ad30a9404c4881810a019c1fd849d086222049598c671aa6077405d876310be1f8c2be83fb0816103c1d783b5271e35a46c148818862127404280671aa6331c0ee88811ab2319c2fb80bb0ec6217c3f1857d081d220624e8bb7010a12cc6a583b5282a32dc2fa8880a82b1f84a00c8710fe211c29ffc06727fd1cfe05d873f0271318638882fb0d1e1a6c310860718c233361378ccca7ff01e4004840aa7ab05f40ea93bb18de4f261a68386a72303d4995538f8e261c449c5c09109054dce1c183991a654cee17082e7197d4ce60498492a65701cc17580d8a5671afc35b871125654c4617c9310a51f12c40bf928f19ae09bc68a4d5d85f23572947c6bf0d6e1c44177868f27624a3a3b9c0670ee54c4634786090d354ace177868f251f1a4430d4bb7a85e2eda6d0c17f2735367e389817f1a8136066c08d9e9b230ba4a0a4bb7976e15ec6a98d911b3f33749c586969b2315ec6c0cced04de3472676c17f05da33b41c142938526004c0c34d75979234ca6b2c0bb0ebe21bc3fd8d61886213025f7cbef0905356605a8d589a8700f404c4d1f86b6054c1a94cc985d61a5a60ac26f1a5e0e646884bb78e261c442bd8bb701224b0425984831aea0ebc1de8d65085630546c44caf8e9a1ea260acc15093a03a4388868f0bde13049478ce2976f15ec60a857b1b1205fc5db8caf19fa33249bb81d51aa632041c3936f069a346668e826f19b93326388868f0bde15ec6c0817f1aa60e1c6648cb71aea35743038cdd04e6367a65bc49b00ce0ed465b4ce380ce32de218840c995f1c442bd808f195d2ede2bd8d89019612dc6ba8d53196e33f46718bb726ed338e0bf8383086215ec6c080e9010a019c67182dd1a3a33b61cc8d3899c7126c6514cc9865a360424d80e9010a019c3f187e510be21343b1877901760b8c66e834d0e6a2f8a65bc711195f50cc1518cdd044609ac6574ca381764c443af4ba981ce03745d44c778d3634443048c7584de334a622d2db073235ea613c7190925305617d8d5297df00ac06c4be9854e092a5dbd3e91a711066047871105ea0a8c01b87130966120a180cd5d1ad906060748d4e82ff05fc074818103ca353a0c0d45f02ff0c04a2e80d501a61c4c388817f030231249608d5d271d06060bf945d06022f4c9b981d301aa034c0338181083207940f38bb717de02ec3b088710fe235146ae8be88ee7002403c4419a85e0c045e984190ee6034c06a817f176e02d41728cc9179233a220cc773060233240bf8bef030251745e9937303a6019c05d8c15179202d46228c270e221c4c960945d06022f4c9b981d300ce02ec3b088710fe21d7c43787490302106499d8d2e883303540668067075e002420c842300f131160bf8d2a984f0c0460ccbd319d130563b088710fe24dcc5f4c7130e221da66758d591a8a4b0423a8d4a8cf71da405d418182fe06040f281e70cf52f8e611853b18352ede14682e51a8a35746ac428d97a633aa0c2c49b1b210606a17817f28ba0c045e9937303a6019c0c28bef182a07d461380b505ca02ec3af876310de217c3c7877703020a346118d1919010a360c0830117a605fc0c2945d182a07d461380b505ca2fbc9b981d30e261c4429d828d25824d5460d428d82fe51741808bd326e6074c9aa8c18830351741808bd326e605fc5f781d300ce061460a81f5184e02d417280bb0ec221c43d387130e2206740c1818117c635d20c0c183033a51741808bd326e633240bf8bef03a6019c0c28c1503ea309c05a82e501761d8c42f87770fc61d8443887a70e261c4429d8181258231dc60d819f03422fa45db93b5267a0a9414641818302074c60c85852785309e664830128ba07d45e4817f01aa034c6ae8d2a982b05fc0f7867a97df035406987130e222fbc6438d751b42347a5f7cd5d1aea127c6b64be399024b040cf81a11b022fbc5e08653267a0a941484acd8e261c4499c477382fe0c0406a80d31aba35d463a859b1ad919ee38987111a8a354c960853b1a9506169ea853b19f905fea2e830117a64dcc0e98067184e35840bf8c591872311417280ba82ff309c1808bd30e261c440c2817f17c62b3c33d81f319d6356467186531a9519ee389818502fe1c445f18acf0ee6358461383fb28ba0c045e9937303a6019c35f86b703ea19ec05a80bb0cea350c5668cb70c2a18f40828abd0862307a5f1d42f030a1dcc6b08c2728ba0c045e9937303a6019c0fa80b517c602ec1728ced020a301a5f1cbe3030a30525f1c1850ee63584613818117c607cc6768ca2830b1dcc613830117a61c4c38881f703ca2eb46758d5919c630442868d4b0ca614ec594417f82fe1dcc6b08c2728ba0c045e9937303a6019c0c28d430176)))) (q (q (ReplayFast.packedGroup 6 0x1fc43b44bc997921a5a3fdc0670ebe1d8c437885f0ff61ddc6b08c1f194e36225e4c4b3060106162538184959b2b346144bb79a2233943298d20975305fc07280e7272a2ea23f8c017032e05fc03387130e221fc462094091ab202340cd93f3006a2edc04382e50ca6352c96084831a8a12642588a171a9e354c21881df26812ede0c082e919d52b2638d87190e262b22183c017060d2ca6603940d18c92c9e3078692959b194c60348bf8afa2c9a3f8c01702fe1c6c38c871305de285c6208d4f011a4d9c0cd8027021222fc00b940918824fcc0338499096612e425b8d4b1aa635141da87f0959302349b3819b004e042445fc8bf01b1285e00b817f01ca03740748c7b17764c8c62648bf81ea03ec0e847f18862143403c840b0f6b4dd43a44181802e05fc3898711188233ac0468180851b005c0bf87130e22312c6798181a732066a00bc01701ce03a468a8181002e039450b41818302005e56487b5051a05fc3898711002e35b49608d7f094a4eda00bc0170f6a1264180828d094612a46bf928f1b111ed600b87b50d2d1f8e960861e8f6b1fc43f1828d002e05fc17d8387159a0b74594832d010a335c1a68301183e1ed445f810503b63412594c26f0fc52b363f1828d19ee023ca19826f19ad2b2600b86968fe30a346a747e3851a005c68a428d851a1274250849b18ba367c566428d802e1a5c146801702fe1f8c17d83870fe20c041a08c108fe3005c3f88c61096e33323f8cd0d096e357463047e3851a005c5e48301096e3512146c0170d2e0a342188017176e1c4c38886730fc60bec347869b0c7a18d431d862116162c3436792708fc7005c1468bc906031c44988428d802e1a5c60a80d702fe12e41468c9b27924dda146c4b3097230545e980d70862005c5db817f00ce1c4c388828d07060e1c1c4832d06820d3418087e305ba31bc594828b15911f8e2188017010a019c05d876310be1f8c3bb8c1918de34e43f8939298df34742868c0886030fec67e8cf3180e0ed4678850d0efa1fa4205428d8862005c042806706020a3460ac017182a1a5a633cc6726761cf260ac017097230540ee8d18982b12e400b8d19002e31bc1418c15190b4e341718cbe982b31bc0bf80d717920e0c1c484b30862005c042806701761d8c42f87e3190a1fc460a8cd28fe3021403380bb0ec6217c3f1876110e21fc45db83b5196e11dc2f7938905123402642c0d700ce34441da840b1a0e14349f48c0898df035c5e480cb002e02143888c1b0546088c6428c6f05be09d46454c6f81ae005c6374c858e22035c065817f07060e2460d829f054a12cc03380bb0ec6217c3f18c85271217bc1378cb719a5321606b8c6f997e09ac6494c1b99ca09bc65d4bc9802e331c3b4c26f1a1111d605d83b50ed10c06a338ca2802f05fc00b82eb08ea12646428c1b0602321c5e44c1b990a12642548bc98e2616346c447b5896e35b223ac475002e35d43da48bf897236223dac4751a9d1da6a00876088eb1da400b84750f6a2f246d08d388f6b1da43da801702fe0bac1c18475176e1c4c3888d01188a0c4c4b98289117d30366ae8d448ed311d40bf87130ed216346a9476988ea005c175807302fe1c642cd8c6f01f6036439ac08b0122124a23ac01705d62f4c0bf847526de0e1c5e493d5065a0d343b48c11016a02140338ce905ca02ec3b1885f0eee1cd46064c11896e34aa3b4c475002e05fc1758387069a4dbc9ea8bc917a61c4c60880b50ed2161c6c04c19881600541da813f18351ed600b8bc918311da62188bb7010a019c3b482e501761d8c42f87e30f6a1c4c3888cec982311d400b8bc9097234e423a801702fe0bac9b793d517a62edc04280670e261c443b48c11017634041458d578afa2ca2680c713287d30462598475002e05fc1758387069a4dbc9ea80670ec6217c3bb8c1118360414653c50d027130463b088710fe22edc0428d568ed3166c6324475982211d464d84b51a8911d6608801717a611d498f8bb7010a019c389871101761d8443887f10ed1304600b817f1a02076c6538c109a03005c5e98475263e2edc0428067017634043b088710fe2354c2588d4b1aaf0ed42384d01886211d400b8bb7010a05fc03380bb0ec6217c3f18d591a02329e6538d249a031c4c3888c110a1a33b65948675081d329e0398347285a00cc0a34c9b83ba354a23ac01705d601cc344869104c208846ab82791935005e0bf8475002e12646428ced25664ec46534ced816a321c25593b6990b126424e939b18b931ae3298ce8802f321400b847502fe4e6c6354c978d9a49c2642c47505da05fc9b94c6b942e166c6764a1782fe0bb41c1839926de31aa00bc47502fe0bb41c1839926de005c0ea8c6a802f005c23a80b505da05fc1c18399198a05fc23a82ed07060e641c4936f010a019c17380bb0ebe09ac4378c6b192e1e3c50b8202802f05fc23a82ed07060e64699847526de12e464284b705da05fc1c18399002e34aa642c1dd03aa320200bc47505da05fc1c18399198a12e423a82ed02fe0e0c1cc8d3908ea12cc06582ed02fe0e0c1cc8085002e0b8c6808d2f076a321465b4d018e2217d43488313053e3402642cbb7010a505200bc17f05da0e1c196806701761d8c42f87e30f2e3214671801704b53216339936f0bea166c642447588ea353a653c4990e26) (q (ReplayFast.packedGroup 6 0x33a418983b9135e0a244c543b987720f3639881a117810ee63898d0105120ede2be8a14860330341768285870e07cca10817e8017303417686c30d6e002c1ab81ef07062f6c142800b0e32124c07c8c0d0d6e1b0c1ab8d7b26de1c6c38c8769181a07bc17680f90116036402886c30d7e1b04165807f0466050c01c841307b60f32145c7c90ff10a165b4800b8602303417683990706030406680c728921c6436186bf0d82002c6138051287a01fc0b18233023200e41ed848c80170cb40058c0d05da0e641c181f301824dbca2493bb1836022400b8b5d170a2d8425282e304360c64152828f18221e9a005c3010015065e437877e801730341768399070607cc063936f28924eec1dc800b050a0b8c1458c35032e3372142cc0d05da0e641c180d50e3232ec173873d25660a14249400b981a0bb41cc838326de51249dd80c707720edc0f980d5011211dc329873d25660a145cd8677185a2eb40b18105094a14ec5cb800a850b30341768399050a0e0a33bc0d52776306c38d8719039a2eec0b18c9f0ef221343b2944f186202ea23bcc6519fa05bc2cc8cfa8773005c5ae8b6105c6194c3b18b8c876f30341768399070607cc06a80c126de51249dd8c1b05fa0224389871118062fdc5fd8b3d0cee308c5f184a506320a941808c07159a0b8c578828f159e1ea43d683670716217c41087cd0f2e1fdc43b825b08ee215c37183b707721aaa566c0890e22301c56682e30d1e307c2f780ed269e096a614c101026d2da600b8b68983701a40358c028ec7022403580170e220bbc5be8181093602ec3b1885f0f2e306c12d821504360a8c5b04c1b85de005c38885ef0d1e1a4425b8b890bea2dd2606cd2516da303260cc221049130560a18118982321c43b0818101753036a17945a97372eec63d80e317352eee07680df1775302621793a29793023c93d4b6d802e05a45b64bb785ea1a3a5d4c06f00aa01fa5cfc53d0a7249f2594c08f0e361c449bd829e9593014450bc63d00fd1fee3b280ba8fe3055c1ad4769a7524eaa3afc23300710a1602880c1019a1c64142467981be4eba241c01727c90c1e22c807e86033644613428da75a0262142c48d08a601fa0cdc01716d9065e29d8d008303005c5aa80ed16f905fe29d8d38802f05fc0c08285002e0bdc1c1838707120cb41a6819703364dbc9dd828d09622b220cdc1971792005a0cbc181002e05fc17b838706820e0c5e9871b032e066c1d6932326fe0c04125941d173d0c0600b818103361a5c0bf8197011a0bdc039936707061c6c1c38341075a083c06c84b9069a0a1460481df1a39066e0cb8181002e05fc17b8387069a0cb41c1838917a64dbc564875f051a12e405a41978302005c0bf82f7070e0d345e9828527764e0c183936f0601005e0c0817f0e261c4400b80910fe24d0c0cd80350906035c2588383070e4ee41c4832d0519005e0c0817f0e261c443f8808d033600cc9cb87130fe202340bf819b003e00cc9a187690302005c0cb8679016a2edc3af932326fe092c1218b9e8ebf0a1400b819727ba194c9ef4679830205fc9a1871305f60e0c1c393b907120cb46a0828d8e2602340bf819b01fe4d9c0ce9343050a0a34a0681df19010a365fd81d918450a161428a17051a2f240c08285142e0a340bf82f7070e0d34196838307122f4c048871326de19e49b3819b181a2b240ce80ff09662ca417280b48cf305fc0c08a170ff60a36142809102fe1c4c38887690fe2066c01a848301ae12642598c670ebd0a1650b81810cf205fc17b838706820e0c5e9871b051a0a149b38ba9041a0eb25d4c28502fe06041c3807726de50ea142c18102fe0e0c00b8197060e30e416e828b050a30ec9b78ba9188a0c4c45b4ba9989a30b425c859b18a50a360c0867902fe0bdc1c38341070601cc033871b0e262ea40469367033603fc60683ad041e036424c8c110176021c044828c982306040bf82f7070e0cb4033876310be1ddc09b818102fe0bdc1c38341002e5012606c713011a05fc0cd80ff00664d9c0ce818105ee0e1c1a6832d07060e245e9807300ce4dbc5648b29018a1264043936b017630445fd4ba9830219e40bf87fb85ee0e1c1a08017187d19e60c086c30d6e19e43fd93431752179e2f3944d07320d5a3fdc0e701ca060400b9437185919e60c0817f0e261b0c35b87110cf20b6c1c1838707120cb43fd808d26864d9c0cd93b906ae067401980ff07320a8c6428b288ff706040bf82db0706005c61a82df260230ea33cc7fb0302005c0cb8c0d0cf202d2606c7fb093206043b4871105f61a3c63084a318ed1fee00b81970ed206043f8875f05e60bec5db80b51836194c63a475f8e2602340bf819b01fe00cc9b3819d26860604033871107060e1c9dc82a307120cb4594808701761d7c3b1886f10be1e3c3bb8203026e2fea3f8c769002e50c23b4c181002e05fc36186b705da0e0c1c3839928060d5a0c0c01702fe019c38987110fe23104a04808d2686066c5d48033006a03fc3b48d4b2582120c6a280d7093212cc258818105464c7c6a9808703be1fec05d4769802e50246208713011a05fc0cd80ff004e00cc3f88ba9032e02243b48cc717a633ac65986531ab20be46068c1503be354c180c4b9060130560338c110175303624c84a318193046033876310be1ddc6c681368ed3) (ReplayFast.packedGroup 6 0x1d649c28795026e080c60fc32d07120df260dc0eb1e1e0aa40d08f81020601149a5809497ef3e040b38bf68a0317941224291820a4d643d2886705220a3c376850106ce087c355c3330e8a1aaa608c3bb07f1301e023821918070254a21828e97f7448c0b78bf7a29a16848a54b97972e3c3c15480e1077238dc01e912302a6057c0b68fd11f0245340ed8105034602543d087570ede4e145f1c11f0a3604e25edc32d06862d947e84bc18e2e2eee3e9838c975b111c8a543c187820efc3654b9b8eda2d925cbc30119a633448918b8d96f20e6c0798b8983ca084a5c2c4a109811de60ce8212877305a489143018602463a1acc15d02be05fa180d171207a44c413783010ef239ca180d13107720cb410d82df06020d643d4938516ca3f9a5c0c74b16fb1d5404b47318e6239ca1acc28f05523cc2180d18f22620d641804b798ae62dd60df872286b3463c3bc913105be0d6402880f100d60ee41968fe722e240f484281db020a021c075827100fe483c22c8137241247fc958849d0ff50d661dc816902a20d461a886bd06b12dc60af91228527075414940bb83be02ea564c1dd26a90a36041828c942f0b9c9ec488380ea4aba43fc06d27a521f6252939c8f43020c3d0487b8da64a8243bc621257d21d60eb8c2890e301bc564486f80de285a183c075060d219e0eb93c290bf127467148598106350a2c5c0170b15214e02f824290a3111c95b484f8e264a9203cc06700f1176636785d88bb71b3c2ed40998106026204ec08301390a3e043828e831302140c4440d80da103204ac083012911ce0448472881701b4205441180da1042207c06d081d096e035825a827f01a409f413980d204e209dc069027504f6034813c826f01a409b4471811211c204bc083012d026e041809a89d31b4427444e78da2139a37dc6cd0df51bfe36686fe89cb1b442724291810e0a422eec6cf0bb9175636785d48baf1b3c2eb484d90ce216241ec8671079204e43388128f77219c3dd483390ce20ca415c87710e91ec643b87b08f1721dc3c5473790be1cda3b7c85f0edd1fbe4378cde8e5f21bc39747d590de1fba3e9c7d50fa51f1e3ea87c68f671f543d947a38faa1e8a414c82b10512076415881c902b20ac40a480b9056202a3f6c82b0fd921264298848907f214c41f47eb90a61faa41ac85310691cee441873a9087220c421483b910620ea3e4c7c910a120063e488008fbb1f243ee48219042213a3cac84d0f291cce43887328fb321c43ec471790fe1c5a43cc87d0e2d21d643a871690bb21ec38b485b90f21c5a355c85d0d55215642d86aa8e77215435540198e76006239bc73700311cce39980188e5f1cbc00c4b65820a01a49a3418783aa061a5b0c07328592d7604792d496b3023c96b4b55811e4b125a8c063252117a636a85e884bf01cc12f46658e221992133c07304cd098e039826284c301cc130426580e60992151c08f05450a6e047829a853b023c14e429f811e0a7a5a6c08f24f10a8604782a08e0f1b4c38344f98dae13e22a9c7130aa519a638886688aab1c4c2aa45578e26155a2a8c7130aa1106e03a841a828f01c40a340ab811602aa2f6c6d50bd917ae36a85ea89ff1b5c27f44fb8dae13ea27bc6d709ed13f636b84fc8ccf1c44333466b8e2219aa331c7110cc501fe037807e8e131b4c384470d8da61c32385c6d30e1506560468194832702340c94199811a06622acc7130ab1107603a841c883f01d420f400b88de002a5a4c6ef25c52d161e192a6967b01549494b3580e6498a567c01717192b3600b8b849563005c5c04a15802e2df24e6c01716f126be00b8b749317005c5b84857802e2d923fcc01716c11fde00b8b5c8f5b005c5ac47a7802e2d523cbc01716991e4600b8b488f07005c5a24781802e2d423bfc01717110ee61dc9131231e0c043bcc157236d1dde0a991b68ed30a9412147659b96068c6db4187810a040c0cf81868ec7170c01c4293833e0a4c10141c986e20b420e3c1c90e42071a3b0c7610342067c76347619dea068c7b9473d82ae40d2149c0870f2a1e4442688710f561e0414943b9877244c48c7903d22e23f9c16f808504361cc484280eb0e7a3cc415481a1051e1eb4410875b012a01147ca8163236d1cf68db805101e240f4398821b020a076c04282df00d601bc39e828f0f52217c3bb827100fe483c0b784590272482c28391fe8e7b01440788d49054a0a9c9d590e90ae62ea40b181cb06e60d9412182450b76191498e473182d246da33bc16922d1179e0b18f6488ef05a481a4421a5a604c2209c15f1f2902ee3d487a710be21c43bb8761017604e21e6c075084102ee2c180ba877344c48c7830184de39ca142c1e70b1d05fe8c380b584de398a005cc0d0d861adc00593430bcd002e606800b06fe2f6c00580b502fe0a14606942105da0e1c389871115622da402881f3266a4cdc9b7807f07720c0459a82550f050c0635f86b70c2e0c1c30f4285816a2f3460682ed00160a120bfc0b5179a3034176800b070e07cc0f7942126de1c6c38c87130e2207340bf89cd1aae0f320bfcc0d070e07cc0bf40b5981a002ca108b690602014499a933700fe02d41dccc0d05da0e1c06a87192566114c24640b598d602d2180cc0d0016508461f800b0e361c64606936f039a0c04a1082ed070e07bc0f9837f0e26))) (q (ReplayFast.packedGroup 6 0x40b479181691ca62f8c0af8f8a97c7068c081803d01ba054c0b68fd9234a076c5f18c038eae025a5f1c74d0ede4e145f1807897ef00f406e8c028bcf1084180800717ee324c63582df204a3b9410d85e701d606940228c74992709bc6498e4502de45f42d0917a9927086c07582df1926331c6678cdf1999331e03582df043609a41388c9301d6331c66b8cdf8552068466ec28f26f21d6c04d4cd79e963c0c0b18f4503aa3b1c0268f3916a2117c062816f1e8e00046458f3c997f15bc27c4c93997e324c6db4ccf9b6e3784022814d1b9533360ab8ed4998f041404280eb1b6e0aa40d08579051d32fe07581a118e9324e7a2816f0b423d1a63ac2a918052fde0038bf7200e05a4635c26f1bed2fde003817f20e205a46494007a03a001c887442186022fdc4e68421222a40b48b18e5318d641d463a91a2997700dc1244ca7a56a466a64dc76b023931d607281d519363f640ad8c7499370214171821b00d60414135827321a246a402d8c9b194e010c8cb85e5048a09241528037051e4ecc9f88499093a466c659c4512569329e03c87490fde1cbc24c849d09420ebc8cd91ab193f181c1e64c9b9a1e108c21e8431088e465c8cd91a50bca1c143248b970c1613ac954824898d740b4042916302a6057c7ec8f8b03b600fc07982e300d6022c8d180e904d609cc86891a9193601e43a487ef18d6127403a919a9937468c211843d0862111c8cb919b234a179438286490c0e1a5a210cbf70842443c649c26f1c8932160618c7781820e0a60dc2cf0e452eb69e28872884331dc10d806b17ee0c0464280c3018a036c079826904de09c47108df71d2a382c74d805b03aa306c6e5814d1bc2041402d82dd010e324c14782a510a609145d68033033a1082649d3b327e212742508e8b1d3a181c1e6868f078e19a260dc1d5033e040c5d6c2dd010e306c14782a50606080c3c787ef093a12847458e9d0c0e2eb43474c1b8f52306c9c2832d068604dc6f04c8b87764ad2643c32d06c9321663b821b00d60b740438bf701160c041378df71d2a05fc0ea80ef030e16843f787671d2e1e3c9bc8167051e372c18193ca987f30fc1224c818da61c8a63dc13926b21daa63bc00720392fde5fb91a302d205bc83a8c758b424692635c49f18d607cc8d34c6f8a1a04fa635c4990942036417d91aa97ef2fdc5fdd17b02d205bc83885a122f92fde02880f1010e0b745fb901d209601ac10d80ef00fe05a40ab90071f76075c5fd828f276609c46354bfb80a203c415282a701562fec8094c6ba7e2414424e845920892fde16e808700a203c4037808b0602001c0bf806b043603ac134827100fe058c0b78765051e0a940558573091a2fdc22f90fa8ecb07543b24c6789c6047a0c3c499093e12742508e991d163a740f98075030d30a661481f3248d15e60ea87ab27661e149f88189093214dc2bc8e9918cb07cc2c44c1b8f561e549eb82028ecb1eac9d9878527e20d660ea8359033e040c0c485370af21d940f992470b4249323b2c49901b20bec3b284a10b42493a3b2c589248d0d6624c8fa7093e12847d48fab03e6061a0bfc00704360b74180826f02fe0d6477a8e0b20fa0aa4070828f26f21d6c0b18c1a86b309bc10d83590ec92e361dd83cc8ecb0b743b28f2b1f220aa407081a3008a300a3b2c2dd18ca0a3c9bc875b0eca03bc5c6476582d21d92632c2a902d236da5c6c1691d2905fe138826f04d2086c03582dd010e05fc705905d20fa428c078805100fe058c0ab8b5108b23dcc7e0909d211e424c08181db18c905fe5c680f304e209a410d806b05ba021c0bf90dd23c201440ae815100fe2d447c88fdd08b2476c8e2810303b6473c632c0ef009a512a5c6c169171931860148242971b09bc5bb89cd17193176196837c98a715bc3914c4d83820f443914c45896e31061dd841a987f17942464c29a49217d42f992331852492a61dc3b1081930c6696872298373bd43b08c1b1ee51d966db87651836372a616c04503460252614c2fb184f12dc06c4c1b808a02525fdc57317ef2ea412283e909192eb612182270cd12e5e1dd845107f10f4602d80f3059e0a4e0df80aa85230bec1c2428787d24a0c965418785f60362003c301172e41ac5fd8e37224603ac66782dd000e3c3c60d82a9034200f40a680951fa21d4c1488186800f2fec71b827b22a209d485980eb19a6334416e805b000e0a9418182871f02214c12280330842070c0e28722850f019c0ea8087033e040c01f829304060a1c3c9878f0e5e1d343b783af00f2047c21183d109c244f410fc5e507f1001e891800717ed061e0b3914c800f42cc003912300ce0754667808702062eb48a6815b0e0a3f446138c2926b2065c3d287ef16ca219c0c38189051e1bb42018583099a0d9c10f8511102a2152614d123184e108c01f81030ed6047c2708534984f00fc0ea80790e921d3c9ac879517b6080c1c48364975b040c02d8c270f4a0a3c10a8bad007e040c03c874b0bf2092408f85e509c644f2613c03f0e921dac03c8525023d001e02d912300ce07546698ccf19a2021c0ce819f1f0205347e8810502ce45341488749184e001c021828f227a1ea49d985e5270a4fc41248867093200cc01b82250a0e04c48a084ef08a2220a613cbad00f10a469ac829116c9308e04a8007051d1d6608281d50eae) (q (ReplayFast.packedGroup 6 0x25a0c3c1a3012d02ee1dc8001193602ec6fb873d06b203e417682e30436021c035818706320a9414787a927664e149f884770af2413c0f98ccd200e3d941be832d10e915e624f904a86b3075c23b9006830f0e6481a40bb8176030407c82ed07060e6473140bb8176061c6f094491cc5089e9d984a127e1061e731810505da0b8c10d808700d60e640c38db719be382c0d08579044d061e1cc81db05da0b8c10d808700d6061c66b93f0844f334c18c41878116061c74a40bb85da02ec04983590f5607bc0ab8b710296071c11381d520f9089e1718c0700de086c043806b21ba015483e8c1f0f1e080c1c48319054a089c14788a92766036424c93f0983f021c3d287ef051e126415280d9005e22a4070824696e3055c63a47ab86b20b8c10d8c2d18ea301c3d581f31fba437459e907d16e247742cc91de96e30b8c043845723be473c2548ac88f570d6410d82e319ca30b463a8c0700de2dc47ee801d005e0bb4171821b21ba41f412182a5051e1ea43d593850f2a307a5b8cce505da0b8c10d808700d6036424c87ef27e21e3c9d9828f054a2dc418c8d9b1f8131de2db92ca98eb068483e4c2d81260bb41cc816306321d841528cdc86b305a41ce82ed05c6086c0ae8319054a0a3c9bc875b185a3e4205dcce301760d64a248f2a8ecb0d0c1be435983de01bc17682e30436021c035808b02ae036424c907d03aa33443b387fb033a4de43ca820328aa0a3a05dc2e3043601ac67283591daa3cac176808707320c64152828f0f524e145b2832d02c61d8405d8c751e910d6667283590eca3f74045806f05da0b8c0438b7103e6477c63b8ac896e30b8c043806b01b212649d2938516ca0cb4674907c8ecb0d6467282ed05c6086c035819d16e2334415281f3051e1ea49c287651fb933a606c936906f91d96082813920fa477c282819f23ba05947c8435980a2022c672806f05da0b8c10d808700d60e640b1831900fe05bc152828f0f564ecc3b2878527e2067424c80d903e60d6405d8fc10b323fda05dc7ab0f0a041405d818886b3022c037835899cb07540ed8fc086b30d6485047658f5e2004211808b00de021c3b28fc1213a076c2608cd1093e07cc8504ce382a2337c0b48fdc99bf07941ce82ed05c6086c1be832d16ca1dd466bc3192766334e152828e99a301bc043808b26ba03641528499279d2df65be8774999f01ac43a804b02021dd42fc811c8e7b1cf47dd4ccd82c640d2663c55d10b5329e177831899371cc473991b7210a05bc90585a1241131de24f91da97b7076c7f34b8983aa42125b8c19d26ba02ac7058059033e372a1dcc001203a443c1dc8e3717123c3c5b88bdb05ca454c06e803d1702326a5edc0012262329c1768c7717b531ae5c0807897b7443c000901d077238dc5c48f0f22622dc406e8bdb20d6329c176803d18d6329c0ea8b7105da037401e8067010a326c8a98319054a2fdc04a80130ea6065c3f78189095a12ac29b914f228207cc95d87591fa1329e1cc912297b700041dc8b891e1e2f6c8984c9b80f21a448a8844922952f6e80e8e3716e203740f2839d01f60bb401e8319054a02543ab938506fa2f6c8914c6b8e961d54a29809496e306840d1906b16e23e025c4c3b91c6e40740428cd3221e334400080f5171241ac0ea80e522620bb464d8c6b2165326e1768067043209e489191510732326c18c4b8999a633445bc8b8899370a94348915322960b9425093ce9713000489180f507462e248984c9389421fba63ac1f306f9313662693b487fb0b3439143b9a03a00041fe83b920d6448c78780df034203e4898839905da0c64152816302de055c7c0914d1fa201142cc8095229e07cc3ac43fd8002407488783b920d6448c1fe9130844f19a411385b7049131ae9da943d072a4a02618c1f30841307e1018c1f16c92f8e1d8840a96a31a1406c43fd873203e41768319054a022ca1e816302de055c859821907fa03b48a543fd9fa201a48a680f900de02142cc914f03e610848a982e50eca0a3a000c3fd0002461a2f3c107028d00061fe800122d1160e25a83cc88430bec94e417f896a107a070c5b70cd102d63b78756800f17e408f400187fa40d4003821b05be0004154828f26f21d6c070817f0342026a000c3fd206a0ff4795800707fa000405a440787760c0625a92b480030144078817f03aa001c1fe8301080e09c403f814b1fba47840b2845923ba476c00091ce880f0144078800707fa1084138804d00fe478422f91c486030ff42f385830bce0ff4003817f080e0a949ae81c5038607dc1808133273e30c22f3c05101e205fc0ea80eb000e086c04382df00d60ff4210826904e2040c03f90dd23c22d4422c91db238a512c8e7458382963f72203c06b01d6021c0ea82df04360a3c9d993f109321ea49c2810502721cdc20383af239e4ad422c827123c110867c883fd860210842f39115205a458c79182e304362f8c83a81a101be301c86885831ca600f45fb82a507fa3e2c1398245235217940b39197234a1104635807887fb0b8c10d81a1007a037c0ea808500d6040c64d872f0fde0ebc24c8c6b00f2108c1fe8ca698d7037c5c0458382c63c8c81690750342037c7c58045222a0b8c0ea8103010a01ac64d9359032e1fbc0c485830272055c7ec45838a6e12642c18c65234d301e1568c0697c7) (ReplayFast.packedGroup 6 0x20ec4174d89898a36226cfc5ad26ad366e2be8d91a7fa16946c6c8291115362628c93fd09ce201c4434d818de219043844d7f8212064a6bdc3e709fd35d636292ca9adb13543df4d6189aa13da5aac2f516a935761e1841a9a9f13dc36087229a971c4c39148479066211a6a4c6d3250d351e35f872290f3202c43c4d458af6350e2ae85a49a5715a426a84f89a431b344154d1d89aa13f268cc7110e45345632192ca9a2302a424b4d078ad61b6c2db84810aa2341c3314d0f89aa34361f984fc9a130fb427f4d078ce615d43924d0590ba212432e4d0190c6337267dc3f30bd533de2ba855299e316dc3314ced8ad612042a84ceb8b7600e2674c6db25d621849358ce58e4a338e33986928a8715ec2a14cdf898e206c40384e699bb1b6c9754cd785e60e0a669c3cf0ba9334609784fc999f16ec2dc8038984715946114ccd89aa15425d8c30d17612fde2af8bf6995f50d41c64c9b825613e2649c167039531d62db85e898d750a437c4c4d86261a5a61fc52d25bd30b6111829c985350a49754c23810a020c10081aa983f1bf440d8c07a8164baa5fdc5af0cb92fde263854497eb0bcc9fd4bdb811603cc06c4b7d803e090a5b8c56b0aad1eae1dd844f25691ea602f82488f2b1ea40ed87948f533ee40ef903e8f2b07747f54779808a01a406f876310ea1d969ac87528ec7069404a47618daa09223adc5bd0cc51cc6021842b081a19de3da80788b0707a408781928af303e423bc05725210f1e08481e1035a064a1dcc0e300920262157c19326ca045c2a842278eaa4ecc61141bd8b8a1d8a05dc5370b1102b6056849f095248ca056d247093a48d204ec3c7078a1b2a000c0bb0002027472280e922f5027600080bb013a41c4076917a813b19dc000c0bb013a03740748f450176027407480e5002e0ee4000826b04e62dc482e85792145027605d809d1bee11dc80380ed2095027605d80db07720004157809d015a06f46db80df1c16398c0a68582837b058c0ae875a815b02740568e6302be1cc2057c2cd03864d72056c16301b602bc0de8778813b036c056809d1b6e037c3ca8e0a813b0274113875b9e56037c83e4227813a054406d8cdf1fb90276176821b0162036c1cc816906321d843b282a5051e4de404e80df01da3d1204ec75b1dea011404e40ad81b602b46e58795044e398c06d87951c160bb41cc9449287a37847108bf5199d1e5673181530b07337c6f040ad81b6338c05680afa0fa03b48ed40ad80a2022c176821b015a02cc05780b101b60e640ab943d00fe0c640b782a5051e1ea43d793850f92160c076806f1fea49143ca81050272141434092471862492a2c1c06b20ba160c136863d21451e560378ff5248a041409c85050a0e30a418392328b074e147b98fc1020604e47b9905d213e012c28285070e6e428484983af0b051de60f2839d04251cc670580ed1d290abe05d8731055d1d967b980df1d8d0abe84280ed2411089e6e5819f1c1502ee1dc80010176089c3bc82af22d1140617680fb073a0c62157c2ed204a0e641358273218645fca1e8f1922f600f41578f8500be1d9420091790bca091412482a5006e1e84211844707f213cc8be42af8f2a09ac861827322fe0e64176943d1e3245ec81281a3080245e42f282af010a01ac0ed8b6504a2140415282448f2b51247eb4779817645c23b2c1a102be41c2280c03d0f42025425e93ac855f00f45be4227817639145fd916881770ee40358001010e086c17180bb055e0bb411387651dca00f413582732026414481a83990ef2401c825850100f21d24a2486911f76414c0eb8c928ef33b9401e80fb06320a94280828f195e01e23b2c22705da09ac8099035073250f2113c2ed002e0b8c10d822703a607540ed826b0f2a1d9483e8f2b01f60e7418c82a50ef22fda3b2c22703a60bb41cc87ab0eca33923d5c399002e089c0ea81db04d61e5417680fb06320a940a9821b05c63b543d58bf703463d623cac7951a5a4374626907c96e343e46be8c4c8f2b0e64176943d1f8e054c82e422785c6086c043806b044e09ac1398b711e5643748f0803d0f2a031407d907d23b606842008bf7238a0a9403185e5048e00dc33c84a1093a478c8e786071713114420d479585da021c5c487670ff64de43ca828f054a0c641c4839d20fa06841014b898d22476c25091e296e32dc40608399071d2dc61cc82ed010e0c64152828f27664de49f8875b10b23d2c3488f4509423d323bbc49f0fdd1cf603881ef01b1089e176801704d6089c1ca83991a5a437494093b4844f03d4171821b010e01ac139943d063243ec1528691051e43e411390fc855f0abc81e4501a096108c2238431087a413482290430776018c2f283f909e2124a209c39f0e450abe05d83b900020abc07a80fb1e62421490481a1080247dc10d82e317ee0a9460390e904e614049074401807a10f463542af855e2e243bb8bda855f02ec1dc827304d60b8c10d806b00021cf4874920f236e3cc401e8401210a06845fb82a5055e09142f291f708261e4c3a68079087a4822209cd4705fa080c946859f241110061d18413007a021c08181a317ee0a9418c869101ae484490484a10ece4e94410874d0e6e1a0403c83af080217bc211841b23fd0d6601e83588f57057c7ee473da1d2483c2bcd3b5059615cc61f43598342))))) (q (q (q (ReplayFast.packedGroup 6 0x23c017808d092615ac2b98977115a060c1b7898301c225f41238387047a403c860491785623c4a450c23d0bb9123e4b8896b122e226c247905312aa2282247c917114225ac48b889b091e255606580c7011a258c2c48954891f226c247496b812202342ba896b12f715ac2aa496b922e25aa4b8c57306e61b4c82e872292d715ec4b149658dde1c2248bc89b0196032406389170b120e1c2be91bc92ab060c81d495381922466017825e922f226c829848f922a1c24385856b0122022c48b845b091d245e048808b0062007432083f90929245606580c70122023435d858f0ab10dbe18e866f06dd215642a890d9016139244bc90d203e225a488c5730925243645986cd0aca24344a98919122221cc8298817122e060c37e891492a724342b288b30d9a226c4aa86711056218c4b292690a42254a4b2c89b11662434366856512aa19c441588630e2e1f1c18e905306d6060c934852112c5256635c866892ab1b842b286cd0122023c4aa882b10c64bac290895912d603844b24959863a15947ee49558122022c047866f12aa03844ac856f07e612524aac0cb018e02344aa905312e216340c1857b207524362b288b30d9a226c048808f0a4e243468086e125d6218c430882b24d619bc338897b0cce385e33987269a03149c2b286cd12322f2e4158d00923f1a0c34a490d8122023c07085270aca1b3470b8bcb0122023c070891f051245bc3198629121a24742da8ed987d24b2a70bc6cd0c42385c48c8e2b9056218c37f4e178122023c07086cd179749a44318f6f105522967b68f5f03423afa44dc89b116621961b8886491370d8c48388a51212226c1b989791856218c5e589249857022c04685710256073a5e5c9730d9a158c415489b92e61b3444d8565285225e69348521125525ce048808f0cde19c449b80e1126522a64108766914b407c45488a5005e0a9400e824312f20324017825f017a007404790a9179642f413782711c2e25cc8634bcb811e0e648604979819200bc12f808f12f22f2c715827522120e648864bcb811e09ac7b583991c8525e60b481631dda225a4b9c64300fd22964548bcb06c6241c80f802f054a0074123897912e630ac4524973854a00bc00e824712e530ae7ae808f011a4034615839b218125ce338808f0122199c046862f047a403486190c912e619442eb88390f664f8415b497991520d8c48386cd0ce649c4152802f003a091c064825f018e0e1c04790c104da4432454cbcb06c6241c80f80c9005e0a94048808b003a023c1448ed907323f1c45480e10cce091c3488683202218a43178978a0233cd415690f0a01f3b841569010915322a47b0856f20853b665e587210192031c76c8387075125ce2b589729db30a94045801d005e0e6c79082431dfd2f2e82e8ed917953dae13582691c813c8615682a71e413b661d0839b074600bc15280910116007404782431ed63b640708f5d1dfd3dae152801d005e090c04790c11eba3b7636a87229797407c82e8bca9db30a244804bcb9796022c047808d073e3b647b5900f0116023415682a71db93dae1c98f6b112d3b661c9839f112e0a9400e802f04863b647b5c1831ed63d8277fceff055243327b5d04320a623a27aec23d11e10dbe144836e9df716bc2eb4eed811e3d7477681a103463daa776cf5d0116023c75d819f1dd930ae045808f1df6068482c4bcb8122023439186b3207e155c44b88e9011602340c18b9517960694615505d8192031c1c38c0c92e725cc4545053812202342b4905ca03f15cc829500f9db60ac480f4ed98116023c0468ed9201a0aa4807505d89aa155a829c3730116023410681cc986f00740178242975b031c01681468bff17fc365436f811e02341b78c37175941463b082d6a09b21243e2504b90ba20d42ea4f5d8116023c0468edb1ffe06947ae501385ae400e00e802f04912196045808f10c925ce0c189729edf22cc33789009ec3022c0468ef19de23d8219ac6e106693bc68098f6f03463bc27b0cf6120050cd619a92eb208b1d144365043805a007409849198122023c33786711232247a81fc02d003a1b5c098502d8af615023cfc03d00f21e7c42c491981c22462812c20d074d4076370831d25f921e643c84e49ec33d840d28ee0a027067c0d08ec09def068c77b500785e208a41304ff78eda04da7fac2eb1fad3f9e3378675264d3f76337828910e64f141b44fd9845e08c43654fd7844209827e8c06b042e1cba5c4c3bb17113f1e07d83a306313f062fb840e9f77041439f4fb9811212943f74fab84f644aa7d4c5990b423a827d3c6e30e4d3e5607d8f9183ca03627c5c0fb1f0b079c06c4f81a39210f48f24f73896e107a7b2c2e9057a088c14d4409820a076c03493f1274a4f1c39993d10812096a7acd3ed10c13d3693a86fa9e971b34a1492688cef19dc2054339a82e1502198c3310d460ce27a4c65308e53d1e17683189b47368c2604f4581d2126c39f4c67809a319a79ec08f05e6036279cc2f704bd3c8e08a8b408e7f01a439f4f0f80c617941244f0380c600e277ac6f30d953b56188837101420b5274ec0d7018a0984010807e9d3707a408781469abb12bc6ae4e9783ae4e1c09e4e8b83d60bcc1be4e53a4d249b43944e378ae602a40e84e2185da0e1a6fbd26b0e49372e2d685d69b6f131428c84e69b43) (ReplayFast.packedGroup 6 0x11242238dc10846208c03a802b0036059c91f9223212e167c46e88af222a480c1fc8393025624f4100889c91bb0344066910d088e059c80685891b8201d42b58d711cda1c8a457c07502ce35bc91188af10c61bfc48148d18d521a8c28848af900a20ac96388dd02560fcc44988ed040219c44688371115d452e24583fca29315bc68651418db61c9289ec4810cc5445e1668318a22b01d403991452227179413590f4a21f14ac28f896ca21b3704850c06f00ea4282854c8230a6937066e090a8a213360c2384dc1884a10c4216882301a203340378dc11d06397c74291090b1213542b4816709f944260378425086210b474184230a69428e1da84709b83108c4118dc10a6a428a7ddc1db1f7543f60668027168143462b580cd004e2dc424990c78372064a851c42d214537062168e6d1b82428e48d900c9cdb0344066806f0e2639662c68acc9b8313c42798e6d08621b5c3918dc121460dd406880cf019a02fc00d80290632090c2c7807300de38f471382691cb1428e27984f11b821b5c3918893019a02fc10984eb09e601cc037802706ee064c8518da9059a121c1678b71218e38046ff82691c05431e06880cd00de067c2c48dfca14701bc6e1820111a1370636b8723019a02fc037802700360e841b883730156064c4498da91b8636940d08dc09b5336a46d581a31bd136a60d2819f1b5139b621284310dae12f425f80cd017e01cc038806f00ca009c00d8b691c5e376472f84f309e237144858e6d11ae1c8c1b883730156064c6d78def008a068c04b81db275939b625f806f00e237646e2810116d21b5c2708171252e06745ba8daf008a02d604b80b5023d242e0378083011236bc2438e629123224439f48d785ce0b7c73686911c99208e411890b21a21c1446b8531084601d4037802b0036428c8638e60a147108c037802b003610c421290a2a1f742cc73050f980ea01bc730842f1cd52096402882521e3158c2d250e980ea01bc709842f1c11437618c869aa1a3208c46b90a9923642a246bc90b0a66235a1ebc04300f20f5c3ec874a914319c445050cd898a4c32864c37106260eb2863c431087a19041fc91c2a147428c72f50c180ea4304861c431087a3e62860c07500de371e6e484251b8d42f62ae8746a16710c421e91c2a1631bc41af8708a15301d4037909f24861124748509f886210bc756500d80ea01bc75384312479242e48d890a9f7b1314272490b921601cc037801b00523a9c8ad826b04e64414806925892174c2c03a806f213e3ef4411807500de242c21684472143246c7484fbda1423ef2851c64107f1428603a806f213e4142398c3b10e613ef603a806f1f7a427e323846a9fab42c413a91129f7b208c84e80d1019a01d403989450b423ef48909147213e41a27dec0d1019a01cc03889470a0e3f347ea8fbd213f16240af8d2aa13b01d4039806f085a111c71a505980e601bc71c90b504ea445a828c5190a4a251a4abd0511692147c4ab505196924b7c82c48239236208a7fec26904d6395a6fbc37311e9208e41192511046238484e8df700ea01cc038909f1faa3fcc21a83611ffa242e4858b4920a13ff603880731faa427432382731ff9427e03a88e10a0e48e284ec07500e201bc7538de70a0e3a42821c385226d37de037891b1cd2208c48d807100ea01cc8f691d51fc644a421a8507128e4b7c37786f112af259c12a891292370344487c0cd0b1d04fe12d933f027d23d638992e89047208c06680d10b1e1c148f348238a2e01d403985330a624274381836112ae208c47a861d0ce61b9c392888b1052168c2b188dc904701d4039890f1226246c2b186e50c3a168c3398df71045255e2f7895704aa243c8218912a13b0334068858f21264cd48de50938de21c22847d2ff210b0e2c83ec7d31119396e1348e5aa0eb0dd405482d89c6f0dd471b5071857a0c62835d0b504e6388a82ec26f04d6432a82cc90b20a309544a4495780e601bc828894912ae259c48d8563098a1bb42d18825104e201440984e50a2210a42158e3ea0a3238482889452087158c82185a2a0a301d4039862b080a4522821c4c5104e204c98688d6a07f09ac751501f8b6a186a808c07500de39841379184a01f006c0148248a01b19041244f6f8e3e41427b6c74f0fca10c49ff4f6b8d8a1b241194f5f8ada07427aec3b1084e102a3edc49b08e20f543ed87f29e2712dc20d4eed85ee4f226c4c0c501861a3a680c103034606225aad31704bd1d9e03481df0ecd25e61e586ca92e70b8c12d497181e201fa182c06d0bee0224329821b060a25ae14787af0f921a02182c305115322a43404959995e1bfa4aac85d1092195a4a9c8631062175249bc52d0f7d24d61e989338b5e1752497c5631b1124ae2db80e116aa198a492c4810929123e2da848e921315742bd853e87e30dd405482d487bf0f7c1f88038857719c411e83030575232e88591230ca644b245bc86506df0dbc46589390d9a242445b897312f250a42b1855d124a414c49749158bca1242465c36f116e242444d801d005e254c46587090c7624d43208933048e08f412a90ac9197032c06486ef122a231c2c3892b126a15f449b868f0cea47ca463c091011e25621b7c36f112f024404586398ade124a247c63925950dbe44b848f12ba158c46388cb0192031c048808b003a)) (q (ReplayFast.packedGroup 6 0x113227ac4f50c3a01d40378f5b1f4a39827adc61d09ea3d6a7b1c07500de381e7038e0d084a3822749c07500de3d8c73f8e8d08763a4a7b1cf571d0e10947514f5b9ec63d6a7d4c4251c7136ce6dc84251b653e8672784251ca9371616f8dc49f3301c40378ddd1ee310946f14f57885e3d5a7adc06f21823732720c57501a20334038806f0056009c3898797271e4c84286858b12bd37161718e4090a715cc27e44f59b8a10f442984f500ea47440b38f9e9b8b01d430e8853238613d40b38f989b8716d496548538862187403a88af09ea1874215843102ce3e6a30ecdc509ea059c30e47918fa60e2a30ecdc300de1e4430e8f7109523714211900d09ea01cc0388fa1086e3ec47ad8f8303be214c764848b1ece09bc7c64f67819e02fc20983fd0631214e03787910846403401e80dd1f523e34429841300e63e0c06780bf00ca0c6434882a51f660b9c146485380e63e0c0388f5b019a019401385730ad605b40ca8f7510a63d9a7d4c07304de3e0a7d0c06f1b993e3e0b681d09b8713d46e28f7100de10c430e859b02da370a7b8cdc509ea187403a8f8f1f3e166c0b68f709f1f37147b1c16709e93b8e14492649cdb1d0c37f485381ca214a6e2c4f500ea01bc73684f31b8a3e3c2188f929cdb01bc21180731dc639b47329125086e47a410f8fa29cdb1874771806f09ea10c47364ee389ea187403a8f8f23a205842cd907a9cdb37140b0859b1c093726202914491db1b7c9754853820a23b227ac8530c3a01d48248dc902be39b47d484f51f4248da27ac42300ea01c48288441088e48847f884f50a0a253a736c15f084601bc7369051086a10b42818427129e13d47404e6da21a01cc014910f085610c477148538c3a214c8248dc91cda3d8c0af910e9ec7403c037842d02be3d8a807c07500de3a342cb8e8e9cdb412403a8e6d1efe403c223914f84de4672807c075246e057c7d0c59b212d39b60398435086245546e7c26f2359214e4298dc980ea37246e78fa1088e3e7a6e7c43508623eb26e4c07500de373c6e448538c3a01bc014900f2092214c0af8e6d1f52443c2168f638b323832736c0731ec610d42188e6c9ec701d47bf826b1ec5412603a9049229e10d48a8c43123c9453e8e99147888e4742886c07500de43dc43b910d085a3a8a889d1132446112c91351138882110c91f500f884601d4889900d228e403a8a6c42b086e10d49185147a22a10c42158435245144566b5843d1ab5444e7f98722a1ef10d487b510f80de383c2cd8e9e9f5315d403a806f1c123ea4747510d80ea01bc43b8ea8a1ef10c421b9252a1a340346b148538592214a84ec28324c942467ac8bfea09301d40378e611cce10b4732501186fa39c2807c07500de2dfc5b9842716dd4036015801b0dae1b541fc500582ce39a25f4cbe90ff13fce068807300de00ac9c7800b801627327dad08d086242427d2ce5f084a39927d1c26b21bd3e7621892289f133a3c911843d246d3dfe03a8073228a42748a14f63a1ea111c8794dd19ba2111c224923e9ba348dc225923a91db0684476473b8e7621826e7cdcf085a373246ec7430df11876037861d11ba246c6e84f5788523a027a1c5af0cda175a46ec61d11b9396e2da85e89adf396c71f47ed8fda21aa487c8ab0402250246ec393104601bc46e910f1d3d2376037839302ce399233cc0850cf1187630e890f02ce2372449c12b1125243e6b784350856243c30e839300e600a4771d2291cda17943d44e6da1fe09ac8aa4d6f9046443c1c98e6c921f187446e8393121e35bc0b3844b1cdb01d491b4d6f9046443c03a8167247d243e21a88dd0c3a059c21b80d1121e496230ecd6f0c3a10dc48d8fb48c3b034406680750b1e3e8a30cc61d0d7218626b7c39300ea3e7c1c9842b1f3635bc1f98e6d201e3dea736c07304d63e0a6b7c42308563e6c0398f83043e09ac7bd48dd87263e4c46e816107264794411910e91bb01c403781790846208c29a84f300ea0e4c457d1d10b3f10ac8e3421f8056006c10f4393872601d46e0806f1cc242cc224859e914701d403990112241167e03780751cc2475c039912104d6436c25ec5e5201d0e4e6e0807500e20e4c25e8f5711463fca25ec423104612fc6e0910d0726167c29a816d089212f406880cd00ea22bc8608fa31f4a3dc427584f10b1214dc46e8e6d002a00140828f630a9a3e74238828b0eba35bc04b8ec49cdb01d47b881d700e63dfc03288ed1d8a35be03980751efe006c014826b04de3de47c489538bca0b2c12348ed810600f404b87570ea64e143f78251026d237603a819d11ba3b140d08f630a9a124a46ec0cd004e121c0c98b70915f108c41184bf1b8244341c9859f0a6a13840b6843d019a01d4013803f0202228c84c922503ae13ac27880b51e8622bc0ce819f2092121c2a88194915f01cc03a9147007e033c08f876f0f26080c135826f071243dca1e91a0816b069405a48a3a21a108c4118dc10726167c29a86d702da10f422484471cda034406685890ad21c8c26a856909fa0fcc45788a3090e4342451c0750926153424088a3114f229c80281a31de5229e0d2819f1dc5228e45588a3114e1bfc2d7866d12a522be868854d090e071a2cfc43d0892111c21180d1019a01d4039802b0036403491f9223228a1624695911307f10e4e0af910d087a) (q (ReplayFast.packedGroup 6 0x10dc46b80951e7612f47a84095886e10c42158073012a456425e913e812b069404180e5007e019400d8029049e1dd43aa87690129093e0eb80e5007e040443a886704a2093c1ff840326e1235e21b843100e6242c46b915904d6440a485c43100e63c441358f0491af1c14211842b08620e8400b890b11ae4162485c705084610ac21883a1002e09ac13790d311af1c8c1cf889d118b0a94643482d885610c421b807500e63ed483690a7097a20b22d3c7591122001c21b8431085605b4211807500e6169c7da906d214e13c410f882d84d6417a2d3c759086e10c400384f50202108c2d384f1091620b43f690a8905b00fc03987750eaa31ec7888f5104d6087c78245a78eb210dc218842b000e2244211922d0e0a15bc29a43a1a01a357a0d9c1a5033e3ba2003c759000e143447040078eb2001c21181b3086a10ac86884f50862005c448811b00e201bc411817303ee169c41687d3074223146018722918b01cc8aa83a31b9d0e860fb80cd017e0e844a0821306ea4fdc46245a98fda4242003c4f503661d6421b8431007e10d4080811b00e201bc37f817310d607dc41485a70b521fb42b18565000e1dd20d9c75900e601bc0d9842d0a0e443471c852b112225b41b0870112ad22be3e78409a8162ffa0d9c4f5023601c40378173112201bc45780cf019a39dc62e88910eb244340378e9f09ea040424e88af1216033405f821311ae10244a98b7f1562019439c81db1bf606cc391495380e601bc71d82df05ce395c3488eaa921701bc5bf8ab101c603bc6dd8e5718063d9a46bc083010a36ec0d78dfa915f01bc1cd8e768fa30e442d488290fa1229e558872288131274039806f1c76033c0668029037e06c41ba8dbb1bf60a6c041804501c63924171821b0812317473b48918eb213d4038806f003600a44538dd902023994212849d21f2397c62381df0a1a224472688af008a012c6d789531c3522be485806f114e108c27a80711bb204047328759093a109472f8c4703be14344488e4d115e1dd42fc915321f201cc71780651b82087c70d82170e660ed473184871b5e038c46b873e9b8301bc0388dd90202033405f84e1023e0674109839d1cb9242e453806f0eb23994212890b1cbd224603780711bb201cc71782df01de2242623c8a700de1d646e08e64915f229c03787591cca13d40388dd902021fb46e04257808a020c08081d718f6037c3ab8753270a1cdc3f78257026d229e3ac8437086201d403988af224a47a413584bd21bd228e8f991df0ca645b23f6c1df0a1a04e23acc0750fda229c3ac90b323a11d663f68075114e1d648eb844923a11d6645388a3114e13d403880751fb604043ac8c4723aa077c77980cf019a02fc1ce8213033a3cfc62e81369e7f1fb44538075084613d401f80711fb6040403991210eea17e408f826b09c2087c86d4ef380ea46d2623c8a700ea47442ba8392914f1d643f68075114e311c779919f088e4672779cc470fda09bc7bf4c4782da1d62453c42300ea229c1d1807500de26bc06780cd017e300c3918fc706ea084a601c0cd017e15cc10948a7a01a44523acc7ed09ea01d43ac907b188e41cc453807518e601bc4d78f6709163cfa453c075007e3bcc06e88a71806229c03a80711f7e04040399069007e108c3b7826b023e09cc82d84e12136087c79fd08d087a4252453c075019a009c0ce8193114d311e3f6875900e601d413790688eb31d643f6807500e642848a791428eb3454c3ac84f50236033c05f8c470732406a623c42309ea1fb46238f3f087a11248b1875922d2439c0809047071241028b4c07500de26bc0398ccb2501439e03a806f135e01c460b9280a08f039401f807503ae080c3c9826b23ea481c3b790e7023e138410f4f3f8eb213d403a91d11e7e410608d80cf017e406e71b83188eb3311c3f684f5023601d4038806f02e2406c85090470eb23cfe1cc92008eb300fc03880751fe201cc8a180e5019e033405f826b21e60c6416582a51e7e02543ac9200a037009c0668192988f13d40668075004e06740cf8c470326411a623c4f5019a067401387ed087a311c0ca81a522c601d403789af20362ed4974502b8ad6124a80dd1630fda406c0668027032a15ac03a806f135e121c88a8722a037033401381950ad601d403789af084612348068722988f067c03a806f135e01cc62388a7203640cc820848b1ece09bc81551638fda428403980752286458c1378c61059246728b1c07500e6450c13590f2a2a713d408d807100de05c2863c0cd004e431a88bd385020221d41278736990f321c3bc510f819e02fc88b50cf84d6433a860c075003600a43b08ca098c3006c630489d819e02fc20983188fdb01bc03a84f51cc21fb444e8e091d1a42862cd839298f7069463d5051817e006c16280aaa093021c10d87329beb011463dc0df012d227603a806f113a05b4747489d8a4a01bc03a80710a2e046c066802720a231ec6da889d1bea06540d78172913b046c8289049113a257c0c18926a09301bc03a807118f636d428b811b02e601bc03a8b73135e2de263dc06f00ea01c46ef810121fa37d40ed8c7b2091414628b8d2b129d412602281a3023d02d606f80b4a01f4b2c7d9c6c509f93e961f98dc29eb715f441147ed80de01d4730851f1d1e05b47048e8d0b36428230ec6f90fda) (ReplayFast.packedGroup 6 0x3a47b647db87661f6a6d5cf211dfd300e07d8c028a2b1b7c28a442181161082688d14d222524d63368934924b15ac4924c7b89563f0262cc0e3012d312e1768f948ec701143b145438aba150a200c0e3080121fe172887e90fb01b443e47a1807a1e82462c06311891da624d876889e307b42784c49808a31ea61cc5731a2130d60f78eec852307cc1484bd38ac636da438c0f110e121d60348874860f03e4183485981ba2162427c017109d106604287110e26022462592c11892021c61c8bd3186a106462c86bf0d6e36aa6dcc71328ba4d926d9c0cd00de01d44d7871301a2390472c42578c06095a4b8c05112e12d361788b4c9b5f12e46d6c2f501b136ae2fb861f11ed36a625a87aa9aff088412f4c878c4e08f43388dca98cb0bac1324c6189c6048262ec033003e0922623c26505f23322149c0f30525300e1d1821296bb088413149738d8e186a4abc6c906ad1db63b680788bcf179c0bd4953897231924a7c21b12e5242e02f81308a2b14742628514836706cc77b900891af1bcc2da861490ef235c43b485191ae3a8c4288ea891af43dc6e8442180de03c421048c5857a17941118246915713542a9489d83da35fa448c0e309420a32447c6cb078220b62e080388f1f1b6c99487248ed30ecc23847598c0e3c4a39dc22916b9169e08b854f168113d67ea826f219d13c625884bf8a9a163225ec5c308fe198a1c9c985047a267212bc6b90d621afc362931704a30bac130421f80ba02aa05fc5270a42253a05ac73b0df5001e0388759000e02d405f843508623fe205fc07100de37942168de2817315cc0e840b5912205b4038806f000e1d6405a8dd52142378a05ac07100e610c421b80b51ff63f4c25e826b1f9102d60388f99085610c47f740958ade13f2032c4251d4100ae2af84c709c90066392926d25d5001e00384f5020222443ac842300e601bc0b68095003202fc01580b50106024c02280e300ca02e4278856b043e43f46d490a1012e38047058dff0ea60ed47e840b9817e4ce405a4065885e01cc037806521d202e471f40b58eb213d44488007012a006405f802b02da01cc03780b521423802127d3130dfd02d63ac84f51122001c04a8019017e00ac24e824f084640340b6810100de02d47058dab0112122c1c984bf03be143439f82df1ece380a05ac4f50eb222440038095003202fc850802b849e108c806816d00de00ac00d825707f213c405a87691d2a38346dc825101d6169a128c10100de169c0eb83b50946022406880cd00de019416f83a104a214346b48ea1017611c23b4c07300de38e205ac01b084600ac1fc84e1020201cc03780450ed202d4700476980de01943b4425782da01cc037806504ae38e43b4ce0d01730114041810103ae037c05c8c7a84af093c211900d02da01bc7068db90916095c2d3cf671ca9095e211806f1d2a128c04480731c72040416f83a10a1a208c1f98534817f108c0038019005603449c7900d012a22440b684f502021d64039806f00ca12142438769105a1e3c05f8e391c1a075c0d280df1bea02e63ab8755270a094409c80b907fe095a05fc4f5084600648068095000e22440b680e3017e428487440bf808a104c06780cd017e01bc01387050e460c64152837501320d940c98757065a4e143bc85a68f1f0254003889102da01bc3c7482d8826033c05f806f010e020c6d687230f270afc18c47698032121c0038095112205b4037876901061e3e6dc90a11b551da600c8487000e0254448816d0eb213d403787691c1a380c6d5849d21d203bc3c781df03b638446f4854d21f91e3e022806f00e6380416f8065051a0ac425e8dfe8ed30064243809500de1da48508db88ed3075c04a84f502021d64039806f00ca069406f8df50eaa42841288e3905be39522d4c6d70a69169e5b28de88743075c075873e873f090c2f5424f819e03349f18c0c803302543ac806f073e006404180851b66431c6fc84251be500661cf8759012a093c03780191f420b7c003889102da3d8c07581d709ea0404032825107423a042d383b1009a41222d3c06f00ca3a0472383b1009a1ccc10b8e23058631821cfc759012a093c03780191f420b7c003889102da3d8c07581d709ea040403283a11d020ec402685a70b520e7c128820320921ccc0ce81a51c8e085c6d990511c4516a60378087010a223c7238df906ba2fd41d445a7819e03340378389070639d2128c77504a24fc21d0c095000e22440b690a11ec50e7e3c9878f270a1fbc128c4030271006604a8007112205b43ac84f51ec63a4c38280191fe601bc38f8721073e443c44e88c51b65006603780951122001c0b68f6300320942140c399070900663ac806f012a22440038e930d220a0412787051eae05b47b18ff305fa10945bd8723003201bc04180891b72122474a401989ea01343ac83b109560b9c0eb809500ca006488b93a503fe15cc45542819d4a10947444251a1423a0200cc101076201345ff8869284e0a0410b8019256216a2127c07300de3ea471940958eb210dc218842b09ea005c003889102da108c03983a10b4e20b404a824f22b244fc7b384bd20b1093e211842b08620e84137824f002e09ac7b390d2849f09bc211842b08620e8421b8017049e46bc165889c849f108c21584310742005c25e8f6704de466204ac42b0862)))) (q (q (ReplayFast.packedGroup 6 0x2d5a9a5d34b10e54ec637286e715594ebe83e8726a757149c7fd53a989420b943fd482d8b7e20b29d1c3e709194e7e1f084fca73b1aa42a051f78b5e19b48fb4ca381da328a9cdc6db1e09301e9fe8c07110d4e6629085271419307e2908c1ea3ef18bc8fb53978f621f3277dcefb0dfd2846338866d14213bee93a8efaa72b1bbc31d870886731b94266858506721ca29c9c0a501712fbe0488beea71b191c97e538986c640928bec6ef22f94e1e2b98c80a1fb43f49fe4a0f8ac6283a1dbc57b076d4dee095853109f14b962bd92e4a6f319d44ff53778b5e19629b9c5630aba2bea9b5c5630aba299a9b4c2550bf54d9e1f392e692f312cc4bc938a984f01d461350f78d9e43da9abd2cb00c6090a937d26f25d5307e36f8c1ea6ab20ac672c88519c94d2e40b8540a68f206c403802a99cb1b942be8ce4a5fb14cc97e43df87be4b2a386c3610e194c469888556a68300cc01b84de992705b4649533f818a163a99dc82b110a1c9299cc82b110a1caa46ec6df11ba4b1a99ac2f904bd4b3e96792ea9deb1b542da8ef4a05b131c81653298b76090a72bc573014a395a993c30307154c8e4b881709b9f11e42464b03a1c2399c135912695f3373c57c8b029edb157c7b64b19a56a1862581cb190a3e2c0a1cfc037004616e41cf531fa63e14ac28f8a78a63f298c98ec52114b14c46258858ea42b15f42bd8a70a11707940e54e2b8d9a38aa843d087242a168484550878b32165c8435089a112484c2cd9218a617023404581ce9e8b143408080891e894c26174829ca60314c497ec3630e1d4afe2b892bea5cf15c4095852f09fd4b962be8aeaa10b421439352e38c36185c96bc4b725694b562be85210f1d4b169548242a57f14c495948258a32209295bc059015548ae915923908563a82959c12b09fd06a62b281a8a14315ec85052af8c4221de43b8692a54f1bc42989308a54b1bcc2e086caa543016407a80aa939f15742b289cea0a315bc0529050a53b15742b2899a98531b3461452918ade4a3e09584fc98d71b346355287888a10fc2199220a4fb4b34975527ba4ea1be25e5c6cd179549e62da8635259549de5a28618a4e315944d152638a5e13e292cc4b30d3116767b1859d0b26493e1c6907d25fd3d8e9348e9710c216547b1488f8de6223a926c3032519283e2ae8a0ea4974c4c37d52498ce64f82923c66d1e9a24ca1c8c2fd07214916338882a921b2434499493587a624d4486c90d106d48d63908496a4674aac49945cb8b9649f2908c52507a61392907c8330f9d482603183f8a3ff19d43718724a3ef08f493b51f3841a072a8f1c6470e1d478607980aa8c2b1ab43588614a3bf463c88651afa71646ae2598692a353191c299870ea34f15f439251a5907621828d1c66d0cde27828d0c6dd145d33ae2f685e907ee33aa8cfc5651055466e310869aa32f1484532518fa7b61a6a43bd4410d35202e414881510161b94262857d10ed3bce2be8ef29b030d846c051878c66291a43cc6d110f14616378917aa2ff4b1c53b439183ee0e428bec63b22f70d8438451798ce61a5a8b8c2fd0d3145be31e869292f30f244bc516d8c821a4a8b4c6351f2a186434c88d70d5d0f2e01b80230795458e2d886750cad454e18c8f10a29f3c8430f43cb87960ef41cf49bf8a4226fa8a6c2011781445e33a8a50a22b49d437f51138a6a449a7cac5b50c6a17a25e9c63b1f2920962be882517a5443e231805708d54436259868ea1fb2eec44650f98cda1d1a87bc5af0cda43c695585d6a1d305b41ab49558b5e19b44aa4d059a0a23ba873c1831371436e0938038a1a322149fe50cf81aa0e12863c2c5092d42a601a938aa14315f45924cd18ade0fd46684c078db6301a846c371190141ce36686cf150d2536003894c9277001c49d506984023a5a4a5c007129541663668902a0a30fd424b5049806600d415180d727153f0606980d51f81411e179904183d60e0a80dc033168140361f48c38a01307dc1c64b3f967e4baa7fdc52116292fee3368bfa9ff31b9c3934ff3840a036205ac5b10dba02d27edc4b305ea3f027eac231044617a27e9c37106260d741d24fc1854600dc9c544098812221a7dfc3e9091d3ea61e792ca821f07a408781949f4318dc2da8f9499bf149466f8f809b8718dc6e14f998e0a38127cac6ef0c292be6290852b15f13e0626389089e7729345248a55098e242436d8f3a90ef139428884250b45214643b88509edb131c7b68bf69eff49ac9fe4f6da5ce13927b3c57b21213d8e93592fe9eaf03bc6514f519f02399a79fc02304913cee97286fa9e431ab43914f1189661a5a2f3c5e702f13c167ac92ea9dff19042f44ef78afa1692779d3fd1b1a43c2776c6470d353ba603184969d4b4ff453b4e97995e49a274ac3f7048217aa749c64307d2119a744c6cd0da229ba72cc1e101b1395e1fb84969ca720ac4318bfe9c9301a474b4e478a4a149c5884e418afa29da4a2c007128906a610081a89c7f01fc0b94e1180fe05c2705c5250a322962701c22905e20a8a6fdc36502e937e60f082129beb320c6ce859b1b153756a1c872698ff37542cb85a118fd3416367866d0b5e34126f4cdd51b09378e17a86969bb3149c28c8a789bab31f42cd8d929ba30d9469a4dcf8a4a149c531430585ba0c126e0c6e71ca531860268c609b6f) (q (ReplayFast.packedGroup 6 0x1364495857112e206bc0da8b4109fa13fc0f581e90d7622e40b8492b8daa0a4c1cf805b048613642b883050b764b2c4b8892b21ba353c36a8a810af62b343914d4f8c422ffc43687d3212215c409581cb20124b92495c92b09b215c42c38d4f192641748de492b89b218844954d4f8ae2353a495cbff10da1f4c2b88587125604ac64981cb03ee46f41c692e4925715c495944d98ae213549474305873e15c414992790daa1c6c0e181bf06ea13f427f84c30d761b1436484d509ae136428b85eb2596501c310830512561994237867326621cac442888d10321f4c7a2890915e541762bd857d16550c1620e905d060a3214246938b0d2e035c18c430580b6090c11094070b0e25c445c817106a6051c06980d503a650f49c59183238244748b391bd236a46dc2568304a2d74f841c548b991720d928b4c1bb0e4543863398664a0b31b949e9494586a622e60ad835a87a30bdc130439f95f2438482c856d0e2602a414992790daa0e7c04f88b908f2251418c872301a60bb40dc83d127aa152c5bac5352111251602d82430ada1c4c4b889450a6a2dd48a9c6971acb0bec3474b7596ea42224a2c2210a6a4c1c6b248b98ada12321cfc29324f202a487088b920b20e7c04586d50bd61b142dd80a522a611e401c86c50ada063c2a986c70b1e07c409181189173251445c51538ada1c4ca028556a1db12d420d50e1a0b202a414985b70bd612047265059a0b20e7c0548293013e43827ddc50d1f7543862b9848d2716035c8a950dd83e6163406b8382a0bb25e4246505981520a4c93c85b70bd64b2c726846f0c42501c33286731e763f9e64b872b111a1f4c7a2d32713cd39362db8cf10cd2088ca0b439f81520a4c1cf4de388fa12326b2d135232609bc73b4a958af62a524a5ce55233210ac8ce494988523a3a3c8c18d0aa50a4e05482930c6a3e5402e8243013e437401b80d70d164ad48b4475f8d764b8a19fd21500310cee37994030d950a4e3c882a505261a6c8c78af685271e44152805d12e21b542ef85e5067603d418c8573090e0fcc1f180cf05d20bac176800b0e46070c149805d12e2022c29a8af923760d940b9833f02861d7a19dc48707e60cec1b2837f15f214d48dd47959c9a386c82e90ac86770fcc2ef805d01161b5419d807307c6500c2b98795069e252417b86cb20820e0c13081f30066155426f47958f220a9419d8b4d0bca14d457c919321da0a9c8b9434590f219bc546433b8f2a022c02e87910bbe179415283e3129215cc29a930715f2107436a894b01c2378c4a2833b068a08cc365803909ba48548d8494b92e21b5466b934d03ca359467881c326f1252698d86968f2b01743c885350ae60f8c04f85e50bbe0a944b8808b21c21e544a29403046600e4091814327ca0d6c0d786bb023125164a29059000e25244a585631fcd1e5657c897116060a9414f80d708360b6c06989710b1e46c4844815f035e054c3ca8f44a1c325c404586d519e21a143439379282e3c4c0e182930052359406c4de3a3164384153916a944329141448a8c8f2302a46f180f506320bbc3c886929403490c84f9256914710bc2248e608f2325c4054805d1bc603d4243831905d6002c17480e105de035c06980cf07c60fcc2b982fd0daa18842ef85e50e4606e40e18293090e15cc2c7855500ba25c40459415007208cc19383650f22288450d857b11451e465ff8c9710da1e445004de39bc61a6a50fca0b0c56287aa0bc6690d0e0a6aa06c5b70cd24fd42f44de3890e378aa02c1b90e45500e193940ca6f350143914de39bc61a5a8eec1f102f128069bc8a009bc702a46f191dd0bca177c36a8cfb07c601742b989712806035c06a84b90706303439181b903860a4c2aa9417006614d457c84df283a099498b83492375507629a8233064e0d940bd5417917201744b8808b0072505629a817b27ca0d92a01c05d0ae622e44b8808b0d1e0be417d8c0d0e46070c149853502e605ec1b2833f0ebe4f960a181729bc747740548de3053d02d636680b4a3bb17942ef80a900ba022c36a871119e219a4342868717120a6c014857319f6027c39180d903860a4c80389711acb074c29a8af927ca399c8ee918b23a6449c8f2806701ce022425182df1ac93936a018e4ca81b0ca401c540985f20982a02d31b181949be36d926e80331b6c00c520b8e5250e41b65117a7ca05ea7cbd11714a53d16905920324263fa47cb8f451ced46c688291b104d2456aa01c27504d238ba493c18d040a072a491c9230a32249a8c6ce6b231a09bc89554019c16299428f8a56a7ff13342c2930ca7e715c49338039024e13e29f6c1d1039e08145a053e98aea10229f2c365166f05140b9472b8e563e9c2bd8b36a7c708140fa53df815224426eacdd506d93936888905d1c9904363dd88868217042c08686caa76314cc3834ff38db64ec27c7c5711f1e13e2105c20b1fe54f760f28382941b283488882731c994f6e2b98494a7b31b541ba92818e224a029ebc25525914f562c78552a69713742a94a0d84e209ec717440988124502503ca0d0a5214745034a0d941a148c5024fef898e157c9a54fed9fde37742188fec9173001c45c53cb85064f2a9e9c6e316614f2e237865ca793030c06083848caf16bc32b4bef89662fba9e1c3030f214eee1768384a7731bcc30b53b78892) (ReplayFast.packedGroup 6 0x15a40c98552921f033ca1980cf1b661aec4b38941121d259e6d980cf12ce4a5c4b680d1019a01d4038941d0b1e3f0c283909892cf033c35d894192da145c64d935a819f033c411943b1205033e6d9943b019e033403a80730afa25b437886ef070a259c003941f0a6646ec90191350e0217d490d493d9282208c2be893ca8774e6c2be88e0899f040426785129e0b11bc3314db39b6650cc7ad4c9b8ae2326a6d9cdb31eb61b6478254378ad6154aa1ac1830df950ce2909432a4c715c40959262a867001c4a386bb0a2e1efc05f5431898a14429e6c521180d3d6e4818f5b11c1080e0728203279a01e26d9c91b1b6550b62b68c809b67257c35686bb0ad636ca4afc57d0af6257aa14c007283d36ce6d98552a83f15f44a3541d8afa25b26d9cdb3019a009c391941586e6064a489c57d122549f62b1852724f950367fc810d259150166d085fca7c3143433b53db863a0cca9ead313046a0a0c16853d386261a6a9d1c3130d294dee4319379900a3ef29bbc6f3038a1b1c1ad4fb39f6617aa9afc74d00f1123e1f6848ea6b702fc28c895aa6af07cc1c3534d9fb20a8a9a5c613281136de24e8db6815b15d4056534781524f6a32bc66d0cad4c6e2b8937aa62719b49bb52ed8ade4e8a7edc65f1fb524ce3368932884307cc210476381be1d8a8c9c56d232535862b48d608e7301a439c4ac9810a2b22433c43d008601e233bcdb708624ac44338015000a19da922c6cf24894b962d18d8d0e510c2e188830b01b14ace20291d2a51f0bbc7c55259840215942d24f599eb21bfa92bc2d905ae0c2c15151f38af64bfa8d8c665169a187a8ccc08b01221252688c08d0122155a4a4cd111d06252475451878d161a621f2c5b907ca4b2a56ecadb0cea2b728b2d36f181945869c0874aa0b31b6c82c515f83e60e0a0e2c6f30c3506c60e281b10ae2286a870d0bf05a943162dd823f0bd1229e70190bf0c2d0e6e7ea82a2836306c41ba81c507363e5431a823f114e0b5434c90bf8d061a2c151501b83c22d027f3d11d04d639721cdc1c50ae6125c0d881c506ea229c16a839b0bca4f7c34c92590cbe2eda453c1b1038a0e6c36a8b3d0ae60dd429a8af9114d0e6e2b983750daa0b647c083150e560fdc03f8f6d00661c8c389839b16d2057c9f64fdd886e1e827c0c2d705b217ac18685bb0b6e0a8a7b6c2d705b20c341514f6ba68e3e027a2c68722ce1a5a0d8c573038a286c0d84dab8aea1ca20d8caf90361337e6a7869a8497215c1258782978b0a0c0be836c96eb0f9426b84fc95e70fcc93c4a1f8d0619920d8c1b10ae6071450dc3f3092d1cae3888edc868b0a0c87041b18ae6071424b81b10e560f3c1a289e69417158c53743459d1229bc2b183450d5229147ee8a8c92571f34993472b836224ac2db8a0b21ba17a4965848100c64fd433286830ce6286c3958a549437280c50f8fe6941715cc0e28493127616dc0d8892b038a11bc048848108f62bcc5ba86970d0e197c6d581c70236282c29a8bc4922f457c48b90be9417284c50d8a0b0ac6337a6d5c94d04152dd67a391671e8a16349708b7495e7120423785b70bd60f3c0be8f6b0d221a1c32f904120362bcc1818dab22c12bce5748f6d15e5406e5098f6d14353dae24085b70cca1a5c1748f4720360a6a792cd890d310a4e04882929e3719cc9374c598aea42425e2cbc522ca3c9415690d4978b2f1415382b11e352f1678382a9218924ee2f2849687af0ec41eb48b988de124a447c857181a22e43d643cb8ac627e20d8c1b10d3618840d886970ce64cc219fc5731db906c64958573038a06c493c8f9507ee090c01483ca836306c4495833f1a9e1a4a0d8c1b105fa188412743cb89263e5493c83f7048608840178635178a2cf451083e30b6a343436a938f0ebe223c1e583650a6a449c1398e668797223c1b2853523dd06c662c81c5205624ac62c833f1276462c6868f451e8e15cc0e28091079646648c391b101f64cac38986d5092e395c39185e50362163c8c985531ed600e28d8d21b02da46fa8ccc92b1a1a3d147a385350b1e42228c9c18f2695462e174829e98b324ac686833f0ae6071462c8492a2e7163c2aa4d0d81ae343219fc33f05fa4c4c66e516785d20bbc332433f867e1204678869121b93cee2db8f950d063d94332433f8b6e3cec2f48f650cca19cc19f4f3b925618843488cf108de3cea395c72b2786223286ec5b70bd25034804c0632595247e31a891e9e8f034c9af4f45990a3d1a6a7cd89194d351e3488cf09a1b031418c4c5987964e2a125d35304960aa43fc4be9809231625e2c6c7044a4d5a5bec1eb168128860198b7c92570dcc0e286d50ae61c8c106839b839a07445e28c0c85270ef401c41cb86260b62056c4a50159071614986d506e607142b8872312e22da40e5839b25da1b042b881b51a19072e36a83730ae2066c39141c5852607142b981ca89b30bcc15143059442279a0e5c37312e21b543918b690f5a30341cc839b10ae0c1426c81ca91731c449a68be8860b3034388830501520a845f4439f8ca60a3a0e2c29306e625c436a839f038a1c8c5b484d982ce2be4558439f852615cc02d83730daa1c8c1cf80a904850e7e1b991f3060b00cc9ad8c0c85270e7c1498305117213643649290917315c436a8d470bd51366054805b073e0a4c12180330442))) (q (ReplayFast.packedGroup 6 0x3a646de8dfd1c96128c1da865303b614e475786111c7a0b8c60492e4929f188430d887d20221c242ac859112ee15ec734455990fa02440468621295a156435d86c50c36404438489068f3b032c063858f0f391fd61da84a308524424206479d90fa0244047808d0c421e746f68e451bae392c29d894e8f3b1fd443e80c7005a1e740a380910686398a4a7c0c7005a051c048808d0de60d0c1a681c50d8a156438489768f3b226c1da84a310fa17bc063802d1a021e7423887f327424f442068429028e0cb41a6894f1c651e761da84a30bde031c016808d028e369c3ce87e9081a10a46f9853b1d09340644d887d0bde340443e85ef1136031c016808d1b7e1f9c3cd8da7028d36fe1da84a30bde031c0168411028e0d0c2be8e689b4f0cb41a6894f1bd614ec71e4d01876a128c0638031005a007423887f327424f4420684230866051c1fc832d069a414c4a78e3b0a6225da3fac5ef113602440458031003a02346e98da71bce378429d84a903ba0ed423887f30fea4e843c28411081a34042818423085236fc6f28ddd1bb713cc1fc487d9136241ca558bad10f9302603680e3181121f62f78091011a39cc6f894ad1bb621f473c54ad8196031c2c7487d876a128c29d910910f952ae37793518c4245ea44dd4ab113652b22c8c0cb018e1642808c0c9018e4d4244dc6210dde1c241b0889b0192031c80854ad8196031c2c78e910afa25baa55c0c9003a00bc1308e3504da092470f4d7b819603245a4868e8a5b14b46bd54a98e420fa432184970bda529e9da869a865700dc01a832aa94b15bc1f98fb2a94700d426d909996e242642a849b18aca26c293dd27b126552861ba8b6d81520c4c944937f07522db41d2549f811e0244070549d8b7608fc67d53afa75e0e32a40c6d5290152465c394911b15526e17d8664a8e3110c22484371abe51c46b5549988623282a4bc57519d9525623d8662a9271c7c047808b05aa0dbaa48c4311aed523e2188d70a533153494c548d8e3a125a689c0e901ce344aa45d32b0c2d5226080813aa90f34a4a42c49d0981520e25884b90cc551e6a3c86d31bb132ee0318cbb07f152061658244a8ff32a42d08c5aa8fb1d14420547b87520d92a3cc6d714c951de36a80550492088c122871f12e22cf416a54758b4234c2a39c71f08b20c1c4b882d48f6b1ed43b6547180c6517aa37c441088e357aa36ca37132a51ae0c18a5aa8cf145c63f8c790b3216846c3546581d2219a919c66d2465391e7238b20a8c7391c57e546180ae3042a2fc6d50dae3042a2ec0d5253d516e3698906a8b3411434940d1809a0342688c71d0d66032c68885889ae7141c2828d72a8af1bcc1ad53698dd64da2a2acd4318ca1a5297cc6d706ea4be2a29c23d1e85514617b8b54a51f0f242a5938a913b2dc444e8550a237388c21a90f2a1af15bc1f984f6a08b12e49474e298dc218a4a16904517fd35be86b8d6f1c51435e88d826f04d6435a88dd0bb04ea446a7e1c1db03aa07747e1544b80ce512aa26c0e72899513e38d82d1111d513607580ef1c19512e034806d1bbd510636b87130ad21c8a8a0c57b22814b7639082d4a0033ef426292dc943f16f450f4edfa882400476f54438d061d6aa20c1a51dbd50fe8da85f5223950ee17a82a2a8671baca16c25527b51f063e09264a83f15bc27f4f778da2159c4154f69804601fa777cecb1ed206847bb4edf9dde067c76f500183464002a0ec23d150d4f56516823d13a54b1602a92c49233246406c537b808201e29b6c10502711ea695487a8a6b70dcc0e652df8a6e0652301c6030d954a5e6dc8780a43700f403c516188de154284cc1ed03253b6e04380851db542263ee875ca0ab015496582489eff15ec4db4f5da10e4222178c22905e2097a7adcb1d0a4e2cea779c4af07860f32736c2571fea17aa6d9c4ad0942168a19bc06900d60cda6c8c48116e1350e17c8264991f15dc6a147438e8623b2637c49b09812e2612e824292eb131428e8e6d09cd1c9636e86750e4925b6389942c92cf1c44640495f8ade125a4adc5bd0c2d253678886850cc5251e41f8888927b16bc41a884927aa175a491c371191d246e28e8913a6f63372487c1e10325240e0f2936c91cb4c5c13148e18c1e2e22466c03f0206067c072818922c201e2455c49d0a0e3d72449c5bd07991db625183b5081508c614f829b0462198a1cbc3970e451d960ef8c6e81a30ec421384e307a9033e624876510e903362db8664817f15a4455407181ca21d401f876c800f001c7ad88e10a2e301a00dcf7f10c1001e00d943b0036001c03a806f0a4202fc0668946803701c400d857d0a32208c4ad894d00ea01bc066c3e708c9006e003801b128e4b7c4b64071819a006c038896d000e4b7c4a3407180e201bc2be882302e607dc779895b1a5625d42ae8d90819b046c06688e10afa208c9ad857d273624bc4ad40cd819e257c41180cd12da001c4a3807500de4244310846a819b033c4af80d1019a163c41189030a42224c47280cd004e06740ca905503062332067c0d1019a163c26a85690aa603340138c9b0325006e35d890f00364c6c487882312be1aec48d801b0ada154c0be86f11226033c2cc8db30dee24f44918941a7de504c3e6838c803736cc067851700e201bc94b8173121e208c4af891b0d760334013801b0262) (q (ReplayFast.packedGroup 6 0x17c466548c78daa1b4c36b8f5b04da33623bdc77b16f51e6e28e8b068ef70c4c00f896302862d2c01a86d50dae231c1fc877b172e116c5b98b7f0a0e51e23bdc79b0ef60c4c18a896302862d2c19680ff004e00b434990451706127c0ef81370efa200426080e30b2e2d0c5bf80a902c2250a463c79b0ef60c4c18a896302862d2c034832d0daa31745ab80ff004e00b4019830d054a2dbc02788c7170e1a4c8228b8303be04dc3ba875507722d0c1608b5f010e086439983b104da2dcc9a58b5a918f2dbc4b181431696009c01680330d5a1ad43488b8b0942231c31e826106b60d5c625816d08ca2dfc25a94790a0a2e0a463c96302862d2c19686d50da619242f788c716e60ec420687e10fca1d5495883b916ca2d0c5a781af1bf1231e0a186ad0d6a1b4c36b860f06ae05b457c8b7e8f371dec189801f12c6050c01a86d50d5a1ad436986d70846231c1fc864916de109421c8b7316fe183c874477b8626007c4b1814316960cb436a8c5d16ae03fc01a86d30dae2d4c4ad8423118e0fe4324869103ae04dc5b785ef17161dec212879b16e6183c5ad82e7042e096a4adcb5312ba256a4b1c6d306ca2d9a4aec5a116fe059c5b3495b96a603b436a8c5d16ae0c54186895b129e1a445c584a112ba1ff4260495d97162d1c01a8027005a1ac435a86b3054a4ecc3aa876316860b043328b5f05ca0864147865316ee12c495180d90a9a050408c495b96a625562cd8b8292731b5462e8955008224e24aac0e90daa317403c8751100225546ce82791959255624f84c0929f009c01686b50d664a7c0f881ed0231250e35a86b30426078c0f08118927f511c2604939807e2f42453c3150846231c49c88a71b16357c6b5843710462dea48cd0071fea0b5a453c93f123224e446384230e3a1c7c3498b7b1abe51c447882d7114e124a49fc8c71b1524e646389390886362a49cc8c712322dea490c6d306ca34ea48ec03700463dba48cc8c708460c5403f80571abe231c6c5843f1b0a05bc69848c7918e10ec21c843d1b2a2e1c46dc16f1a75231e21188c712e2236c4788d6708922dba478c05d28bd236ea48842f08922dca463c69308461c7436a871f0dae0c3446388c309260b5c32f83bd07f2008415148a78cbe1ac435683bb28be3c4c01088a6918f359c224844516de358c0b78d2691871c7436a86d700c6124c1de83f88fa315943e848c18dde22de341895a8817005420548ad915a4394895826b1cd522b6456827304da386a456d0ad04f238ba44dcc6505e2287a44bc49f27c11e4e506918c8b1b415c1398dfe8a7309e41368e0086fb16342c480d884ef04540c940c99ade09dc1be80c91ade09dc1be8e1884ef35bc13b827904da38b2064c2711c29007600e92d10b0d00763498685231e1a6c29c801d0f2607b406c80f509e203223c9c5870ad61a4c2c384810d0a463c34d87110f263202449c36106a10326815858c803b0074018949f01920fe243ec0f91047015c03f47f5887648da3c9c5570b1e1aec36280c10e1219a41b187928f3b008401b83f88c9f3a8421b92388a7350a44114001800218cc327853911b51c3637b85390361193e000862f11e11866047866d0ce2230c50f88c08bb7131428e84e6836706cc77745418ade0fcc8cc4001912e000229cc09101160fa42484001800214e406580311126164229cc5390a8215ac2c4c0cb018e024404691728a83260c06580c712ee16344ae857b0da202440468541115a162449c8183209e193c7f74589915a022c016801d011e02348148f1d034604c47c345418122022c48845398002032c01883cd0002032c048808b16921eac24840258d9e2552000c001120e009437893508193032c06390530b11009606380cb0b1e0244046897b0a72009406380cb017a032448c82730a8202341c29019175a14e406480c7070a09cc01280cb017a246404891311f9e44bc29d850d12c5150606480c7208514e631090b1116d0df6139827b04f242aa113c4cd0a81020606e879e800300043109185120d000600086210102089c05e801d1f7e01fa113c8b7019603240638025017a0df448c901f0dde0d9472e40818002527c06592ae80030004040822712fa189c4c086cf1242032c06480c7004a02f4048808f011a188448c86190ce6287c4c186e70cda16bc1c389390a723fe418e8163110a46dc8da911d205e20c41368b9f0fea176a2acc6bd12e514e649086e70192031c045808d070e22dc4a193af03ee071c7b088ac844f02f400e862100fe4bd429988c71af61a4a040c0010c42241c37880bd003a01fc299870c8003000429c80c9018e1884040898121620e0c064801d005e09841248e3104da3872040c0010a72226c31085f50c4e0324063802f12fa42c41c182611c61000629c889b0f3a17d4000808112fe032406383870ab10206048808f0ccd000648e86e7019200bc133806d0196031c048808b0102023c04686730d1e192c00084a3070e22dc49f8ff9275e36c46f88e43111a06840ea80df05c61f4c9f89327044d1e76064802f04ce031c1c38e308b23024404786688ab30324065808f0c961a3c2ac8e430ca639f22acc0911ce514e606480c710fa14e437983868a7315642c8879d10fa226c06480c70c42253c1c3917b0b7a17bc048808b0102023c0468977130625bc283850f0a1a) (ReplayFast.packedGroup 6 0xc4c0cb80e501ba316ca1e8b98832f065c2078423123a0b2c64e8ca911e2526248ec4230e3a230c654843109262d1465048c388461c744618496881f0c3418982a5081e32a4a1e879f1771103e0cb813b0dae0a94207894f123a31c45d987a1033a06944858be4923b1c741528493123a1e7c5cc491d8daa018c1248221042a00a436b82bd123a04ec152897d12161e7c5d28ba1171e0b8c01f80790e921d443d28801051e166c26089730c962efc05b8b95254614dc466497d8daa1b5c38e871f0da60c4c152819d039a1e845d28ba112e61ffc9e8827317862eac3488b9706ca2f1c5da832d10fd25ce2cd84c1177e12640f68896929f1b5c62d8c9d173a1e840ce81a517a224e60308130881f065c1658c9d090e065c1658c9d00ba04ec36b8ca5077201e401f8bd1015204c21dcc49b1b45065e1868313054a010c1dc840f059632a421e80790e9a1d443ff819718de32920cbc2cb195204ec400859b195a065c26084a1196a254c64c41978a6e153461781d50dae01e4466874917a2065c02c8131033a16840c48cab020a053c5fe440f879e52321dcc04318b631e4a1e843d1732103c1dc48978daa1c7c18a8bb11102022c809440fa6be1d5a09dc6d518ba24e444b815f02ce04eca3f8caa827724e444b815f081e25f436b86d512e6007c01a83f912721b4c189889702be108c1b2832d020e103c07f813b129d25ce20783130da6225c1b2832d1272057c084810712fa253c4b98c4318262d94958874f28de4dea4bec0e901ca31e24b9c3130da6225c1b2832d1272057c083840f01fe253c220813ba6f61d249ac897f02762fe42d08c1c929f0c4c369889706ca0cb449c81670212041c2078c4f12fa30845cd937a912f103c44b80e91a61225e49c8107081e0c4c18a86d518ba325444b8027005a2ec44a780770da61b5c0bc8c091a61253e0918212912f035449c81071816042461e86d518ba32542078077004e00b4019871d0d66348c0f98c4b1a6e154c63480e502f2225c6938973129e1d2410b935919862d941968b60912f039401a801f0daa1b5c1fc844f1a52225c698494f881e009c0168939020e1b5462e8c95021230f46918c4b18d2039460580850082019c07f803512e61d243a793590e5e253c3f683b3034234a46968bab079a4b041608a1e92e7219c698494f83b64ac43c281390aee062249cc40f0daa31744a78bd1007e24e24a7c40f008224e64a786b50d66050408c83130da6103c03b81e102e20d9419681d312e603fc36b8a0d0a6a108c49c80791fee3072593d34b164d24e61868033129e1ad43598141023207ac35683130da6103c03b81e102e20d941ad826103da108c31e8938929f25cc20786d518ba00cc186894f0286056c12f8bad992a09ac661494f8daa31742078973004e00b45d88a0d0932253c6548bd1007e2eb42d4c6d30b51253e2078973004e00b45d88a0d0da61b5c4a78c098a6a103c0208499175b108c5cfcda300f1253e207804101fe25cc1868027005a2ec45068035003e00cc18a8c1d173e1d249ac8bad181235ac3f68d87129e12c431e8d7d04c202241da8fd119a9302625b84550d252eb624c80670daa1b4c36b83f91abe09e46c586910c92363c2f787311ad612bc25a860f1afa361c66a81df05ce3ee25cfc40f006a007c36a86d30dae4dec1358423114e33541fc86490c1e357c2158d6a941b03a40728c7902da34c24b9c983081e01dc36a8c5d062632ac3bd814312e605da4bec40f006a007c36a86d708460fe46b1843d1b0925ce1358d51068233623bdc6d31ba1103e00f8027005a00cc18a830d06261dec03f840f0d220c1c31e846104c225f45d88499141a25cc4634a0d81fe1b4c1b2816902ae0cb44c18d851ae230846cc8cd918fa17dc17380ed03ae23dc39c4983a8f225fe36986d70a321484537497d8d5a1ad436986b30282231c1b2816312fe0d6a463cd3f1a6a302c6948cc30a0e17dc53a440f862a007c3bd807f06261b5462e8027005a1b4c1868693118e1a2406c8141081e260c4be8365192a09b466149838d26050434480330d5a1ad45b08983141a0d540b18169129e2dbea338de8941b00cc5b08027005a30c41a08c4b28ce34d24c1c1410d5a1ad4359816f02ca0d544bfc1eb0231103e0e985ef084603fc6c58921184a0cb409b877d0fd225f43098d77093a103c20685070762365422e8d6692fb1ab435a86b328ae0d5c0f581630231231e189830d062a1dec3498027005a00cc35686b504c2231c490814306b60d5c6128c3102de36746ca895d8a0a51e2463c8c7061a00cc13083130ef61ab435a897d12fe25740a1816f06ad2576189830d0066098446383150ef625f44bf8693004e00b435686b512ee0d6c61889810bea300466c895d28f1260660b8d711ae651e24bfc6d306ca34a42fa8cc292fb1a4c01a897a918f1a4c01a88c712f712dc1e648c78ef61b5462e88c712f605bc64a497b8daa31744638ca10ef61b4c36b8cab1eb625dc5fe850712b5231e18a877b118e007c03f86d508ba05bc0ac8165129e349c69b8c0b1a5217442868b2c918f0c340198261062a1dec4bb88c704da332a4bbc15712e70544634896f9a62168469a48c7918e1b4c4ad895d04da30024aec693004e00b428685071b2630c46a8495b8c5e2cc24a1c9430be617d46bc494399c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e25a8896808300a4369831300820cb41b2896300960594a3a877a80970c4c3698041065a0d945ee82a500962eac01489631a621d8c3ae880101be1b4c1b286d70b421dec29a84570846521a025c3130da6010419683650052258c037831500a2260c3bd88a71a4501060fb80290626010443f804b12c601640b8834116d501661898029009621fc5a58b7b12c621c4020807302761ab435a871f062a0c340b3835508421dd448c826100b200dc24c83cc8eeb097459344218d5a1ad443f83130052012c4b1887102ce0d545a58b7b008201cc09d871f062a2dcc24e805912320974210805f0ec1108602083130052012c4b1871f1232097443882d7217e1a4c31e85a880b3075c07686d701160b0402c81b516be2d3c04381050e720b945c58c3112a9012e438816500821084438816f10fe1c7c46382f116c2302c64a8bdd05ae339c10a8069020221d40258971010e1dd422b845d0e6634a41d88d26918f0104438816f10fe01cc38e86ad0d6a0c541aa88a700a2230e02b8496914f05bc03f84610d26229c698859b1a6d229e61881f31a21108602a842090ff21c401481590f4921c606786d3062601041b283410f3f260c6a8413d896e04f2210c6d5183104f69a58613006e0f32020c0290d5a1ad43698313054a01045ad813d19b2330c1b2816302ae0d6c5ea8c0128f21de428385051742332c66d897108421164349413d82de330a020c029008204f43cf87a582b62d9a3cfc0290f3d04f6020815912ed033e4c18d3480830a9402087a5019e04f40b78c0b0ef205940b78bdc827b05bc5d540cf8f4a010418982a5027a033c0b19474827b1ab435a877b027a058c1ab47a5808200a435686b506260a944b18b4b16860d5c3bc8b4702ce1e7e5bf85a116f5033e2d080ce881f0b9c448413d977a30843bc8bec819f2ee45f587791839010601486ad0d6a0c4c02080cf027a0d5c4b1897108ae25ba09ec6b50d620b2c16082330d5a1b4c189836506b60c5401482cb027a04ec207826d170d103e03a808b0e3a01444b8845300720f0c246413d80ea022c5ab8bfd12e2115c655869328f214146188cac819f010435a82cb058207dc01486ad0da60c4c34980cf06ca0d6c09e826d16ae05bc2109467195504f65c38cff184a362c6bb8163010e0b8c0eb80ed093a103c5f840cf8d5a1ad41ab892104da3252020c0410d220b0401486ad0d6a0c4c1ab896312e221c4230813d118d010602082c10d22229c014879f0af204f4067479f96962d7c5bd879f010e03b425081671c9225fc5bf413d80a251ca067c8a70daa1ac435686d30c3e1924067879f08c2260c09e479f96962d7c5bd8b4703ae021c07684a1081f040439c413d80d633e46b88d851842021c43f849d01da075c9a740cf82c6059c23240418d2200a45c5897108c2260c6cc402982761b4c1898029019e0b0409e8365065a01041a08343081e1e94348826b0f3d229e17182e71a051e7e0728067197230043cf8cd519c2021c0eb92b127511e9620780e5027a0c4c369836500820d0c1a0832d019e00a409d88a726f61d249ac826b0f3f1b5c600887516ca2f5461981b500b1103e09e83130da60d940208341081e00a41358c5e8083103c636813d0f3e056c607813d0f3e059c5f080e500521e9410c80870d6a1ab418986d3027a0d943cf815b06b601cc19680cf01160104033813b0daa040443a877525621ccc3a783af00f2108c453864904ba183c01c805d1a9a219c2188d5a8f4b1ad435683130da604f41b2879f02b60d6c0b3840f065a033c160802900821b546028bd718c621d407292b10e9e01e421188a70c92183c67a843119dd1e7e2078c6d1aa216846a6440f827a05b406789830152300c0f28d50832f523c6c2413d827a0c341898197040a0e0c6914197827a0c54189821303ca348a09ecc6901ca00a406782c119ce0864033827904d634ec661869100e634c469f84a1032e1d249bd8867084610c409e8d26832f0b9404382a50f4a1fbc14781d303b2194c44b8d37096234b209ec8f11a51033e01480410626033c0cb80e900f21d249ac840f17561b4c1b2813d065a2e3c3cf816d02b62e6443a8b928f3f260c5de413d8da60d941968167029a057c5de8b93027a2e62207c19701d2033c5cd413d92fe075c09e419792fa033e38f8029046a0b5c09d871d0daa1b4c21188a70c92065c5dc826b19aa01cc307822905e235ac196842b086a357c6c28493052601845f58d31068e05b460e80cf18f1065e36986d50846229c324871f005208d416b8313054a111c21881970da61b54324826b081e183c1788d711a520cb41a3816702da305c5f380cf18e5103e3698cc319b20d940b3815b02da0cb45ea8c010ef2317a0cbcbb50c1e09ac5d0402992e6103c4618a0d01d225cc20786d52006065c186879f00522ecc43387511002130424c849f093a2efc8608f8a805325cc2078a0d0f3e03a436a86d700c609241108ba100522f1c34984a1172e13045da87ff0bee4e843a687738ee6217a014c973081e1b5403182490e3a124c0149003032e12cc6258bae8f3f283415280e90f3d28365ca8a0c97370a943cf4b95881e25cc4614a0d92e625f65dc82a50101016602c8130923b247426049738596103e0cb830d081d253e6378653123b1ff46b48472881f240c64c4197861a) (ReplayFast.packedGroup 6 0x3c76680e71d66009c016897f01123b1c258854d257a0362059c00f1d9a039c759897f01ae02cc04484bf1d8d02ce08880b31d61045625c8284802312c494c400f8066003c75c8ec105ee2f540078eb91d820bdc0888eb103be000c762850d01ce3acc08b8115062203fc0198b91171e1d943be87e912064f1c043808900223aec76384110bde380c1338661069e1b2a007c9631d7a000c762877b1da217dc08981111d62077c286831112fe096c007832d1d820a0475f425b9206096a3bdc9631d7a044475881df00063b14286831101fe0bbc481873f079300cc04380891d763b1c32f82a284b70444758831103be000c762850d01fe1cfa073c25b01cd0a460b78da484b71dec76881111d62076c04280031d8a0c4407f89031d92127475f8fbb0e723b3419682911d81039e0738ec1065a096c4bf838681cf3af407383c90006283212dc25b0ef7181475c8c0f0226181475c8c0f1d7e3b043bd897f05011dee0018ec50956044475881db010a0c4407f832d12061ce2302c0331d820bdc4be825e87930444758808503b602ce07f83110e71000e00183c91d723afc76080b31b4a0cb44bf86050ef6212e1408ebc8ef702cc1378da48c0b0bb420bc26f1d790f26001832d00660f2412f40b39d8218140598027005a25fc20b845917323b3c06c82ed05ee3af41388eb88c0b00d400f884a8c07031495a40b3806a0f340888eb1062203fc24c84b5095e3b347638ec903be02245f0873f1d922f840888eb100d2126425a8ecd03be0c442578ec701121fbc3a480350a0a1074765844f08ae3b0c4338da48007000c25a8ecd02223ac424c81df1d922f8407f8311095e3b1c0448738800700d495a860525621d3c4418da501663ae40018ebd1d92039c433827b1d86238476740038066000c17586028167220c6d2860525621d3c137877b1d7a02cc001488392de115c5b58eb48ef709cc767845117ae3b22302c1111d6218140ef877b1d9918160888eb101fe04da001c11302223ac418880ff006a009c016897f17222e3c06c806f01b603ec7648da51d6a075c09b873925620214001874f1d6601e408a8117084611244418ece8c07225c768861304c1096e76882fb1d81044612d81111d7a044e1768ec08223258c75c86051b4a00cc088811317222e3c13d8ecf1d7e0d1c131860d0c05303e4b18ebc84b73b0412d8eb912c63afca248ebc88eb077429d8474981312c47634c0592fe09c41398ebd00de36925acd437271528363c88ec492072f84764477b92fe163a12dc25b0066097a188c31105b600cc12f8baf06233ae416f8ebd12fe00b416d877b1d82009c06c82e31d7600cc5ac831119ad1dee75c8ec905be3af476082e71da20b6c25c8ecd120628321a1c3430ef51dce22a87729803194c75d413f827e077c0ec8eb11d6a05543b9c5971d9504fe2188be1095601b417280870ff619ec95887e918021dcc2fb8eb918ca0cb409f8eb10a1a102c3b24773810e0b94255806d17c219ec3f487ef0e9210c43b94c0180da2f8433d87e90fde1d2421885ef0ee50e7e172839e97af219c761497f9d922f5c75a8ec103e625fa5fcc3bb19652f8607480ed17c12fae5068ecc97cf10945f14be58b7a197c30b40e781d6039c5f0ceb512de36925ebc1e51d812dae5b58eca975f2ebc75f4bd5865a097a5e3ceb10a1a3b3412e82f726ad2efe0f781469767141c09b8ecb03ae05b475a4baf86823b025b5c5a11d91229e4b788a71d6904fe1758ff504ca2dac75b400f801a003c09f495585ee255475c4ba58b1e3b32148c39905212e860f9858e97373afc3e18eb6973303e422c869a914f229c764406f80de03e406c4b9582a63afa5c9c15b1d7d0d0e1a18ec096d709ac75f83471d710f061e08f02969f1a4476848a7914e16847654b2781761da2506c59b1d69280e07b82751b4927e61cc8ebe92ff166c766496b896e1a4a425d2b5018a01fa2a4c431085a36940b58eca87930bdc760425b868e3afa0fac2e512d502c61e4865f1da23b3425682e906320af415f80b11d6e3ae410b864b12fe0b9c5c88b8f0d02212c9e8825b04da09ac1968ecf1b4a3afc03783650e4622040ab816902de191c71f93870a920dfc0fa801f03310f261748319057e0f244bfc0d507063b021e4c3c917222e3c974938a845312c494740b1a00e08a47648b27016125f61a08ebe81630ba48038229217e3b442508e030c9617bc18c82bf17222e3c7628723090a3b0c1d88425081a1f9c9d088210ffe1a0405884c092ef114c4114973865a3aec7458eb292df05a475f49639d9225561378da51d7e05bc0b48ecb118f168475a48a782de3afa452c54d2581225e2508ec890ff079c25a858e90e31f0c7604791893a3b223bdc1531d6a075474d8eb28c0b055c75f45ff8c0a17fa3bac7751f3a3a0a3bac42508563a7a210c5a10b2e418a09dcedf114901664fc85271405012e2b68790808315cc24640298052010402c8b53027605b40a98b7f169651e4283850516e62e0c03a804a827700a45b3805980821b4c189805906ca31a409d816b0ef504ee18986d300b20d940208c6902a2302c03794790a0e14146948d370097079c0254059808201640b4816f130631f202cc04118d201640b58d3480b30104634806f28f205440208c690d5a1ad460583550a0e14140f28d291a6e)) (q (ReplayFast.packedGroup 6 0x88c02d82c504b51e463048d428ef70fa42f64777a62a2214a098819273a0daa037c4a700dd1dce04982a9122d1dbe04e92b48ecb00cc01b8ceb07f11d3e24b856b27161242063c35d204902f605e80c704251cfea16947d26d1196632c904d06d11a1e1b89440832b04240f081948c1b027420e44bd806e0a6c15082f5097918162938c6a8b1b17141404549a5822f9450f45398ade3202136c54904da163429c859b20d514e685c82731c4d09b629c827904da38f42cd8e388a93152483291070b36440a2a4c5490c0a09ac837859b22b91816709859b1d59152681f91588a8f29ec4ef8c8714f9105e3438b5088230fd404a43cd8d0645ba1e4c05f00aa05da1e0c2d305b21c847ed8492875f159c4db434f812212c47c243498d761b241aa434386260e92188c3e7283d0ba61f684fb0d8a345214ec76f023d0a4631e93a285031204334425b8156030c968829c84af00e493383e110a504fe36386b906a5045e17d8f90822b4b6418c4113a76a15cc96c943c822303ac08840fd86e60ea2039c0ed0eed01be1d98f48801b1244960856b092d001623d875a8007001475a80031d92031408b4005800603ec75e80051d820b7c75c8a031735001600287911d8a000c06280c3017a003475c8ec90942126c7688ec70786301464f8ece801b3b243c88ec5114e369424f84a11d9a3b44309806e800b3b040028eb912fa01cc758800301b6030c4538da504be09949998eb704ea09e475e8ecf01f6183c7648eb51d8a2f1c33b40059d8201cc758800301b6031406180bd114e3694033826f180a09ac75e8ecf1d6e3afc07d83991d923ad40eb800d0fde4e943a493a110ce03f47618009000a1ce412a885f17f23b12006c0731d62000c07d8eb503ae021c0428973001903f600180db018a229c6d2886700f23b0c22384311d961eac76240b78186097a006c0031d9201cc75880db114e3694043800d1d7604dc46292b11d861d3c4334073972601cc76440b18a42149c5704073816201cc75e40b19d96000c07d88c680e7229c00182fd172a03f2007c4231689000e001800f022900b62a38194801f000c4538da504ea3adc4388ebe80073af40018ecf001e01cc75c860f005901ce7648ebd001e01d44bf825700e6128424d8ed11d8e0bbc04880d880e73af40018ecf169e3af412b800f00ea25fc0398ec70122044a039cebd00e602c475d82e31d922f844538da500ce04fc12b80b11d76086c75f8ebd001e01d403980031d9e25fc05b8ec105da0e6406c86910632024476882a51d8e194c0fa425781623aec17188a71b4a3afc7648be11d7a003c0398067093212d425784b71d9a3b1c768813f0686077c758413f8ca6021c45440b1914e369475f826b1d6e3b2475e800f00ea25fc44080b1096a0e8c5f5400f9d8a01cc4538da51d922f84218849d001e0d3c763400f801e25fc048932b1d723b144538da500063b3c764826b1d6e2e445c7813f0e460b2449d8244827f229c6d2849d17c201cc24287311d8502c61749070801f3b1403980031d9e229c6d28b91171e1264140872104b60d243488ed11d920a4475c825712320c4430683af1d8e12c4766813f1d7602c400786ca875f229c6d2843117c20d3e3ef8cb685230a9424c88a71b4a09ac75b82bd1d7604fc10d829086930c4c12d431185e21abc16b425b84b63432140cec517222e3c18882811a190c46152800300e6126476788a71b4a2e445c786911da23b2439182bf05923aec75b8219027e0a460fa8ecd0ca63022140c4131d7d01ce764825b00e63ae44538da505020ba418c82bd04d63ada140cbe100063b3c3488ed100e63ae42fb8ec50bde0a046ae8ec7114e369475d8291265e3b0a148c4a705210a060018ecf0d223b442288ec91d860a044bf807511023aec2f78ef31d9212845f088a71b4a3b1c148c3b30ca611cc3f9874d10cd0a0625a87731d99096e4fc8ec080e717bc0164003800617bc12d8003000225fc2f985f51da23b141778c268007229c6d2800300e609cc75c40038002229c6d2800312fe2e445c7827304f23ae475b8ebf26561abc110834909320cf448183c11d860a043988ec4850312bc24841138226036212dc02d1d7104d698b8260822f25fc2cd8ba482230b849d240e788b2183c74e841e816712742128c3a80df12d41e6806f1d96111c5f08037075e0f0c763849b200e502475d894f1da101be0bf84551d9e00b413d8ebc805b2ebc63240278b6e17aa007c33d1d7d000e0018ec50f2201bc76886051d72003c7668027005a02cc75a896f208a105c6d240b381ce01bc76883c9120602cc0888eb1062203fc0eb873e80df003c76680e7120602cc0018ec502223ac418880ff005a25fc08b8ebd1d9204d475a81d70cee369403784b11d8e022439f413581ce003c7668027022e3af476480b30c0a3ae418880031d8a17dc760802d12de3e2c1ce85491b4a12c46868c7b04d63b1c3f38eb710420af46008680822f181408ac9631d71039e76082ed1d7a255476440b39206000c76281111d62181475c800f1d9a039c75980ff0166075c09a8eb512de04546d280111da23b1c2fb83b51d92217c3f292b117663afa059c6051d723b0405982ed181d02ce0888eb10c0a3ae40598ebf065a3b040018ec50a0e3b2c4bf884b04de0a42059c0b302223ac418880ff0e72) (q (ReplayFast.packedGroup 6 0x1dd64058775086a10b42138e8090173e24405844108723a32405d221088e39fa3f3d0fb23a1183635c86c70d7e18323c7c12f024e20b229cc2f704c90476720880b151a2b8453b885d0a72202c546811d102a27943108a5311fa24042ad855d0aca3d8c53f89a1146233345068bcd0f1e2d145428a610fce2a2242ec80b151a21743b549e590162a3453b85210afa202c7ac8a8c90bb21744058a8d0a72279453b485d8a72294c10089a114ee21749b38a6090bb15f45018a8510ba202c546862d1eb1280e29c8a53040226844058a0314da15c409581b10a5e3422501ca770a72202c54684e113cb15f408e48b98a7e11bc020485d90162b8454647d184021f4241bc57d25c9202e41b880b14da21742ae8a7f09aa4c6a42ec85d14062a14367882b110a3a9242ec80b14da20dc5018a850ce22794945931a9017290c5308a03150a20dc2b9880b07a6217433889e506ea02a44b68a7f11723daa42eca03150a290c53083d30ac61b3c405885d10f220d435286310ba9290e41b86d30a723bb4979853325ea2d2435b92891a9d24de49b86bb187d280e50186458c8a0fa496586b92761280e41b8a0314c128361f983e525961b142dd885319a2436a501c6411486280c5368a770da2158c2628a0d079e4b1c5cdc80519c928363209185146229dc376831d2596370c2d58a890f321ee4a164a0387e64afa47fc57d174920de41b89a090eb15f49fe8d8d24b120de53b880b0a72294c2be9259105220da405ca770afa145c28c8a6d0a3e298429c8a530c8e30fc8c286bb1462326c5d289a08f1f15ac38988fd1202158c2b28a6d13421b5c26a8ccd2326334423e882d067514e653b88ff14c214e45428875151a19043c78a310dce2ebc3398b9b1766469c445880b260229b247fc875271a2a3243ac539150a2f5432188ff14ee15f4674478f8a722a145e78a8d10ea29fc3c78a610c864f4c501478f8af61e3a43ac539150a2f3c5468875141a15ac76e94a917ab298453b857d0f1f14ac5d786730c661e3a5e7c64121612ebe29c8a8517362ebc5e78a890dc61a4c31086410c862a34530852b0df2218c402869717aa2f5c7364bd58d26188429c8a85175e2f3c54486e30c822a343218a610a561be4431880517362f545ebc3cf07e645fc5364bd58d2618845cd8539150a1904546864314c214ac5d78bcf15121b8c37c8863103221d450689a114862f542b5856f14fe29b40c1902c97ab0c3c36a8edd0826125c1ca8113027e17aa5e7d2791f2a18d42da86f300c64e8c5e78616975f14e45428baf0c6a1a4a5d7ca310a722a145448255175e2a34320945525e62984315836322552ebe5188e29148514e629c88ff976629da29cc539151a301c53b45398a72176e31d836312c914e654485390dd229da29cca890bb628c4858864714c22e6c29c8a6d07a629dc426c4050afa400229cc6cf10ea28345cd853906e2279433892ab190d176e53b8a43063a2a242d686cf10ea28344d088ff06e232042ed884d103650d42b58a7e8bb713142ed48ff8d9e2e6c4f2867111f715f43a348759c8229dc5d9887527362a3243ac6d329422ecc521887517361b949fe8887175e1eec8588a310d3650b41cc8965151121d61b9820d074e0d8c5d9820d124627945cd8a8d0dbe30a43388a85140606c23b5d2cd11d9176e53684cd0d0e29fa289c3132836072a267c6ef1f42407c72d82f91afd09662b2885a823b29b453b84c50dbe149c2b188fb11fe294c975927d10c621844358201100a1edc40788290bb63ef42898511099e168c02683b1023a1dac9ba93590e5e02cc43a8259063e0cca5ddc52f1ad920562ba86db10292ece290851f151a4e345304baf8c4227944428887248a502c54286ff0c822a325ccc3732881205653b858717662eec530851f102a268441b8829178e49645368a53175e298428f863b0a620d8c544817f256520de4458ea4902b2eec53087130ada2e64320863b150a2a2440a8837190e35244f248158a3e20545e3930d14da130c98d4bbb8c8e2eba5d9ca7717662eec546852119d12f3626a926297332a3421181b1150a18b45cc4bc78ac6202a5ddd2f50e0e298428b853114da4ff42b1880b11152ece53b93cd151a1bbc544918514624ff444382550f764f6c5214bafa79a2a32063c373018d2e96100924e89f704b41f784fa973715945cd837313412e6e2b1855d14da510453f4b998a563d625cac25d04652e4e353833297231b941c5907d0e512e3e1ee84f696d71b347294b518b5a4da25a7c8210d012b862908a76941b26843898db9179a290c0c18a7e94071b54321896f0ef60fa436286bf0d7216ec96284670486016c006434386e20d0a4fcc01d10ed12562b5847d07c612524dbc5b10cea17ea4bfc1d91eb125f6a1d82d292e716dc0d8896f87d234524b1d4590d3525562b784f6929f021c9e7493b80c2376a195ca2112150276195809c923312847ab490386aa0d5c17b813491c30dfc8dd48c7a5f60cca462c6e111531b34a1548a7863a1e6244bc83d26d116562c9859512b1012602483d52112025a441c5ab0d3e385c332488185021b146c84871979633749cd886d0b2a2eea433d2db01f9212e0de86688fe700dc9714677893a19da1efc6c706520c9c1ef47e78c4a101492147df89aa120444e84fc84b716dc1408027124a) (ReplayFast.packedGroup 6 0x2832425c00710950f7e00383de869f001c1a74765800e1d92416c0071059219e0038866882f001c20b4117800e045a12bc00704ad0cee003833a999f001c667437d800e0df26c3c00728b90c2e003830a9b07001c822420b800e082a149c007052533ae00393f298d7001ca014c4b800e33aa618c00718952ec60038bb097b7001c5ed4855800e30c23b5c00725b5036600380d88073001c01c45cf800e499a2e6c5770ed5172e5a2861e855f0abc2aa45c98dbe131418e85cd0b9617242e788548b9b1b7c2628c6b0df2218c40288a70b9a3ef26bec373270d157e2de91b0875f157c1d749678ae6259a6bdc8a70b9a00aa6bcc1bd0d95343e2b48d0e837b001c0de4d738a422aea6b7c56b090233b42aa928509ba064a6adc3e112a9355e00380a920ea0c3418a85731c6e073c60c93df08f611e47b680332035353e12e93b89a9b10ac89f4d4387620f5269fc56b072d34b626288a69a3b4414753826b22b534461348b5a9a133814734859b1cc9340e215909499f315a468e4cb399663faa3a1c5210ed5147628e87430ace33e22e5c5cb10f13406377870a99ff44f43628cec99f314747de4b3b84ea38ea589ccb31fd12c465888b3b0c622c4a588c62b0c4e2c4203ac2f300e933de31093d299d342fc3244ce787e615bc807444d8b5a18c42264ce58c4e496a174c52f05d1211e2dd82210bd1195e423865699c315cc24b4cb780a601fa613c9710921114e4b88b4508a6124260cc08d1cb11fd638f83ac854f0a9c77e46039cb60fe2229c05708a601fc1dd84530c05039e02a8221183201fc06180c51fae309c0738c8b196d10a621487f4996b48c491f842524a5309e02a8221183201fc0618fd7196a2cf4124824312e2309c8704cb580aa306403f80c31fae088405b8cb500aa306403f80c31fae08849df4cd581060224772433983060ce227ed26709f932ce659850d0a0a480a659d2050a0e486260ccc191966088465b822104a130663218c18999b1c4c3658cb989ba136c01c4cb780aa09242da905496731b1459c41338266075c7e181df2015094612894090d3132d611088d70491061e02281869967088402a83e9049132be02a82489833015460c4ca589de4a6a3f5c90b127217aa226c8350fd620fc2ec844d04d617f263ec05b049117162e282990cc931ee26e811898f3023c6d74c7383d609da629c6d718a531c6934926d1ff102de05b807e98db0bcca4d4c6389721a5a530cc63038d0f6e1ed8a6098c73d7c0f44c5f810e0b749d24c4f810e020c78b4c43960a360c3b64c3b8a0614147f24c3383da12c49908035271d30be249821f09190b26390871f0e36306c16484970bca1a6a613cf950c6a3056164869a981f12043ad4c098ede187a603c329182930162978310918f231c1c64c018402060c4a04bf985060db25f5c6cf24652f9ea09881906d61aa49394be583da4d92163c2c7059e17ac243866887830f0434b4be181ee2ea2445c6290c66297a40fc5b126d11dde2bd8776903b207c40e87c7111651125ebd423070522be457838c97ab098480382eb05a504c601a802302611dde0c185610eed2f361a482f710152f1e03185e5172d2ce608c882c954f49ac7d349b18d8e240a35ec56313610a3e326828e8cd71b8c10093ae8ca326741008a4e882332bc66e431b8cc21b2a115c4ad03e908960be8cf680eb1af435a86c30d924d3200dc52f154e08ac03a86c70d7a107497185170c42089436f801b0df108965a292b5096a06b432a8a7080eb14bc5a292d7083a4ad425a8aa7045e0c9c36382250cd6145c2988f95167241cc5e3811d25ae2d1495a84b506360fec03a86510196104259cc531035a2a02553c52f168a1074a218aa70a5e14c403a92b501962cac59c4411835a1b242ae905d25a6104459794030d9e2f5259ccb45256a12d40d680d701964b5c18d86c907f601d4969841128060a8c8398b39023a2f34597855d20ba2f567f990f8979b145c328cff30ca1144626685850a212ce628b86558af64e6a328c4cd0aee144440888190f324984328865523012a9e29792b5168a12d40d68a5b0a5e2d1495a84b5035a01d428b853125ae032c5958aa7083a510c59c92d31eb218b4592d3cd16492ce60d686c917aa104459c80d7179a0a8c906865322e92f563648411179a487a553c0750a5e4ad40658b45096a107496b8aa6979b035406b80cb28060e1a595c125025a00e2553c1ad0a6214bc28b86c925a61d6c5e3809508220f3ca0189e51aae15f45538b2b164a1b9c316927a978f15bc279848c936f1b8c4db4bb38a362f1a466c1d511992ebe2b19210974b1b948d3447d88fa528a3afc6c50ebd2c661378faa960b128c85144fb8a5e13ea306c6b10c192b86388908c951b12745f348c18c762302544c56f273d092e9bf824a8a5b15bc296408b81164e42542c0dd2435072618981c8835b15a46664195835a065253fc0831db507a60f4934490ab1b4442a4a7786e2495a486c66d12191d7e26d875e94db04ac7c74a618ad6378a0e5c3710395249e2b6892694a715ac6e74a438abe40b2518c3272549280e1dd83c509f927962be8b0493432d1424949578cc619a425b8dac84470914124822325b9240602f930291fb076c9b6485d9632106a0dbc1eb1e7900b60f68109036e00b240ac2f50cbe30b2405c6bb12ad)))) (q (q (ReplayFast.packedGroup 6 0x1ec31092cb0c1a1b1463b85ed0dee227457c85350db606c402f805b00aa09044a4813f0792235c0a98145021e161c529858e821f0ebc37b8af90a6a256c4f2810f1d4e48bc7a992cf036610024adc56b0b06154a46bccdd10da1f4c0b981f7071a2b7493743c980aa017c31083c902f605146c7821325c23c9209fc6210bda015402f92cb0b760d740bd88d7027e0e7434d48d7a8123fd434a489d80021884345c3e507e6339c96585bb1655184642383d08ab31bcc37b807b24f20fcc57c85351f2a18842da83e325c6039c55886d500c6000412e8039021615640d893e50c22188e06280d50425184603d92791f2a018c1f180010de618842da92e304ba31ac37b83f315f214d407386d5199a4ad446b867310a2279400c4559a4f23e5403185b50de618841f192e304ba4f4c1214549838a30ba289c52115dd11a697789c6882b10542be8468882b15f420a43818c523d6a03dc3810ce601ec28985c90829144e2e4846889f70d2409a44698c522cb220ac6f70c46256a1f7c207074d0f763178633161d08c61188666869b13542b4889c851f0004310876b230e03620e2c0c1267d02fe1b8851280f70a3c20a807b03e62a648b7407b882a0a3c4dc852f000218848b7807b04ba04f41a6834107de118c0f283dd165605d203dc28f137210548b7868b0d1214bc0008621017e01ec23581c50ab220b403e8143024a27a406c40bf851e26e420a86f30c420fbc0f580bf0a924bb2125c00b0495105614789b90a5e0004310838107de051420a910f08c64ddc1ee8c0d04ba184455b43ef851e26e41c086890d1614bc000862101b201f41f3846c80f714bc03d83ef08d1105620a813d28ae1b2427d8c6a956f1b5c2e7833a95331a242c74a93a6f222124dcc4ff12ab3c6c1c047f18d061a4a316c7f106a516fe3e989b889ff149c3178ffa851f0e043398a9309fe1b241c0828f0c5a25541dd92d689ff0e04339828f0dae1bcc00084ff0aea161c00c871309aa15a428b85bf0d9513fe1c086890ce60a3c37984ff0c5a2a4e28b926e8c5b0a3c00086210c5a071412e876f8ade0fd427c84f707c22caa1fac56f09ae0fd42e7462d800215bc2df44ff8dae4b5c3b784d707761c6431684f687eb2cac1fa84fe8b7f17042df45578b1e07b42ab4a038ae21b143c784f88c5b1b5c5a292b50ede06b40118a03002e30343a0862d200916fe36285bf165613e2147c3810ce60a3c937462d93ca18b48504a0985a231f416a428f8c6618bc14749f380523d1a4f4c1eb167126ee8d1811c93734fac1c549b58db615742bd92ce84af04ac12b49ad83e603624c3c109033117362ae85cc9283158419c479b831e31ea3bbd3cd15d919361bd80d88b9315f4290801888233fe4924838a875f158c2b289b2866f47cc2bd818317ce22120feca6303eb27a436681fd144a07d419b83af1ae6297420886871b7e17242b288728b9319c44ec44118eee296a1d7c9e913290cde66e886310c2504c19b83af27de36fca3543af99ba21849358863157e366492289f30d0e47cc55e433799ba21844d68dc11b7e3dfa0facaf9144a1b840fe89e919ba218c430941324d61edc19b8a37063a3704937833327de49940be8ad5075e159410d84ad0aea1b843668c29248a19b40fa85ad114e130ca1b43af99ba2184431926f0ce649ac504433799ba218c4dc89ad24de19cc6269413130e4fbc9328289248a05f414189bb11020eba19ac3711a310aae2638d7a83fb27a40fe833505562aec92f83370822080431788ae882310442cc862f21210cde4dc8201066d0aae66e939b0556218c430886d282636fc3e993ef1efe060c9778ad68823493c80e850513690cde4a08dcf15f50cd64d28a9324ba10420fecaf903f90a3e3cd8afc83fb27a454c86e125d6218c430886d28261edc3e9926f05560c749f79265066a0cdc19981db04360b8c0fe828f25de2b22147c6e125d6218c36686bd15a630a492285c9051e504447e42ab956e41a44d641fd99ba21b43e9939b24de12b44318afd13722b647bb8e970716193415581fd129d2a664d28a930823080420849e995320dcc58389e90a2e326c638c6c118a527a61b98cdd10c249ac4f48a3723e636fc52d49e9953a510466e886124d6218c54d8da5228249143398c4d13d12c1e57c8cdd10c249ac9fe8a5895ab4ff45834a09a3e64dcc9228c4d141124f6336893c95332a6455d8ad5263a31c24f2c57b13c931c60ce8ac895774f3455d4ad5a79a2b52564c31d24d237046388411066a218c43684ad28261f4c932836b07160b745644dd3815215cc0e64a99a79a2a626dfd26b278a4bfc2ba8dbf27dd37462bd90bc9b9f493c4a085751b7f05f405f4ac981d62b22585c2f124ed2bee8738b0a875f0ebc4d985670ac22bea2e5c5cb0eb50a867ec82a09b7b1b3c8254daf862e1a5a6d6c5651151173629085cc9b4f0ddc3914b0f8c522c3a6d2c55d1535368e2b289a49b3315944d64bfb85122fea6c7c0c32529095e66882569b1b31ac1ab43919c6e0e4483a4ce59df6047213ec37504f9302636286c918111e8e0f5908a89fb08f4643830310721e8c6724007800e13f263cc00718f130660038c18999b001c6664cb9800e32e259cc0071671240600389009657001c5954957800e255a3c7c0070f1d06de00381b692c7001c4b14a0d800e) (q (ReplayFast.packedGroup 6 0x22e401286e10eee02c437c88630d9a3efc5248605201a19bc4e389fb070a27c245cc777004a293c370866d0c0a29223bbc77726ce497a3bbc777004a1b8437c8863103204ac1f9929119f2130c5268a4b0aee22e23bbc02502561ddc370866d248e30a41e7855d15312b5e11f85ea84b31bfca0586cd04b12b5680681b095a716c412a84050bf91dee321877a824f04bc0938cce959309545284abf98720a4c9ef4abd8aca38aa55dc23d13ad2ace366865104b12ac6144867526252a9618e8a34865f1314370832e954708d41e7827c8a2b19b47bb432f8b6202d420285fd065e145212cc259131d2a6667c8a4c952310741e284f695130dd46ab43dd87ba2c420c3c0e3030d144637285108ecb00bc3b2467781ca19da0c5c6430315294e2e08d4e937f07ac9b243bf877e329223ec56b08f9235e06289be8b7316e446b4a0d810a3352502c4d7151127be9d3801f1b721c6c38c871300a2014c9f648b98aba22e239fc6eb0e7d18162b1860492330b8448c44cf8c6e133a3b9c2fd0ee51d9601087648fbf15ac3ef407383b201ca4e5c541141926fe0658d8684fb09f49e5934692ab149c4df48e18d763022445c55d0aca272a3aec563154513fe2b18a6a82f307cc710410782f2041c5df44c18a4e465a104c527144d05ee2b185651381041e0bd810702f1009601283af0c4214bc147418b87da17b204dc209124501ee29784f90a5e2e3c5954025875e01ec0128c39201a02a4006862127a60dfc0ce82a508461bdc1b291b91e4e038c04d875d1002130424e91b5089e13fc4704141831605049f143858b6234b203dc88b00f6255400680250c424f4c31180d701aa0e1437b800d06ca4e6c83b859b2371255644592ae91c3003447048bf8ac62b9220ac6e123410e069cd857b117d00960128415075e18843bd81e19cae4ca44b74025870200941d7862103c10e06012838112a9105631083af004a10540f0c1e125d910564f7841493ff149c53549ed8a4e2a9220ac025075e188434d88770d2612cc33989ed082a00624f7c02500f506ce02d81b2870318bc37b838093db1dec1f493b509210096012888b26ce0eba4f4c6d525b1083e06180c1018a083c1c3886691170ebc7df916f0ce613fc93746518ca227b433689ee8ca319bc3388ab287bf14bc6b04025875e3efc012862f0aca2672012c9bb004a0f7c37083af0c4230a428b828f09fd0f7e006862f13d9009601286cd10561f343178a4f0ca24fda147c3e725da35b41ef4025804a18841d7916f0d121a6c18b828f1e9613fc2b783e7180a4cf424b402591160ebc8b78673001a1b34439884313d24bb4237802493d327a42938bca93d300343178aa2911700343178ab2804b009432d828915210ebe1d7888a938f2bd433789fe869b0d3469549b990da256e3e992ee9147228c732843723a10ebe310895b1f4a0eba48dc6db0e4d0ebe3198a5712b649e431983cf0dee06c41d7891b14b107d637b81f492c719cc8b8838a92b7003437b863303e925260b08167074d240e1f985ec91af0f8c96543c9a00e0f2244ec0a10925082e10581d08c5b158c2b289968c230fcc96545598b563ea226fd1630aea45821efd2c108c50f2613082eb05a10d2e2db896e80f7149c290807a821f059c0b1846c80f718a458b400d821e003403d41b381564ed4792400d92de1ae435f86c50c420fa463b877b1f7e00041ef86d5036611b423180e70c5a4b1400682cb0d3212dc6b241b392de16e4310877b1f7e00041a581b302de3a4c4bd8692869725bc2dd85b91f7e0fa40a1815900723a4c02d8ef3092106ce36381b286570fcc6ba90d683671ae40d941e1a3be1a4a0bbc74f2356124208cc5ed07c6312a087c6211206184437b807b0362227408783f702ee240c2f18af919ba218c40283e3079e14d436a80010c422ac408c8143069600e49548fd5047e130c26f82810c660ebc272832b1601046637b807b0362156444e810f07ee05dc48183c906ba00041f18c6b15f214d431081731b1e3f5c08c86bb06b607949378c03281d04660bb835d0dee01ec0d88559113a043c1fb83c90a6a05cc6c78af919ba2184935800107c631ac3108949218a00e408c88d703c2341c9b249499f8e1a6a481c17706ba000403d810f07c60fdc63586f7113a14d42ac81b10c4217a46258c750d8a050c1e4811911ae05cc03f80f91e49235e31081e11bf2300c79243c98dee2be466e8863100a4cbc1e785350c42046c0b18851075e13a43148afe86572f2c3378a0482ef000403d810f07c60fdc63585590dee227429a81b10c42235c2f183c902ee050c01c87eb047e211c30886f70a6a18840bd8d8f25c21e4a0bbc00118d6235c0bb889d0c420cac86289030c2205e2481cd8f04c24f741a848d78daa000431085e918961b1435f86b90286240a1e4c6210792184659e869a87931bdc03d81b1021e0fdc00083e319ee227429a832b02ee1884121884714421564635932f15f21b54558817b07921aec428896323da256c4f243c9a5520d4c69f84de82ef05dc5f0817483670d5c3088354821f156403d8621259618342dc86b90d8e1afc3628c770dee227457c853503621b54000810f199e050c481835d03660f2403f80f1018a1d3a1e4c90306ba252446b41b399ba21ac41481631292291c52c8995027f15f492c410f8ab2) (ReplayFast.packedGroup 6 0x17045ca4c9b8dae326a26bc4d71ab523ee37288fa84174c2c10542c78b6e0b1a41bc6e5106d044ea4081129a2f2dfc68b8275195524f662686731279361e8bc91409af719cc64b469f8d3e22a26bcc00d17fe4914431455f968a157a6bacd19023927fe6ba8dcb13fd35d611e939881fb083407e48dd8a5223720c5c3750315343e3398f0496572cac67c485381ae4c6227ac4f51a1e387a093c6c5024e214a4d8c6c50d7e26c2097c571003e04bc9f64c0982161faa5cac32717290a7e379873b053e2f2415080d71811318e631858e9ae7095477c4d578a564c726a7c72105b1353622d85349597459c57b4aad8a5200aa4e4cfe721b10cde4e48acb066e2ab269fc7111af134b64a680d89a5705742354d0f89ea38d41348e508b9716f42e54d07856e4e5c9934b318c7a1a624f6c9ed1c551bae37582550c4e501464349ed93da22a255ac30d0d2d1bb611e8b748dd31bb455686e915691bb637586ed16612bf67798462800f343c00349c3830640524a5c9c30a3227223f3c94b15fa1f9a596c6e50dc62cb2669c5ab19a5340e20b8664897b06f425e80388aa741048af85528d3f1a7c5ba4b3b8b562cea66ec5ad0bf502d605a848c91034fbc440926499ab116c96849ed8dba1b844f64ab98ac62ae2440c28302fa2202666ce071f6a10f4681495f87ce257a65ac38d275e1f343399413213a0332652c5750ce633fa622cd5d188a198a133c0d704cd326e2b78d1895672acc6dd4c7d9ee61a4a63dc51b1385179e8ee85e69897035c8674c298e264bc2588c5c3097b12f45884c03a8c614ac723464f8c9e112484f8e90885310a49438c03245a10b49134429996a10a4914842f2445300e21c842724752f8673d92170862481a5c7d2131cee10c49014b758d9e43c25aac41b1e26357406b82309677505c3314b3988fa15ac2c48038962f077c81d4b1188fe19a2587d3110aa52ace5598f4e961707540eb878126861e5a583c2eb16a92bd6853843121352a6657a8a99089610fc2228e80960335747898cf095ff430c7cd842b1f3d2bf621e843123292bee6e38dcc95eb2a6457a844108723a8a57ace87088e48b2577c03507f12a6654c8aef087610f47544aef9d3e110c9294a1d8c622872576c68328862c2c50f455f8d06157a572c5bb0bd52ace22384311e811dde3bb8ab295bb0bc43c880cc954b2a94717478b9fda1e2c7b88dde8be317c42f985f523b117c689085f122592b665a2855895ab279490c4ad3943e03343244ab3a3a645447334aa5a24210c489240659d0a01947484aa38cca199c04881bc953348c491484491d0528e65b08f39075127ee4fd8ffd1c4a09bc86a49fba2322cec85b49f19c4a43fc21890f4938f01841fc46138c263dca4d4c9a91c7210b471a49a9886a111c8a149659c764514218915492b327948de42e385c60b9c8bb48b991722562083c107074d25664ac8e388caf195c7a149599c66109471a48b9917210f4218913a917335348a148a3807e00f400147e79c9e1094728478b887a10ac7f84651942a262c21289ae8b3f228c32845598fce15642cf8e648eef1ddc732842d1cc11dde21a91468ca339ac8f4843123ad173631b89648ab342cc2128e5e8a2b035c9e0441183e62e8406b83868657384c7cc8e0e83171c4c2b68edc80b7469437d4007a94a15041f9856f16ea125c02d8007293a02ac062938b25a504fe0c78038816302c408e410f8ac627aa058c10f016204fc12c80b1031615944c741a98a82529467d8125025a333a0c5c3f3025633e42ae8a2a827f043c05881a9027e043c05880250dfe218ca058ab30aba062c12cc563144d062e0958a2d106224cc0c58a2a827f043c0588025027e06a6104852b0aba15940d489a91776368a0d4d36724b904fe38a82590e2a1b6c28a8a2c821f043c09f80b1004a08245118411131e08044ac413f821e02c410480b1004a1b3437f8863105619b4516410f816204fc087851724ba190c195410f804a02c409f8e2b0cde274c01280b10dfe21ac41488630f1615041f9856f293a043c32887770ab206a451445598ab23eca0d4c56f023613b44c782010352173451547778162288a328c3f3187104fe0588025027e14845b5866d155104fe05880251c5619b43288a9715521bfc43588290eee04fc4d54777815204ac1ba80b903ee3bda155c80505551af64b882d88ab3090400340b18162047228ac6fb10c6211441885138b5e491c5518f42891f16c433a936888231bdc1c0c38103610e162b189da870325bc3bd85bb1cae2b54121422592e215e416c41a9a4b208940d440b18dc202c401286fb10da1f4c430926b08210cbe2b18a3885d315944ca418b879e33e2087c541293a0fd486b40b59de61192058c0b1070a009492f80b5021e1af437086f910c2203c434883f10c620145258a4714920cbc963410f816a0094370925f0df221a441f8a4b148e0fcc93c8ad314a102d601286e11326293c2b2877681630e1437080250d9a02d4321810f01621be443186bd149629245528558821f190c29783ed05d2123c0c5810f16ba47bc89582550a2502d61c286e1004a02d405886f910c6264c5278515149102d6012852f17761efc14784c30c7a2a9405a851307011dde33688a88ab320142628fbd0ab21e62197c3cf065e49e45284385870a22e437b81b0870b))) (q (ReplayFast.packedGroup 6 0x1a4a561c88d27f920762bd88c50306207254ad35d01692a4e1e789249487158c59148b78de6287c5a688b6942308f44ec496d86ea25b24ffc56b055d21e643c86a51b79252611e8384926b08f44ef44fb8de21b4c27d8350924f060c54048e995fe2bea052c3eb014a24921f7c37306f60fba292c3d30a49230e2b18ae890cf131428d8934831b0dcc106818c909b2a4c5d245258a4a1b8c42647f59bb229ba3d1c18315850a06676913d050236440e281ed18f1108621091008f37050c3cd476b8aba23a2317c6cf1b3d185e0cf86fc846311ec11843db8ac60f6a2afc55f288517563888d988aab25c4461807e8a8f25c424b412f95fa1232051c0a3025d12f6a048ff50d2d082620b8c4c840f034c06a868e81fb43dc08e4059809601640d680b10e22171c07e80a906ea41d425e941a81fb00a494440598c5e171c02c81f5009602c437b8365040e2c44240902b288625c432480fc840f012c37b83650aa901660d6936700960dfc37b83650a8e1754103867100b208248dc45478c7a151a2eac6f700960d94058855506fe46fc1bf8cd523751556025837f0b0e48548de454780960dfc8df452787f2271c9c944bd8ae602947744297852e0fc2208cad900810f6e2ae8ae286df05b40b38e36809718bc02542f389ae33aa155d0a9168108ce9b083a681fb2d542cf404b81fa012c0d68373181a314a107c5cf1a7d03f60d683730ae6012c09587a3284902e605c8b171f6d02e60ed81dd1fc5012e0d6820d035a012c054857326b60c4c4918bf507e1012e0d680b92506012a05cc20d0359012e6bd81ad041e4a1407e81f300960dcc2b980d5017208cc0c685c722de0aac1b78f3885570dcc2b9834f031a0bca07ec1ad06e615cc05c820f01aa08cc0c680fd05560f6c3488c0d1aaa1c8a1edc1ad0ae60d3c2e3916f05e62d841b7c03727160fe424642f38c2e0bcc30f434f8d6e3c82155c1ad06e637dc49384c112923542107c1ad017208cc2e3836f041e50941b9818d250a15cc37b83a701fa219c344869322de21bc0fa82ab05e60d3c5b08033006e2d041fc8c930ee90d3e606914e85e74b045cb8040855711e48158b711d3614d40da8172846706b494280b906e61bdc2e3834f055637dc11987f5074e3884208804a846737dc1b9818d048a0bcc07e8c650466249c0b1894915290d3e103852714210bce28a839922a508ce122836f01fa219c8c58c6504650aae36d86f910c620c41558dca84674a142b984790466154432488d68557171c9ea82ab26d627b2119d28508f22dc46fb83db031e1ad41198038840f1b6c7a689fe831b04a49c941418ae612040c68554817306b49418591041e02e452180fd061e05041a78d830cc505060d692830172290c2c8820f250a2bac0f68d910b0d02e60d692830b22083c2b983731a3202e41798387040e050415ccd3718d2166c6984141817206b49418591041e0bcc1c381eb06e615cc1038d19192613046f440b9835a4a0c2c8820f01fa1dac0d69283017203f444d82fd014a024c2c8820f0b8e09142b983731a321ad494283a715d6050425e82330506519c6f486ff10c620c467685c7035a15cc649817d05720f342a38c1f17290ae640287b10b8e07d42ea867105712bae9418591082e525443340b9835a4a0c2c8820f0ae602e41798387040e07ac9ad40b9835a4a0c2c8820f0ae60dcc68c80fd113602e43b5c207082e52543b540b98b8e09140d6837301720e9c0b1894909822a566558cd904d62dfa521c1f318da0e1a4e2c0371e7d0aae37086cf0ce21be44ed89d513be0aac43146ed8ce21bb2462c183148522761b8889c87eb4cc46528f5880f715bc29783f500f506b631781ac89b7220489e87c70ce6368a0d6c1ad09b6370484893cd0af6271226dcbff10c249ac46284db23e64ff457544db952a4242104cbff10da1f4c848859b071906b646280b10902082462c81ac8413231405882090ad6162426d8d0f1b8e424436294969bb73fe465292fe955b101429185108bab276c55689de8413082446286db0df621b43e988630162376c4188671248a175494e4209918a1b6c37d886d0fa608246edc9851b0f4bbc4eb44db918a02c42e3856b09024b44249805d09b60fe22e1c57519fd0826338820889b7170c26d8dce918b18bc6c342098c5a23144c78209157922762b5848111ea1acc358855116e244f40f6889d082d2cee94e8dda8bab15bc26a84810fbe42641e78033167617526edc6cf1055361e5ff8d871bb60dc449e88689bbb0dc449ec3131279361e6c3811c9bb7361c6ed8bff10c61b3c8cf85c71375376e6c38bff10c620c42e383931b973d0c08e4dc78502373c14c8cb89a1f029c1f589249213450468789089b0f361c3418c4d1b0e16f4341913d17fe218c94e924513a6372c4ea4d879b8e0dc46ed831317fe21849358ddd1b0e377e53e8e29147937766c38a2a9bb723d435986b11b9d371e5ff88630d9e371c4158bff10c620c494e862d09aa373c66987de9b8f19c46e389d29baf13546e7d13d19da19cc9f44dcb97fe218ca098c97068a49926e3c9e31c5227526e0c201115d36fe2be89c485231a0c1484aad87a62ab26ddcdcb154e20ba6d2c2551505368e4468ff89b3316f419d4d5b85060da25cac9dd190e29d2179c0d305e6340a375c5ad0dd52d463138b508b83) (q (ReplayFast.packedGroup 6 0x2c467686c509b508160c281cf0db6283c0c08729110a504c0ee810f110202c20eec00d2121073e2b18a12831f063c26e8d90831718b40848a68830b1b4c0c2818b0c5a156c6a4871326d5062e3168c29141d06163168375070906062b189f4827f1b9c393888528262202091c55b0e2a137c39240ef8ac62922047c51b2199002e35f8e950212002c2dc85e925960fa4a53871b011e01fc43e80c316520b52047c7130e2246bc606824b0f862da2005c7190246002c2f290c680171c440918e03021236e420c871b0e261afc15285eb07d20f8c11292970f5a1fdc035808f05b21e0c00580471fb6213c50a8acf03ba103a047c7111c061fdc035808f090e02841608c0d139a285442b849b01de0b7c8bc8acf0eb221544d784751599048e35f871b054a048c16b85eb05a2121c2bc9165181a002c3fc89cd0f5a06040e78c350d2208640c28d590f2e194c1728069129d048e38c85e5092e042409180a1027e066c35f818a827f1c642f2848d027e4ed434b41cf96161e9a09fc7130e220bec5f74123824604fc35f942f0906062e4b78970827f079460641238bca1c6424b41098daa0dd40918e371ba60424944818b16fa3032091d3d9015215cc1ba82051cae244439a8123039e2a2411f813f096645b41c0412398720f8c2b98735024618bc08c413f8556125409f439b873618be320838087370e6c18983f087374f641cd82f5274514f61ba8d1889b315ec0c18be6894b1c4c2b58edc873f190c9e941278362190c09341fd971e07f466c42f98c120be47eb436798762c4a199cb9b1f79086e10d876a84bf097c1998e0d085a383a199c431086a429212fd0951c12111c84b421b843610dc2178e0c843742542248e0883fb111c21a920083eb26a44b241178a6e161a037c245196200c6a0e89e6802f008c01a8031006e1c4438980170f4607d40fe87f700d6097c60689cd00160dfc99b851509b22df4044885707121fe46e2944f0436271499682a500de0bec42a81170e7a2b349c193bd094a0c22037c2a50ff22b3c34a839f0bca1ebc4c5828b00dd097e3898711004600d401b92c1052619420fecb6104be0be434b41f580461e8c5b480230f4607d4a10819a83eb466c0fa80230f461c4c3888035006e0ccc0fe877f0c76098c3fb8955137a2a745508a9f0cda19d43718acf0d222e8ca1d885726421fe4134878106ce18bc32b853d153526f601187a3006e098c3fb825514bd2556547825515811e8e03f933718190cce3898955161a06c44de87a30665255635b86410e0e1dfc0b7870883eb1c4c38880230dee07d401281b128da0cce6dc86bf0e224a5c62b833b00fe18d46c4410d8dce0ccc08692fe929716d431b86ef25c635fc06b82f9256a3e82451cdc31b52133a301c6f30b6a16e47d292cb07ee4b8c5c48602911f1b3c52e482d93e2446c223842d1c3d1f8e2988b488f3703dc23b478f914601e23b5caf51c2518665848adf0bab15f45c845cf92aa252a2e0ce5d223a09cc8df43e19eca1a5219dc643067617ac2bc869686772cf434b42f38c8227e214fc06d0112128c9d24257900212a2123cabb149d028e6c180a304ae1bcc1234257809602c2123c0a30dae091c38984d51732414c66880b1053e095c19d429f848e414c0518b990162135466886c7105a1e3c3cd42478bde091c36285ab053e280c3c78095079e028c28b91151266047214fc571233230ac1e783750c321dac6de425787c24a42123c29f19a2028c2b885c70e6a01642e082f30baa173c12b863d181a4f7c3a0824716d2223c1a0800a8bab15c439a829f19a2171c05180590b820bcc28b86d70d960ca455f86ff10c620c408e89bb1e8638ac2ae893484af15c439a8cd10b8e170417982570b9e182434b871b2522121c2bc8a6d16d1173e3bf816f1a79095e96085c70b8215c439a861f0d124e2c01a82568b831b5c01b8a3104ba17049c592c10d12187a2e0cc0d27be4d4c2e0429f814615c436b85c70d821b24828873500b2173c12e85cb25da0a7a2e5c9790fc50a7e82885710e6a173c36086d727be0a7c2e0c2450b81028e051805888ff1bcc2af40a38b7a16443419443143e44f423f8a5301462d342ea863d0b95175636b8cd10ba9028e2de87110b8a028a529d44308fe16f4341913d0b221c4445b8a5301470dd40518ab68b971aec2e54d83801a01626bdce631cd214ec6f74b6b804a2daa6adcf130d25355631a8aec9a7f1a9c6ad88829a1f2d14997848c9a0f189c2d685fc99d7218c430881924d6242266fc6071ee512a6212948488174d649ba850d0952102c3f64cb38a664c8a61dcc3b19653366738842d1ce933561818d06999f0dfc6064ca5889210bc7384aef803e2bba649d1371cf209cc90e4c7999be45b2636c42d1ca93166378870a983f10748e943bf89da0efc2324b97801a325a5b8c65f0d1d186e31e861a871f335c1c782d495a30ce4568412787da049c965406580ca48aa5aac57b1b7d046686280390482046253bc02104820fdc053802714ed01960328431087a489256bc5bb15ad2c8e389856b21192c5e5108cce95ff120486e43c582fe3bcc20e83c50aa10106779932f0081280633a866f2675193e3278a0095fb16dc89e4afb8c1a4cbc9654957895e255a575c05502b23632574c293092512f611084bc95c7133493f4ad9882e) (ReplayFast.packedGroup 6 0xec439887490e964d640859017005a13c4246410b8cee142c2878067010a04145b28733063e16cc35540e5822622b2030c10b00c205848334061821605947178061223e4494140911f224a51943a8880101ca52148908b450281042e030911f007a042c8928cb7022b161c29b8e2f28ca1d243ea8769224612c414291dd0b1d042e894912700c2447c085859920cd042e0ae81491c5e3f34220850514b1018601e80610216448409f9127037e44a42818114837f04fc0df912715f2042c8909125085a29640e785071f9a052462c85e6827f06fc0b09067029e3f340b28e2f01ca042c8909125154a127433b850d225208bc4e383bd0b0e448c29b813f160908be29a864122da007425c85cd10ed045652c8435045d042e03081bf19863314608811512724cbc2da810b0dde2be48894115837e0184608803d00fe15cc08482a9061600f46618cc5022a0bb488e430b9c5e42b413a911085530eec01e8cc3198a2f1c4118793022a035c177885c837f0c2c890832f077644941549127037e165c1809128865f44941549127061644846b082dc844b165c89441959b6e0894958906711fa065480b430b8552449c892842d037e29642838fcd029207820dfc2a907ce35848939125037e0b7489041bf87ce0aa4893912507f611942d081be85bb16842cb9067258644a2154c52f224a13cc88f828109c20594717804328ca1d2c3ec8d4307aa44841d98b4522450a0621e81651c5d08be03f8e2e8383417402c90a0837f0574833410fa0ce06fc0e08cc3198a1c8a06dcc310d31026624e809781c624fc04b407582aa3f3201ec1c5225200f412c9066807b01d406280c101862f6c07d8f0b222200f415282a9221608bc14d403d821e1d5c06080c3018a2f6c78580f71c5e00f406d8098821f030406180c517b63c2c07b810f1c5d09662cd91248453168489342258a0e19da102d1270b4244920f0c5a120cd073e283814b1f9901d60e28074830b095c3a8414198de448a03ad125018a330c66291290b36165c833912701ee03ec717911100ea448458c845519be107c47092ac80eb44a40a091230182030c06291250b36419c5ed8f0b010603dc717806701f6444403a8185054a0ac415490ad2216205489685811231061606080c3018a44942cd906717b63c2c07b8e2f093e01d406d893f10b10506892859b20ce03ec88880c1018603145ed8f0b01ee38bc24f8075076a050442c87570ea64e843ea876d0aee11c20a0d12500ea036c06182a505620aa4856910b185a192c48e413f8faa4c3a087c0750e9a2a1203ad125018a108c03a9127087210b488f8c8b224101d689280c500ea043c895843b027d043e03a842319be01d4062912d021e04fe3d5911e821f043c8949125087a04fc717410fa24a128403a842301b636a45a2911f224610f40448e2f02d603e4078815920ce44447858fcd021e0b8403481d7275901d689280db154a448407c80f101ee01b424e842f22223c2c833912b0106043c3aa8075225a0b840c2407580da449424e80f720ce03c4785810f0ea644743ea8755028244a403a9123160a14dc4a9407581f2444407b906701e23c2c041911d01b6330c662807522160b740c2d3f103ae05647e64141a24a04fe07b859b20cd01d632f8075045217fc6c4410f989205947be40ef908e4cd2052cbf317e21c8a04fc09f065e089408780a505120c0c3e040a5823a4dac04f80a5090204fc3398cff0cce15d414192ff28724992052c09f030a043c55c932720fa376a04fc25926d6029404f9184814b18b408782a5014a00340e7809f01de0814185862705122a2c45b8a4281df06c40f0877a814b027c5058bff10c221b4112926b0fa6258c48d409f8c5a03bc0c58621013e0cfc0c2810f14862ffc2b1886d27862b9a04fc0ef0c5a062c2ad8589021e0a940c28b110902063ca218649014a40ac4258c6b037a027c5a6913d082e0a040a081450d764c1c1ad433f821e0cfc0e7828906150cfe0c2810f0db62ffc8fb886d278622fa185c185021e1c544618205047a33520c5c643036103be31d8641030a03bc087932709fe062c125d20f190d08960778185a6d618b41b9810f054a06141c28c29048a08941ae8c94844b043c152894903150616185804b030a18b49b5810f0dee1c4c1b9833f04961d741cd8673181e00941128ee3278a45bc4308c030dfd0e6e9b5810f04960c2c48d813f110a0894a098ee2830b18b49b5830b07364a140c28024873718b4942936b25060c2c6e78bff10c62184422926b023a048c27f43858c5a4dac389855b13d10c2e505862d26d60aae3898d7c844b158c58f4185a5060a02087d36b044a18b40c2810f070a156c2c4835d01520dcc1f782ab061611e49ef42aba6fa0e92112c10f070a156c2c4889c830b043c112804b030a282a125c56315890896087862d070a0e6c0c5c56314d106060548c0d06264dfa087c18514160614087818b0c5a02a40c083750ab61304112823520ea00a46a5936a844b4dac37f92750e2a17745498ce484330dd45ff88af10c621b40fb94130fa6374c1c582fd02fa2fe41f8418b8ac6062a102c563164106060c08a0a839f158c56341818c5a156c012818107b602a4240849283030034316810900b216743ae410f830a073c5078181079608142ba8219021e00342ca4219865a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c83381511c5e10d40048f7d007e078c07480790a321d2c2fc800f028e03fc090400fa242023489380750036419c00781511c5e10d40048f7d007e03a403c87490e961d543ea8045223e00f40f18213198633140a180a71e16122c02e91e1072e0d0a053c01b20ce01d40f191210022448c0048f7d030e405c96f8b04811b006c833815500e9003e00d906700ea05540ce808d001e3c2a046c0090036419c8909127011a38bc21a8f7d007e06740d790170206449407480790e9617e428c811e811b006c833815100eb448400d90671f9a01d4046850702d6449a046c0751f9a00448919121011a1db400d906702d6029a055c4b91ac9029e892842d224d02360048f7d0202004489183b5094600f43f087e51ad24ac423994890fda23f41969129202e4474046885517ea232a03ace2f154a00247be803f0022448c89084a3224a03a45cf40458022448ca3280e90771006e12c82052252006c03a80a7008a2a944b88f0a814f44a400891230036448425183b5014e1ff489280ed18dd029e6b480112246045c23840999ad2045c3b4407580ea108c0089123003644841da84a300123df401e845d08b64494717912b01da00fc03c80010e924dd4206813f0be101d688f801b22424494076807508c238bc048c18528c901d688f8011224644940769121225601d480b81ed09521ffc3fe93a11ad202cc3b485f10a6e350203ad12501da00247be84a9033e040c02693490ffd006e0fb8011224636a488f912501da006c21184571c5e0ee4a3240498aae161a00dc4b5256a00246d480110922281429a848d0ad64aec6594011a24a012483381bf002244840249067003600247be8b4500ea108c22b90171c5e045c466407583da042a008c04920ce029c80b81d5010a026403a91250022447c048803d01560b6c06c81f32239034632f8bc88157109424e806d1945029e03a809903da12fa04cd1250092073a03ad1250092419c25881be8093024401e912500924484257807501b2079488e40758122006c8928049224212bc5a28455223a0bec06d40498022447c0248e2f28ca1d4440080e9002212a488f405180123df40808074809305ac00d402d884a12743f6850d0efa1fa45f14011803600247be84871e1605248909125001e038c0d281a320ce405c0b58e2f154a1e3c3a481551f9a102c008401b805a006c894402d805a3c2c2439125223e04540168f0b090e447c892912700123df4024912101a21f5c9ba88ab0b423f340a89066809300b47858051014e02a40048f7d224e121c88f84e3009a449421c941f0092405c08183c3013242b40558c6713661dc422c87dd225617441ec40aba23e449c8928439010a00247be819f20ce05447e6806903b602ac22c83070eb2444448c912c815700247be90ad224e447c271941f225617b438785d116422b14012818325a22c6a04cc02d1e16014424480e480a300240168f0b090e447c01e8f7d0092405c081912500a202ac102810e80a300247be912700a238bca32874b0bf23182024d125224e00b4785801b225215345f281af03c100b60048f7d009200b48334011802244a204bc03d12ed012689380091efa449400781a3202e0044112404580123df4016c1a5001d006e8938597224900563da8078801f449407180091efa011400d9127001e447c21c84e317d201243ab80150539003e00d9127224a00247be8045007a02641dd800f2246126c04b8423088e1114717912b00ae21bc2cb90ed2251003e04c800f007a03740048f7d008a00b204cc01b224e44940048f7d008a448421680988037006c892809302c244840ca816b1b52073e83381bf8b3644a20cac457168a12420b0d12500123df4022849d02c2447c212809682c3006c01e845d1045006e0048f7d008a38bc00d802c8293113c5a2401ba24a38bc200911f198633142118aa5089244ac997860b0c0218ec1dd853509d6006c36541118d362cf42f4410b896a12fa072ccc3198a306a06ec9771c5d018626087f4805b2a1406e8b808013449400491270b42419c0a48fcd224a002489380e5225200b488f80610846042c89085070222117c71781951b6e14dc95888fd202e1534621912282230024893810b00c244942d08d2b20cd042e8928009224e168483380e510fe44a2072d125001201ce2cb9126805b00248939125044a00b4833815d00120454892402da24a08a4004d12500c205840b2814f20ce38bc7e680092242113c22a911f225651943a487d50b3644a4039802d202d01ce25a84f103da2c9c891402da8ca1d24000912103ae019c076803d010a00b403987ef225212840df402d807a0b6c88e859b225212d44d6400982c2419c0a78fcd03ae05947178067224a03b40308423093a19dc2869129005a116c89580010216405c04280090eae044488880e506b23c2a088c03d022206fe896813f90aa4472072c1651c5e019c0b09067029e3f340eb912501da018433b850d225200b422d810b202e021424e842300124e9416d8cc501c9002689583fb1c5e33149d0874d150a01e478580090f2622b442f85f105de044a085d12b1c5e018421184f103da448c085874d150a3c2c3c988ad036a4ed2085c001007a1ffc14f82db01b212e45c2912c805b053c7e6816120ce44940b28e2f0cee1434894849d01da330488f804328ca) (q (ReplayFast.packedGroup 6 0x2140418ee0872f25b47e0837512cd0e160418f331e5e3b4c286857b12c10de64b6858685571f1c56141239f8241245a0408f883202240438cf328d230cc67e40738dce482a00dc01b120a239c02985310a660d8c039881b1026201c47188d911be13342bb8baf011e23bc2e688f680e702140448bf724c2254200dc90500362c8c3698df70ad6120461780c10a9235ba00dc2ab119e006c0398565112901ce04480871a0a047200dcb230c8a2f3c03988f7023a22c400d88c8814719bc08e409990da1f4c430926b27fa11a2030c0a30132012c0ca88631062003403083790ce2048c26a8385036a334c6e74385809606544318831054a171c1c241238132012c051819510c619c459d40a38132012c00686db0ce222a40918099009601841b9856f032a218c42286d70aba28f46ba855d1562028c53e412381322e64030409980c20e5c1cd8059001a06544318861108a49ac1d288d50aba293404c84d5023a048c0518a50874b35e402c439b9b061b6c37d886124d619c41c788a8872f1b6c1bc8671035a00340ca88a910c249ac4c9838f90e2164c98a423181ae08c2030c09f0ce21bdc0308bca870b0e4c1774379847a06740d6800d0ce2159434f435986f2193219fc82d03ea09a413589fb18da13d2197c92714890c06a0c82d8856f01c461242678b5a189c376424d97ba2f7c39142238b321082109c4510601014e1b18052837b15bc63884f880bb0fe402e82d8820f00f453940ff90a24cbc54c408d85b201541114053811a1c3c323864100a629cc2d693051452095452c86210e161ae46808213048a277401e8b95037a19c4375882f1072047441d87b326d219cc3328283166a0adc85b82fd084e1e5413390ae80a71c3c3238641011a188438586b90d76340498280530afa084c12280ff020e16b4197851f049a09544e9898f27aa19c42b28b74865f0ba437689d8849b456c85b817f1b922842083ca2d14ba0954202851f228a05fc8ad40ff820e1c84310824d0f222cd413182650cca00cc069811d282a03fc587921484270d0c86481e504260e1a18fc3732711099e2bc879b08ee4cdc1d54211883a107c01b826682eb358404f408d82ea34040468a6b0e161adc35d90d70ade2a0c84686cf13c619c46be899f0aca23ea0bacd0114e902366808a75125e02343858d0102ea29ac47c831f0e1e188435c86470c82297c54183d300a6267c2b392c710ce202408e88351142278c86483430626084c0f282111a590c7e680808d14e905d6385811b065d02360ba8d010e1e4c140468791166a14e4131802100662a8c08e86752381041e29c8c650749014e9828373041a4e2408383ad01f2014a0bac70b02361b64680870f260a191c3208a29145e28945168405067e289c18f84c50a360f4c2b384e502ea202219fc70b065f1aec65f431f8e161adc9828d7d131d0c2e5978ad116650a3e42a83a8815f13046ab830b0a2e1efc3608d6d07ce135c2b792ed18a60a3c4af938b0c7a02d40578f10861714ac2908c0514b10c1e147895f0c7a2a52181cfa31cc903263ca870501910bbe08e80251e850b962dc89c485bb190406642db8c2e323a125c24b264d0b061af8b68824319bc09042a98aba15ec99c429f86e2002c629429d8dde1c0c57d859e85131b7c37c886b10523bdc96a857d12fe19fc33e8ca30b450a1e2db86108503104c2cf40458dce0112077c79101dd0966432889c83e71ae40f9422f8b22340a114c5410d15089636d86e8800b1a34002421385f62ad2102c6e7196907ce35889b083db19b428941e7840243f20f1d3cd14b103360668c7483c3179424581ca83ab027c42d40738c7601cc7ca41cf8da64a220dfc63b0fe106f63138c871b42123a0c5c18b050e06c20dac4d519f224943ef81b51b2104662dc8118832b00345ff418f9f261c147d641878c761a0c460889b0d29061631b8b4924f2133c22783bb1296396a0bac3d308990586329811c829340242f441418cde2daa09fc675023904861448cd4823f1dd40b68558822b002c76e40cd87c20332087cf3b123d042e06a80c101a6079c60c8b5882071b8c50040ffa3fe251c4db40e580623252071c3930402091a06ec03121c9036e372857d0da21d1a059cbe1194a480421b8e74814f131c675409989aa063c6eb8cd10379025e9fa80cc811b09540044079879a2bb202dc6dd00b617ea029c70f0c8e01fc00f8053177e05d203ad455217501ce2dc894a80a318d49e9401b8b6219d400d40458606421201fc451265d00f611e89dc803719bc144831d0cb100565458011a87e46fa007c0c305de522a004c0151c5e003c21180091efa00fc89280e900f21d4440080110281003e89280112246003c88f80151c5e51943a4874b0faa02643b4857b2251003e00783bb256a449425a912900e6003c1dd92b525ae4cbc00d906700a2055400784b522520054717912501d244b424c85ef0022448c0448fcd03be011401e911105c21ce488e832d0a29011600a8e2f01d244b400891230112442c46582e5169e1d9a01ec01b20ce447406a839d0a020afc160838e802b003c04b8015224e44940078011224600247be911f009a10e427187db0a6e0b7200ac01b02d6419a007c00f00ea448400d90670022448c0048f7d224a05447178aa5007e03a400a400fa24a4484046912700ea) (ReplayFast.packedGroup 6 0xdc31a841d0c8204540d4813315ca07840858691061a16ec019802f0212002c36a82bf1dba4ba4242808f0b0e1bd425d8bb10fd62cdc2c38af926de0792085c2d905a61c8414a8697221a124a056c115015a48d47c040ad8c8204540d4864315f204cc31a8bd5013e01440848621054a177c1f183f7265e07847b680ad0e420cec0f482fd061a0afc39a8493007207f423c8cb90aa62ec40e9810b03222d640f8944b16060d94603811b03ea296430c88ed12ea21b4524895b136507d6559882d04be07d402380df04d60b8c7478eab09560a320fecaf927164a8c42981e483d304540f080ad0d2d0786321864103c2124c240872b07821a4415f8ad283c31c842428d4705b104563218635022a17ac30681a9022a2b5c32189710c8218d40f087210ad60f2429a877513ca2be42c38d1c83c32b5c32189710016190431a81e902662be40f041e98daa0ff20f0c9fb28121a5a08ac64303c225c408486410c6a01441f9848b090e0454166869702664cbc57c820718c62f5c15781e5a43207f44f24115891604520f0c00b0daa009c24582c70e4504ce0d48534815b1a444be405186261a5c9e983b500a23b540508fdb122a072a028c05110ca02b41ac8fd2815b0c4c34b867300a24f4c3218bcf06e21b5406284b7001629dc391807f03c20d742ac8b9714c501469e98c4d06e204540f0839f0626014431a829f184e0e7c0f283b90626014431a829f200e18bc1da8f7306260e2415288b90eea1f9c08f806b02b6513416f89230f1626fc4a9813300ca02b40f441e580a20bd41a190c903ca0e1a1e5c97103950ee6339839f0c82188464b8a62853f0bd47888b7080a30e7c02883130d2e3dcc1da83130daa0e7c9e9837105aa002c34b80510e46122407082071a820a7c0e485e50c8225c41dc82fb070d0ee61a1892302da047c57c8ad4876b0dc425242f3823a278c33786f716d623e404f8565024e267a10dca5128022cf417e8a5f076a086c54583650a6a02c47a887770b6e311210dcb3d14be190457d859f10a205b410d82f30b36193a179c64111ae0bca1dac7d1133d0eae79a8f0d04e636c21d2ce3122723f7489741d59e8620cc33686cf03a90e865648a22873728a412a8a74868f2ea441185ea867b414c59542e5967a21f42f641b7836e1dd205ecaf30c6a02f47df86f70a6a2be4006835d23dd02f637b8fbf0a6a2be4006863523de3efc37b853515f2027c2da86f3032a21ac414800d0bd2052430182e51b2e042411f92e305120d1c073833d02e63bd40fb80bd197248542d24397832a348443142898daa302200dc01b05110e1600d93708637006c1d0430980361d9a16ec01b0e710aee00d8fd08557006c72442a380361cba150c01b0cf50a6e00d87fa84ff006c9f8425380364e920fcc01b142d07a600d8308839f51e469a41bba38e179486f41b9943e31d41ee41b782ce15620d7c46702d6118a091d3950da6190438493d31bee1aec35c8eff0292288412193f50b1a15ac84c847910ed03462988052811b25c4046408fa69a4d0415140898cbe1242043c9170ee60ab48654085860232ba041d1f10bea4752039d0990d8a19a202dc6ff10c249ac4318819100a020c02d8072810715fc33e840880f315940fc85810b49019e035806704fd01ce00d93a500e6299c48484d109a61cda039c01b09ca132c264937080b71bfc430926b10c62014129867f00b6450435284e514cd006e041801b00e62ffc310802500f218a447b408380e6065400d4073919e218ca098085010e0db200dc0730036022404182ab113d0226042808718461e2493593c506da4ff4494401b8036234a041c073010a021c1b6889880e7241400d808f00e60d840428089010634bc79581cf2069023e039837f199e02140448083207a073c798407381a2023c2ba8085010e233c03988c881a3023c2ba81b711a606bc0db8123011e13c420c892b0de2034436980850112020c04387b1282620641b68543125a152c15082bb05ba24c2091c08f09e20214043812306fe408a091c085010e07a2047c0870246023c18d80831e3a06ec67e81b8835f021404388b524161b9445d408f836e023c2be88ba811f023c2be8928811f048c04788f70afa0214043836d0f8a21243e386ef0112021c50f89690cde19740d7865b0b56027c3398bd3187e2d120d7c089010e19bc32e869d0e2d023e0478085010e15f43718dd51251023e091831b0bde3bcc14d81af011e073a14dc083010e313c2fb8f0918a23c52091c31b036e1b4c04193f9169a0344823829b0246153c15086ef1de623dc1c28f371e1a17dc7974385836e048c2b693f9037306e46404379a10616848f3429b8cc20c6c0db80d11e8a1a5c14d80331e8e33fc5a0431b836e0c6c06881b706360de48c5869686f30c6c0db8085010619841bc83851dd50de618d8661036e021404183791dce0e16565869686f30c6c33081b7010a020c2cd86971e8a2bdc9708ed68637021404390290da629fc20c8085010e409c2cd8b791ffd07a61b09020839f1b4c0dc9168836f07a405481cf141a020c04480871e323cc464281b683d302a40e780830112035c50690411e61073e05481e90106021c5d381ce83d30de44b680a906361bc4377837f1de60e6c0f48384863725b4369839719ae0e6c79185a702461c4418d439b8152))) (q (ReplayFast.packedGroup 6 0x3e211800f008601bc07c80fb08d60c5c0b0832d00521b543698245006203945ab8c5b02ce056c089406f80860364021800f0da627cc03780291a1a329c995861512862a2a037c02900dd010e211871d0e3e01c40c8832d001a010c69d81af039205bc0b6816702b62e1c64182b7014906be4f98ad8832301c40078191079e1c74358871f08ce118c0d7816f1a7631a469880250b36459c69b81e117420df41d389f28323064436b86d500b24eac04f81d283231b5c36a8059162a338c2e440718daa1b5c00780f901f607142358467013e145c1e7807100b206440f18b150b9218a433986151639078e36a81d3922629ca0c8c0fb1be901c60068df480870d7469d400f801e074c38e87f11de62e34246400f88461c7438f86b3001e02bc0128d3b1b2a05b422b844f02ce056c6418b871ace0294612804300e2075c19689210712080c0cf8df518aa12d44528048801f003c06cc6d50da600a4018824501ca0e6464c400f92d6003c07a80d907861d3c3d586d50da600a40f182450321078e07d81c518fd036638e8492801f25ac4f986b10d5a0364007887683c31ac4a4141d381aa031456c41c9815e00946ca4191806232a2072c6d50da6091407241858e3a15520b0c9f30da60d949dd8d2280df1b54369806e827f34d41cc8d5082771b545418a2d286628fa091c43d1acd044e5fe807117a103260b2816b12e204ea056c57b0e2e49fc6e882a90f8e11bc351867306d21d6c0b04073815a044c0088a5d0d9e01cc5a4863b14b214c404f9354815b01cc0c2811314ba19b40df811c811b1b3c338924c80e7297c37180730246044c0088a5d111e023408e866d2649023609f807380e617bc0c88711015a291c089801100a642341b883130392023480380c8815b29642be81130dc61c440c886d30e5222343e99289015901ce089801118ba074c0c881230e420dd41618a59146e265419c8a5b090201ca0e9c1130e2206443699289132a044c3698c9b11ea296c52b881d146d064608980110246297413389d8830b004408941238246156c08989d9030a423438980d126e5061609189d90ab6044c3698a47002229740c28675023a14f417441858c4e1b8c38a8fa71b7642144438269107a3372094c5ad063a1b8c12a8627286604343dc87bd114e20fc28485fc8247044c0088a5d0496044c0088a5d190e20bc4218113002229742ad86d3146e291c558811d1a320dcc174411383c6298a00dc521003503be1ba80a90a7a03bc01486b120ea0c044a6820b02521d82077c30d052d021e48b8087054e3c7a06ec24501b902ce08e866f004a0474179881f13a50276080831a80bb482402e4083823a19bc4c2401d8e261b541bb92e88023360432280830c82007400886ef03a5004604e8641010600740088707114631e204ec3630106048c2c340838166014c0778155179e190474d930100224bf41b187090d723bfc51092cb0d6e16e46be8939013a0c3c0898123030a1074a2a800902762d54041899e81df02cc320930100224bf41b187090d723bfc51092cb0d6e35f449c8123013a0b9402981710a0203ba059c641230a02740088d0d0c82061443b809d002219040c2864518fa0b94a2a8f47277602cc6498aff13c903be14e8958813b190434d4011802216dc01786b90e1219140f2869b05ca027486285b504a21c1c0b6826c813b00442f186bf0b6e1b5436386b9013a45b44bc802f0d360b2c248409d80221afc36a92e9002216dc362872103c2154400885b50b6e00bc8ef916c802300bc2f48c150daa23d404e810900a200bc2f492cb054a3604322811103d21c642dc848b090a1a6c7b280e103ca0dfc8b680ef0d3619142f481910dde356c43b821b0c463d743818010832317a48b680ef0c8a1c1c384828902da252c96b820726ca06420f4c00b190102760178610802b00bc862801501de2d8434c401580a20d94058802f0daa0dfc00a8fbf0b6a00bc0288365013a0d1c2e0409d86ca46fc004831504e2460a00ac37f1a4a005437a809d00122a2c1bf8015237e25ec2f991c083cb078436a88f50b0d078601782c91f2a074e46b887683230eac0598ef1134a297c12a83a4822b05bc57540ada5de265204cd3fd133100be0568099005e179408a82bd058a022434b41158132002c01785e10daa199407086910e46122416a40ad805e179439082cf092d026608a8641005e02b408485e5047e090432186350c4202bc04c856b08fa0cf459c8547013e14d41e2814328961dd452c801b14bd026608a863500a202b4084819510c249ac08e9215172e47fc04c8f96826750f424841158c6a1904545810900a2042e4d18a55027e19aa056c64100a200bc31a8b5d06ca002408580b10159042e0848051005e179431a825b021629445178a7d148230044cf410b805e014431a8b5d0c820d9400483a100a200bc08586410212188436e86fb10da1f4c31a8b5d06ca002412a92ef131d042e01780510c6a2d743208365001202b6545808f84aa28ca017c635022a02b457281e1021615e432180ad006e18d420e8641022a06a40998ae503c2042c02886910b7600cc01781090c42023c16b872109261fac0c8847903f906461528af903220bf45d8911703ee04fc5458a750dfe1b6c59f886b15b62ecc52441919eaa4904755925508620202047c643015a) (q (ReplayFast.packedGroup 6 0xe014800f0e3e01f435e800280fb51dc0144003805225c4014807102c605bc03e807300021c7438f86d30dae07440408003014a316c5ce8cab034a31eca3c40a580021b5436980308007003c5e88bd90562000a040c6d313cd01f6038816900510006038802902d2020433985750002102200cc02900fa01c40ab816f001e1c7c3698dfb29260a3a000c019010201c4014800f0e3e1b4c000800d00fa2154a3d4019810215d433980730032148ca3c408b82c62fb2040c071005205bc5b74071801e020434d802908c234d469880710b4231a2040c0811a76022c66f8d28811734c4039808b084a349a045c0290e3a1b5436b805707f20ef44b8849281031b4c03986d7010234a4219808a81031b4c03986d70102349c21f808b8a6a34d2040c0290daa1b5ca304043887201ca014c71d0d6600a4021800f0d2e12e40244029814a003c34b808100521ac4356808b0c36010c06384810155031e021800f0d2e12e404586ad0d6a1c7c369828518c60ea40f8835b06ca348a052c587008502460078696811702040218575001e1c7c34d86970c4218f417c8673188e401c16880a50daa1b4c2048030809f003c34d4029801e1a6c34b86d500de04f44e280288087013c4c1800f0d3602040458d1300863074610845508b6305c0488c128087010c0ad81550571010e4c18d85008634d2045c04f13062d2c3d28b7e8103260c00786970d361b4c36b8cdf018e01cc36986d70a6a065a034c6070c91013e4c1800f0d2e013c78d86d314f1013e007869b0d2e1b5402789c500de0be40348b831a3609bc66d40698a1a01a2037c4b7193d01a60078d0b16e609bc665404f9306003c34b86730d361b5438f86d3009e00a43049007027a0b44034803100321434685827516e501a6656850d1941013e00786970d36013c3048028809f003c34d86d30daa192403489830d2e1c7c0149007027a0b44027845b00de2d5c6548cad192232346508c9d1a26077c24f8c5f27422a32037c6d5020d013e0078d168087054c63f40298052010c5ab826f1911010e13a8d108053003c5b18c9104d632f2007c06f009e010c00780730daa1b4c1ee80290d06009450e406f809e1a44007804f0102184c045806e8103022c00786b10d5a020406792e3170e008c94940cf8d22013a040c04f0116003c36a86d31ee61924037cd77170e25c459e806e809f022c00780730daa1b4c027864907ba2e1c07c887d00fe359c011841d1aee109c46d8d94809f0364310808b0086003c03986d50d621ab436986d700520914067861f07f62d140408b8b16f62d5c5ad8b77094e00c403582e7042e281c5bf8b670db6056c0b681670c3a2d2c5a98b470766013c08080ed03ae0e12040c00f0101033e00780d90c1e0204045800f00e61b4c36b80cf16f50366045800f0daa1ac43698615168a198c2298b87004a00a4122803116ad022e00780d9168a1c7404589a081b3003c03986d30dae03646b5844701c9036600780730da61b5c21884350a6a3612021c6d5054a09140078043010303e40c24043854a010c040800f0da601cc36b8b4316f60364067cb73085a031e29a8b7e8103020400780730e3a031c5dc843113422ed2063c00f0daa1b4c34886490e3a03a469880cf01ea003c03986d50d621ab438f86d71ad6187c21582eb1abe2bdc7e3821f0732031c2938037147103a600780730da61b5c218844701b2039629a8d7081b3003c38e80cf968a022e478848c8103003c03980811b162f0c4b89491170e23c40914081801e01cc36a86d3010206e40128031173a32a44b893b68087022c15280430102003c36a86d30dae027c57c8cab056a38ac018408b801e16a2040c00f0daa1ac435686d30c420f743f893090e761fca037c0730e3a1b5436b8d8b170e10946b38aef0eca015c57440438e3a003c049806f1342010c039887d010210c467a82ad195102065af82ad16ad01be049948c808732841568cee801f003c38e8734801f003c021806f01b20d74634808106ba108c0678d3108aa118422d80ed1a522d9c1eb8d2681030364037835d01d2003c021871f074e0dec63484230e3a0394067898300c234c4230845b0b3602042468d370962022a072c0d900de0d7401480e481b3003c07480d90c7a0992074c0e900de1b54014824502260d7409d411381d21b540148245022604ee5d68b668227044c3698225001e01bc09f8517005218841cc814300961be443087b70275050e36a82450da600c464c413f930604fa074c06f001e118401480cf01d21b5436b80e51a6a012c9d540cf86ba033a089c63d001d03a60378399001e11843cf40d9861e01ba040c71d0da61b5c24b8d4d177a02045bf406f801e01bc369862105fa1b54014824502c202944c18247049e00c2052cc9506823262037c02900de27cc021816106322bdc35686b50e3e1b4c36b8c8506a625141ad8143029a29840c98d511de2173a037c6ad0d6a0bb40b089450f3d010e037804305da0bac0b086ad0d6a347a037c3a3001e01c40378b6680e3054422c8461181634a469a8507039d01be10683a308461c7436a871f0dae01bc64a9481048a31744858bab054a243c12687a1034630f2037c39d0746003c35686b50da61b5c4c18d351a9a11540aa8d271a5234c41aa849d01d209ac39880090bde3192021c02925c1) (ReplayFast.packedGroup 6 0x18841aa8bcd06b2457c032921506f1019e033807987ce4b9c297856f060d019e29783e70ade13dc26b8c0507be019c24680b52716058c0a5815d01ae03541a490c90705019e00083e70a5e0f7c2b791990ede13dc36486c50d821aec12e85cb25d901961f392e7180a04941ef852f03320cb402d8163029605748f7903923923f84840845903b6041409b91e523a61df4076825680b70f9c2b780b4804f0fcc03992d3168a06da00ec11300e60194295809f003a009437f8869107e009c2da811d1c5619bc02d40638ad6004a013c01d02261bdc00a802500ca06c4039852b00ce3e5431a92791442018c08883cf0486088403c80270dfd01e6039856b0ebe426429a8b4510a1019e039811300ca14ac00e80250db61be4434883f013e27b4051805b8dee005408e93630165009e430926b10c62014a05852b0d9a004c0158cc70146019a00ec1130dee0074028802f1aaa0d941bf8081237d007608986f70362016c12d801300e614ac00e86350c42105437c85b7014e01e4089801d0c6a016c013932d16021bdc03281b104b6004c039852b0c42105437c886b105221849358869107e218c40c85b7013e29ac8a08db3136a33ac6a2867f0ce6109421e86a515a633c42fe93f5280e11bc035803b00aa36d433c854280f3044c00e863500b61bdc03281b104b6004c039852b0c42105437c886124d6218c40c8805012e00ac3398cf108de4984532405b82260194039852b013e1bdc0d885b7003a188431a84150df221a4a13886b10520f3c0638863100a004c0158a6b0d9a502c663881910c249ac033805b012e19cc678848708de179456e85431a8a265c09081a11ae5019e8f989ea80b7004c15982370476019c4cb8d4500f207fc02d40c78226007431a85b7188a179456e86f700ca01cc240913d205635343488971067d025e8a08012803b044c6aa8001022631dc2db87110dee06c4039852b188a025c339801d0d3604440638280803b1b6c00e92eb00260386430926b2281025e2db8149012e31d2032c113027a04ec31a81230b6e33ec9968b010bca1b6c31086f7036201cc2b7825b0a8e1bd409f941f012a145c26186f910c620640329407143501962c3801301c211bc08f806511d233345aa819f034e151209fc00114424cb4a4f8711120213b43ba413d8226048c37b81b1027a15bc00392b7143504f60588113027618d46c48dae8277000408983e50dee048c0d88903186e2884143813b0d8a1afc35c8901000d04ee30881128247044c37b8015005e0a1a090c09f144e2374514411380b203d69e68a7281e300046fb40d980020362048c045068a3352040c0730c5601cc3198a8a802702040098a4c8117156403940138116024400940e99afa0d7c0298373058227bc0b58741074d022e009938d149a02060458081002503960e68bc505a9022e072811d0116277c49a81211479022e009808b06ea15cc64080a90b0e29c490a85d51aa60bf49bf40e58002004c0458711037e29f4125928913bd004e07280e901162a0400980b112e62c92074ca8100b2004e54080e900c2004c0748a810116013c53d862f1396027a074c0f101d2022c0848a7a81e3022c07480131502065443188451062003436d81ec81d32a040ca80ab90c249ac1db931480272a040ca886d0fa621849358869107e218ca09800d065a1b6c072808b033a03a405589fd117a27dc457838b172e4c540ec82e101d612b4078827f129e4e04009821d03120daa055ca81011603d44b980aa81eb03a4540819510da1f4c0728af1264e2862074c0e9147903c61b4836d0d4e0c9419181890f0e1e1441081f905361a0403685fc81d32a0400680e50116086452640e58002022c1b9928101d22a04072804b032a218c4228831001a1b6c04581ed023903a60008a8101ca012c0458373250206544318831126a0bba072ca7b0316022a06cc373250102961e9807281170294515808b133623fc53840a5814a004453d929d0de24a9c8be92f514ce29f4538852500e5022e0458a4c814b022c0528a4c819f00bc11440a5947a266c5408201019e0364052800d115d03664578205001a28aa067c201004a22ba052c08b003206b4557408ba42a029404581dd150102ae0308a7a811702941af938d01a2022c03940a5814a2a040d68a7b00a2277c51580ab14ce1b8403e83af0c0a19bc08e8d551bbd031e63b848521b902ae5798dde814b4e34048c07301a20d8c045ca7114ce027c008939514f6149453e4081802229ea03ec6430ef625bc7df83e90b7216dc0d9817680e32e4c2fe404f8c960502016c5f71e51006619681ad0032293a014c7c910420a84184806b0661006601482fd003245e464b40298dc2492c00cc6210d2619cc31086e1001f4fac842400386162742000c091005201c4001815702de0004007845908be260400c807d184236146b18d93020200b200cc071005200040b49466801f013c000802900e205bc0ab8d95184a25746ce4001805201c438f80010daa091402a876102c6003c180815701e2400c0b480e700061ab435a885506b60062000c0030052003c00084610d3500064c1804f00020204a2d800300e200a400786d50e3e1b4c6558d9508b2117c6c28d711ac600c416c80f102ae3084080802d1b2621546a8404f8c42013a040c071130601f6014816f0115)))) (q (q (ReplayFast.packedGroup 6 0x2240ce8099023a19bc336805f001a002c0008015005e01a408c80e709ba0ca477a80b08113013c04980890239024e337866d00be042400640898e22013c044800d0ce201e402f408992e6013a034c0130e2a01f419c808480c3018402f405da0f61c1484b405188c610a4039401b81fe01ca000c00100360c4c028805d011201a202ec05b00020dc4189805100ba00dc504869719d21a6a044c05b000214d200dc37100a2006c1e540698d2e1a6c03480c680b71a1c02d8587014e0dc4629835d1a71016e343801300020dc4189805100b61a5c34d82fb12a61924344856f00324fec00b937f271e25c42c5405b8686248c1b8815f02da06f2000c001023a016c044809b189a19cc189869b0c42000408e8051001a016c04480d510ca0a4405883590b5a033439f807c81132194104405b86261a5c000811d00a23b540508093011100061b8800100b603541898f110d2e12e44ff83130d2e0144006869b0c42377433980e50162222437180a70e59024e1f580be80b70c4c34b80e50c962edc028800d01ca0dc400083130d2e1a6c310864b1aca248c0fb8ddd0f1a0b540498c0d0032016c2b5804f017a06aa072c63d27a50186030807d015215c41ba80850baa43f49fe82fd03ee2214a0980e480c30184041400d801a2a1a076c00d066d023e006808e81bb003406e40e7801a042a066c00d146502f6006832e816300345454031801a00c2057c00d060902ae0069270814f003482e4099801a241a042c00d14f1020e0068a5480fb0034522406f801a29ba02fc00d13cd013e00689a280972e64009403d8c4a01ca012c1ef070d007e0738114803b1354009400d815e1bdc00689730039006e4b88b3d0109003601e801f003a003400d899d007a065443687d314e60094009825925de293a012c19510c6206401e85610b0a089c0c18a3e803f0074006802f00362e5c33980cc8037007c01e802500362a0a012c0a70039003600f803d004a2a0c006801b945a38a451f400d804a00f44ce801f150623ac0068a730096108c0018a690ace006a025c03d004a29cc0ca8861101e007c541800d003a01cc29193ff0221003600f803d001a18a40558a82804b02ac025801c803f02bc087801d815e007405e802501da007c057805100260074057806f023a19d4179403987da345402f8b16804b009400ec01f015e014400e80ab250625ba012c01f015e01440ca886b013e1bdc08e804f13b622cc012807d00e62ecc4ee4025836218bc01c401f81620654012801f132226e451a401f816200940ca886124d6026405780b101e200940ca886d0fa6020c067800b005e4314431881925de292446a88c50232004c00f832919723bd47cb8b96810704743378d8701050096057862f0dee06c4386802500731dec76c85b9144216ec72b803881e302c41cb80b1032a502c366809f198e004c076c0af000613548a483f30ad2151c01340b5a5de292a012c0b5004a3d9a057c03d01e902ae03e801c814f16dc4b7801c812b33e4009406183024be202dc55b00b501661ba8018807b01640258059032a21a4006803d023a025449e8059032a218c41882ef046a211408e866d007a16bc0068933079e09f405380611a42145c0ba40a7832a502c08f8012812b0164006819510c620c408e8933079e0bbc11a88450cda00f42d7827d06e202bc030cabd10e2264a025c19510c249ac0068b97262a3d9c33980ec807b0184078811d020a012c05389db000611fc082804b01b2029c4ed80ab0026000c0398095032a218440789e3155a00f2055c00d09020d3428b83f4814f04142e3804b01b202541c9819510c63ddc2e9851d13b9025608285c7009609140ca8863103220c400686f713aa029c36285ab250616f42ec8985079e02544ed92d1118a004a04ac003036a02543248013130e270a053c0ab020a012c0ca89db02420f3c96880a700250486082804b032a218c4028831001a17742ec87150d4a16b427289e30a520f3403940ab820a012c0ca800d1bae02aa078c6db01e2004c082804b032a19b4a05811f8d9a331a078c105009600340ca886310623d0c33685c701e236b41c941138aa2004a082c061022601640ca886124d604142e389d713760e3c690411380b2047c0018061001a4e64089411f80b200346ab81138caa04461fa8012820b218c0ca805881db170c00940e1a396471429d9030818f1dd42328072816b004c3898078800300045b640b38002452a051c0010269025e0008b06810300043d4407b8002514203cc0012511019600088e480b7000495c401980021c8a001c93726ce000c297895f00f24d741e6805a800701945dd856f07ce466403d8ad7038241cc29784f70d82130c9b3895f091a11bc04080970006016400c400380020dfc2c38013139e000c93f91fd0ba6306c877409780020cd2040c3e70ade12344af8bbb0a5e13dc26b938b0d82314c1668f108033006444590a113562aa454b82010e8501be070819480cf00046d3406580020f9c2b7852f25ce301409284f7025a1aec36286c900ce1644107895f091a019432f829926ba4a8459880b480cb019c4af8c05025a14bc26b856f07ce13dc09283df25ce2a8c032935d077e01bc236406580ce30141f3856f091a11ec4af852f09ee1b142c886bb0d920f7c0508a1f016a04bc0b1814b02ba) (q (ReplayFast.packedGroup 6 0x9148e392b5054a474404583b102b205944b8816b00aa3f7c7c98f2d20fe0924080804d0ec6085409740858002011c9ca84bc808f0004008801721be011c0498e650606041c13a800923120bac18c81c50109024e0008017011e14c44b8816b20fe038c033cce100ae2bbc3ce82931221011e86f808f054a011c8c480671e5a0b4c13a8e6502b205940b58fdf1f2641fc3bc832d05e209a4004406792e209d47324047808e3cb44b8800101520b346999395190202cc03184890116045c20f841d025a035401a92de808f000415290df011e011c9ca8315061a019c0ac816502d621f403f8fdf1f2641fc8e38021004604043b18261083a1d4c00491d107620aea033c001011e14c4181800904c200dc3ce8066811f00045a491e5012602540478e64812b0004049870f007210740628f6881274744000801723ca03fc8f4810f1cca03948e3870b08ee1bc49e491b8811f041499791c6810b15f48f34027880e009a041d1e30001014e2988000800f15bc9978a90800b00043f1801700020014008800714a2293c3678a3502524a9c51140078006001405e8874800b000400b80110aca292c53982010d9e28ec9778bc10f9a1f2c33684d924d60474002800700a636aa03ec017016901ce00b814914c9016e2ef828880a71b8c3728a74805741e48e3859b239500963728084802f000403e802b01d200040158373041a0d8c1d6818d063e01f42b98d7d00020bb41b18053002e1d04012805b02e100ae03e802b0bb60002015c08f005601cc0058a73013e00041b18082811f00040158073011e0044534408f800200ac04783cf002229cc4ce8a8313c22cb405f80010ace131436880530a2e15f4a1881031022204c08e88051032209c27382db0281023e000802b00a6145c2b1801114e62a0c59680858afa04da015c00100e6027c1b1939500fa021405280530a2e00ac0478cf715c2423408e80a1098e2432047c0a5011e02542be8092812b19c403440938002014c28b89e30dca04da047ca7504ce2772015c00106c601f404280a500c6045c015857b239500ae000808500a6145c03e80a500c600ac4018817101220d408b8363272a171c0398cbb090a122c99781cb172a15dc37e817d023e438c0648392810b00040398a65132e15941b1939514d6020c13389da810700040298517219207dc6cd407da71a000203ad3950001016e0008395190214540bc805b01424e3c2c5407381a20002036d1cd23d604848ec4067883a022a02fc26504c6034c019814680b707ac1e38232809f013c02d8e71020a480a02dc0e5022a39da027d1fb1cde043c8fa404b9cba46ec0878105236a4cbc8d940498c76000201cc0010c76107a018cb49000100be3238000802b48e4928810f1d41003600087070dde006a005c01100030054017800d0016150405380a10002024c033402f80fa02144a0804f07020032013cb45011d00360058003002a0034018808500fa02bc9fe857d017a22144439413102623441b4400d802a002c013800d0d9e00bc03e4027804e1a1411840318062005402f403180fa0004041800b010a003403680310aba43f42ea93fd000603ac0fd82ff110a02fc091807305422114058828b000a11c40a54031a48a4342002c005004d0006000800b00b62bcc00180490de6157c01c811d001a00c40254049809200040058af3001a19c48398075023a510c06c846f002602ac076857b15c501d6005805b00022bcc018800d000600e4025c0f121ed0126005805b00bd00e600580ab0aba012a013c56f003a004c02480078026023a000c00100ea002c1f98095186e001c01c856f0a8e009c005409580ea06a40054007801601d4a528007001601d406e85e5012a15ec321862f015602c4726846f2292507c26185170a7e206c40981350109001e005807501ba18bc00340dd80ea339c005408f803a044a03ac00d0162189c06e800b00b6000c01882450c9202c4047807481bb002c02d835d000619241ee80dc829b034c97b406f814a21e2005c06f001601a4042414b97f60472077c0ad01dd05260f38a488287382c01540e181c2042c6bd41258656383408c8e08823f04b46bd811123aa40cc29d91ce82130494084811f1cc904960928e6a8283018c009848c827f37347d881091f3d04f60678e608277471c732811523a104de05f9000826b02fc288412d825a476a065c0d5018a032c4ab412f85461d4a096d1e70a7640da089c0a70225049e00e80a709f1049608891e880e70ffc0394123880601ca090c42500e5047e2178072823310b40394115885601ca088c43100e5043e21a8072821710f40394109886e01ca082c44100e503fe219807281eb18ac03940f18c6201ca073c44300e50396213807281b710fc03940cf888e01ca066c44b00e502fe2028072817b147c03940138902004a056c56d0025029e2b4801281431c4c009409b83ee088a030c51900c102661dd8212812700440934089882201ca034c56301b501862b1884c805f002c2ae8dd10d4200ba00ac061002a41cc005882b110a4ff40424061854a02ac030809e805f02b482c40158212013c055800b0002033c0418e892299002e0058089033a1c5400a800100be19c4006834b263e00bc2408afd04b64b4c33983cf010a2134037402f80d2022200ac0830112080487e80848017) (ReplayFast.packedGroup 6 0x1b2407180a32812332200fc02501c60d5c1aa82f7025d0026012803902b207cc076897101c60024094835506923a7480386c3064e04dca0480c301a60534411807f004619942488ce104ee2d62004c01f007203b408381150296107c01c80ed12e200940ac81f3104601fc010800b01c60f441ab880b001200ec011816b00a61244670813b18e6032405c8b59092e3d1401686910cbe353c043802b131a02944c4402d808e01ac34b806d016e0b9c152899f112200b201bc04702fe2d14687804100c6160c0704035804a00d401c401f8016007a01ac155006d007e01c805301da00940718cbb138a400c20e801f0115009601c80ed00ea010c01c805f02b204fc029800b006a00940568059048a015201ac075008600e402f8e9b02aa053c0ac8053006a002c08b804b038e0092025c08b090e047a01ac41d083e00d406a8146808701d401c80ed009615cc0338b69001601641228095008e311c3ca812300ae010a033c03900a6012c076800b12e2019a025c03900a6012a02ac0951391012e005809f00960154039804d0072145c03d80a509d2200c406926b0fa64ff403e899880f7267406b88ff14e501ce0428a29131e0334100882480ab012c03a811b00aa0096004809f0072145c0398085145a02945178025145101ce12a8a7501b223fc4cf405584ca098c061813300423842025c0ed0071010e8da81111cb900e6041803880272ea402a8013049100e6039804b0062040c0238119007211dc01f81c50b2e475201cc119008602c40718103238600e428a91b280e700c40398102809700c404181030162038c03d869719be011c8e9804b0242472423b9337237501ee0818083008e012c07c887d00fe47240118121183d01ce025804680af3574620848c8097015c025803f027a474a02bc0570086033c72f4057a392042c733404b823204447334037825e0d42019c0370066033c08c8e70806f39d4900810f242500ce73b81112405004e0628033266e004c060858f1eb900ce07180ff0161006e00d9203242604848fd401b8036480407291f88037010c08c91f4802b00c400d8031018a00dc20d8015001600ca00ac12d002900ce3ce80c6802b030401880c50b1e00cc0a380370836004c0b9811b001a00542cd80018c42049406781110001004e01b80c5256a03dc063801300161e7200ac01500963a4408c8ea68097033c088923c802700c40258cbf0d7602c407f803101e618e406180c501f61a5c3478013009632fc35d80b1018202ec33981f7266e054c1b3808f14ea0e3455387ca8097030407b80c302be02c407183870095004603989c0801b004405480a7008e015c0b18167001a056c02380e700ae057c0538163142a13bc040807b1c46417c04d810f080e43ca03dc05709de029c02380e702be03fc0b1809700f6043c13a8099233a183c108407b942a39541348e3900f639d204bc05709de029c05e808f0256011c073815f01fe058c50a80970132383410089988133043c135906d2286166404c91568153011c053805702c6059c00680e701fe285474f80d1245202a4277808121fe09d413591ad012e4552040c5e50101034602b804702ce0f3c08240a9815243fc13a826b235a45545b08c6501a21e7202dc13100b6271a0adc04702c6031c0188006820b029c02b804701fe058c04a91f9012a484c0828e74814f056c076802f014d056e02b8163008d017606e8112800301740004125824a00020a8d1850001005e00b83a08297005c4294149837e00020a0c187000104fe00b8cce8277424c000413789f6000209ac0170c4504ce00b8d8e825f005c9ee412da54e0002094c8930001048e00b8d0c822b005c6424113a5ea0002084d2f30001041e00b930682071c3c00040ff86c20002076c533000103a6383800081cf1c0400040e38de2000206ec6ef0001036e00b8a4881b3005c52840d7802e293a068c6370001033600b8a22816f005c18c40b58e0a0002058c70b000102be00b89d68157005c51a40a788da11ac1dd800112d621ea050d0b518ca434a049cda51459015e00880010a5a000402380931f621c140c780a1014e3e7c0878dcd0f3611dc7ba80c1018a015c09380bb0b323eba02bc001008e024c7d8818f014e3e7c0878dcd01420d842bc8f8d00ae3e0c05482691ef502a62f28cba80af000423b80c300ae02dc13286370f39029e050932f0002024c31d8fb08143000402380931f62063c3828f9b020a03946e68f9f12e22d246ae84908127011c050862101260eec96b8692812718840238f9f027e03fc04940a19f36039c06d8dcd012705bc7d6408580e6269a008c001008e0d84000809f01260044a0086470a2e011c90b808502d2421c0008017029a485c5a48265226609c41cd85d5074100460008047106e484c3828533242e03c40088a72812b005c1bf40938002005c9f38046811f005c52540859cea033413d8273010a46443579132810b39d400090eb04ea09ac13c91912266485c31f8c64809b01cc4cb4005800a267a023c0012352011c04991d0808f005c000808f168a02540428009008e14c402680d7018a2ea47329185178e09bc0999188812b005c0268c4b2371024e0008047009a03145d48e65046a023c29883fb0212045409d81bb19750136000801100020214004806b008e023c2988cbb138a))) (q (ReplayFast.packedGroup 5 0x5400b866d054a0474388810900f2290407880050022029400d916b0f9a1f2c418941324d634fc2ec401b801a19cc11c869705fa423c11587c0802f1b3c373800d0ce6005c479801b10e64a343a38bc124d61edc17e82e101d612b40ec869504a600a431093850d024ff487b826925920cc419081388037156c04a801b06ea01641a7819b13de044c3d1401b800a05ea00bc00d01b10056006801301b2003433989e30ce24c9c11e8cd50f9a1f2c141883124d6005408e809111061ae42eb811301e10056a29810901e1004e516800d145e00c40a08053023a28a4513866d00d10036671802f19c60094006801300ee007c04a8032802717bc01b867500250036671802f0bde19d40068013807a0472006c037004a338c00f8673001a1a5c2bc8095003500360058675023a0034012801727aa17bc33985c504c6025401d400d99c60034017867519c60094009811d0016091400f86730b8a3c3c04a804e8027007c0058012801b00946718023002e19d433e867f0226007c00a802d005600d44b88039017e00348308fcb1e0e037c15540399ef2416c7e28f010202037c0eb82dc801b17bc2fb80bf02320284006905f013a3f2200ac5ef0072387c59a826304ca02fc116801501a608bc555403d883e1834065403b9ce217dc71840399c2a17dc70f40178ce6042401c8675023a19cc00580d7007a0cb437185ef002e00ec05785c504c6025405591392866007c3de9135107e341c08c913280771bac05f808e807300dc01c800b19c61884371932709fa09543e78a730f7620f405f8070807319cc34986750ce600e43718255003e0cb42f7811d001627842e28263012a28fc89a831d021a166446340398d9e16b401c803b063a095431086e3147600bc05f85fd107e22249fe403b8dc61e643dc93d68073008c00f832d0cea1b8c2f784c30d52095408688c7023a1c4404a80650b3244d201bc6730211006600c831080030dbc000403582ae0002016c163000100ae0b48000804b03fc000402381ce0002010c1670001007e05a80008033057c0004009800205b4018400180ea009401c80ed0012054400c8001007e00da000c039003200940a280ed00122da4045801f0002045c258806318c6124c0598122800300e40008018803f009400c81450b1e00e4000c00902aa009401c80ed02a2011c000801f0222342200fc59b23a9006601c80ed0012014c00c808b0112107c20e8131026a05c200cc025007203b4004815116d2014c071801f02e2016c2b980190386009401c80ed00120544071805316d2007c0b8805b12220ef4005893a803f009400f8021006a508c1a84021864e) (q (ReplayFast.packedGroup 4 0xe005800301ea17bc003800d004a003c5164001800e0024516804500f600044f04003800617bc0088007001629a40178a73165a00342be8ba500c2221c1e7881301da50c41fd80508023145c0038009002203a400580e3145a00147fc85bf11190046310800b004a145c0038a2d00620014541800f81263fe4a0688870d4e225a003c0250006001c2e38005001e03c400880131ff22214443888d1062201441e87d316a229ac0528933023a000c535800902864bbc077899e8027171c0028003144e02940018a2700c228a2003c0030b8e00140088009013e001c04689e2800f000c04f826713ba274c00393fc801f044c36c802f004a171c0048005001d004606e811301e2004401885170292004c001809f023a19b403789da8027000c00982350062008404f80f10292047433686cf001220ac5f587cd014a0e4402640138006027c078814901f900460018149023a08f402e80f103a9002600580d70012036400180dd0062012408985170021002606b800d004a03345a888410e8a50cc0554007928e2d42001c0250006002404a80530056006400380328007000c0298095002a004c04a8127004e00b401940158ade025427b801d0027045c7ae4011813e023c06d80a506650016002804919c500160068a83001a03640098673001a) (ReplayFast.packedGroup 0 0xc003800b150600c401280050001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39027 : (runProg 6 (evenMask 217) (s39027,get4 s39027 0) p39027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h31 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R Z7297 u28 28),(R u1 Z3 1)⟩,⟨(R u48 Z774 48),Z5243,(R (R Z7777 u31 31) u104 104),(R u48 Z774 48)⟩,⟨Z1768,Z6182,Z1768,Z1768⟩,⟨Z2642,Z6780,Z2642,Z2642⟩⟩,⟨⟨Z194,Z3880,(R Z7449 u28 28),Z194⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5395 u26 26) u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z1905 102),Z6340,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2848 u56 56),(R Z6858 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4300 u26 26) u90 90),(R Z7558 u104 104),(R u1 Z389 1)⟩,⟨(R u20 Z1187 20),Z5668,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2193,Z6488,Z2193,Z2193⟩,⟨Z3106,Z6952,Z3106,Z3106⟩⟩,⟨⟨Z606,Z4704,Z7686,Z606⟩,⟨(R (R Z1602 u93 93) u127 127),Z6016,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6664,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3443,Z7101,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5308,(R Z7798 u104 104),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z6218,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2666,Z6800,Z2666,Z2666⟩⟩,⟨⟨(R u102 Z289 102),(R Z4088 u107 107),Z7476,(R u102 Z289 102)⟩,⟨(R Z1074 u93 93),Z5450,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1987 7),Z6374,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z6875 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4364,(R Z7590 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R u57 Z1251 57),Z5777,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 Z2248 48),Z6532,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 Z3209 126),(R Z6983 u31 31),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z654,(R (R Z4948 u26 26) u90 90),Z7715,Z654⟩,⟨Z1644,Z6050,Z1644,Z1644⟩,⟨(R u48 Z2472 48),Z6708,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3512,Z7154,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,Z7370,(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z5335 u26 26) u90 90) u93 93),Z7829,Z909⟩,⟨Z1833,(R Z6260 u31 31),Z1833,Z1833⟩,⟨(R u120 Z2703 120),Z6818,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4236,(R Z7503 u31 31),(R u71 Z320 71)⟩,⟨Z1105,(R Z5527 u93 93),Z1105,Z1105⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6409 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2959 121),(R Z6892 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4462,Z7612,(R u76 Z520 76)⟩,⟨Z1372,Z5950,Z1372,Z1372⟩,⟨(R Z2318 u61 61),(R Z6568 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3333,Z7018,Z3333,Z3333⟩⟩,⟨⟨Z693,Z5016,(R (R Z7740 u28 28) u31 31),Z693⟩,⟨(R u65 Z1695 65),Z6092,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6732,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7196,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7407,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5359 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1864,Z6300,Z1864,Z1864⟩,⟨Z2764,(R Z6841 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z7527 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5608 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z6923 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4591 u107 107),(R Z7634 u31 31),(R u76 Z585 76)⟩,⟨(R u76 Z1430 76),Z5984,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2358 62),(R Z6612 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z7059 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5202 u26 26) u90 90),(R Z7757 u28 28),(R u71 Z733 71)⟩,⟨(R u102 Z1743 102),(R Z6134 u31 31),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2590,Z6758,Z2590,Z2590⟩,⟨Z3644,(R Z7253 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3712,Z7303,(R u1 Z7 1)⟩,⟨(R u76 Z790 76),Z5250,(R (R Z7782 u31 31) u104 104),(R u76 Z790 76)⟩,⟨Z1779,Z6192,Z1779,Z1779⟩,⟨Z2646,Z6786,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R Z7457 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R (R Z5408 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u102 Z1959 102),Z6350,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u120 Z2857 120),Z6862,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4316 u93 93),Z7567,(R u65 Z418 65)⟩,⟨(R Z1206 u56 56),(R Z5678 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,(R Z6500 u31 31),Z2200,Z2200⟩,⟨(R Z3119 u128 128),Z6959,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z621,Z4927,(R (R Z7692 u28 28) u104 104),Z621⟩,⟨Z1606,Z6024,Z1606,Z1606⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6680 u104 104),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3451,Z7121,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,Z7340,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z7808 u104 104),(R u65 Z849 65)⟩,⟨Z1821,Z6232,Z1821,Z1821⟩,⟨(R u20 Z2675 20),Z6804,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u102 Z293 102),Z4108,Z7489,(R u102 Z293 102)⟩,⟨Z1079,(R Z5475 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6382 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6879,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4387 u93 93) u107 107),(R Z7594 u28 28),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5792 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6542 u28 28),Z2256,Z2256⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6994 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z675 u30 30),Z4958,Z7721,(R Z675 u30 30)⟩,⟨(R Z1656 u128 128),Z6060,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6715,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3521,Z7160,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,Z7380,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5342 u26 26) u90 90),(R Z7835 u104 104),(R (R Z914 u84 84) u90 90)⟩,⟨Z1837,Z6268,Z1837,Z1837⟩,⟨(R Z2716 u84 84),Z6825,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4255 u26 26) u90 90),Z7511,(R u71 Z325 71)⟩,⟨Z1113,(R (R Z5551 u93 93) u107 107),Z1113,Z1113⟩,⟨(R u57 Z2091 57),Z6420,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),(R Z6896 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4494,Z7616,(R u76 Z573 76)⟩,⟨Z1376,Z5960,Z1376,Z1376⟩,⟨Z2326,(R Z6578 u31 31),Z2326,Z2326⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩,⟨⟨Z700,(R Z5027 u107 107),(R Z7744 u28 28),Z700⟩,⟨(R u65 Z1703 65),Z6100,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2561,Z6741,Z2561,Z2561⟩,⟨Z3613,(R Z7210 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,Z7416,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R (R Z5376 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1868,(R Z6310 u28 28),Z1868,Z1868⟩,⟨(R Z2770 u118 118),(R Z6845 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4284 u26 26) u90 90),(R Z7533 u31 31),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5615,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2162,(R Z6456 u28 28),Z2162,Z2162⟩,⟨(R u57 Z3032 57),Z6928,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4607 u107 107),(R Z7646 u28 28),(R u76 Z589 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5992 u28 28),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2380 126),Z6632,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7064,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z5210,(R (R Z7761 u28 28) u104 104),(R u71 Z742 71)⟩,⟨(R u102 Z1750 102),Z6148,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2608 u118 118),Z6764,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3651,(R Z7261 u31 31),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R Z7311 u31 31),(R u1 Z14 1)⟩,⟨(R u76 Z801 76),Z5273,(R Z7786 u31 31),(R u76 Z801 76)⟩,⟨Z1791,(R Z6200 u31 31),Z1791,Z1791⟩,⟨Z2652,Z6790,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3939 u107 107),(R Z7463 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R Z5425 u93 93),Z1047,Z1047⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6358,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u120 Z2911 120),Z6866,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4332,(R Z7578 u28 28),(R u65 Z427 65)⟩,⟨Z1222,Z5696,Z1222,Z1222⟩,⟨Z2210,Z6512,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6966 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z638,(R (R (R Z4938 u26 26) u90 90) u93 93),(R (R Z7700 u31 31) u104 104),Z638⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6032,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6688 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3470,(R Z7131 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R Z7354 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5323 u26 26) u90 90),Z7813,(R u65 Z856 65)⟩,⟨Z1825,Z6240,Z1825,Z1825⟩,⟨(R u20 Z2682 20),(R Z6809 u31 31),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4191 u26 26) u90 90),Z7494,(R u7 Z305 7)⟩,⟨Z1088,Z5484,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6394,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6884,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4399 u93 93),(R Z7599 u31 31),(R Z491 u90 90)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5809 u107 107),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u76 Z2284 76),(R (R Z6550 u28 28) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3318,(R Z7003 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z681,Z4981,Z7727,Z681⟩,⟨(R u1 Z1663 1),(R Z6068 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6722 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z7165 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z7386,(R u65 Z62 65)⟩,⟨(R u20 Z922 20),(R (R Z5347 u26 26) u90 90),(R Z7843 u104 104),(R u20 Z922 20)⟩,⟨Z1847,Z6280,Z1847,Z1847⟩,⟨Z2731,Z6832,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4262 u26 26) u90 90),Z7516,(R u71 Z329 71)⟩,⟨(R Z1124 u118 118),(R Z5575 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2100 57),Z6426,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6900,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4555 u107 107),Z7621,(R u76 Z577 76)⟩,⟨Z1388,Z5968,Z1388,Z1388⟩,⟨Z2342,(R Z6586 u31 31),Z2342,Z2342⟩,⟨Z3359,(R Z7029 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z704,Z5045,(R (R Z7749 u28 28) u104 104),Z704⟩,⟨Z1714,Z6114,Z1714,Z1714⟩,⟨Z2576,Z6745,Z2576,Z2576⟩,⟨Z3618,Z7221,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7428,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1893 u38 38),Z6318,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 Z2790 62),(R Z6849 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4292 u26 26) u90 90),(R Z7537 u31 31),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5628,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6468,Z2173,Z2173⟩,⟨(R u121 Z3048 121),(R Z6937 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4628,(R Z7654 u31 31),(R u76 Z593 76)⟩,⟨(R u126 Z1541 126),Z6000,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z6638,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3420,Z7075,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z749 71),(R Z5222 u93 93),(R Z7766 u28 28),(R u71 Z749 71)⟩,⟨Z1754,Z6162,Z1754,Z1754⟩,⟨Z2619,(R Z6770 u31 31),Z2619,Z2619⟩,⟨Z3663,(R Z7273 u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7323 u31 31),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5288,(R Z7791 u31 31),(R u1 Z817 1)⟩,⟨(R Z1813 u107 107),Z6208,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2662,Z6795,Z2662,Z2662⟩⟩,⟨⟨(R Z270 u38 38),(R Z4067 u93 93),Z7471,(R Z270 u38 38)⟩,⟨Z1056,(R Z5445 u107 107),Z1056,Z1056⟩,⟨Z1977,(R Z6366 u31 31),Z1977,Z1977⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6871,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨Z436,Z4348,Z7584,Z436⟩,⟨(R Z1229 u84 84),(R Z5759 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2243 48),Z6520,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 Z3198 126),Z6976,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z7707 u104 104),(R Z650 u93 93)⟩,⟨Z1637,Z6042,Z1637,Z1637⟩,⟨(R u48 Z2461 48),Z6698,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,Z7145,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R Z7358 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z868 20),(R (R (R Z5330 u26 26) u90 90) u93 93),(R Z7824 u104 104),(R u20 Z868 20)⟩,⟨Z1829,Z6248,Z1829,Z1829⟩,⟨Z2695,(R Z6813 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z316 7),Z4206,Z7498,(R u7 Z316 7)⟩,⟨(R Z1100 u30 30),(R Z5511 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),Z6402,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4416 u93 93),(R Z7603 u31 31),(R Z515 u12 12)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5833,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2304,(R Z6560 u28 28),Z2304,Z2304⟩,⟨Z3322,Z7010,Z3322,Z3322⟩⟩,⟨⟨Z686,Z4996,(R (R (R Z7736 u28 28) u31 31) u104 104),Z686⟩,⟨(R u1 Z1678 1),(R Z6082 u104 104),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2541 121),(R Z6726 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z7179 u31 31),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,Z7399,(R u65 Z66 65)⟩,⟨Z932,(R (R (R Z5354 u26 26) u90 90) u107 107),Z7849,Z932⟩,⟨Z1854,Z6292,Z1854,Z1854⟩,⟨(R Z2741 u61 61),Z6836,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4267 u26 26) u90 90),(R (R Z7522 u28 28) u31 31),(R u71 Z333 71)⟩,⟨(R Z1128 u118 118),Z5592,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2119 121),Z6434,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z581 76),Z4576,(R Z7625 u104 104),(R u76 Z581 76)⟩,⟨Z1392,Z5976,Z1392,Z1392⟩,⟨Z2347,(R Z6600 u31 31),Z2347,Z2347⟩,⟨Z3376,Z7047,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5196 u26 26) u90 90),(R Z7753 u28 28),(R u7 Z714 7)⟩,⟨(R Z1738 u38 38),Z6126,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2584,(R Z6754 u28 28),Z2584,Z2584⟩,⟨Z3633,Z7242,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,(R Z7445 u28 28),(R Z163 u12 12)⟩,⟨(R u20 Z986 20),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1899 102),(R Z6330 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2839 63),(R Z6853 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4296 u26 26) u90 90),(R Z7552 u104 104),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5663 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6478,Z2185,Z2185⟩,⟨(R Z3092 u64 64),Z6946,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4676,Z7661,(R u76 Z597 76)⟩,⟨Z1584,Z6008,Z1584,Z1584⟩,⟨(R u48 Z2403 48),Z6650,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,Z7088,Z3427,Z3427⟩⟩,⟨⟨(R u48 Z762 48),Z5237,(R (R Z7771 u31 31) u104 104),(R u48 Z762 48)⟩,⟨Z1762,Z6174,Z1762,Z1762⟩,⟨Z2634,(R Z6774 u104 104),Z2634,Z2634⟩,⟨Z3670,(R Z7283 u104 104),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R Z7298 u31 31),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z5245,(R Z7778 u31 31),(R Z779 u12 12)⟩,⟨Z1770,Z6184,Z1770,Z1770⟩,⟨Z2643,Z6782,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R Z7450 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5403 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1923,Z6342,Z1923,Z1923⟩,⟨(R u120 Z2852 120),Z6859,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4306 u26 26) u90 90),(R Z7559 u104 104),(R u1 Z392 1)⟩,⟨(R u20 Z1193 20),Z5670,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2194,Z6490,Z2194,Z2194⟩,⟨Z3107,Z6953,Z3107,Z3107⟩⟩,⟨⟨Z609,Z4716,(R (R Z7688 u28 28) u31 31),Z609⟩,⟨(R (R Z1603 u93 93) u127 127),Z6018,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2412,Z6672,Z2412,Z2412⟩,⟨Z3445,(R Z7102 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7334 u31 31),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z5314 u26 26) u90 90),Z7799,(R u65 Z843 65)⟩,⟨Z1818,Z6224,Z1818,Z1818⟩,⟨Z2668,(R Z6801 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z290,Z4098,Z7477,Z290⟩,⟨(R Z1075 u93 93),Z5467,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1990 7),Z6376,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z6876 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4382 u93 93),(R Z7591 u28 28),(R u76 Z467 76)⟩,⟨(R u57 Z1253 57),Z5784,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2250,(R (R Z6534 u28 28) u31 31),Z2250,Z2250⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6986,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z657,(R (R Z4950 u26 26) u90 90),(R Z7718 u104 104),Z657⟩,⟨Z1649,Z6052,Z1649,Z1649⟩,⟨(R (R u48 Z2475 48) u64 64),Z6712,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3515,Z7155,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,Z7371,(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5336 u26 26) u90 90) u93 93),Z7830,(R (R Z911 u84 84) u90 90)⟩,⟨Z1834,Z6262,Z1834,Z1834⟩,⟨(R u120 Z2704 120),(R Z6820 u31 31),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4240,Z7506,(R u71 Z321 71)⟩,⟨Z1107,(R Z5530 u93 93),Z1107,Z1107⟩,⟨Z2083,(R Z6410 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6893,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4464,(R Z7613 u104 104),(R u76 Z522 76)⟩,⟨Z1373,Z5954,Z1373,Z1373⟩,⟨(R Z2319 u61 61),(R Z6572 u31 31),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,Z7019,Z3337,Z3337⟩⟩,⟨⟨Z695,Z5019,(R Z7741 u28 28),Z695⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6733,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7199,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7408,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R Z5361 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1865 u104 104),Z6302,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2766 u118 118),(R Z6842 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z7528 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5609,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6448,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6925,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4592 u107 107),Z7637,(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z5986,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6614,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5203 u26 26) u90 90),(R Z7758 u28 28),(R u71 Z736 71)⟩,⟨(R u102 Z1744 102),(R Z6136 u31 31),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2596,(R Z6759 u104 104),Z2596,Z2596⟩,⟨Z3645,(R Z7254 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,Z7304,(R u1 Z11 1)⟩,⟨(R u76 Z795 76),Z5256,(R Z7783 u31 31),(R u76 Z795 76)⟩,⟨Z1787,(R Z6194 u28 28),Z1787,Z1787⟩,⟨Z2647,Z6787,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R Z7458 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R (R Z5410 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u102 Z1968 102),Z6352,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 Z2858 120),Z6863,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,(R Z7568 u28 28),(R u65 Z421 65)⟩,⟨Z1210,Z5681,Z1210,Z1210⟩,⟨Z2204,Z6506,Z2204,Z2204⟩,⟨(R Z3120 u128 128),(R Z6961 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z626,Z4929,(R Z7693 u28 28),Z626⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6026,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6682 u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3452,Z7122,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7346,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5319 u26 26) u90 90),(R Z7809 u104 104),(R u65 Z851 65)⟩,⟨Z1822,Z6234,Z1822,Z1822⟩,⟨(R u20 Z2676 20),Z6806,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z294,Z4114,Z7490,Z294⟩,⟨Z1080,(R Z5477 u107 107),Z1080,Z1080⟩,⟨(R u7 Z1996 7),Z6386,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6880,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4388 u93 93) u107 107),(R Z7595 u28 28),(R u76 Z479 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5794 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u48 Z2259 48),(R Z6544 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6995 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z676 u30 30),Z4960,Z7722,(R Z676 u30 30)⟩,⟨(R Z1657 u128 128),(R Z6062 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2507,Z6716,Z2507,Z2507⟩,⟨Z3522,Z7162,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R Z7383 u104 104),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z7836 u104 104),(R (R Z916 u84 84) u90 90)⟩,⟨Z1838,Z6272,Z1838,Z1838⟩,⟨Z2719,Z6826,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4256 u26 26) u90 90),(R Z7512 u28 28),(R u71 Z326 71)⟩,⟨Z1114,(R (R Z5557 u93 93) u107 107),Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6422,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2964 121),Z6897,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4498,(R Z7618 u104 104),(R u76 Z574 76)⟩,⟨Z1377,Z5962,Z1377,Z1377⟩,⟨Z2332,(R Z6580 u31 31),Z2332,Z2332⟩,⟨Z3352,Z7025,Z3352,Z3352⟩⟩,⟨⟨Z701,Z5030,(R Z7745 u28 28),Z701⟩,⟨(R u65 Z1704 65),Z6106,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2563,Z6742,Z2563,Z2563⟩,⟨Z3614,Z7211,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z7417,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R (R Z5377 u26 26) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1869 u104 104),(R Z6312 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2771,(R Z6846 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4289 u26 26) u90 90),(R (R Z7534 u31 31) u104 104),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5617 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R Z6460 u31 31),Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z6929,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4608 u107 107),(R Z7648 u28 28),(R u76 Z590 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5994 u31 31),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6634 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3412,Z7070,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),Z5212,(R (R Z7762 u28 28) u104 104),(R u71 Z745 71)⟩,⟨(R u102 Z1751 102),(R Z6150 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2611 u118 118),Z6766,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3656,(R Z7262 u31 31),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7314,(R u1 Z15 1)⟩,⟨(R Z808 u112 112),Z5275,(R (R Z7787 u31 31) u104 104),(R Z808 u112 112)⟩,⟨Z1792,Z6202,Z1792,Z1792⟩,⟨Z2658,Z6791,Z2658,Z2658⟩⟩,⟨⟨Z247,(R (R Z4058 u26 26) u90 90),Z7468,Z247⟩,⟨Z1049,Z5431,Z1049,Z1049⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6360,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6867,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4334 u107 107),Z7581,(R u65 Z428 65)⟩,⟨(R u120 Z1223 120),Z5700,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2212,(R Z6514 u104 104),Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4939 u26 26) u90 90),(R Z7701 u31 31),(R Z646 u93 93)⟩,⟨Z1633,Z6034,Z1633,Z1633⟩,⟨(R u48 Z2455 48),Z6690,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3471,(R (R Z7132 u28 28) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R Z7355 u28 28),(R u65 Z31 65)⟩,⟨Z859,(R (R Z5325 u26 26) u90 90),(R Z7818 u104 104),Z859⟩,⟨Z1826,Z6242,Z1826,Z1826⟩,⟨(R u20 Z2686 20),Z6810,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4192 u26 26) u90 90),Z7495,(R u7 Z306 7)⟩,⟨Z1089,Z5495,Z1089,Z1089⟩,⟨(R u71 Z2019 71),Z6396,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6885,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4400 u93 93),(R (R Z7600 u31 31) u104 104),Z493⟩,⟨(R (R Z1363 u28 28) u31 31),Z5826,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u76 Z2288 76),(R (R Z6552 u28 28) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3319,(R Z7006 u31 31),Z3319,Z3319⟩⟩,⟨⟨Z682,Z4992,(R (R Z7733 u28 28) u31 31),Z682⟩,⟨(R u1 Z1666 1),Z6070,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z6723,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3534,(R Z7166 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7387,(R u65 Z63 65)⟩,⟨(R u20 Z924 20),(R (R Z5348 u26 26) u90 90),(R Z7844 u104 104),(R u20 Z924 20)⟩,⟨Z1848,Z6284,Z1848,Z1848⟩,⟨Z2735,Z6833,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4263 u26 26) u90 90),(R Z7517 u104 104),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),Z5588,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2102 57),Z6428,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6908 u31 31),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4556 u107 107),Z7622,(R u76 Z578 76)⟩,⟨Z1389,Z5970,Z1389,Z1389⟩,⟨Z2344,(R Z6592 u31 31),Z2344,Z2344⟩,⟨Z3372,Z7031,Z3372,Z3372⟩⟩,⟨⟨Z705,(R (R Z5193 u26 26) u90 90),(R Z7750 u28 28),Z705⟩,⟨Z1726,Z6116,Z1726,Z1726⟩,⟨Z2579,Z6748,Z2579,Z2579⟩,⟨Z3619,(R Z7222 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,Z7437,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z980 20),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1894 u38 38),Z6322,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2825,(R Z6850 u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4293 u26 26) u90 90),(R Z7547 u104 104),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5630,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6472,Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z6939,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4636,(R Z7656 u31 31),(R u76 Z594 76)⟩,⟨(R u126 Z1542 126),Z6002,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6642,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3422,Z7076,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R Z5223 u93 93),(R Z7767 u28 28),(R u71 Z751 71)⟩,⟨(R u102 Z1755 102),Z6164,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2620,Z6771,Z2620,Z2620⟩,⟨Z3665,Z7275,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7325,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5290,(R Z7792 u31 31),(R u1 Z823 1)⟩,⟨Z1814,Z6212,Z1814,Z1814⟩,⟨Z2663,(R Z6796 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R Z271 u38 38),(R Z4068 u93 93),Z7472,(R Z271 u38 38)⟩,⟨(R Z1070 u93 93),Z5446,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1981 7),(R Z6368 u31 31),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6872,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z440,Z4350,Z7586,Z440⟩,⟨Z1235,Z5762,Z1235,Z1235⟩,⟨Z2244,Z6522,Z2244,Z2244⟩,⟨(R u126 Z3199 126),Z6978,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4944 u26 26) u90 90),Z7712,(R Z651 u93 93)⟩,⟨Z1638,Z6044,Z1638,Z1638⟩,⟨(R u48 Z2463 48),Z6700,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3505,(R Z7147 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3784,(R Z7359 u28 28),Z35⟩,⟨(R u20 Z876 20),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R Z7825 u104 104),(R u20 Z876 20)⟩,⟨Z1830,Z6252,Z1830,Z1830⟩,⟨(R u120 Z2697 120),Z6814,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4219 u107 107),Z7499,(R u7 Z317 7)⟩,⟨(R Z1102 u30 30),(R (R Z5523 u93 93) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2024 u104 104),Z6404,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4422,Z7605,(R Z517 u12 12)⟩,⟨Z1368,Z5855,Z1368,Z1368⟩,⟨Z2310,(R Z6562 u28 28),Z2310,Z2310⟩,⟨Z3323,(R Z7011 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z687,Z4998,(R (R Z7737 u28 28) u31 31),Z687⟩,⟨(R u65 Z1689 65),(R Z6084 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6727,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7182,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,Z7404,(R u65 Z67 65)⟩,⟨Z943,(R (R Z5355 u26 26) u90 90),Z943,Z943⟩,⟨Z1858,Z6294,Z1858,Z1858⟩,⟨(R Z2743 u61 61),Z6837,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z334,(R (R Z4268 u26 26) u90 90),(R Z7524 u28 28),Z334⟩,⟨Z1129,Z5593,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6438,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6920,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z582 76),Z4582,Z7627,(R u76 Z582 76)⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,⟨Z2348,Z6602,Z2348,Z2348⟩,⟨Z3378,(R Z7048 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5198 u26 26) u90 90),(R (R Z7754 u28 28) u104 104),(R u7 Z716 7)⟩,⟨(R u102 Z1739 102),Z6128,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2585,(R Z6755 u31 31),Z2585,Z2585⟩,⟨Z3635,(R Z7250 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3877,(R Z7446 u28 28),(R u76 Z182 76)⟩,⟨(R u20 Z989 20),(R (R Z5391 u26 26) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z1900 102),(R Z6332 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2840 63),(R Z6854 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4297 u26 26) u90 90),Z7555,(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z5664,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6480,Z2186,Z2186⟩,⟨(R (R Z3093 u28 28) u64 64),Z6947,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),Z4680,(R Z7673 u104 104),(R u76 Z598 76)⟩,⟨Z1585,(R Z6010 u104 104),Z1585,Z1585⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6652,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3428,(R Z7090 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u48 Z768 48),(R Z5238 u107 107),(R Z7772 u31 31),(R u48 Z768 48)⟩,⟨Z1765,Z6176,Z1765,Z1765⟩,⟨Z2635,Z6775,Z2635,Z2635⟩,⟨Z3689,(R Z7285 u104 104),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7300,(R u1 Z5 1)⟩,⟨(R u76 Z785 76),Z5248,(R Z7779 u31 31),(R u76 Z785 76)⟩,⟨Z1773,Z6186,Z1773,Z1773⟩,⟨Z2644,(R Z6783 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R Z7455 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1027,(R (R Z5404 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u102 Z1955 102),Z6344,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 Z2854 120),Z6860,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4307 u26 26) u90 90),Z7561,(R u1 Z398 1)⟩,⟨(R u20 Z1194 20),(R Z5672 u107 107),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2196,Z6492,Z2196,Z2196⟩,⟨Z3117,(R Z6954 u104 104),Z3117,Z3117⟩⟩,⟨⟨Z618,(R (R Z4921 u26 26) u90 90),(R Z7690 u28 28),Z618⟩,⟨(R Z1604 u127 127),Z6020,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2413 63),(R Z6674 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,Z7112,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,Z7337,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z5315 u26 26) u90 90),Z7800,(R u65 Z845 65)⟩,⟨Z1819,Z6226,Z1819,Z1819⟩,⟨Z2669,Z6802,Z2669,Z2669⟩⟩,⟨⟨(R u102 Z291 102),Z4100,(R Z7479 u104 104),(R u102 Z291 102)⟩,⟨Z1076,Z5468,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6378,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),(R Z6877 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4384 u93 93),(R (R Z7592 u28 28) u104 104),(R u76 Z470 76)⟩,⟨(R u57 Z1254 57),(R Z5790 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2253 48),(R (R Z6536 u28 28) u31 31),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6988,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,Z4954,Z7719,Z663⟩,⟨(R Z1654 u128 128),Z6054,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6713,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3517,Z7156,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,Z7377,(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5338 u26 26) u90 90) u93 93),(R Z7833 u104 104),(R (R Z912 u84 84) u90 90)⟩,⟨Z1835,Z6264,Z1835,Z1835⟩,⟨Z2706,Z6823,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),Z4246,Z7508,(R u71 Z322 71)⟩,⟨Z1108,(R Z5545 u93 93),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z6412 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4474,Z7614,(R u76 Z525 76)⟩,⟨Z1374,Z5956,Z1374,Z1374⟩,⟨(R Z2320 u61 61),(R Z6576 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3339,(R Z7022 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z5021 u107 107),(R Z7742 u28 28),Z696⟩,⟨(R u65 Z1700 65),Z6096,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),(R Z6738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z7208,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z7409,Z88⟩,⟨(R Z968 u84 84),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u104 104),Z6304,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2767 u118 118),(R (R Z6843 u28 28) u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4282 u26 26) u90 90),(R Z7529 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5611,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z6452,Z2157,Z2157⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6926,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4600 u107 107),Z7639,(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5988,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6620,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3386,Z7062,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5204 u26 26) u90 90),(R (R Z7759 u28 28) u104 104),(R u71 Z739 71)⟩,⟨Z1746,Z6138,Z1746,Z1746⟩,⟨Z2602,Z6760,Z2602,Z2602⟩,⟨Z3647,(R Z7258 u31 31),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,Z7308,(R u1 Z12 1)⟩,⟨(R u76 Z796 76),(R Z5268 u107 107),(R Z7784 u31 31),(R u76 Z796 76)⟩,⟨Z1788,(R Z6196 u28 28),Z1788,Z1788⟩,⟨Z2648,(R Z6788 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,Z7461,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R Z5413 u26 26) u90 90),Z1044,Z1044⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6354,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2863,(R Z6864 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),Z4324,(R Z7569 u31 31),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),Z5685,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,Z6508,Z2207,Z2207⟩,⟨Z3121,(R Z6962 u31 31),Z3121,Z3121⟩⟩,⟨⟨Z629,Z4931,(R Z7695 u28 28),Z629⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6028,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6684 u104 104),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3455,(R Z7123 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,Z7347,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5321 u26 26) u90 90),(R Z7810 u104 104),(R u65 Z853 65)⟩,⟨Z1823,Z6236,Z1823,Z1823⟩,⟨Z2680,Z6807,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z302 7),Z4116,(R Z7491 u28 28),(R u7 Z302 7)⟩,⟨Z1082,(R Z5479 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6390,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6881,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4391 u93 93),(R Z7596 u28 28),(R u76 Z481 76)⟩,⟨Z1341,(R Z5802 u107 107),Z1341,Z1341⟩,⟨Z2282,(R Z6546 u28 28),Z2282,Z2282⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z6996 u28 28) u104 104),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z679,(R Z4967 u93 93),(R Z7723 u104 104),Z679⟩,⟨(R Z1658 u128 128),(R Z6064 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2509 57),Z6719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7163 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7384,(R u1 Z44 1)⟩,⟨Z917,(R (R Z5344 u26 26) u90 90),Z7837,Z917⟩,⟨Z1842,(R Z6276 u104 104),Z1842,Z1842⟩,⟨Z2723,(R Z6829 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4258 u26 26) u90 90) u93 93),(R Z7513 u31 31),(R u71 Z327 71)⟩,⟨Z1116,(R Z5561 u93 93),Z1116,Z1116⟩,⟨(R u57 Z2095 57),Z6424,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6898,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4506,Z7619,(R u76 Z575 76)⟩,⟨Z1384,Z5964,Z1384,Z1384⟩,⟨Z2336,(R (R Z6582 u31 31) u104 104),Z2336,Z2336⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩,⟨⟨Z702,Z5032,(R Z7747 u28 28),Z702⟩,⟨Z1706,Z6108,Z1706,Z1706⟩,⟨Z2566,(R Z6743 u104 104),Z2566,Z2566⟩,⟨Z3615,(R Z7217 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R Z7418 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z974 20),(R (R Z5378 u26 26) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1870 u104 104),(R Z6314 u31 31),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 Z2777 62),(R Z6847 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4290 u26 26) u90 90),(R Z7535 u31 31),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5619 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z6464,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z6934,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4614 u107 107),(R Z7649 u28 28),(R u76 Z591 76)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5996 u31 31),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2384 126),(R Z6636 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z7072 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),Z5216,(R Z7763 u28 28),(R u71 Z746 71)⟩,⟨Z1752,Z6154,Z1752,Z1752⟩,⟨(R Z2612 u118 118),Z6767,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3658,Z7265,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,Z7318,(R u1 Z16 1)⟩,⟨Z811,(R Z5277 u107 107),(R (R Z7788 u31 31) u104 104),Z811⟩,⟨Z1794,Z6204,Z1794,Z1794⟩,⟨Z2660,Z6793,Z2660,Z2660⟩⟩,⟨⟨Z268,(R (R Z4059 u26 26) u90 90),(R Z7469 u104 104),Z268⟩,⟨Z1050,Z5435,Z1050,Z1050⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6362 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6869 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4336 u107 107),Z7582,(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),(R Z5755 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2213,(R Z6516 u104 104),Z2213,Z2213⟩,⟨(R u62 Z3191 62),(R Z6973 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z647,(R (R Z4940 u26 26) u90 90),Z7705,Z647⟩,⟨Z1634,Z6038,Z1634,Z1634⟩,⟨(R u48 Z2458 48),Z6694,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3472,(R Z7139 u31 31),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R Z7356 u28 28),(R u65 Z32 65)⟩,⟨Z864,(R (R (R Z5327 u26 26) u90 90) u93 93),Z7820,Z864⟩,⟨Z1827,Z6244,Z1827,Z1827⟩,⟨(R u120 Z2693 120),Z6811,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4199 u93 93),(R Z7496 u104 104),(R u7 Z308 7)⟩,⟨Z1095,Z5501,Z1095,Z1095⟩,⟨(R u71 Z2021 71),Z6398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6886,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z512,(R Z4404 u93 93),(R Z7601 u31 31),Z512⟩,⟨(R (R Z1364 u28 28) u31 31),Z5828,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6554 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3320,(R Z7007 u31 31),Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4993 u107 107),(R (R Z7734 u28 28) u31 31),Z683⟩,⟨(R u1 Z1672 1),Z6074,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z7170,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,Z7392,(R u65 Z64 65)⟩,⟨(R u20 Z926 20),(R (R Z5350 u26 26) u90 90),(R Z7845 u104 104),(R u20 Z926 20)⟩,⟨Z1852,Z6286,Z1852,Z1852⟩,⟨Z2738,(R Z6834 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4264 u26 26) u90 90),Z7518,(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R Z5589 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2115 121),(R Z6430 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6911,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4568,(R Z7623 u104 104),(R u76 Z579 76)⟩,⟨Z1390,Z5972,Z1390,Z1390⟩,⟨Z2345,(R Z6594 u31 31),Z2345,Z2345⟩,⟨Z3373,Z7033,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5194 u26 26) u90 90) u93 93),(R Z7751 u28 28),(R u7 Z707 7)⟩,⟨(R Z1734 u38 38),Z6118,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2581,Z6749,Z2581,Z2581⟩,⟨Z3620,Z7224,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,Z7438,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1895 u38 38),Z6324,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u63 Z2836 63),(R (R Z6851 u31 31) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4294 u26 26) u90 90),Z7548,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5643,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z6474 u104 104),Z2180,Z2180⟩,⟨(R (R Z3069 u107 107) u127 127),Z6940,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4642,(R Z7657 u31 31),(R u76 Z595 76)⟩,⟨(R u126 Z1546 126),Z6004,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6644,Z2401,Z2401⟩,⟨Z3424,(R Z7077 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z754,(R Z5225 u93 93),(R Z7769 u31 31),Z754⟩,⟨(R u102 Z1756 102),Z6168,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2623,Z6772,Z2623,Z2623⟩,⟨Z3666,(R Z7278 u104 104),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7326,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),Z5301,(R Z7794 u31 31),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),(R Z6214 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2664,(R Z6797 u31 31),Z2664,Z2664⟩⟩,⟨⟨(R Z272 u38 38),(R Z4086 u107 107),(R Z7474 u104 104),(R Z272 u38 38)⟩,⟨Z1072,Z5448,Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z6370,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z6873,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4352,(R (R Z7588 u28 28) u31 31),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),Z5774,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6524,Z2245,Z2245⟩,⟨(R u126 Z3205 126),Z6979,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,(R (R Z4946 u26 26) u90 90),(R Z7713 u104 104),Z652⟩,⟨Z1640,Z6046,Z1640,Z1640⟩,⟨(R u48 Z2467 48),Z6702,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,Z7152,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R Z7364 u31 31),(R u1 Z36 1)⟩,⟨(R u20 Z877 20),(R (R (R Z5332 u26 26) u90 90) u93 93),Z7827,(R u20 Z877 20)⟩,⟨Z1831,(R Z6254 u28 28),Z1831,Z1831⟩,⟨(R u120 Z2698 120),Z6815,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4221,Z7501,(R u71 Z318 71)⟩,⟨Z1103,(R Z5524 u93 93),Z1103,Z1103⟩,⟨(R u48 Z2035 48),Z6406,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4434 u107 107),Z7606,(R Z518 u12 12)⟩,⟨Z1369,Z5886,Z1369,Z1369⟩,⟨Z2313,(R Z6564 u28 28),Z2313,Z2313⟩,⟨Z3324,Z7016,Z3324,Z3324⟩⟩,⟨⟨Z689,Z5000,(R (R Z7738 u28 28) u31 31),Z689⟩,⟨(R u65 Z1692 65),Z6086,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6728,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3577,Z7189,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,Z7405,(R u65 Z68 65)⟩,⟨Z958,(R (R Z5357 u26 26) u90 90),Z958,Z958⟩,⟨Z1859,Z6296,Z1859,Z1859⟩,⟨(R Z2744 u61 61),(R (R Z6839 u28 28) u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4274 u26 26) u90 90),(R Z7525 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5594,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6921,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4584,Z7630,(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z5980,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6604,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z7755 u28 28),(R u7 Z720 7)⟩,⟨Z1740,(R Z6130 u28 28),Z1740,Z1740⟩,⟨Z2586,Z6756,Z2586,Z2586⟩,⟨Z3641,(R Z7251 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3878,(R Z7447 u28 28),(R u76 Z185 76)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5392 u26 26) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z1902 102),Z6334,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 Z2842 63),(R Z6855 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4298 u26 26) u90 90),Z7556,(R Z386 u104 104)⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨Z2187,Z6484,Z2187,Z2187⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6949 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z599,Z4688,Z7674,Z599⟩,⟨(R Z1600 u93 93),(R Z6012 u104 104),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6654 u104 104),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z772,Z5239,(R Z7773 u31 31),Z772⟩,⟨Z1766,Z6178,Z1766,Z1766⟩,⟨Z2637,Z6776,Z2637,Z2637⟩,⟨Z3690,Z7290,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z7301,(R u1 Z6 1)⟩,⟨Z787,(R Z5249 u107 107),(R Z7780 u31 31),Z787⟩,⟨Z1776,Z6188,Z1776,Z1776⟩,⟨Z2645,Z6785,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R (R Z7456 u31 31) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,(R (R Z5406 u26 26) u90 90),Z1028,Z1028⟩,⟨(R u102 Z1957 102),Z6348,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2855 120),Z6861,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4308 u26 26) u90 90),Z7564,(R u65 Z415 65)⟩,⟨(R u20 Z1199 20),(R Z5674 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2198,(R Z6496 u28 28),Z2198,Z2198⟩,⟨(R Z3118 u128 128),Z6955,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z620,Z4925,(R Z7691 u28 28),Z620⟩,⟨(R (R Z1605 u93 93) u127 127),Z6022,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6678 u104 104),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3447,Z7115,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7338 u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5317 u26 26) u90 90),Z7801,(R u65 Z847 65)⟩,⟨Z1820,Z6228,Z1820,Z1820⟩,⟨(R u20 Z2670 20),Z6803,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u102 Z292 102),Z4106,(R Z7481 u104 104),(R u102 Z292 102)⟩,⟨Z1077,(R Z5473 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6380,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,(R (R Z4386 u93 93) u107 107),(R Z7593 u28 28),Z473⟩,⟨(R u121 Z1276 121),(R Z5791 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2254 48),(R Z6538 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6992 u28 28) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z665,Z4956,Z7720,Z665⟩,⟨(R Z1655 u128 128),Z6056,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6714,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3519,(R Z7158 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R Z7378 u104 104),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z5340 u26 26) u90 90),(R Z7834 u104 104),(R Z913 u84 84)⟩,⟨Z1836,Z6266,Z1836,Z1836⟩,⟨(R u120 Z2709 120),(R Z6824 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4248,Z7510,(R u71 Z324 71)⟩,⟨Z1110,(R Z5549 u93 93),Z1110,Z1110⟩,⟨(R u57 Z2089 57),(R Z6416 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4478 u107 107),Z7615,(R Z545 u107 107)⟩,⟨Z1375,Z5958,Z1375,Z1375⟩,⟨Z2325,(R Z6577 u31 31),Z2325,Z2325⟩,⟨Z3341,Z7023,Z3341,Z3341⟩⟩,⟨⟨Z699,(R Z5024 u107 107),(R (R Z7743 u28 28) u104 104),Z699⟩,⟨(R u65 Z1701 65),Z6098,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3596,Z7209,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R Z7413 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z5374 u26 26) u90 90),Z969,Z969⟩,⟨(R Z1867 u104 104),Z6308,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2769 u118 118),(R Z6844 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4283 u26 26) u90 90),(R Z7532 u31 31),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5613,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,(R Z6454 u28 28),Z2159,Z2159⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6927 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4602 u107 107),(R (R Z7643 u28 28) u31 31),(R u76 Z588 76)⟩,⟨Z1464,(R Z5990 u28 28),Z1464,Z1464⟩,⟨(R u62 Z2367 62),Z6622,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,(R Z7063 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5206 u26 26) u90 90),(R (R Z7760 u28 28) u104 104),(R u71 Z740 71)⟩,⟨(R u102 Z1749 102),Z6142,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2607 u118 118),Z6761,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3649,(R Z7259 u31 31),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7309,(R u1 Z13 1)⟩,⟨Z798,Z5269,(R Z7785 u31 31),Z798⟩,⟨Z1790,(R Z6198 u31 31),Z1790,Z1790⟩,⟨Z2649,Z6789,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3923,Z7462,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z5419 u93 93),Z1046,Z1046⟩,⟨(R (R u102 Z1972 102) u104 104),Z6356,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2877 u127 127),Z6865,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,Z7572,(R u65 Z424 65)⟩,⟨(R u120 Z1217 120),Z5693,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2209,Z6510,Z2209,Z2209⟩,⟨(R Z3123 u128 128),Z6965,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z632,(R (R Z4937 u26 26) u90 90),(R Z7699 u31 31),Z632⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6030,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6686 u104 104),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3469,(R Z7130 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R (R Z7353 u28 28) u31 31),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5322 u26 26) u90 90),Z7812,(R u65 Z854 65)⟩,⟨Z1824,Z6238,Z1824,Z1824⟩,⟨(R u20 Z2681 20),(R Z6808 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4190 u26 26) u90 90),Z7493,(R u7 Z304 7)⟩,⟨Z1086,Z5482,Z1086,Z1086⟩,⟨(R u71 Z2016 71),Z6392,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),Z6882,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,(R Z4392 u93 93),(R Z7598 u31 31),Z484⟩,⟨Z1355,(R Z5805 u107 107),Z1355,Z1355⟩,⟨(R u76 Z2283 76),(R Z6548 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3317,(R Z7002 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4971 u93 93),(R Z7725 u104 104),Z680⟩,⟨Z1659,(R Z6066 u31 31),Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6721 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z7164 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,Z7385,(R u1 Z45 1)⟩,⟨(R u20 Z919 20),(R (R Z5346 u26 26) u90 90),Z7839,(R u20 Z919 20)⟩,⟨Z1846,Z6278,Z1846,Z1846⟩,⟨Z2729,Z6831,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4259 u26 26) u90 90) u93 93),Z7515,(R u71 Z328 71)⟩,⟨Z1119,(R Z5562 u93 93),Z1119,Z1119⟩,⟨(R u57 Z2099 57),Z6425,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6899,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4554 u107 107),Z7620,(R u76 Z576 76)⟩,⟨Z1385,Z5966,Z1385,Z1385⟩,⟨Z2339,(R (R Z6584 u31 31) u104 104),Z2339,Z2339⟩,⟨Z3355,(R Z7027 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z703,Z5034,(R Z7748 u28 28),Z703⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨Z2572,Z6744,Z2572,Z2572⟩,⟨Z3616,(R Z7218 u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z7421,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z976 20),(R (R Z5380 u26 26) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,(R Z6316 u31 31),Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z6848 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4291 u26 26) u90 90),(R Z7536 u31 31),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R Z5620 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6466,Z2171,Z2171⟩,⟨(R u121 Z3046 121),(R Z6936 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4616 u107 107),(R Z7650 u28 28),(R u76 Z592 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5998,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6637,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3415,(R Z7073 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),Z5218,(R Z7764 u28 28),(R u71 Z748 71)⟩,⟨Z1753,Z6160,Z1753,Z1753⟩,⟨Z2613,(R Z6769 u28 28),Z2613,Z2613⟩,⟨Z3661,(R Z7267 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5280 u107 107),(R (R Z7789 u31 31) u104 104),(R u1 Z814 1)⟩,⟨Z1797,Z6206,Z1797,Z1797⟩,⟨Z2661,Z6794,Z2661,Z2661⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4060 u26 26) u90 90),Z7470,(R Z269 u38 38)⟩,⟨Z1053,Z5437,Z1053,Z1053⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6364 u28 28),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6870,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R Z7583 u104 104),(R u65 Z431 65)⟩,⟨(R u120 Z1228 120),(R Z5756 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6975,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4942 u26 26) u90 90),Z7706,(R Z649 u93 93)⟩,⟨Z1635,Z6040,Z1635,Z1635⟩,⟨(R u48 Z2459 48),Z6696,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3501,(R Z7141 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R (R Z7357 u28 28) u104 104),(R u65 Z33 65)⟩,⟨(R u20 Z865 20),(R (R (R Z5328 u26 26) u90 90) u93 93),(R Z7823 u104 104),(R u20 Z865 20)⟩,⟨Z1828,Z6245,Z1828,Z1828⟩,⟨Z2694,Z6812,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),(R Z4200 u93 93),Z7497,(R u7 Z315 7)⟩,⟨(R Z1098 u30 30),(R Z5509 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z6400,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4408 u93 93),(R Z7602 u31 31),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),Z5830,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z6558 u28 28),Z2295,Z2295⟩,⟨Z3321,(R Z7008 u31 31),Z3321,Z3321⟩⟩,⟨⟨Z685,Z4994,(R (R Z7735 u28 28) u31 31),Z685⟩,⟨(R u1 Z1677 1),Z6080,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7178 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z7398,(R u65 Z65 65)⟩,⟨Z928,(R (R Z5353 u26 26) u90 90),(R Z7846 u104 104),Z928⟩,⟨Z1853,Z6288,Z1853,Z1853⟩,⟨(R Z2740 u61 61),Z6835,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4266 u26 26) u90 90),Z7520,(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),Z5590,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2117 121),(R Z6432 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6917,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4570,(R Z7624 u104 104),(R u76 Z580 76)⟩,⟨Z1391,Z5974,Z1391,Z1391⟩,⟨Z2346,(R Z6596 u31 31),Z2346,Z2346⟩,⟨Z3375,Z7046,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5195 u26 26) u90 90),(R Z7752 u28 28),(R u7 Z710 7)⟩,⟨(R Z1735 u38 38),Z6122,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2582,Z6752,Z2582,Z2582⟩,⟨Z3632,Z7232,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R Z7444 u28 28) u31 31),Z141⟩,⟨(R u20 Z983 20),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1897,Z6328,Z1897,Z1897⟩,⟨Z2837,(R Z6852 u31 31),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4295 u26 26) u90 90),Z7549,(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z5648,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z6476 u104 104),Z2183,Z2183⟩,⟨Z3071,Z6942,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z596 76),Z4644,(R Z7659 u31 31),(R u76 Z596 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6006,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u48 Z2402 48),Z6646,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3425,Z7078,Z3425,Z3425⟩⟩,⟨⟨Z758,(R Z5227 u93 93),(R Z7770 u31 31),Z758⟩,⟨(R u102 Z1757 102),Z6172,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2632,Z6773,Z2632,Z2632⟩,⟨Z3668,Z7279,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7332,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),Z5305,(R Z7795 u31 31),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),(R Z6216 u104 104),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6799,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z288 102),(R Z4087 u107 107),Z7475,(R u102 Z288 102)⟩,⟨(R Z1073 u93 93),Z5449,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1986 7),Z6372,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z6874 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4356,(R Z7589 u28 28),(R Z462 u12 12)⟩,⟨(R u57 Z1250 57),Z5775,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2247 48),Z6528,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 Z3206 126),(R Z6982 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,(R (R Z4947 u26 26) u90 90),Z7714,Z653⟩,⟨Z1643,Z6048,Z1643,Z1643⟩,⟨(R u48 Z2469 48),Z6704,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,(R Z7153 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R Z7367 u31 31),(R u1 Z37 1)⟩,⟨Z897,(R (R (R Z5334 u26 26) u90 90) u93 93),Z7828,Z897⟩,⟨Z1832,(R Z6256 u28 28),Z1832,Z1832⟩,⟨Z2700,Z6816,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),Z4224,(R Z7502 u28 28),(R u71 Z319 71)⟩,⟨Z1104,(R Z5526 u93 93),Z1104,Z1104⟩,⟨(R u48 Z2048 48),Z6408,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,Z4452,(R Z7607 u104 104),Z519⟩,⟨Z1370,Z5898,Z1370,Z1370⟩,⟨(R Z2316 u61 61),(R Z6566 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3326,(R Z7017 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z692,(R Z5012 u107 107),(R (R Z7739 u28 28) u31 31),Z692⟩,⟨(R u65 Z1694 65),Z6090,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6731,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7195,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7406 u104 104),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R Z5358 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1860,Z6298,Z1860,Z1860⟩,⟨Z2761,(R Z6840 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4275 u26 26) u90 90),(R (R Z7526 u28 28) u104 104),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5596,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6444,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),(R Z6922 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4590 u107 107),(R Z7633 u28 28),(R u76 Z584 76)⟩,⟨Z1427,Z5982,Z1427,Z1427⟩,⟨(R u62 Z2354 62),(R Z6610 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z7058 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5200 u26 26) u90 90),(R Z7756 u28 28),(R u7 Z723 7)⟩,⟨Z1741,(R Z6132 u28 28),Z1741,Z1741⟩,⟨Z2589,Z6757,Z2589,Z2589⟩,⟨Z3642,(R (R Z7252 u28 28) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3879,(R (R Z7448 u28 28) u104 104),(R Z190 u84 84)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5393 u26 26) u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u102 Z1903 102),Z6338,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 Z2843 63),Z6856,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z387,(R (R Z4299 u26 26) u90 90),(R Z7557 u104 104),Z387⟩,⟨Z1184,Z5667,Z1184,Z1184⟩,⟨Z2188,Z6486,Z2188,Z2188⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6950 u31 31),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z605,Z4696,Z7676,Z605⟩,⟨(R (R Z1601 u93 93) u127 127),Z6014,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6656 u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3441,Z7100,Z3441,Z3441⟩⟩,⟨⟨(R u48 Z773 48),Z5242,(R Z7776 u31 31),(R u48 Z773 48)⟩,⟨Z1767,Z6180,Z1767,Z1767⟩,⟨Z2640,Z6779,Z2640,Z2640⟩,⟨Z3691,Z7295,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39027 ok39027)
