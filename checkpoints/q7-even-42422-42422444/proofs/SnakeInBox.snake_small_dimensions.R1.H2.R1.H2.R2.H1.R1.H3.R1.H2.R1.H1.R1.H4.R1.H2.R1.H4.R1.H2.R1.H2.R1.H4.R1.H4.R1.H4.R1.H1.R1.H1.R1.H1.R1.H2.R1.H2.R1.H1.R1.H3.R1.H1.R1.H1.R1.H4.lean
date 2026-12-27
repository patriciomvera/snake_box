import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35781 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391835) (lf 8560081973902582349860) (lf 155653)) (node (lf 125355869642884) (lf 1035913683316555804) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300482) (lf 1035933474525855808) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121032777) (lf 138002266783818) (lf 8121032777) (lf 8121032777))) (node (node (lf 1663115) (lf 10469212171) (lf 7305766433879904206896) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1116987273641803820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8265082710607389065360) (lf 1035947768177016922) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007667) (lf 8559955857719852957704) (lf 1007667) (lf 1007667))) (node (node (lf 945853788618653843) (lf 12885426187) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015911276699) (lf 15435874356) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1130496974353940492) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 8781695088973470040072) (lf 2105581) (lf 2105581))) (node (node (lf 12684861581) (lf 1008892084880834588) (lf 12684861581) (lf 12684861581)) (node (lf 97926681115941660810297348) (lf 8412616119798322495546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181459491) (lf 1130525563267301412) (lf 7181459491) (lf 7181459491)) (node (lf 3522857) (lf 8191246162823429537812) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3506533) (lf 828759099599880230) (lf 1335431)) (node (lf 3288637449) (lf 7084369473998944649260) (lf 3288637449) (lf 3288637449)) (node (lf 12249124497688531386380) (lf 9150593976835685220424) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133265261609034) (lf 1130531062570352702) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552966797) (lf 102263909990452) (lf 1044939579503476798) (lf 112711552966797)) (node (lf 532529) (lf 981886979388424244) (lf 532529) (lf 532529)) (node (lf 14698569875) (lf 15301689444) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 6494001586253917896712) (lf 2056371) (lf 2056371))) (node (node (lf 954848892909928580) (lf 1008922873824018516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 7822320307239519846454) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029609626) (lf 1130514567077117972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 7084387479601361141788) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 8265123232001670463546) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 1130514568285077542) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 101166881308694) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8191210143922015158310) (lf 4630618117)) (node (lf 102815948431523) (lf 9150449846254446313516) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 123158993305676) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 1130525565549002822) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 918834384642424843) (lf 1071971072872398928) (lf 1302667)) (node (lf 12550824083) (lf 981894675969933364) (lf 12550824083) (lf 12550824083)) (node (lf 16577667271) (lf 1130488177992351752) (lf 16577667271) (lf 16577667271)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 118759605043336) (lf 15033171975) (lf 118759605043336) (lf 118759605043336)) (node (lf 105015844192414) (lf 954863183674900534) (lf 105015844192414) (lf 105015844192414)) (node (lf 12913153249393756454942) (lf 16844881942) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244301) (lf 7969741114352389636108) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 1116994970223198266) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643271) (lf 1130517867088445482) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 7453232287984164061210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3375485) (lf 936849888971980842) (lf 1368199)) (node (lf 11068532859376786243596) (lf 8412670155297269645356) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 7449747505) (lf 1103509466953613406) (lf 7449747505) (lf 7449747505))) (node (node (lf 14026940557) (lf 954865384644313146) (lf 999917870841004100) (lf 14026940557)) (node (lf 855785096552530086) (lf 1008926169741606964) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1549304248956297288) (lf 1130514566271811592) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9445854497302812360888) (lf 891787497708224520) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6862900449933387776138) (lf 1106026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 1035927976967716918) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 1130514567479771162) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 7674584206371291693076) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 116558702215196) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 9150539929242110165056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500755045) (lf 1130514568956166192) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 8781587012478017601562) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 1044936279626416164) (lf 548875)) (node (lf 88859811120685952352403462) (lf 10469851164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 136352327729216) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835899593) (lf 118759604838488) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143932933) (lf 837764098019508268) (lf 972874282441408560) (lf 42333143932933)) (node (lf 7449485359) (lf 918834384642424884) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229187940496) (lf 136354072559706) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 111830139851395718072385586) (lf 6051225685288554807304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004465157) (lf 109960491778120) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150620029082) (lf 7084387493895012302902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 6124985642184786214924) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 10469408796) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 8043699252721969889338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 1130496976098770982) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 8781587009179482718228) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3424615) (lf 7969786164642314584102) (lf 1597579)) (node (lf 1333122667527847972) (lf 8412535047308448284716) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 121510062301325) (lf 126457259802696) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 134704133701700) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 126453166161972) (lf 118759604551748) (lf 7527046286980976582794)) (node (lf 11879678096) (lf 12482723892) (lf 11879678096) (lf 11879678096)) (node (lf 12544308436063486623812) (lf 16643981418) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 7305658325498614562824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1252030385236402182) (lf 1117009265149542484) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 34638576148527) (lf 7822338321638029361206) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853205) (lf 1103509461987557396) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 6272586616372495335436) (lf 3416479) (lf 3416479))) (node (node (lf 1843359) (lf 8264979100320919928860) (lf 1843359) (lf 1843359)) (node (lf 48933703852103) (lf 9150566947541339553850) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099005867797004452) (lf 1130525563401519142) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440955) (lf 118759604551702) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 7453376409769309945894) (lf 9463472261)) (node (lf 837764100167843978) (lf 8265042159511796252716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 1035940071595622476) (lf 6375989319) (lf 6375989319)) (node (lf 7449960527) (lf 1130517869235929162) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 981884783653765174) (lf 1071984267011932264) (lf 1695903)) (node (lf 1387172460461703188) (lf 1117002666804314164) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122060287918278) (lf 1130494775062216712) (lf 122060287918278) (lf 122060287918278)) (node (lf 2023655) (lf 8781442887394336833544) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 125353654567012) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369008) (lf 8412697182392592056374) (lf 21475369008) (lf 21475369008)) (node (lf 123710025195727) (lf 138003608223766) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 8560081960708442816524) (lf 3162383) (lf 3162383))) (node (node (lf 6644129827) (lf 8412616103305648078876) (lf 6644129827) (lf 6644129827)) (node (lf 119311039013063) (lf 8265042170506912530496) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608413863) (lf 1130531061228175402) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 7674611231267590848538) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 7969903260431649685546) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 8265123224305089069100) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 125358553464916) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 5460866824533992112136) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1450129) (lf 1026922978950807610) (lf 7969930297422576746566) (lf 1450129)) (node (lf 1107989974287311014) (lf 1117012562409111604) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777877) (lf 1130522262853320712) (lf 1777877) (lf 1777877)) (node (lf 1007723) (lf 1071931485487398920) (lf 1007723) (lf 1007723))) (node (node (lf 8043618172539877081226) (lf 16643981323) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 7379562422871689527354) (lf 15235342531) (lf 15235342531)) (node (lf 17248821471) (lf 1130531060154433562) (lf 17248821471) (lf 17248821471)) (node (lf 3244315) (lf 8560036929110215540756) (lf 3244315) (lf 3244315))) (node (node (lf 3557138469) (lf 981870487788011548) (lf 3557138469) (lf 3557138469)) (node (lf 50032947060803) (lf 981890278997311552) (lf 50032947060803) (lf 50032947060803)) (node (lf 860263) (lf 972874284387729456) (lf 860263) (lf 860263)) (node (lf 3211601) (lf 828753601907441700) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 900814488306352172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 9150503904843137646664) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080077512) (lf 134706147819630) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 8781587024572645507120) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 1026920777309929524) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 126458870415456) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 6125057697579801018376) (lf 2007251) (lf 2007251))) (node (node (lf 10182836931262867980292) (lf 981896878281670732) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559227) (lf 8412553067204515938358) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844702937114) (lf 1130525561656688652) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1810621) (lf 7010429357724455305228) (lf 1810621) (lf 1810621))) (node (node (lf 4228112407) (lf 7822239228152575868956) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 112162668904506) (lf 13490512067) (lf 13490512067)) (node (lf 59930430972003) (lf 101166210785318) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522861) (lf 972862187813158934) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 101166210383910) (lf 7158066364012550996100)) (node (lf 58826892337187) (lf 100067101294636) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062963875027697804) (lf 8486457149184428113996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315742765) (lf 138003205521476) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 425991) (lf 972886383511928902) (lf 253969)) (node (lf 3959857203) (lf 981890277923356724) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 138002266234954) (lf 121510599237781) (lf 121510599237781)) (node (lf 958549) (lf 8560036922513145774088) (lf 958549) (lf 958549))) (node (node (lf 1777813) (lf 14228217940) (lf 1777813) (lf 1777813)) (node (lf 11732417495893667069982) (lf 8486421108292781178934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305037) (lf 137999715434518) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 7969687071156861091852) (lf 3383707) (lf 3383707))) (node (node (lf 12953297041) (lf 102265050841116) (lf 12953297041) (lf 12953297041)) (node (lf 48933166964745) (lf 1008908578226700346) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616163) (lf 1071947978631921702) (lf 61029942616163) (lf 61029942616163)) (node (lf 3309887) (lf 972888576092618774) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 8781559997477323096102) (lf 11074117765)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 136353133035596) (lf 14027448519) (lf 14027448519)) (node (lf 1958118) (lf 1130534361910591562) (lf 1958118) (lf 1958118))) (node (node (lf 3288473613) (lf 1116992772475125814) (lf 8191327250706466537534) (lf 3288473613)) (node (lf 34638307680295) (lf 1008918473160097844) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254830104774) (lf 134702523547656) (lf 135254830104774) (lf 135254830104774)) (node (lf 13872496543863466164312) (lf 972878683709308936) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590957989897410068490) (lf 15301959780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559217) (lf 8412724203990356328502) (lf 12953559217) (lf 12953559217)) (node (lf 14967070879) (lf 1130494776270176282) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 972878683977744396) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 918820093004709916) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 8412634137495366893632) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266394310) (lf 101166881923120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 936849887898239002) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 136348770959367) (lf 891813893100847152) (lf 1138699)) (node (lf 103915728511117) (lf 1008900881645305900) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 136353669906516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 666607513118081032) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 8191327257303536304202) (lf 1543675923)) (node (lf 16711622839) (lf 123152416636980) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1103512759717183496) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 8560181037701221892104) (lf 2056379) (lf 2056379))) (node (node (lf 156132597514252) (lf 7822194192156302082076) (lf 156132597514252) (lf 156132597514252)) (node (lf 46734412128323) (lf 8412580091001303466042) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746397716005191888) (lf 1103478676735262756) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391773) (lf 8560081965106489327636) (lf 3391773) (lf 3391773))) (node (node (lf 55528894341157) (lf 8486511165991677591580) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 8486511185782886891584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032805) (lf 1044931878828441648) (lf 8121032805) (lf 8121032805)) (node (lf 3424597) (lf 8560054952304818077732) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 7305676356389798494246) (lf 1335429)) (node (lf 7046750245) (lf 1035922479140732972) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162629) (lf 8265123239698251857992) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930565173291) (lf 1130517868430622782) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 8781695110963702595632) (lf 112711552868493)) (node (lf 4362477613) (lf 12214255668) (lf 4362477613) (lf 4362477613)) (node (lf 1794259) (lf 1035953265735155812) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 7305649318299359805448) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 112159515033676) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 7527136373262611120182) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 137998641578004) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248821441) (lf 7674512144379207122956) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564831) (lf 8486322014807327686684) (lf 1564831) (lf 1564831)) (node (lf 15503777987) (lf 8486457139288823463994) (lf 15503777987) (lf 15503777987)) (node (lf 59930162274341) (lf 1130507971215212582) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 792724797103849494) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 972878685722574886) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 9150422824656682041388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 981896876067078220) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 138004682096708) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 837769590141796359) (lf 972888582535184458) (lf 1187979)) (node (lf 12550856883) (lf 1116998268757737524) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 1130484879457419272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007253) (lf 7305676339897124077576) (lf 2007253) (lf 2007253))) (node (node (lf 1515657) (lf 14630871130) (lf 1515657) (lf 1515657)) (node (lf 105015911309471) (lf 8043735279319965663286) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 138000520839190) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 7674584201973245181964) (lf 3260681) (lf 3260681))) (node (node (lf 1008911880251736208) (lf 8265006121918684200988) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535120437257) (lf 9150611983537613340730) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391780423) (lf 138001058709546) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440961) (lf 6272640667264605274138) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3506553) (lf 8781695105466144456742) (lf 188423)) (node (lf 59926403915789) (lf 918828889097732140) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 981901274113589332) (lf 14966972619) (lf 14966972619)) (node (lf 16040902862) (lf 1103512764549021776) (lf 16040902862) (lf 16040902862))) (node (node (lf 5436219409) (lf 864793392096739386) (lf 1044943972181000260) (lf 5436219409)) (node (lf 65425170161687) (lf 1008922871206674484) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 137997836648456) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185305) (lf 7305766411889671651336) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 123157516910646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 193520556818520) (lf 138001058578458) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227925) (lf 8781695091172493295628) (lf 3227925) (lf 3227925))) (node (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045382) (lf 112163071557696) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870068535266164902) (lf 134701986119728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 1044919782925172762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 1008892084880637963) (lf 999900284157935664) (lf 614411)) (node (lf 8707709976289488486564) (lf 9150611975841031946284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724066449) (lf 9150593986731289870426) (lf 114912724066449) (lf 114912724066449)) (node (lf 974931) (lf 7305577260705321746440) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 981890281211904064) (lf 8781695128555888640080) (lf 12013707411)) (node (lf 34638576050203) (lf 125351439925300) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 137998104707084) (lf 15101272277) (lf 15101272277)) (node (lf 2056429) (lf 8560226073697495678984) (lf 2056429) (lf 2056429))) (node (node (lf 10537361549) (lf 837755296490618908) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 105565599039546) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 1130507971080994852) (lf 7181492323) (lf 7181492323)) (node (lf 3424547) (lf 891794094777991188) (lf 3424547) (lf 3424547))) (node (node (lf 125355869642914) (lf 8486529180390187106332) (lf 125355869642914) (lf 125355869642914)) (node (lf 113813212455107) (lf 8486529200181396406336) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121032805) (lf 138001461477438) (lf 8121032805) (lf 8121032805)) (node (lf 3178841) (lf 7305703376888051138596) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 8781442902787499622436) (lf 286725)) (node (lf 1368103) (lf 9150620974244193681436) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 126456722931776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 134704134553680) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 10470121500) (lf 7969849220534656024624) (lf 1155085)) (node (lf 3288719403) (lf 11543593004) (lf 3288719403) (lf 3288719403)) (node (lf 941365585509941392) (lf 126458467762266) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811091) (lf 855758700152012808) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 12886040640) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 136347495776308) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 1103478675124649996) (lf 16711885001) (lf 16711885001)) (node (lf 2105565) (lf 666609712141336588) (lf 2105565) (lf 2105565))) (node (node (lf 14832345229) (lf 1026906483658752028) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 8486403096093294919738) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504023779) (lf 1103509463061299236) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 7674755343157132083220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3539301) (lf 7010555472807673069606) (lf 1597575)) (node (lf 7046832165) (lf 7379517379178834346028) (lf 7046832165) (lf 7046832165)) (node (lf 12249124496039062568972) (lf 123158724870216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133265261609002) (lf 1130534361105285182) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 6346382602072256233604) (lf 116557292929076) (lf 108863999754308) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1008908577555300404) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 136354743648356) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 1035944471588290644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244527) (lf 8265042165009354391606) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224362949183415074970) (lf 936830094608564244) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 972854491231731724) (lf 3252619) (lf 3252619))) (node (node (lf 1302685) (lf 7379535384781250838556) (lf 1302685) (lf 1302685)) (node (lf 48933166964805) (lf 8412697184591615311930) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425509) (lf 1103496269055787046) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 972874282441244694) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 8560145025396877279270) (lf 2483200005)) (node (lf 837764100167843978) (lf 105564659515436) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1026932872340865100) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 1103509465343000646) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 918834388870463542) (lf 999917876880851032) (lf 1695883)) (node (lf 837769598262853778) (lf 1008916274136809524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967005383) (lf 1130493675550572552) (lf 14967005383) (lf 14967005383)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 1576312652513787934) (lf 138001997414422) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3260685) (lf 828755799320117260) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 105563585773596) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852041) (lf 12483117114) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777095) (lf 1130522265135022122) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 7969741122048971030554) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3391869) (lf 972878685991010346) (lf 1630343)) (node (lf 97318390292645) (lf 954857686116761644) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 123159530176596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726385) (lf 1130534363252768862) (lf 7315726385) (lf 7315726385))) (node (node (lf 1187977) (lf 981886982408585274) (lf 1044953867785797700) (lf 1187977)) (node (lf 9076653869361651925158) (lf 1026940568519524404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1103496267042521096) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812229816) (lf 936823494653018120) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043492070650799079562) (lf 868363) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 126456051843126) (lf 5570617411) (lf 5570617411)) (node (lf 15101321433) (lf 1130517866014703642) (lf 15101321433) (lf 15101321433)) (node (lf 3293463) (lf 6494001592850987663380) (lf 3293463) (lf 3293463))) (node (node (lf 3557072931) (lf 8265123215508996046876) (lf 3557072931) (lf 3557072931)) (node (lf 1044953874766045320) (lf 116561118134336) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7047274597) (lf 1103496269726875696) (lf 7047274597) (lf 7047274597)) (node (lf 3457357) (lf 8191327230915257237530) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 7969903257133114802212) (lf 286739)) (node (lf 127005875298467) (lf 136349911810076) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 7822338331533634011208) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 138003608961118) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217805837) (lf 918828891312324652) (lf 7969903263730184568880) (lf 42334217805837)) (node (lf 3154468903) (lf 954863182198259764) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1026943867457142880) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7010456377123196321800) (lf 2023669) (lf 2023669))) (node (node (lf 46731190509573) (lf 1117002668079775816) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150619963546) (lf 7379535399074901999670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1130512367516958732) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007229) (lf 6272559594774731063308) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 7084369465202851627036) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 8265060181606887161914) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007331) (lf 1103478676869480486) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 8191327227616722354196) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3457383) (lf 8560081975002093977638) (lf 1335443)) (node (lf 1333122667527847944) (lf 8486322023603420708908) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 130306155323533) (lf 1117002666804592712) (lf 130306155323533) (lf 130306155323533)) (node (lf 893035) (lf 114357464334404) (lf 893035) (lf 893035))) (node (node (lf 7527046286980775231620) (lf 9329000500) (lf 122058139484228) (lf 7527046286980775231620)) (node (lf 12886352016) (lf 900825483422728244) (lf 12886352016) (lf 12886352016)) (node (lf 12544308436063486623764) (lf 137999045009434) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 7453232278088559411208) (lf 2007157) (lf 2007157))) (node (node (lf 10256632915856606773254) (lf 14227767303) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148511) (lf 8043699250522946633782) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853197) (lf 1130531059751780372) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 6493947545257412608012) (lf 3449251) (lf 3449251))) (node (node (lf 1286289) (lf 8412553052910864777244) (lf 1286289) (lf 1286289)) (node (lf 57729796874311) (lf 119859250413626) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008066820260004) (lf 1103509463195516966) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522875) (lf 127555697704982) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 7674737338654227218470) (lf 10000343173)) (node (lf 102266058326154) (lf 900814490588217388) (lf 102266058326154) (lf 102266058326154)) (node (lf 7449731143) (lf 126457528238156) (lf 7449731143) (lf 7449731143)) (node (lf 7449927759) (lf 1130522267282505802) (lf 7449927759) (lf 7449927759))) (node (node (lf 927828394321723526) (lf 1026920779927552054) (lf 972881979022803006) (lf 927828394321723526)) (node (lf 11363716796102272647188) (lf 13422362676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135254830153938) (lf 1130496974085505032) (lf 135254830153938) (lf 135254830153938)) (node (lf 16577781943) (lf 101164197117960) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 1117018061242564708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 8486484158687564480566) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 134705744510998) (lf 15101321423) (lf 15101321423)) (node (lf 3211535) (lf 101164465553420) (lf 3211535) (lf 3211535))) (node (node (lf 87650737709102135901454371) (lf 8486403079600620503068) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 128107132035271) (lf 9150485886046581620800) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 1130534359763107882) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342661) (lf 7969759136447480545306) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490004101) (lf 3506557) (lf 8191327239711350259754) (lf 13490004101)) (node (lf 103915460059277) (lf 8486484153190006341676) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223437) (lf 1035944469642133588) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479536) (lf 7010393326728413020168) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1712273) (lf 1035930178205564986) (lf 8560226107782356140102) (lf 1712273)) (node (lf 1107989974220161190) (lf 14630469684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272265) (lf 1130525561388253192) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 7453376393276635529224) (lf 1007707) (lf 1007707))) (node (node (lf 1286173) (lf 16644137080) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 7822284280641524072506) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 1130534358689366042) (lf 15101305041) (lf 15101305041)) (node (lf 3277083) (lf 7674611227969055965204) (lf 3277083) (lf 3277083))) (node (node (lf 6778363941) (lf 9150566931048665137180) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 9150566950839874437184) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 972874284790382640) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 8560036937906308562980) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 6494019617145101828134) (lf 1106053)) (node (lf 126456052375686) (lf 918828887084269612) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928551710789) (lf 112163608428616) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030211084363) (lf 138004682702958) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000834017453136398098442) (lf 1026915282369413164) (lf 8191327243009885143088) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 1035927976698888244) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 1117015860944126048) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 6272631650169745866760) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046450943836164) (lf 1008918476045942860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107373) (lf 837769593363054646) (lf 12685107373) (lf 12685107373)) (node (lf 12765696388194831515674) (lf 1044912087619141644) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445858999802391134396) (lf 666609715228344332) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6375596055) (lf 8043600157037493141532) (lf 6375596055) (lf 6375596055)) (node (lf 13893181639) (lf 8043735281518988918842) (lf 13893181639) (lf 13893181639)) (node (lf 59930430971973) (lf 134702523793446) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 999883785980035094) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3457387) (lf 891813892429758502) (lf 1089541)) (node (lf 58827831877675) (lf 7527109346167288709164) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 954875278302806092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893029) (lf 138003608223812) (lf 893029) (lf 893029))) (node (node (lf 647185) (lf 1105972) (lf 999907981276201030) (lf 647185)) (node (lf 3557187619) (lf 1008911876090232884) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269854716114) (lf 134705744666728) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 958517) (lf 8781397851398063046664) (lf 958517) (lf 958517))) (node (node (lf 12416360585) (lf 119856096428122) (lf 12416360585) (lf 12416360585)) (node (lf 11732412989545260630046) (lf 918834386655871030) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 137999849668630) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 6493992581253686394892) (lf 3178761) (lf 3178761))) (node (node (lf 15101075613) (lf 7379562406379015110684) (lf 15101075613) (lf 15101075613)) (node (lf 57729259986953) (lf 9150593969139103825978) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 1130534359494672422) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 6272631660065350516762) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 8265123246295321624660) (lf 14966989007) (lf 14966989007)) (node (lf 16040902862) (lf 972891876976427088) (lf 16040902862) (lf 16040902862))) (node (node (lf 5435957261) (lf 12214255623) (lf 936857579513495620) (lf 5435957261)) (node (lf 34638307680279) (lf 112157300195380) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 138001058430984) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583272) (lf 999900281473581064) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87421711769747) (lf 126453166194790) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526449) (lf 8486511180285328752694) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926708908190) (lf 1130496975293464602) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326223) (lf 7969903243938975268876) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 9150503880653881835548) (lf 15235063971) (lf 15235063971)) (node (lf 128107668971721) (lf 8486421113790339317824) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266394278) (lf 138001058758704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 972878684917268506) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 774704907143184412) (lf 909828291610361904) (lf 106507)) (node (lf 103915460010125) (lf 9150593961442522431532) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 8412724223781565628506) (lf 114912858317001) (lf 114912858317001)) (node (lf 958547) (lf 6124985639985762959368) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 12483354682) (lf 8781623067663315697738) (lf 1812111379)) (node (lf 16711688377) (lf 1117015860944044084) (lf 16711688377) (lf 16711688377)) (node (lf 1777865) (lf 1130534357481406472) (lf 1777865) (lf 1777865)) (node (lf 1007725) (lf 8781541966586139164680) (lf 1007725) (lf 1007725))) (node (node (lf 1279038238836817932) (lf 774704904928591900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 8486367067296275890234) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 792723702625468452) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 936849887495585812) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565667) (lf 1008892085552283676) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 1008911876761583680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258185) (lf 1130531061630828592) (lf 7047258185) (lf 7047258185)) (node (lf 3473749) (lf 828759099465662500) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 7453250308979743342630) (lf 1597573)) (node (lf 3288653833) (lf 94565113954348) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 981894677043822664) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 1130522266477199422) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293049477) (lf 11543085067) (lf 891817192172601406) (lf 95118293049477)) (node (lf 401453) (lf 864793387331960884) (lf 401453) (lf 401453)) (node (lf 1728707) (lf 9150621013826612281444) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 8560027915313891016712) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 8265006136212335362102) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1130488178797658132) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303889002688) (lf 7969660049559096819724) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1826975) (lf 819740901202378780) (lf 1826975) (lf 1826975)) (node (lf 15503843527) (lf 954865382698156090) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280644) (lf 134701315031078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 101166210138134) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 999900283486847014) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 119860458373196) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 1130514570432561222) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 837769595577647158) (lf 1044946176573243466) (lf 1187975)) (node (lf 12282388643) (lf 12885426228) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269854716052) (lf 134699301388296) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 1777801) (lf 1035951068926492768) (lf 1777801) (lf 1777801)) (node (lf 105565935583414) (lf 8265096208204882935862) (lf 105565935583414) (lf 105565935583414)) (node (lf 1826911) (lf 12349038614) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560027917512914272268) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 8412580074508629049372) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 125356808634426) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 1130507971483648042) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 828753601236353050) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3539321) (lf 7010555475006696325162) (lf 319495)) (node (lf 11068532859376786292772) (lf 9150503889449974857772) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 119860995244116) (lf 16040714443) (lf 16040714443)) (node (lf 7449976913) (lf 1130534362313244752) (lf 7449976913) (lf 7449976913))) (node (node (lf 9731940489) (lf 864793392365174842) (lf 936859778536783940) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 1026937269984591924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 891787500862357512) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 7453340364479616499720) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073885339) (lf 15435874315) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 1026920777712959542) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 1130507970409906202) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 972858889278242836) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 8486457122796149047324) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211819656) (lf 8265096213702441074752) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9076870067985174806694) (lf 138000521003056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 7674755346455666966554) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155211) (lf 1035913685262712860) (lf 1044936280431722544) (lf 1155211)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 123159932829786) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 7674512142180183867400) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1035933476740448320) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 1117018059967332404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368585) (lf 1130488178260787212) (lf 14564368585) (lf 14564368585)) (node (lf 2056413) (lf 8781587002582412951560) (lf 2056413) (lf 2056413))) (node (node (lf 86322065875085) (lf 864776894657495068) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128261) (lf 7822320309438543102010) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913024067) (lf 1130512369127571492) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 936830091722784788) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284114751620) (lf 1026906484061798428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1026926275271098432) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032777) (lf 16443179076) (lf 8121032777) (lf 8121032777)) (node (lf 3277145) (lf 7453277329477995986980) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 936849888569327652) (lf 548869)) (node (lf 6912532515) (lf 126454307012636) (lf 6912532515) (lf 6912532515)) (node (lf 927853687049044106) (lf 1116998268758081600) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608659657) (lf 138002669437008) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 24740152582149) (lf 94567328546860) (lf 8560145030894435418160) (lf 24740152582149)) (node (lf 3288719399) (lf 136350985551916) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1117012562409242714) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 891787497707847688) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 918844284475113544) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816351084699) (lf 868404) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 2105533) (lf 5682263784414951669772) (lf 2105533) (lf 2105533))) (node (node (lf 121506572181645) (lf 1035913683047710748) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 9150485882748046737466) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 1103512761596231716) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 7969930269934786052116) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3359079) (lf 7305703377987562766374) (lf 1204363)) (node (lf 7046733833) (lf 7527091331768779194412) (lf 7046733833) (lf 7046733833)) (node (lf 114912724082829) (lf 9150611991234194735176) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261412394) (lf 134703462531140) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7526974222789667537028) (lf 125351036878859) (lf 111063023042628) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 1026922976333217844) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972369429) (lf 15435907174) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 1252017190627065862) (lf 116557561544788) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356244511) (lf 9150485880549023481910) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956382669815962) (lf 1130517865612050452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 6051225687487578062860) (lf 3260675) (lf 3260675))) (node (node (lf 12953313437) (lf 7822257242551085383708) (lf 12953313437) (lf 12953313437)) (node (lf 57729259987013) (lf 8486484160886587736122) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008067021611234) (lf 1130517866820010022) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3359035) (lf 1044931877552914454) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 936839987327434790) (lf 4630683653)) (node (lf 94569476931722) (lf 7527172396562072010796) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 1103512763877933126) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 954863185621057590) (lf 1044953873154637912) (lf 1302663)) (node (lf 29140480991253) (lf 1026930672914726964) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577716423) (lf 747672312786239496) (lf 16577716423) (lf 16577716423)) (node (lf 2040055) (lf 7969786148149640167432) (lf 2040055) (lf 2040055))) (node (node (lf 50029725442067) (lf 15033171979) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028272) (lf 116560447045686) (lf 175926223028272) (lf 175926223028272)) (node (lf 1576312102422429726) (lf 138002265882646) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3293453) (lf 8560054939110678544396) (lf 3293453) (lf 3293453))) (node (node (lf 6644097059) (lf 7822320292945868685340) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 136351925076026) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 1130525563669954602) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 8191102050933888303130) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1044936280029069354) (lf 1122313)) (node (lf 103915728511147) (lf 9150539918246993887276) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 8486529211176512684116) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 1103512766159634536) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879456905) (lf 981886982677020730) (lf 1071984262045827140) (lf 11879456905)) (node (lf 1107989974287311026) (lf 1035947767908483124) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564368585) (lf 1130517864806744072) (lf 14564368585) (lf 14564368585)) (node (lf 9187586568371679461560) (lf 972852292208853000) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618172539944263818) (lf 1138794) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 12214681654) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 1130522264061280282) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338083) (lf 8412697168098940895260) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 936845487771353136) (lf 8121032807) (lf 8121032807)) (node (lf 3490125) (lf 6272640672762163413028) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 8560226089090658467876) (lf 548883)) (node (lf 100066766635142) (lf 819749693805723692) (lf 100066766635142) (lf 100066766635142)) (node (lf 1679437) (lf 8486421118188385828936) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 134705745166440) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 80999653353768227677749252) (lf 954857688331354156) (lf 7969930285327948841008) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 981884780365135924) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 125359358771296) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 7305604282303086018568) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 13422878792) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 8043618185729653817398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844703002698) (lf 1130514566540247052) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1941725) (lf 6493920523659648335884) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 7379517370382741323804) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 918836585679126586) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1035953273856082082) (lf 792724802137096230) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440941) (lf 101165404733462) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3359083) (lf 8781442903887011250214) (lf 1597587)) (node (lf 1333122667527831560) (lf 819749697295401004) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1062970472298815690) (lf 13422641224) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315742821) (lf 138002668585028) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 136348502523956) (lf 127555697705028) (lf 139275)) (node (lf 1466419) (lf 918839882200645684) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 134701181263908) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991349) (lf 7674593206973476683784) (lf 991349) (lf 991349))) (node (node (lf 1220745) (lf 14228185172) (lf 1220745) (lf 1220745)) (node (lf 96111964126363120197550110) (lf 8265060179407863906358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 1130534358286712852) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 828747003226963980) (lf 3482023) (lf 3482023))) (node (node (lf 1581213) (lf 837755299711893532) (lf 1581213) (lf 1581213)) (node (lf 44535120453641) (lf 8412724206189379584058) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008067021611172) (lf 1044926381270302758) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244351) (lf 972881979022753814) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 8781541983078813581350) (lf 11074084997)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1117004865827848268) (lf 7449862223) (lf 7449862223)) (node (lf 7449927727) (lf 1130525565817438282) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 1035927979182309430) (lf 7969903271426765963326) (lf 1187857)) (node (lf 1387172460461588500) (lf 954875276826345524) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135254427451590) (lf 1103478674856214536) (lf 135254427451590) (lf 135254427451590)) (node (lf 2023607) (lf 891813890416492552) (lf 2023607) (lf 2023607))) (node (node (lf 85232590831888008332066826) (lf 15301927012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575609) (lf 981884781439172662) (lf 12953575609) (lf 12953575609)) (node (lf 15101321375) (lf 138004682096662) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 909828289194442764) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 9150485866255372320796) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 109964048269376) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 101166881873968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 7674638252865355120666) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490069641) (lf 3539325) (lf 855785096081817648) (lf 13490069641)) (node (lf 130303739125901) (lf 981879283881033772) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 126458065109076) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260282928) (lf 7305541231908302716936) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14027202705) (lf 102263641948218) (lf 8191327255104513048646) (lf 14027202705)) (node (lf 12953526455) (lf 1026943867054456884) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 1103509461182251016) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 7674737322161552801800) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 6715389547731715719196) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 8043645209526441345082) (lf 15235375299) (lf 15235375299)) (node (lf 15101272273) (lf 1130494776941264932) (lf 15101272273) (lf 15101272273)) (node (lf 3293467) (lf 828759098391920660) (lf 3293467) (lf 3293467))) (node (node (lf 3557072901) (lf 119857237147676) (lf 3557072901) (lf 3557072901)) (node (lf 58829979639883) (lf 119859653066816) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032807) (lf 1130525564072607792) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 8781397866791225835556) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 828755801064947750) (lf 1138821)) (node (lf 3288653861) (lf 981879282806980652) (lf 3288653861) (lf 3288653861)) (node (lf 42336231399437) (lf 954873079279550536) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084331) (lf 1130512370872401982) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81000834017453136196747268) (lf 94565113888779) (lf 8560262124484747264048) (lf 81000834017453136196747268)) (node (lf 7449600047) (lf 100062672109620) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 15033253984) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 6493992579054663139336) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645083369476) (lf 1035940073810214988) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685107357) (lf 9150422830154240180278) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350171) (lf 1103512759985618956) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018081) (lf 7305577262904345001996) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375858207) (lf 8264961085922410414108) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 8265096210403906191418) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971941) (lf 101166210834470) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391797) (lf 792723697592205334) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3506539) (lf 909828290939273254) (lf 872488965)) (node (lf 58827831894059) (lf 8043618180232095678508) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464460) (lf 116561923440716) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 893005) (lf 134705744511044) (lf 893005) (lf 893005))) (node (node (lf 647199) (lf 425995) (lf 1071965575314260038) (lf 647199)) (node (lf 3557187603) (lf 1026926274868150324) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 1130480481410842632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 6494019600652427411464) (lf 2040053) (lf 2040053))) (node (node (lf 14563844233) (lf 14630838362) (lf 14563844233) (lf 14563844233)) (node (lf 106115691405495) (lf 9150503894947532996662) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 138000118136854) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 828752500785184780) (lf 3211529) (lf 3211529))) (node (node (lf 1843345) (lf 7822284264148849655836) (lf 1843345) (lf 1843345)) (node (lf 48933703852101) (lf 123157785346106) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 1130500274902138922) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 6493992588950267789338) (lf 3375425) (lf 3375425)))) (node (node (node (lf 738671712145571973) (lf 3449251) (lf 8191327237512327004198) (lf 738671712145571973)) (node (lf 26941055082509) (lf 8412634126500250615852) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 8412697198885266473044) (lf 16040730831) (lf 16040730831)) (node (lf 1958094) (lf 1130525566220091472) (lf 1958094) (lf 1958094))) (node (node (lf 3288473609) (lf 12214919222) (lf 972886377069330500) (lf 3288473609)) (node (lf 34638307581975) (lf 1117004865827602484) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1130507969201946632) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264583256) (lf 1044936277747367944) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102815008792731) (lf 1117019160485757030) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248559289) (lf 1008906379203444790) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 1130500273828397082) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 8191327223218675843084) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 112160655638556) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 918839884214009920) (lf 128107132035209) (lf 128107132035209)) (node (lf 8781695141208057757862) (lf 1103486374122078256) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 7969849208440028119066) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 954848891969896476) (lf 936849889374634032) (lf 221195)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 8486511200076538052698) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007735) (lf 6493920521460625080328) (lf 1007735) (lf 1007735))) (node (node (lf 1812127763) (lf 12482723851) (lf 8781695125257353756746) (lf 1812127763)) (node (lf 136352328261814) (lf 15033172020) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040025) (lf 1103463281961631756) (lf 2040025) (lf 2040025)) (node (lf 208915397509228) (lf 7969903241739952013320) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 156132597465100) (lf 9150359765465805717532) (lf 156132597465100) (lf 156132597465100)) (node (lf 55530505183301) (lf 864793390150582330) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 1130500274499485732) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 1044936278552674324) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565637) (lf 9150593952646429409308) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 9150593972437638709312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 860261) (lf 1103512762401538096) (lf 860261) (lf 860261)) (node (lf 3490133) (lf 7010555471708161441828) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 8191120071929467584550) (lf 1138823)) (node (lf 7046832167) (lf 1116987273641361452) (lf 7046832167) (lf 7046832167)) (node (lf 59928551661581) (lf 119860189937736) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076801067) (lf 1130525565012131902) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112710479093893) (lf 11543863340) (lf 936853188446388286) (lf 112710479093893)) (node (lf 4362477613) (lf 900822184887795764) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 126459138850916) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419))) (node (node (lf 14295474325) (lf 13690830859) (lf 14295474325) (lf 14295474325)) (node (lf 864795044787617948) (lf 105565330604086) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9224371956933029675210) (lf 1130494775867523092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 8191020978444014092300) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 9150404801462079504412) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 9150539925943575281722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 1103490771497566246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 101166478606358) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1044936279760633894) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 8412580083304722071596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1008918473831350348) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 1103496271203270726) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 864791188308672523) (lf 972891881070067792) (lf 1302673)) (node (lf 12282388627) (lf 918844280247222324) (lf 12282388627) (lf 12282388627)) (node (lf 14564352199) (lf 137997836271624) (lf 14564352199) (lf 14564352199)) (node (lf 8121147495) (lf 7010555456314998652936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1777849) (lf 123154631311456) (lf 1777849) (lf 1777849)) (node (lf 105565935583390) (lf 8412670160794827784246) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690034767) (lf 16845832214) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 8486367050803601473564) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1035930175990972474) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 1130512369530224682) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506497) (lf 7010510430214329516058) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3187075) (lf 8560081977201117233194) (lf 581639)) (node (lf 11068532859376786292748) (lf 112161729380396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 8486511196778003169364) (lf 14966972615) (lf 14966972615)) (node (lf 7449944145) (lf 1103509466550960216) (lf 7449944145) (lf 7449944145))) (node (node (lf 1187981) (lf 900822189384204346) (lf 972891874627551300) (lf 1187981)) (node (lf 11437512780695877238806) (lf 1117009263874179124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346960968) (lf 1103490769484300296) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136904835801273) (lf 7969849198544423469064) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815008776339) (lf 15436177510) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769360) (lf 137999044608026) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211543) (lf 7969687075554907602964) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 954848890023739420) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 8412670166292385923136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 1103490772168654896) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 7969903251635556663322) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1269899) (lf 85771235967004) (lf 1071957878195994672) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1035922479409578028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 1026940568922259546) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007715) (lf 7969660047360073564168) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 1116998270033264704) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 15301640244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930377) (lf 1130493675819008012) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056381) (lf 8191327221019652587528) (lf 2056381) (lf 2056381))) (node (node (lf 121506572230805) (lf 954848888547082268) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926090784102505085681668) (lf 8043681238323460374586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 1130514568150859812) (lf 6913024035) (lf 6913024035)) (node (lf 3408169) (lf 972858889278619668) (lf 3408169) (lf 3408169))) (node (node (lf 125355399856260) (lf 9150611967044938924060) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 9150611986836148224064) (lf 120410282221763) (lf 120410282221763)) (node (lf 991337) (lf 134703463465030) (lf 991337) (lf 991337)) (node (lf 3342681) (lf 7674638258362913259556) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 972878685588357156) (lf 548871)) (node (lf 6912663591) (lf 1116978477548781596) (lf 6912663591) (lf 6912663591)) (node (lf 981897982156300426) (lf 12885770304) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835915977) (lf 134704671424600) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957921293) (lf 819749699509993516) (lf 936845484885573680) (lf 24740957921293)) (node (lf 4228259887) (lf 900819985864507444) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 14630600794) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 679987) (lf 972852292208476168) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 1035937874786959432) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150620029098) (lf 16643981364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905947) (lf 138001058463756) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007277) (lf 6051198665889813790732) (lf 2007277) (lf 2007277))) (node (node (lf 8117414155484147122316) (lf 1116978477548339228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027628456416746422278) (lf 109963645616186) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 8560226080294565445652) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3408231) (lf 7453277330577507614758) (lf 1335435)) (node (lf 7046832137) (lf 8264961094718503436332) (lf 7046832137) (lf 7046832137)) (node (lf 121509793849485) (lf 125357748158536) (lf 121509793849485) (lf 121509793849485)) (node (lf 109412288167125515646877738) (lf 138001997414468) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046280383705464964) (lf 126452897726516) (lf 114361557975108) (lf 7527046280383705464964)) (node (lf 12886352044) (lf 1035930175722176564) (lf 12886352044) (lf 12886352044)) (node (lf 48933972254741) (lf 136354877866086) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 747672309497905160) (lf 1728691) (lf 1728691))) (node (node (lf 1252030384766599174) (lf 1117009264881107028) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356211743) (lf 109963377180726) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305051) (lf 1130525562193559572) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 6125012663782550487052) (lf 3350935) (lf 3350935))) (node (node (lf 1581215) (lf 8043618171436002656284) (lf 1581215) (lf 1581215)) (node (lf 40136939708425) (lf 981886980462428218) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041039229092) (lf 1130522264866586662) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 114361557975062) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 972868784883269670) (lf 4630814725)) (node (lf 102266125508746) (lf 7822320301741961707564) (lf 102266125508746) (lf 102266125508746)) (node (lf 7449731147) (lf 125358016593996) (lf 7449731147) (lf 7449731147)) (node (lf 7449960551) (lf 1130534361642156102) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695879) (lf 954863185889493046) (lf 1071975470918910040) (lf 1695879)) (node (lf 1387172460461703204) (lf 109958276907060) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568621060294) (lf 1103473177297993736) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16712130743) (lf 8560081958509419560968) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 15033524320) (lf 50031738724379) (lf 50031738724379)) (node (lf 21475369022) (lf 8265123229802647207990) (lf 21475369022) (lf 21475369022)) (node (lf 15101321435) (lf 138002668584982) (lf 15101321435) (lf 15101321435)) (node (lf 3326221) (lf 7010555458514021908492) (lf 3326221) (lf 3326221))) (node (node (lf 3422904355) (lf 8265042150715703230492) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745161) (lf 7822320312737077985344) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805324288199) (lf 1103509463463952426) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 828755800259641370) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899086345) (lf 3441021) (lf 8781541985277836836906) (lf 4899086345)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1026937270387376212) (lf 53331750395977) (lf 53331750395977)) (node (lf 7047094321) (lf 1130534363923857512) (lf 7047094321) (lf 7047094321))) (node (node (lf 14026940553) (lf 1008908580441292858) (lf 8781560015069509140550) (lf 14026940553)) (node (lf 1107986675685277862) (lf 119853881704500) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711885013) (lf 1103500665089097736) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1044909887320522760) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 16644104312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161600707) (lf 136351656640566) (lf 14161600707) (lf 14161600707)) (node (lf 15101321425) (lf 1130525562596212762) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 7674593213570546450452) (lf 3195163) (lf 3195163))) (node (node (lf 55528894275619) (lf 8486484144393913319452) (lf 55528894275619) (lf 55528894275619)) (node (lf 50033081294923) (lf 8412697187890150195264) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274569) (lf 1130517867491098672) (lf 7047274569) (lf 7047274569)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 8191327236412815376420) (lf 548899)) (node (lf 126455045701766) (lf 864785690750517292) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 918844282260521032) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 138004280049768) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000833945388945089052676) (lf 981879286095626284) (lf 8560226095687728234544) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1008906378532012084) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 1035951066711900256) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 7969687068957837836296) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122309) (lf 13422362635) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227823600260169882) (lf 8264979114614571089974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002650) (lf 1130517865075179532) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1941693) (lf 828743704692031500) (lf 1941693) (lf 1941693))) (node (node (lf 6375596059) (lf 7527091322972686172188) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 9150503897146556252218) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 855768595756695574) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3391851) (lf 855785095410728998) (lf 1597603)) (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 990906280989769868) (lf 136352864600136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315742797) (lf 134704670638148) (lf 7315742797) (lf 7315742797))) (node (node (lf 139271) (lf 136348770959412) (lf 936857586492899398) (lf 139271)) (node (lf 3691421747) (lf 954868679756480564) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 137999850315814) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958565) (lf 7969741112153366380552) (lf 958565) (lf 958565))) (node (node (lf 1515669) (lf 14227767307) (lf 1515669) (lf 1515669)) (node (lf 11732417495893935505438) (lf 8412634131997808754742) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305045) (lf 137999044263958) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795))) (node (node (lf 1843357) (lf 9150422815860589019164) (lf 1843357) (lf 1843357)) (node (lf 57730333745223) (lf 8486511182484352008250) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 999903577189629974) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 7969903258232626429990) (lf 10000375941)) (node (lf 26941055131685) (lf 109962706092076) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 13691076684) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833839) (lf 1130531063375659082) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1140957193) (lf 100064887128118) (lf 7969930293024530235454) (lf 1140957193)) (node (lf 1499191) (lf 981896874993221684) (lf 1499191) (lf 1499191)) (node (lf 135254830153926) (lf 1130500272620437512) (lf 135254830153926) (lf 135254830153926)) (node (lf 2039929) (lf 936849886690279432) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 15301640203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575601) (lf 119858981978166) (lf 12953575601) (lf 12953575601)) (node (lf 14967070927) (lf 1130493676758532122) (lf 14967070927) (lf 14967070927)) (node (lf 3260687) (lf 936849886958714892) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906183) (lf 8265060184905422045248) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805189808295) (lf 134702523875376) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 7969786158045244817434) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 101166881472560) (lf 900799099506311300)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 14227947604) (lf 5436416017) (lf 5436416017)) (node (lf 1657384043480219696) (lf 7969624018563054534664) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1204243) (lf 102263910383674) (lf 8560262136579375169606) (lf 1204243)) (node (lf 136902151184567) (lf 1035951066443415604) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843417) (lf 1130531058946473992) (lf 1843417) (lf 1843417)) (node (lf 2056411) (lf 7969885227341442498568) (lf 2056411) (lf 2056411))) (node (node (lf 156132597514260) (lf 7084324429206577840156) (lf 156132597514260) (lf 156132597514260)) (node (lf 1017928978064261315) (lf 8265006138411358617658) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 17248821457) (lf 1130496975964553252) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 7674638249566820237332) (lf 3375389) (lf 3375389))) (node (node (lf 6778429477) (lf 8412724189696705167388) (lf 6778429477) (lf 6778429477)) (node (lf 58829979607107) (lf 8412724209487914467392) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047274569) (lf 1103509463866605616) (lf 7047274569) (lf 7047274569)) (node (lf 3391829) (lf 6494019616045590200356) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7010528451209908797478) (lf 1204357)) (node (lf 2617548809) (lf 1008900880973856812) (lf 2617548809) (lf 2617548809)) (node (lf 59928551710733) (lf 116561655005256) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930565173323) (lf 1130514569895690302) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112710479126669) (lf 94567328989228) (lf 8781623053369664536624) (lf 112710479126669)) (node (lf 1450033) (lf 1116992771199516724) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 136354475212896) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 828752500516749320) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 112157300195339) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 102266795671606) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 1130534357749841932) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018049) (lf 7453151215494289850380) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302683) (lf 8412535038512355262492) (lf 1302683) (lf 1302683)) (node (lf 15503794375) (lf 8412670162993851039802) (lf 15503794375) (lf 15503794375)) (node (lf 57731139018789) (lf 138001058676774) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 972867685371379734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 936849888703545382) (lf 1409359877)) (node (lf 58827831861283) (lf 837764095804915756) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062970472298815628) (lf 8486484170782192386124) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 892973) (lf 134706147213380) (lf 892973) (lf 892973))) (node (node (lf 81605370723245044590002182) (lf 1138740) (lf 936859785516154954) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 1035933474257109044) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109332) (lf 1103463281693196296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007269) (lf 7010528434717234380808) (lf 2007269) (lf 2007269))) (node (node (lf 14564139157) (lf 14630469643) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405471) (lf 112162400469046) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832803997) (lf 134701985955862) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 7010501415318493364236) (lf 3227913) (lf 3227913))) (node (node (lf 1843393) (lf 8043645193033766928412) (lf 1843393) (lf 1843393)) (node (lf 57729796874309) (lf 1026922976736215098) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 101166479269930) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 7969732114849716273178) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3473785) (lf 8560262118987189125158) (lf 73735)) (node (lf 59926672416805) (lf 8486421102795223040044) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 8486484175180238897236) (lf 13893198023) (lf 13893198023)) (node (lf 16040902862) (lf 1103509466014089296) (lf 16040902862) (lf 16040902862))) (node (node (lf 5435957257) (lf 12214951990) (lf 999907975236206660) (lf 5435957257)) (node (lf 65425170161703) (lf 13690830900) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 134699301765128) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988130267224) (lf 1071957875511640072) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 102814874558611) (lf 1117019160754192486) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559281) (lf 9150593966940080570422) (lf 17248559281) (lf 17248559281)) (node (lf 53332690018385) (lf 101165405528090) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 8781623033578455236620) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 128107668906121) (lf 9150503900445091135552) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076843046387410583718) (lf 1130507971886301232) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 8191210137324945391642) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 1008892084880637959) (lf 972878686393663536) (lf 352267)) (node (lf 6936768500368374268044) (lf 1026915280154820652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 1008926170412744794) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 666607516205088776) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 12483387450) (lf 8560262142076933308496) (lf 10403094675)) (node (lf 1531963) (lf 1035953265466703924) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 1130484879725854732) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105595) (lf 7969930263337716285448) (lf 2105595) (lf 2105595))) (node (node (lf 10537361557) (lf 819740897712701468) (lf 10537361557) (lf 10537361557)) (node (lf 55531042054213) (lf 9150449853951027707962) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 138001058660388) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 7969849205141493235732) (lf 3522845) (lf 3522845))) (node (node (lf 94569074278532) (lf 123155772080156) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 123158187999296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 1130534360165761072) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 792723698934480932) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 8781415882289246978086) (lf 1204359)) (node (lf 7046750217) (lf 11543150636) (lf 7046750217) (lf 7046750217)) (node (lf 12249124497688531386436) (lf 1008916274808094792) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076604459) (lf 1103509464806129726) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 100064886702132) (lf 972881985465417790) (lf 112711552835717)) (node (lf 4362477585) (lf 954865381221548084) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 1117018059967381604) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403))) (node (node (lf 14295408773) (lf 981901276059746388) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1130507970007253012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 8559955859918876213260) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 116560715481146) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1130512369261789222) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 972870983906312214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 1071957877524906022) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 864785693569187884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 9150593979034708475980) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 1130517868967493702) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 918834384642424839) (lf 1044949475108126800) (lf 1695889)) (node (lf 12550824099) (lf 954873077803057204) (lf 12550824099) (lf 12550824099)) (node (lf 14967054535) (lf 1103466580228128776) (lf 14967054535) (lf 14967054535)) (node (lf 8121147447) (lf 792708305771692040) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139145) (lf 1117015861950873696) (lf 14564139145) (lf 14564139145)) (node (lf 105565935550622) (lf 8486457137089800208438) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690034719) (lf 138001460477974) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195149) (lf 7305658327697637818380) (lf 3195149) (lf 3195149))) (node (node (lf 3422855203) (lf 864776897476165660) (lf 3422855203) (lf 3422855203)) (node (lf 57729259970569) (lf 126456320278586) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214755541699262988326) (lf 1130514568553513002) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522881) (lf 7305658335394219212826) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3219847) (lf 909828291207708714) (lf 1122439)) (node (lf 11068532857727317475340) (lf 8265096202707324796972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 1008922871877861460) (lf 16040714439) (lf 16040714439)) (node (lf 7449944113) (lf 1130534362850115672) (lf 7449944113) (lf 7449944113))) (node (node (lf 11879456909) (lf 918836587893719098) (lf 1044949469739221060) (lf 11879456909)) (node (lf 105015777091751) (lf 14227767348) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248486494280) (lf 1130512367248523272) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 9445854497302812360920) (lf 8560145008904202862600) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407194820755) (lf 136348770959466) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 125356540198966) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1130512368456482842) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 6493992585651732906004) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 9150539909450900865052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874296258696) (lf 954868681233039424) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047274597) (lf 1130512369932877872) (lf 7047274597) (lf 7047274597)) (node (lf 3342667) (lf 8560226083593100328986) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1400971) (lf 1116978478823964700) (lf 855780690787549232) (lf 1400971)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322191048) (lf 125358956118106) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007699) (lf 8191020976244990836744) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 12886007872) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 126450951569460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272265) (lf 1130494775330652172) (lf 15101272265) (lf 15101272265)) (node (lf 2105589) (lf 8560262102494514708488) (lf 2105589) (lf 2105589))) (node (node (lf 10537312397) (lf 981870486713958428) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 8265042167208377647162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459523) (lf 1130517866685792292) (lf 7181459523) (lf 7181459523)) (node (lf 3457321) (lf 7674737328758622568468) (lf 3457321) (lf 3457321))) (node (node (lf 1026915284114751620) (lf 125354795368476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 125357211287616) (lf 120410416439491) (lf 120410416439491)) (node (lf 860233) (lf 138001998348358) (lf 860233) (lf 860233)) (node (lf 3359067) (lf 7969786163542802956324) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p35781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195291cc2b12471493609180f501e2346a3c1c85d0f0548b642d86d29adf35bc9168d00a4971bbc6df915b1b7949260e085bb0411491e0918d34a47b03540688cb4a46b085410d8cc29adf09541288d6e8e6f213439b52078dde33848ad8cde8e47341c903923d237e1bbc6998723032636a489186611b49481e378807100ea01dc6a88d89033a481a391cd071a6601648df9241051202dc3a687230ebe48d4922c0590249490e30f8da0a4831bbc223844b1b42456c6cf523f80b247fa91ec0d50272332291ac0ef01ea48d291dc0d9016d48e6163917305f948de43787a4a46b46c46a852338dde02048ad84071a16109471f52318d660b1c8bf86d2a45f04e4665522d849e33f2915c6f10d421a540cc91b905ce0d02914cda10b7638ea913c85f0e7d445634486f5222a2112912c647190d488e02880a2a443217c3c2521f8e92217439e521d80f60124051521b8de22efa90cc6fd0df601240258186a353113c8d45217888e112c71d47278faa02dc3938752a42b1d3405b52138cc23702908c0b707121d34907c84d0fa1483602d805d1b3d46a603d86ef2351482e1b0838ea40f4634902c02b0495480637882cf06760d346e951ad9bc2456c6ef4e0fa2b63902683ce0f239e46b48dc8db9240246fc70791b9239e1bc40cc833d06820b3c9028d06a267013489952059a7a0184902818b01ea01640688251051e01dc903920b019610e48ff520b81d648263308e04a40f020444b861f1c0148166ac9203835a46f2900d1b91ba5479604091df889e032a707c06123be07348f281991c1d47ee8f880b6a3ef21343af51f18ebe21343a64e0f81ba477c0e6805100f6476c03091bf0de20d0406582cf23a647bc10791f71ab2374c030869d0d2a47c42e88451072a01bc8fc82271c1d47c61448439039a01842e491f11a7a016407a91fb01aa47fe05b874d23fb1c8c3af812aa3f71a7c34a91f908a613428fcc66119c947de69e818b1ab147d63308d46a3e719846b151f1a3a201ba8f7c07500ee354a8f6c0d901aa33928efc19923bd47ae6aa818b1a71468603d817f2341478642e875aa3bf1bc41a082df23c201248ef51e983de287a8dbc059236d468e8d18732a3cf01848f2c2df0419478e41b876aa3c31bf437c807b23b609e4378833d01ba06b405151df9aee374c1108cd2a3bb06641a051db8de2075412551d98de20d2c16f833aa3af1bc4350869523ab0d0419e834b05cd474e0bc91bca3a318140fe51cf8dfa1be4378827d0502473603f81cf0495472e42e87cca39302dc3a691c78e461f441c351c590be1d2a8e1c1990de247061a7833ca37f46e470951bd8de21bbc8ddc07d02c9466e350869500c20b9c8cd51b98de206641a6833ca36f03d48dac0b70e9a46ce391875f024946c60ce918ca35f217c3ab51ad8de246ae03f8246a353109420351438102450a8d3d15b09a1469609c8cf2905f21944174201a246398a0fcc1f9003208028d1c85d0e91468602780a2a33f1bbc2248445233b391c8ad8e50a3371bc40628340a33302f41a0519780c246560e6820c907f19ac396c72d107d464e00d802f03ed218643086f4a3231bec34f868d0965463e232842ca31b1bc4377918b80fa05a28c4c3850999461e36682ed05760b92398c6b90a6a12ca394c2fd0f4a1e9c39887290f26213c3d082c70da6086416d5173a2e61e928c2c6b909ce1b8a8c1c1d703b21aa2397c72f10b117ae35e85eb0da146060a3816ea2ff21443cac8650f291cae429872b0f720d128bbc6f50ab645dc431517d83a600c23dac7310f6a0d1a8bdc7b50f3f21bc3cf5179840e414a8bbc865102145d635c849309d214dc08e84b48f2f1e5c1a3872b0f7145ce4378792a2e30b248a2c6f5228a1e5a36ac6ad0da9212642486888fe321543f847ff8ffe21bc3b7516f90de1ffa8b6c6f106120c2c15f8244a2d71dcc8b4c8550f2d459e015802d0b1945960ee8244a2c70c64389471d8c7e10b2248c48d09220df400887c310ba1c72244c85310aa204a23fc47f017e12228b0c1d1039e45628afd15922bb01fc0e782448adf0d942b7515b8102115c1b2840a861b1bc4189830ca2b31bc418651578d8a1b928aac3170e25454e3e99151906e1d828a7c06308ae171e1ce85c10b8e1aa28a6c19b0aa5452e06180c70061452631986af0b42451e37a881d228b215443341d383a2074c35444c98d92132403184570739450e22c840aa2831b1436f513f88c2032a89ec6970d46132a89dc6c30dc944e62988436a26f02ec06281b8a26b29041898b76a267017c1ea806ea263159c897c453090d44b63788bc2a257017c072806ea25303a4893c353055515be0408457080515ae34a84ca899f133c34c84c88acb15bc2b587128abf15942af8712a24b33842848ceaa247066c2b384530aa5448602f8451079a0e7288fc6f5068a218c43287b6a23b14e418d8712a23714e438951198dd60fac317850d8a1a445e37a87ff222b21bc43051138d5a1b4c2ce88511037219440d51118dea1e3c4208868a21f1a7c34886430a621c4a23ec6eb07d6144a23ac47508fa032a886c0ff02c5442e3518699041a175a884c6ad0c02136c36b51078d5a1afc36a51058c6e0a7433751038dda0adc19082faa20318d420f50ff853a18dc12d50fd840e08a2368c6ad0da143ee234846d187d) (ReplayFast.packedGroup 6 0x4ba694f8dbb1b7a499495f52e7909a1d7c96c52e5909a1c82971d24b088e372a96ed2bf25b94b0606486ef0caa467c72092c11aed4676377919ca5c31bbc70a8e1d22b6142470b52dfa49614246e252dd9b760a3c71152db881a101a169c6150c3a0b4a96cc05702494b5e05e82a8865b084c15282cf06860cb296ac751253e065c969cd6f24c235aa1fbc61f07ed0b5e16b8dc4a57f0a3495f52d18a764b361c2922ca56f476470552b38e6e1faa941c61f17854a0614682f9001a003c0a883ef047d49ce017820ca4e30e1490bc6950d3e066c2684e0f8e4e0e3216cc35b24e60e1a169c2d905a644526bbd15b1c9935b690b8e47088639426b2c749016d350696182871b7534c66988293052a3662698cdb30522388a5d3ce0f1c990b5e284854485a30b5c1689114917b187c5d347518ea203043788d33117a34d412581cf042e34c245ec75101924a043a88d330336352495981971a5e1bbc45e8d450a12346630f8c86917b22f40cb8d2f00ea032406080570dde456c2058d4306b616ec6a0803b074e0e243e7885f0e3e00440798d19025e34f245ec0c10de206ec0e0824b1a691d466b6927125061a8434a831f05d60b5414881970312032402b821b042e35dc6b38d591aaa353c1a982491aca22f43a88d52a34f0be458b4d77842e086c16a91a705f21eb46bb8353163935de6dc82491aed4a0e6b6922b043637e46eb835325054a2e30f8dbaa4e3066c9385283817a0aac6eb5271a4e248ac9418df8908f21944238688a4e30d0c6b686a10d2a0c7c1759271033602f410d82ab1bd9359e0cd8d66a4e349c416a92b706864b3429d81970df61bbc34a86f90d3e13448ad8d6107d62cdc9458434a59f15b41e48486a59b4adc8d381470346267a8d3c6f1162d35b60cb86ef0d421a5434f8d512456066c1758d991b5235b48d392cb8dde1bc495b832117554b263778bec9adb066c6d4922b1b321a540cb8d510dde1bc434f8d6d1b120be45d591a78a12469c6d04d6d833636a40cb8d510192030437786f1049600bc0e7840b1ada36842848bed1b2e0d4c1108d8ea58f03d409246498c922d326c3cdcb0492361a945c1970436085c9458d54a58b1bbc34a869f00ee01e48d38dbea5870a341418dd6a583032422184471c82398c932c5cd0cb1347601a803719fe499468e52bf852a372a95ec5af041d4aee1a182aaa57303242e28658a33f11348cf52b78dde2d3a95ac8370f5d4ace3778445089235148ad8d42a563375c16a8d389acb03340678cfb06a635928e6d1f70ed147169388b749aeb004405b91c50e3d1e2e406878a8f5b1bc46ba91cd1b691d460e083310f5a1ec4426880d0ef61d4410480b70b5e113432c919ea55f4abc6b54249839e0922957c2f91b951f1e42687c6a55b073c13e52ab8f661f52954c07b0de2099c12352a7a43e02da952c1cf03ed4a8e3a580b6a54336d417c8dd6a53f01fc8ed529da5120d22124c6f100fe098c12451e7839a479a94dc7370e814a6607a8122a52f0be411c527d833a0cf291cc077047135be5828d1b032e463401591d30de22f0c94b807d02ca1a8434a8d6f15064a5491c927d05c948e637e86a10d2a1b9c37c9239063e0bac8ed912904f935be0cb918d002e00ac8e986a10d2a093493581f71ade35d48e180e905ca0bb415252979a3601f40f08197231a474c0159295160a07a454152958dfa1be4378824b04fd4a4e13c827f01be0aaa3d3c8650f4d4a4641b87889abb02f41554d1b9aba346c0978d58a51f1ecc3a347458f1620343a2528b9a9e493606f8d6584de0a926aec165059e040c6ac82ed027204f46978cc11aca016401b928b1ab60644926875b10ba1ccc6ae8d55251b03a41554d5d81aa01a41de8d5ca5170b7c8e19286a44701ec06f826f24454a2642987b8a50f354410d8d54a4e70e9c6ae4cab8da6258637a885110ca218a3bfc7990e5321043bf416596ca32ac394896102ca346c0cb918d1a3200ac16a820d1a390596394896524e249cc37786f102ca1ca4655927124e6356437d868d0d3e06b4504813d160a12d4942c10d18dd4a0e34a869f027a132a916c6950d3e13428d1c0b7234601a2655c6ef0de232ac03e80f702ee059a655c72924e249cc0968cc11a5e040c4b08d5905e62d94655912d0e520adc16c82d5160a32a46a882c9232a1e746a787c1044a48b2940c6551a991cbe39787f4891312242ac4729a25a1ca45b2527d8332470c8d891d30056005c8e781f68e471c8c6c7480190ca200293dc3cb09051ca615b86e724f632a435686bf0e522c1293dd27b180e1bc41798df924d2356293dc6e724fa0adc93d527f8d7e1b4c16d821d068949f63738a95056249ee3d282fc8f6b0a841a247a58f6a1e920b2c197035a0592429c85510a549e63a880b68fdf21943f752778d660ac41645271868649c489652738de249ca93ad12323e549ce5ba927196ca0c84603526f85620b1a936ce17088e388a935c07d0de2091a934c19d0681499e0cb91d2a4cb01f437786f124c9347e03e86ef0de200d401b8d091a3e499607b817b02cd468606e91a0a4c7115432a47578eae217c39a52619aa6187c6b05125a24a330292fc6510d2a1a7c2e6925d89a2496e2308654a4b31154065525785060a146c45255a49e0d02929c2211ad9494606d921ca4731acc91c524f8192)) (q (ReplayFast.packedGroup 6 0x1d34426875f26764a7c9a1d2c71a694d0694f805706c24d046e1c2d300ae1bbc2a9838707620eb46e1534188a6370499ec3ad070d4cee9998295031a4bec0a2933b05a2063414a807500ae02dc3a6884d0ebe4cf499fc057258e34ca958c057256204a469c533d80fe0b4c37e86f90de2091c1258021039e0a0499e845d259d4cf610d8ddea6770a540c6932b2673368410d8de0a65701d41f4932b1b1d369e6d385611b494cae03f86f10496073c92943e986c2015c05b874d109a1f44995414580fe01d402b80b705a20b4c37882492552091c125824d004206ec0a2933707d238ea99bc45d19fb03a406543e98e96217c38f874910ba1cf403a80571af6342c01c83e8828b01d402b80b70e96217c38f874910ba1cf467e8039042e368467f8361028933f63a5885f0e3e1d2442e873d00ea015c6be8cfd06c200d40a2c14501194bee14a8075031a4bec6c4533385a2496c3778e51266610ec99ad1231cb54cce6e5807f23b636cc18f8d31265f063403a92b71a994ca66e5807f23b636cc10b8d86a627498c724530f850e0a446c752fba56e34d26e1cdc10ac2370a95bc0f51b030b5491f42d1a61e0b449948d8111e63874719d313256d23ce7198075031a0be44794e33819e035c97d48f39cc60a3c377915b1c82112c0408057016e1d2442e873d11e637b43308e552352113c96d8d1091e71bbc8ad8e331cc63904225828f00ae02dc3a6884d0fa24cbc030874f106e1ebc169930b1caa23cc98b85af04260b3c19948f381021bbc1ad840b017e23ca997ce631c82112c02b8da90b760e326c0c2d1265236046e24e338dde456c72083a71c6536060408d80a6534c3c1688e631c9a4ca406a80cf1bda34448e18e1d25524cba998c5db0b762ef2994d30f05a239349948e1d26624ade6d492b71a0d4cc61689313a65a0b4c378931306794ca698782d11cc64ca494f932fa5063712994d30f05a2398c2238075031a015c14a80b70e96217c3c28da92652371430f82f9038208fa994c2d11b524c3c731844700ea063402b8295016e4ca4996c21b1bd94cae2dd838ea65301fc3a5885f0e3e1d2442e873d05a201d402b86f12552091c1258d11049a06ec01a83e98a0e02341f48145828a004296dc25125b54c9e3239308a5b74b6c28347238e46365a992ce15067a0d2c6ff532385a61bc495dcd9925760cf2990c2cf06814c2e04086ef26154c7e06f8436a617113c0769305a60a102a168c6ef05a2456c91652bb8696365a711d1bf1c454a666d9821b1bed23ce94f92bf25760cba283c03501210b5e3238a0485a30b4498785091ca2467c0c7807505a6015c37885071b7e0a3c16b88f31c2e0d0416791b3016e1d34426875f253146ce06a930a91e736fc37882f911ee23cc07580ca85af1424168845105ae38ea3a8c0bf0555141e28491b285a3142472480d7261e3944283919f031e01d416980570de21d448d98dbf051e02dc3a5874d0e9e217c42688370f0a1d7c3d782d100c24c7c70b8341059e4a6298fce491ca21bc417c88f7019603a498dc6611bc10b4616986f11b420b4470b931d06790b466d081c1051e32c40c780750dce0be411c823f066618c430e82d0a3671bc48d947518a12392406b930f1ca2467c0c7807505a6015c37880bf08c60e143a88dbf051e02dc3a788370f5e4c6c9708341067a4c746d082df1c014c7610d8e010696378298dc5091ca20a3c724818f05f20cbc1a18661055637823a8c0c30a121bc43a853198e6e1e1a98ac43b00ae0d8498a531780ae4c561d68388a6270d2c7055299a5324bba988c5af0ca1360637891db049636a40e782171b01341606a80cf1a094c3e32a930d8d2a1a7c22f84d0a617470c6f053018de201fc12580210dfa1be4378807f048e092c06581cf26014c2602b83ad07194c1e0068386a57b015c0dd800f03820e2495e8da0a60b008c065530388b61952980c0e105014b56378807f049600bc377845b08154b3e06e80caa4e31bc46df91b380fe1d468ed824b1b42073c2b5c2171af90b4e064819705a6033c06b856b19f6358c8d4865525a915ae2b586ef0de22eac0cd86950d3e132c0cc80c905a6035c938875105f238649678e148ea31d44169929f0336371469a80f50ad602cc0c480570a8a46cc404456b83361a5434f84cb24e2032416980cf01ae48cc2b58e49259e38ea2b5d27103361a7c2848e410ad60b4c06b819b1caa0324967c0bd259d4bf62b68486a5f734448d48e54a583345c8d48e5a85af4b4472642d38ea2065c06486ef24e20b4c6af915b24ca4b52169d271032e1d4494f91ef0312032402b82d30332066c97492c1016e1d2c3a7885f106e1d9c3c287d910164bf493286ef25fa456c16b92fb25ee03d40a882f925ff346470b52fb9a9a4bec71142d785ae492a97ecd431b7a385497dc0f525f30be40a852f79a7e351497ad28107ed4bce8ec8db8a5e31bbc378927385f22eaa3a9c753016d0b4e93881970ea24a7c8f781890192031406080570dde06640cd92e125d24b7c96080b70e9e20dc3d7924f24e6456c97692ef05f21b9c9418e4d1962141c89682d306654a0e17c86f125054bbe6a485091a894bb67318509233949ce94f92df05f21bbc72085091c760ccc20582cf24e54bae6a684471a894b8e94f8dbd24ca4b8a974d2e9051a0a3c70a92651c45) (q (ReplayFast.packedGroup 6 0x1954711843d00ea1bc41b083870f9a1f4442e884d0fce1d34238841107d64c9405b814911de4cae0749348a64b4a7c1478d0112ca4c8e06f93488393071c16881c926431bbc89191c31c31369e22583850dde0b4c2a980571b4e0d6c1b0931b245214341c6531b8dde466e040840aa25b466c0654da788961bbc169855300ae0e1c1c783b10b76369a0e4c1c7028a195471181c90b76470c6cc41c980ae051416886ef05a6154c2aa81c7070a195471183ad225a100422586950d3a176c03a81c92435100622583850dde1d243a6885d109a1f9c3e88471070e0e34206835b080248a2896c3ad038e051432a8e2308961bbc16882d30aa6155403a805706c20e1c3e687d110ba21343f3874d08e20fac89681c9829202dc1499322828b071c168845d08c2388c0a28b8303924bce3308dde83930b4c37881c705a211749928145838e0b442308453028a38640e48de71a0e4b0610d8da483930b4c37881c705a2114c0a28e19067a0d2c7024145838e0b442308e230392051495dcd0723b319846eb414585a211840e481c71c4605141478459087201d402b86f12672187c6e180b702922f0a8e3c21b1b41370e3a6884d0fa208261d68057041107260e382d108b207246e18e1723b238026e1cdc30392071c16884611c46051414783ad087202fc063807500ae0d8430f92bb041e06ec11f91c70f0d4aee2d793150f9e0aa442f824d0f0a08f26e1c2d108b2071c6e19233a386385a6e1c43900ea071c16884611c460514147805702922ef605b874d109a1f441d6820986c20e1a0e4c1c705a2051422c82d30de207241048e17067a0d2c700420985a2118434a845d0d3a176c0e38e2305a61bc430f8bbd0b764aea0e4c1c705a211847118145051e116421c807505a6015c3788149016e1d3442687d10ef64c8c0e085bb262a08249908e16828b0b4423081c7028a072494f8d071b750726168846108a605140e38e2308b2117421c869d0d2a176c0e48dc30292484e90d85bb0cc2363a6e1c3e726564c6a1f3c2890526363a0e4d2131b6905160e38145253e4bcc6dd4145838e0b442308e2308b21174229869d0d2a176c0a281c907ce370c95491c31b75370e0e391c31a110f9e37d86f90106104421986f1172105160e3843900ea0b4c3788149028e370c1f38145255236ec19e834b1b7105160e382d108c2388c22c84391a02051467f4dc3838e0b442308e2308b210e46df8da1028b0a4c0a243e7806a0d84208808f0e8221343e89332838f0b4416986ef038e033406a80cf01ae4d1499882f9268e01ec1f38b83269248cc8918dc29c630b5430f8b129b872e0c18f86a10d2a1bc47248d471b4a0bac16a86551626187c72d4b8388a6117471f43e785a2071c06780d7268e01ec06a934526620be406682d300ca1bbc34e86950de20e146e18553269219541f392c10bb646a46d285630b7638c41ed8b82a69301840654dc385a211646e153478dde448c68743e78dde19548918e491cb6187c1f353458dde448c6f353318dde448c989cd0f2552370295bcdcb2552345a6e1c1c701ae033c06a82d108a64cec7248de71a1e4aa49418dc087cf0e1434e86950de24cc46d241c7838e0f9c6e192b6a58f110495ec65523394ade16884590caa1bbc8ad83e5233a1104725d1231c7d370e1f382d1038e112c21e8dc308b21952718c3b1074e38c26e1c6ef266a0b421f3c6ef05a20b4c0e384590aa61554040840b06b6101c206915b1b860a340c6807500ae02dc3a4874d10ba213439e87e70fa20f9c713803b11da377c716923304a20242716c3b908e123b604086ef0816008c20386f92616032c06f913887cf015c999838707620e9c71885611c59071e6e182f905a21bbc0e384391c960f9c71d88ed24ca3944220934491db351418f86a10d2a1bc46d082eb08f70b5458b43e785a2370c0e386ef05a610e42a982f90de2111c21d83e707da2e3447688ef0caa396c23d80ca9c970e14221843d262635b20e3cdc3051a063403a8057016e1d34426875f038e4a0c9638d44838f071c6e1828d00ea063402b80b70e9a21343af82d106c61954658c057258e3532373c18d00ea4ada1b1c45d08c2391a0e3cdc3051a01d40c68057016e1d3442687d10e96217c17c82d10a760b4c37786e7268e4a0c65881c70aa614341b183868a1b0ec41d68e4b0ac239221b1c78500ea003c1b1823f0c2a14320e3cdc3051a01d40c68057016e1d2c42f8785268e4a0c0e380610e9a21343e882f905a2114c72483ad257a08e4126931b195f02fc15441c7a68e19141c28dc3051a01d40c68057016e1d2c42f87d90f0a1d9c17c869d0d2a176c0e381c9a452486a0e3c6450d2a0e1434e85db05f20a340c680750dce1bc428592810c3e0fcc11f8bbd047a18f40e081c9038e16e46579114a68f0b449a3925b1ca14d1e6e1828d00ea063402b80b70e9a21343e8874b10be1e143b382d125024ccc99ec2d300ae1bbc99d8553070e0e3c1d885af0cb2396c2b08e5ea677114c2308e5aa667015c99e4dc3831a0b4403a86ef0de24ccc0408459081600bc6e1824b07ca492c22593031b95370e37784590102102c01786f104961bbc22c808108160d6c1f280572496370c3e8884d0e9a02dc98192bea6670b443779333267611042239345a246392299dd333052a063403a8057016e) (ReplayFast.packedGroup 6 0x4a2c17c8151001a002c98b82390b5e0934196528ba53e371422c92818e9a21343e8929f268236fa920c07500ae480605b874f106e202c900464983924a7c0a286ef0de2118422f89350c92475670a92731b7924d60c6818f1c39192603a8057126a02dc32491d5051a37e28eac1c9253e19246dc49358c92116c1d681c71bf1192605f912683930b4c35086950de247540e442098dde49c20e4c1c904123864076814505a61bbc32486551c4624d470a806322b6392e70b80cb17071bbc03f928b126524d6711928f1b3119260e482091c3236640a286ef0d3a1a5422884551c2a176c9388e22841307240a286ef0d421a541048439126a19545c18d7722b60bac9758e4b24820b543244e4b8dde4cd26bbc6ef1c952e0e1698385089635b49858e5a926b1bbc200919f1cc6112c2238d772435100621c8654841306340e4807500ae082420086551a6202dc3a6884d0ebe4cfc10481c90802195469886ef0dce448c6a34401828a1bbc34e869508a61174230933b17064a046d242098392051416986ef041210046d280ed126a4aee49c80ca8803063403a80570392082432a8d31016e1d3c41b880b028a1bbc378840124e6018c16992bb1caa37140768e0ea5770634900c1450a8910060a286ef0d3a1a542ed8401243508260e481450dde1bc41048d31240235ec2288da517560be46e08249042e35fa900c18d00ea015c05b874f106e202c0a2869d0d2a0e142ed9201028a1bbc200c40124e316ec6414401828a1bbc3789273265108260c681c900ea015c22d845508be39246d28e3f06c20a4405b874d109a1f44988838e839332c41048d99039201d402b92710caa34c4200528f8dde1a7434a8385250316ec2ed8c82a4e3051403a845d08c2116470a8e231c2e16ec1b093152426389e3e78dc390be1f62104c209196310e421e844108764af2104c18d028a01d416980570dde082432a8d31016e1d2c3a6885f109a1d9c3c287d90ebe370c658933f00c6456c37392f725f603a4707c07f0195370e32a8075031a015c05b874d109a1f442b58d9f0dce350a3eac081080d15ae02b83ad0fa908260c681c900ea015c22e846108b234c405b874d109a1f442b58d9f041236822b5c075031a015c05b874b10be1f643a4885d0e7a116422e80c3028a1bc42b583ad06c638ec70783f507e2187c0028e268ad701d40c68057016e1d2c42f87d90f0a1d9c230845d08b205142b58e3b1c1e370c1f8456b80ea063402b80b70e9a21343e8874b10be1d9c0a2856b05f24c1c0a8456b80ea063402b80b70e9a21343e8932925f616ec12493150ad5475e377843f08762e9a0e4d1d70392051416986ef0caa486c0319225927233f290dc6ef0d3a1a5472385db244a320a8ebc1c9028a01d402b86ef018610e48eb8e1d1c2a063c8ad845f1c2e34c471180b70e921d2c42e885f0e7a1f649098005243634646dd521b8de24aa41238d09049a1044048521387ee0fc46dd8411255234228ebc1c900ae05148eb843900ea063469880b70e9e20dc4059213031a10e437385451a91484e0c68439240315146d44d7b828a1bbc3788d9f17560be46bd51d7831a10e406180750de2116c22f8e3b1b3e0a4405b87490e96217442f873d0ece1e143ec8e0f07e200149408e279b7a4aa41238d0b049a0242707c40f1c4d370e0c68075250235ee6de8217049235ea0e4c07500ae10f41d681c90caa34c47078e1d031e370a707c1c90caa34c41d6843d00ea015c0c68dc3816e1d3442687d10fa9369e6c492a919fd1f561c28387071a0d6c1b0931b245239420e4c3ad087a01d402b81c91c3a36640c787d51c4634c42dd8e0e8fab10f40a2807500ae116c70b83610faa4c4498a47d58f9e1f4442f884d0fb21d341f880b708220a2c168cd09255236ea0e4c43d00ea015c0c681c91a6202dc3a6884d0fa21d2442e8733075a10f402b92128393116c0c680c3075a10f403a80570de2071c05b828d052249c46c483612552091c1c38cff049a1f54208928f0a0d071e02b874b0e9a217c42687670fa20e1c0c6814500ea00341b0815105f249c20a2c2d1038e051406a80d70fce470c9a2414585a2370c8eb814524b6341a0a2d1d71b864a7c0e48145038e1bbc70a8dd722b649946a0926d1b4d475e90082d1038e4c826e1d2010dde0b446e191231b4a086c6f34dc39b860b4c8eb4dc39b8619140e481c70dde385490d915b24d9370e0e38dc31c4548ce32a8e22a40305140e392010caa388c22092331a0e375c1448da6a467470c0e381450392480432a8e2308824ba46d3520185a6071c6e18e230882486c8eb83e70cc201d40a191eb1a7203d4900923ea43734c46d3c1c700ea015c200cd3f01ea062c8da41c985a205140e381c90802369c32a8d070fcd484e0348005070d369e20081c9028a071c168807500ae1bbc6e18e230896369c1f387d1109a1d3405b814922461a541c2869d0bb636942dd921a8fcf1bbc3f34dc3828a19523f3d1231c3110060e48145038e100432a92bb1c4510061d6843d03921bbc16882d3028a154c2aa81c700ea015c32a8e2307ce1f9c0a480b71b8610023f3c695070a1a742ed921283930b440e381c926411f3694f86ef0aa61a5434f8dc10ac213320e4c2d30dde0b440a2855311da071c91981c700ae051416886ef05a6154c2aa81c9075a)))) (q (q (ReplayFast.packedGroup 6 0x15c39181c90ef64a7c6a080b70e96217c3ec874910ba1cf40a286ef177a386471186491c2e02048d4844f25b634225deca6b174b05149784a6b838e22f403a80570e4607243bd929f1a8202dc3a6884d0ebe39020a7c1c7117a01d402b872303921dec94f8d41016e1d2c42f87850ece29ac0a78e1908aa19642e282271c41053e0e3814500ea1bbc37882f911ca05440a7800b01e605ac11c824d04a2093c9318d251a1e35fc32a8053017e028a535d29f1b82115432c85c5044e3722476d2431b651dee0e388bd00ea015c3bd8d31016e1d34426875f267e086c39148bd831a1f9c49a477ba4c61c8c0e392c08e47071c0e4814505a61bbc6f387230ef637dc3d68ddf0a8a11449808d191b691eb66838d8f1bee1bf4377869d0d2a1be437883850b76176c6408ba5042e1eb4117861f0466378453591a904f91dee391831f038e07246f3864508aa48ca391c1c9028a01d402b8dd7031a1c8c6fb8295016e1d2c3a6885f109a1d9c3c287d90ebe1dec2a288bd253e4bd46da48bd9bae06349588d8e8ef707243918145233a4a7c3bd4723838e07249318de6838f32c40e3456b85f20b5458645458dde46b20e3c5450ad646fc33081c687cf086c39141c7838e07242a2856b1a0e46fc97983e700ea050c02b8d8f117a47ac05b48bd8e96217c3ec88bd0dde456c6f0814500ea0fdc1af8dda8ad715ac33085451bfe4a7c96e807500ae15ac5de818d016e1d2c42f87850ece050c4764dff8a8a15ac5de856b0cc21514698932f1b6523b66e592af11d915ae0e48545028a01d402b8dd71bee1dec0c6829500fe476c05b8d8f0e9a21343af92b08a8b071c16986f10ad60d042a2865505be37fa2b5c1c7028a1bbc378856b253e195422f91d48ad7071c2a2c5450caa117c10d8d9e8a8b07246ef828588be19520e3c1c9028a1bbc34e8695070a15140e38d07237e176c33092711b1d071e0e48545028a071c94f877b23ae15140e3929f028a072414241c7839215140e3807500ae34c42b580b7031a4764711456b8e9a21343e8856aa33b0e1434a869d0bb61bbc6c792711bed151632a81c7839205140e3929f0a8a341c3bd919d23af06345de519d828a07240e3929f0a8a341c142c77b25ba01d402b80b70e96217c3b38785050a23b417c8bbd8cc2388a476c14500ea0544005829b04711dee37786f125422eaa142cdb50cc2372a0e3c38503920514377869d0d2a071c2ed8285031a063c71186611b1e37b447685bb08b2320430f9338850b07240e383e700ea0b4c02b86f1016e0a143a6884d0ef62ef41a091bf059e49243914bbd850a07240a2850d04364bc46cc450da5e2375a1f3cd3107ce46fa142c1c9038e23b43309298838f072423081c7031e4cb46d441c783920a1411781c724ae0a2c6c741c785a61bc40e3833d08b6143498e8da08a1b01d402b8bbc850b1bc406181c900ea143412581cf233a475c1429252a3af0724476519d88b6015c05b874d109a1f4447686510b5e086c98a8da091db363c45ec2170f5914366da821b1b11071e22d81c9038e3664196c21b1bad071e1d681c900ea015c98781c7016d07260a282d30dde0724030929f065a10e4286919d25c619548cf88bd1c46111c90988ec917b467c0a282d30dde1bc445e82f91aee239499b519d8a1a10e41c28443089223b498586551ad923b63778e551c9223b42a9450d88721bbc21e84410876475c8ce855324ca23b471d432d865a14340c691c3264224d2286d1c30a1a0cb40e4929f00c2051416992010caa392c97892249c97386471180ed2616392a912c6ef1b82484e07692baa40323cc9788e339c32114470a47cd8f9a396c2288e4691e737042288dbc8f9b115422f8e3e8a1b0cb40e4807505a61bc41c2850d06820b3c4798655237e480407a92d11c661f34147923e91e714340e4832d253e051403a80570a8a46fc9688e3308a611646e08e49051e23ca900c1c905a60cb494f814500ea015c6a38d3526160a3c6a288f3816e19246e1874a8a1b0cb40e4929f028a01d416980570dde489432a92dd016e1d2c3a6885f109a1f643e892bd2402484c479855311da4a0428683610c924cf2900c07500ae072494f92250caa4b749005225865a072494f807500ae489492092dd016e4a2c70c84531c394a2e3a5885f0fb20cb492081c9253e051403a928b11e6114c22c933b0c923922920c46108aa3952912c32d03924a7c0a2922525ba490295ecdbb1c32388c98586491c2d489637786f108aa38649398dc09c83015c9a148bd8dde1bc47208dc51cc6456c17c88bd1c99484e3a6884d0fa21d2c42f87d90ece072494f814500ea0b4c02b86ef11e6154c47683872502003497c48f3828a01d47318dc511e61924726432d865a0724030814505a61bbc912491188222442196d1c3065937fe22f8dfe8c930d841fb45458d3e1a541c2846109a10cb61968545031a24d422e8e148a8b0cb40e4929f0c92051437785451b763854711915b25fd15160e4929f0c924b7403a8057016e1d3c41b880b065a051437786f10a8a49cc6e2845d1b790cb619687af831a062c69f432d83924a7c32492dd028a01d402b80b724821d2c42f87d9065a387471184591c2e0d84909432d83924a7c32492dd00ea015c05b874f106e1ebc3a6884d0fa21d2c42f87850ece490405f8061028a) (ReplayFast.packedGroup 6 0xb4c0b480ef00561a5439183850d3e0fdc3e692cc87ef1bc412583f687d30e146b681450dde35ac6aa8d611aa20fa493a820887d301e40a28d5501aa0fa245ec2d30dde1a5434f82090f9b154c2b184cc8e470b4c8e98d048c934b0c6a08db4880f0d848e44039828a35bc16980570dde1bc40e480391ab634fc711807d02d2347c016840700ee0a3c30f8e1722b6102c70a8439089e11643248e191c3a0eb40c991a2880f0f9c01cc1c905a61bec37786f9007222f494f87230f9a118c2328081080e4c7c9a448bd8072051416986ef0de233f445e808122b6102c6af802d02d122f60e4803905a61c8c471475b9a9a34b47238191006e12fc45e8e5f0eb621743aa8113094e38e2687c6ef0de201f4169816901de05146b7805700f2111c30f8d891a6a0b540918761106e1d3c05b80cf23a634025c1c2090dde1bc403e82d302d203bc02b8dcb1cc622f403b919f0ec220dc3a78b83016d238e0a28d5111c6118a67ec0390dde0b4c9668553070a1a5434f8ba789de13325c1c0cf174d1c8e37786f10e45118e0a292d2807300e423180c703924a7c3e686ef0de2030c169816900561a8434a88f3841a44a417247cd828a35bc1698d631ad64c2c9304463828a00e41b18209018607246b782d30dde1bc469892cd0f9a10040b4802b01de092c479861f08c6456c9858e3e88c70fdc32484511c7510066b184511abd0d8e06181451ade0b4c37786f108a64cec22c8d631c9205a430f802b049637020a7c6950d3a0e142ed8ba5170500e621c80c70186072416980570dde1bc406b814f06c60824200929f257e00e40b4802b01de03dc107846307ca456c9258d4300ee02dc658c20d0e9a0b3c8fe4463a53e4afc0a2820901ae119421c8d6f00ae118c2e48cb100ee02dc3a4885d0e6633f430f865d1c9d33f606b80571a5a399c01b83c500d132c66e5865d1b9110060a78363041207246988cb086c7031c06181451ade0b4c1b1933708b2100430f8e3a9963035c21c80c305a6015c37786f1007205a401580ef04960fdc1f2915b2496367c6a1807705aa47fa1fbc439028a35bc02b83f700ee02dc3a6884d0ebe22f430f8da11836351245ec0571a9a306c6d943f78872030c02b83f71b1234d403c82d5016e47c4923403981ae10e406181451ade015c37786f11abe35ac8ad92611ac20924954824700f2353c67d824d016e00e4208921f0121053e06380c3039205146b782d30dde1bc445e8169005603dc12592bf11da083c2d792cd08b232041d680d70872030c02b814f07ee348403b8037234523b637880c30dde0b4c0b4802b049603bc0a28d6f0d421a5417592cd08b223b4640c1911a9a35145dec61f1a6923b695f80d7087205146b78057177a2e9403b80b70e9a21343af88ed00ae16ec6a68c1b85aa048a5dec3850d2a1a742ed80d70872053c6d08a6b1a892e9e8e98d16974b372c2dd8d889707362469a8a6b85aa2d8a45ec0d7087205146b780571ad60a5445e929f23de498422c8209016e1d3442687d1264d22f60a28d6b1ade3544535926108b222f2535c14511c7092410b8d4e917b05146b58d510b760e1434a869d0bb60a5406b843900ae08244ad80b70e9a21343e893088393072432a48438df61bbc37c807d00f6020467d8433122235823d6c2911b111c8e03e8169003e33f2324c14505a6033c06b8d0f23a6358a286d1cb0e650f9e0a282d30dde1bc46ad8dbb00fa0f9a200c14505a61bbc3788d5f07ce36f21fbc14505a61bbc3788d611b7e0f9e9028168841306440ca8d48829f015c03c87272629051616986ef028a053c06680d501ae08241f38d051bce01ec8d491b3080246fc68387ad1b1e377c22893011b6a187c033821f07ee306a200c455237244b21f3d1c30413053c06a81450412143403a8145029e02cc10483e70e46388c06b82d3108601847258e3301aa033c200930b1c2e19243ed884d0fa20d8402b8067070d210e1048145029e035406780d707ce10043918d091c4636648d48e170c3e210c10483e71c4605140a780d5019e035c2008d092352385c30f86ef00ce087c60d83cb1c41210e6cc8e230dde1a7434a85db1c2a16ec64047d990861dee3e087bf06911c8e5d28209828a053c06a80cf01ae0f9c20082091a0a36d403d91db1b1e46746ef814f01aa05143778067043e0fdc60e420985a605140a780d5019e035c200933105a20824030929f244a11449164209829e033c6d383e7256e0b4c0a280cd0dde0824947921b00c64aea104c145029e035406780d707ce100434e869508a2176c1048d7a88031bbc3788de71c3249cc98943e7a4c60f9a1fbc3cb1be50f9e0a780d7019e0354066814505a61bbc3788de71c32343c98982f900f6238c06581c988c24c320e3d2cb2591053e0a786ef0392467c0e382010896111c89186ef174d08063778200838f053c8cf81c70dde396c72a844b088e35dc8ad8e48839310040a7c1c90e46053c1fb8d0707cd0fde0a781c705a61bc41a0872307ee0a0c93182cf00ea351c07a818b247d0fde39181c724c6370403f91db2581053e39181c70392051403a80570dde22f43bd929f1a8202dc3a5885f0ece1e143ec814f14d62ef49788e191c4638548ad8e171706187c1fb83f5001a003c206814d047605ac12682511a1203840544bbd94d6053c0e388bd00ea)) (q (ReplayFast.packedGroup 6 0xb4c3ad85d307d904ae16c82f902560fba16ccd891a6a0b5416c43ef8dde1bc45898b0d0c3e4bb2168d24f0109072690b808580721bec37c86f1010a01fc954824b003200840e482d11ac233046a88d6b19f6039406583ef070a15ac3ad8749080210cc6b484110b6a312a1f7c2d1039235ac6a88d5b0d421a7434a85db1abe16ec1758a6b1a5d0b460e486f1010a01fc125802100720fbc66a8e2301ca032c16883850eb638cc32e8e2085a3021411783ef05a209246bc803f1b32016c0e4926d1c46385c03a86f100fe092c0dd8e1506c216ec69f80f500221c7c42f87cf24150fbe03a81c90de2021403f824b0042091c12692a9049206341f7856b08c619221f6c6f90df610cc1f686e70a8a0b546d2865d1b5d15162a2875f8c8e2d92373cdb305aa1b9a3adc0e5004200643a6c3d100dd1d26072839500dd1b9e3778e5b256e4bb42088b2a8c9300e41698ce08ad703b423dc4510195118e042807f0de2092c01083ef00320394065839300dd0b4e01c8cf3088e332402d82d287df072469886f1010a01fc125802125521a8434a8d6d05d648b423d83ef1b4235147248d0d01a61b9a1f7c6f90df64aa4219807f04921bc4123824d0496008403a818d08c61a5434e85db241a06ec11783ef0ad61924391c1391b2d192637c86fb08660b546a38cf91a8610442dd8c4a8ad74aa411785450c92369c2b58da48a8b1bbc2a28b4a8c9316ec71f8d0b0ad7104459b454596c20fac59843ef80ea353472d92b71b0e391c07a83ee88c735b4906803919c20b4c231847b81da114c06544638d2a1a742ed80390dde33246798cdf224a49c2205c0d3247d0fbe1b0803f0822034c048801125ca1d021f6c6f90df610cc37792ef1a8e33e41f4c41118750b4e01c8cc919ca330c65a8291007e10440698269a54e0242042c08504d21ebc969426984d2356c92d820884d3496c49a4085a3de00e413492d305a602141b1ccd5027237e2042c6a10d2a0bac37882f9010a368423d8d44810b1a8434a82eb04020be41b180e5010a0fa416a92831a9904ae978850925de0b546d4408585f21bbc37888b911762c3458983ed07ee187c1f780f51b660704373812b0ec21d7c41b884d0e4a1e243b480110472052c0198085049a05ac0518d1687d34a0c6d9436380721bc46648cbd1c6233ca169c26925a61a8434a82eb04021bbc6dd8dbf1b1234d46e582d5088e0b4c1c282d90dce448c377845d0aa600e466586fb0df237040698d01085a012403d80e5035e029216cc6ef25be2d3a169c69d0d2a36f42ed8ba516c509a6350869505d600e437d86f924c60b6468d8d5b1ac233046a88d2f1ac6017c07282d504d2117c065807b05a6210a16cd2630df61be416c826900c60e1422f86590b860d8c99b807b097e0e5c21983e91c2e1f9c7108d091c3610441e0890487d31bc41f3c2f911ed0d8e93186a10d2a0bac37d86ef0df20cb407280cb00f610cc1b18e1725c238644888d0886c71bbc37882f91176239447788df25de0fac16a8da0865b1a8434a82eb00721bbc3788cc9197a3354892856a85b3498c350869505d600e437d86ef0df2332c6dd8dbf1b1234d402f80e505aa09a422f80cb00f6233c46482d388660fac46142698d2a1a7c92e420184020a341458d9884031eb46dd41459c0204962848e0a807300e40a2812504024c0c68341458072049416986f1067a4a7c90181448403470c01c41458392118a092d22b0073051416980570dde1bc401c82011ab6375c69f807d02d21c8c015802d01de09a470b840b0872116c227845907ce092c96e8e231c3a01dc0c98125016d09a60a282011a7e356c37786f100fa0b4c0b480ef003e00ac01c87231ade01e41348d99253e36ec324861f1c460cb416c819324b6387216cc05705b202da196c4390886499470a42d980ae32c2134c039065a080601c86ef0402456c1b1929f0c924c0c1f486ef22b602040a282d30d2a1bc434f82d904d2357a16cc6ef22b6020416986950de21a7c13482d8824b015c3a6884d0ebe19840928d4685b3051402b8d5523de35ac06a844b016e1d3442687d10a8a0b6498d4545828a35ac6aa844f23e50fa6104845911790d8e01c82010dde456c04082d30d2a1bc434f83e904d305a4016840b08b21342100c1451ade0724100929f19020724100929f08c61bbc378807d05a605a407780390e464afc1b180570a8a35146df807704d202dc21c92c7233e39248918e4c8a8b0724100929f08c61bbc378807d05a605a407780390e464afc02b80790a8a02dc222844708764cd47314545828a35bc94f87cc84d34b9c3a64201839200e437782010322082469c8d4d224647d2100c03906c608048e3854484030724698803906c60fa43ad8269088a111c21d82011cb509a6935824d00f21bbc378807d05a605a407791bd02d61c8c02b80b70e921d3442e884d0e7a1d7c471821b1a3a023467f826924a5238e02b8d391836363a3adc6ef0de201f4169816901ee03bc8de816b1a1e1d6c5c143e9828a4a1a1b1c1c9007205146b78363253e118c3918c81257e118c37786f100fa0b4c0b480ef070a35b40a28d6f00ae0fa403c80b70f9b1d34426875f25b20fde5de8d4c87d3015c6df8d4500ee46d21b1c385039200e469883e907ee082445e88ed06c50fde01c81c91a620fa437786f100fa) (q (ReplayFast.packedGroup 6 0x12d635c84b48a3f1bbc28f45218dde1482291c6ef0a451476377851c873b018c1ce40a580f60292051c07b014502a603d80a88b4b1adc2d245ad8d6e16b22d4c6b70b5116ae35b85aa89771ae425d44b78d7212da259c6b9096512e635c84b880df017c03746e18d6a1b82372c6b50dc91b8e35a86e2861f1bc4187430b8de20c2a183c6f1060d1d3e03e910c82c701f40b1416180fa05820b3c07d02cd149637785248e970f9407740398072481a3a4c04d22551cfe07391328dcf00e4679468d807233aa2b2c03919d1151601c8ce488c700e4670440b8072337a1fbc03919b10fbe01c8cce86c700e4665433180723322196c03919810b4e01c8cd485a300e467742398c7e1c4a104c71b0e2508063cc81c990821e3a0e3c42b0ac90596278914082a301d40a88165047d05a62a984990a450596948876a829f03ac2414145901a1ec2077d1c3010902de3d987de810b053c7008085029e37e2042c085029e065c350869505ca02dc37786f100fa05a400f81c8816f02140a186a10d2a053c17281650dee03bc37e8359016e1bbc0cb91d30df61be434f8145038e10cc89182d0839300ac106414f81de021401c813919c2335405bc079032e46f40bb816b23a600e43778ccf197a48f465a8cb9050e01640c8803d029e023439f885f0e960b4c05b8ce5088a448c675414f80720934128926b199503be0778061010a01f437786a10d2a1bc40cb8169005623ca095c343066103be042807d0dde1bc40cb8169005603bc378824a81df0214350869505d600e410083630dde1bc403e819702d203bc00b801f005646f407491d30286059437d868d0d3a1a5437c832d07da01bc0d68145039204ac1ea83cd0b4a10d42e9814f03fa08e494a8d7d1ca234349148253145504ae09586fb0df210cc11c8dbf1ca235147248d0d00ee0644091844101a647ea0e4c6ef0de201f40b480ef003e050c0b286fb0df2498c06584330872118410481c71b7e35147248d0d00ee102a0e3c1c9038d05160a28d3c87db00e4669432d86a604e40e380390df61be46648ce1197a332c16a83eb0c3e2cdc67992630865092607282aa829f053c6de4239838e0fdc1f58b3705aa362430f8db283930fac59b414585aa365a095c05900b634ca042c1c9010a37e409580858dce1a8434a8085047204e417281450492384a0a2c6a10d2a0b940e3925b028908e604282390a89021611c8085253e497c01c8ccf0dde33cc23183ec84731a8434a82390dce0fbc09c82e51c260cb4124c2491c010cb60428061253e0fbc35086950dfa0cb437c872304fe0124074813905ca084c037807b034e4d241ca87488e4703a415443ef81d21d3c155432d82721c8a11cc039065a021411c86e707de1d2634a869f02761332391c0610d421a54172919487df0be411c926307de00e466f872306c208e401c8cdf24c633943a48cef0756017417c828d01d24a7c8f7868d0dde1a7437c86f10e9e0a94926824d1986169c0de92970f0e21343e883890b5e196423091250bc62e8a3a7c03906a6334a3a4c5c50ca11c8e01c926319ca03a437d86ef0df21bc465a84330822237c5c49125033611849a446e7810a00e494f8ccb027236e2324c1cd03f9142e1cb84cc87df110c21d8e3e85b302dc3a788371016150211cc45f24c9021604281c99ab200e409c8cc0810b02140e4412b807204e466a412580be01340374085824a0214377812b224608e416c9209010a0494377812b22460fba231d123048d0b6616c8dd284931bc417c8248847308e470943ef84720fbc16c44018a1644521f7c139048f00e48fc412b825600e4196412b848e00e4095864919d50fb601c8ccb224a4bc216cc0390272333a123c6f7010a1bf41ac86a10d2a0bac09c82d8847300e48d2412b8d421a5411c41258072493c19686f90dfa0214095807f0de2091c12581cf0502037401080cb08c210041f78139024a0fb21f7c6f100fe092c0e78039246a3322095c03902560cb667081391c0104ae042812b08c60cb41f786ef22461424324c1391c15151637e86f702720d62196c6ef22460cb2200c039199e10046f644638dde448c6e2850907da00e491743e98e9e02da11cc50905d6071a095c08502561c8c042812b24b608e2169c43b247508e602d930f031a0b4c1f482f90382100472a843b01c601d46f680d9016e1d2c42f87670f0a08e4126921d234205ac69380f302950fa62008dc485a71bf437d86ef0df21bc413e843305a60be423183e91bce395412885091469118e68884018a120fbe09c83ed8dfa1a8434a86f705c60d640e343e98dde1bc42088a33171209442848dec85a71bbc6808dc51b8214241f4412ba61e063403a8039199233946658ccf00b6036421d82f9038202dc3a5885f0ece1e1411c824d04a2093c65a8cc300f601448d080dd1972028c079816b0295021601c86950d3e02140958cc11ace14ec168c13b099504ae09581c980720d8a095c1c9010a030401c86a10d3a1a5437882d1025633846d08e5105d6351416a82d31b7e092c017875b0ba6393c890865d1c910b4e37891a6825702140cd812a8493187c8e2412b8d421a5417582d103920e14042818901821a74378812b045e092495482470496093401782d305b21d6c2e9912085b300e43778cc9197a449416a8b4e85a70e1403a869d0d2a) (ReplayFast.packedGroup 6 0x1b8a709c0b90551349e69387789c17353c2544e018dd61e3a6ffc81b0f1e19f42ce4df98d8a13d438b86e29bef216c3694df383aa083a12cc6b30f2a1e3c12c82cc85f718c41198861246e0bea6f6c1db03ba1aa26f3c6a903ba45626f0c077050649e26efc1cd041d376e07684849baf14ac68b4dd381aa035c7fe4dcb81d237260cc80ca9b830d4c1534dbd81d236ee0cd80ca9b7342a41dc90bc9b6b18cc6bc4db3891a143a2cfc5770b3d36be4b091069b530a7488f4da78cd63696396885699bf1f2c39d474580c6133a11fc0eb01ba3c620a4c50907e1003e128808d0e8a48e2003c4470c3e0a3c0698411011e1cf43c187c107e60fd4003800f19be052411f4da1900e1eb2434c04510d1367e25384dc8eaf0ef4253875700d1366607880f51e091d5e3ab8112885710ac2424849831621243b4814a9b1f16ac31f86410155362614181bd049e08ea6c3c44b0b660e226b2c4571ac935fe06f80a69afb45a43dc4d7b866a0ae41834d798aea16726bbc52f096535be07b81609adb18240b24d69892a12ca6b3c0e1090935961b2839c9ac71acc3c44d5b8f121cb43374d598dbe1a5c2d34d55855e1e741634d4f8fea1eb26a6c529092a12d26a4c7ef1036166c34184a89a8f124c27184b49a8b056c0c346258c6221843e886249a871b342684d41892612da69fc7190ae134f63c487fb0c4d34e635185a485cb1b341724d358a76147a697c52d1a5d34ce3ba87ac9a631b3427484ca9a5f056c28f4d2d8fea216436a4d278fe212aa692c8510da9348642984ab0cf21b5268fc46b0c6a108268ec5870b0a00c268dc4d7086e11942ae4d1982b6345e24c851e9a230c4c3894d0fa5120d1a686c11d0969342e08681729a131fec3c44d058dea19d436a4cff90c20ac491b82fe99fb25843684cfb8fc6201267cc2b105fd33ce03c807719d133be4b086d499d701d4039817099d315dc3134ce5891a144a670c30324d1337e03c84470fad336603d92ce99ab005c0fb4cd38e1e1c442164ccf8a56148a344c5bd0fce1a22665c05303f93326665818b1991332e6658f8f03263f5a665c191031a06547c94a6b81d629aa664c18f031a3eba661c6b703f9143601d83a7071214340344cc18092029265ec54f0932147265cc643086932d605f86548247064416a81229963126429385470a3932060698041083602422c6c04d07ae01ba248c3d309210da607682a886cf163435443578a6e1c4a1a8c36906ce1aa20c1c18305560d5c1a88712983711441ce4bbd892612ca5d2c0e9069e0a925c4c0ed05552e0e01a83b908362d860348b4ba536023a598d17b068929ae2b381b8946b14d43894a33834244fa515c4e5126b124c398491186ba0e1a482d0f3089a43c2425c035019e212a479c2b105f523b620d808e91c71ccc46fd1e104f522f616387950f6e0d1245cd24510df4544008427584ea09cc389418581c2061421480a490db170c32b486ba46e2182434c4a70225219e8b081f690cb49148e6814c9087210c3aa486385ee052a42fc35d0711217605281c7037109ee0c580f5248909de13d870f04ed2156319878e909b451c2cf484b811a1d1411d4849a3ee4912422c6f50f7e0d1a421d1e1248921061e88124906f03ac24048338fca1eb2416c48d06e612a2248c6dd0c1d0ba636682ea85c30b8434d82e884d301cc134448f891e12422e3c0630b8d132626484ca90570d948a7482980ee4a5a412c0d71c59207e29d92c4903b1ad48a048178d6a455a3a6c0630e9915ae031856a8a0f01cc283406980ae01a2312c6e90c49189e37486268c471ba431146218dd21882288c6eb0a21167e357859e829701d40a5409180e6024204ac073012908ee03b823a829b01d40a6438b80ba0e2a1c4c05d07110236039808c87e701e41f9438780ba0e1a1c7c05d071d0e3602e838c824f0164093412980b204a2091c05902450fc603c83f087eb01e41fa408f80e6023a049c07301252056235910085971acc16542c98d660b22166c6b3059912be35884ae895b1ac425644ab8d6212aa163c6b3058d08fe03b823e8da71ab436942fb8dda0bea289c6eb0a25143e375850e85ff1bb417f42fd8dda0bf236bc6ad0dad12a635884a8847b01dc11e45a18d5e16822cdc6af0b351676357859c82cb1ad40b2480f90aa21220e5c8550395203642a88288f4721543d1480b90aa20723c7c8650f1d1dc643287708e4321343904759909a1d623ebc85d1ac91f0642e87d68f7f1f043df47ab8f821eaa3cec7c10f391e463e087908f031f043c047778f821dda403c81710291ff640b88068feb205c3fa47e5902e1f923bac8170ee91fee42088328fcf210441547e390821f8a3efc841103d1c9643787248fa321bc41647cd90de20923d9c7b3101d1f2e3d987fc8f8b1ecc3e547b1906e1fea38fc85f0e3d1ebe42f87c48deb21b437a47ad90d61bd23c7c8630de91e2643486f48ef3219c37a468990961a22392c8450d11072e3bc81ca80231c9400847218e42004238fc71f00211e16359926e8ed71b148c2476780fe45923b0c6b522751d6e07591308807020420140ab80f602aa053c07b014d169e35b85a6841b0184106440581021012204c081081108460308210841f0184107421380c2084a125c07f0495090e03f8242848b01fc12243098de20c2236fc6b50dbd))))) (q (q (q (ReplayFast.packedGroup 6 0x15dc2cd48eb8d9a186446748e78cf219ec7eb48cf893214746b284d0919b0dd42fb859a919719ec36948bb8332383a454c651237d22362c1888c90671b3426348159066205244fc6470af2188230bc31b0c86028413e458d917616344668617119622a46da81ef113d22a645d88e70b1a185c4658633119a23ac38b881b1076021c18b888501820d041ac82970cd5185e04388cd11d6185c376831700f601fc32088cf04fa227c31582970d6620fa2c6c0870c2e1bb418b807b00fe1634477864112a609fc454862b0d1307842d1c6b31f25163630b82b7110a021c45d88e70e2e1ad4013820d0dda0c5c88680c3017201ec014802500fe1b0410388ef0c82194c49e827f0586223c371858d0c12168c1ce86a90916242432385791b621a22484c9091a773a8c81883a7206523be44288e711de24f636288e691df1c5c44786e309e21832473c8bb0c2e021c18b8885018601ec03f88e70c161904329827d04fe0a5c0f088ee920f405481a861f207d23be013820d11de255c468895f040e191c81f48ef9e6e1b4c42888570f2a1ca43c2889f21fa22a2473c8bb110a030c040807f11ce419485d865312a6187c86448e7917622140618653004e083447390c911d7191c46748e7840e40f246ec5e912ad22ee2fe88bb0bba17fc2f48957120e231e38b8164917722ec36185fd12d5230e2c183970bad22ee2fe88850bba223c30b86ed010e0c5c03d807f11a20adc2fa894b0c82257c13f88af0c560784359815091571b0c447c7170dc1185e45d88ef0dd218ac30b913311e1222608182ca82a31de48b482c6810f021c44788f1110a22ec35f88ab063e24cc35f86ad111244b403f807d10a2213c3cf878f0dd61a043748db71a76355c16d828b0382062c07a81509157021c44288bb111202e4013829b041a0aa4450cfa120420b5483648978a76156a448c6ad09b633ba447c0871176221438b8873111e1b14370889111d6222406180b9010201fc154829b040e409c80988ef0ca6187c816489191ce222406180b9002a009c303860311ba0aa424388e903f60a6c0f5846d1ff9223e38b88850651021e043861712d5223630285a491171b042bc9114910f15d4357911490fb13c470a4873804e083230bc8851bf10cae6d08558865313b470a4087810e06dc4a343198fea12a2043c1ad010e220a12cc5390865021e18c86ad0dda09640438e21118e1bd47c787771192051c2498329092601ec03e84e91e62022c39888c28653134c39888c3011605c2043c88506321afc2aa86ad0dda020403d807100fe01f431b87ad0f1e201c42886d50c2e0adc11982fb1f8e3e747a1905f06560ca404391b7087611142ad461789a605ac03d807d127a3e3c249887d0e623cac79642598632221426b86170fea128c0b586ed00f6009400a8873021a048425586790daa3c3c12c885090e7135c46b86ad0dda441c42888ab0f1d185e35686ed10b21eb48838e208633221444383190c2d186627984ca8c2f223415b86bf0dda2244356808100fe135c36a88510f1e45844458873108e225c30b861920bd21ce040807d09161234667888e8633221c442807b004e01f47c7888f041a21cc18c8887056e1afc03e81471f1a3eec16a8f4690e73e3c44782b70d5a1bb403e85370a6a21cc445814722c23e347dd86f505aa38c218cc87306324502442c2f312d622847199157110e06b444286bf0dda44c4040807b0c52458421a888a910b0adc35f86ed110a223429a888b22c244c2442c873110a135c448c1b711212216442810d230b0b248b2c79d10b61b528b0c62f112d455e1a98317229f01ec03f827d04ee190472344f789ee12ca733c7df0f3138ce179896b11761afc7198851126538ce450888905e625ac18b807b00fe206c73381e11c660d4c13e4e338c5219044778e3311d13ad615782c891430bcc4b58eb5114222ea8a0c11d030d44ee364850aa25b18c447748a18d7e22847f2c1e9055e44ec1634d478a5e351a795c08b12313ad67958027049a00540fb8eb5004e0834126807f1fca37048968fee9d6b009c106824d017201fc09c8eb51d3e088415490129d6b01fc6e08eb4a25b086c09c8e929e57093405c82a91e553d1e89682fc9e6f1afc35e88cc9e57093403d8015004e0d3479582f91e8e07dc79b4f2b849a00540138f2a9d6b085c10a8eb49e8f094c1278f469f2745143c24f2b9e5607dc7c94f2b80f601f4129824f1e553cde79b82511fe944ee3ce885b126544ce35f91318d5a4402896c7a92257214c49951258aee1672886c0c101020d04042510192c224ce2fe86d290fb24cc43e4d218d5a135c3d687790fea3482879c5f50b3943c624684aa9f1f020403e85291f1d3f5e2558fb385923ebe3ce87f69f2701ec03f807d1e4a3ecc1288fb49f1f12542914e6780f601fc1a982769cc7005472fc02703ed396e15582769cab1e2439686689987330c13f483f907e1e22728c2f31c29393e3c487df0b35393613e8e4b81720aaa724c5830d51391e00a802703f9390668486229c7f1e24396866c9c7718ac31a89189267051c4994e398dda1e3a455c8850c6222aa719c5770be2167217dc6ed05f537de3ce8df69c631eac17e4e2d90b2441a710c631119d387615891709c37020403e8e198932148a70bc03500d24a6c283493d924a135c49e4e158d8a) (ReplayFast.packedGroup 6 0x23409e8122811b02340e283b1074e0eb41aa90dc8903018c26780c7018a12020e2c08d00be247c1d483a3038a3b8a240cd4d0aa507160e2891f020642ac1cf80c7017612048f891411242135426c893e923f023402f8355240110a61a4855d100e1ef2091c08d00be048c2148eca91c303c4922484383264912091c08d075a0e9c1d890a9214e15b404683a7075a4762046c39f018e02ec031808d0246210c8da92fd215d21d694486d6908702340318123073e25548558fd6824702340318429027a048a2b4c29d069110a61cf90e106ab42ac8eb4123a40a43b2089c3bf1c490236031805f038a3b34031805f011a04f4777408d80be018c04684a71dc1023602f80630206031400f9209011a39b40898e8d02f2058a089c05f00c6040c904808d1cda134c66e840b0176004c08980a50146048c214864300c6133c8f8891f028e2384189871306aa15a489b442980c6017c2149202824747c443a411380be018c74280f1031649143ae91af02d6044c0228ee0811b017c0318e8501e20234746818b1086476a046c03d00be018c74280f100c23aa4062801f02c6462c0b581130eaa1d648f087410246491476c80b10606023475c824d04a23704760520989a6018c6a684cf0a8e4504490c92109b6249a8edc03d02da044a7bcc6a3097107161cf80c7017607142438f78a3ab124c25c4f799ef2018c02f91d51d9a3b2e76583a11d9d47567bc920923a907167bc81c5242e15b48ed52179ef20714031805f1d9a3b2c1d0856d1d9d45ee1d5917aa3b704dc8eac05f23a93de60e28f790ada475c7bccf790772476c0e28063215e04dc7bf50a384aa02427bcc06323b6428c0e281371ef1484e2c185a4a3d7215c36b51db875a07141cf80c70176018c8f592fd23b547ae1cf81c5074e0eb409b84ef23d5482e2a087b30ec9482609b81c48e5f1cbc36b51f580c61a8c34b84d0a2ff1e7416650e18ada3f5a2a1d2450eca1ecc2a141c5838a14ec3a250d78da645fc164495592aa0ec41d690bc92ab42c41e190ae838b25540e291f521c2435a903ce670b41438690383b1074e159c870520787620e9c8ffc3ad21b9435e0e291f500c6435c8ff9205877a0f0c86951ff80c643b687483b921a9435e4aa81c523ea159c03190ed077a435a8fac1c500c6017c8fa91ff1dde480e77683b51dc147fe02f91ff24033bdc1d08ee4a3ff017c8fec3a907463b8a8fac955038a42ae2b387449da733741d18cd69aef124c6bb4e7f9bee3ad20e2c955038a017c8558e7f0ac204dc7694e7f838a42ac73f805f23ea0e8409b8ecaa3f31d2c23151f5a156017c8fa81c4a167056c15c83089cff42ac73f81c4a15725540e290ab074e0ee403191f90ac242ca8fcc06323f142ae4aa81c500c642ac2b08137236a429a8b2d16524ed42ce09b90b2a15704dc85551fb842e40128fcc13723b53e061cf86109cff018c02f81371d9939de33d82c892ab25544a141c5838a018c73f8e771efd39fe03181c51f02159c8eb41c5838a0e7c73f8fd7074e0eb47bd4e7f838a0e9c1d883ad1cfe13bc7c54e7f8ace3dea0e2c05f1cfe07141cf8fd723ab39dc73d41c580be47520e1c1c503861c928eac5630ace39f41d48e7a92ab017c2aa846d23aa25548eb8e7a92ab15548ea846d073e031c05d806300be25542438eeca2f70e94771512d8aee18b42ce4955a3aa0e7c06380bb090e255277dc5830b4d3ac6351869709993ab68968eb092ab11b48a080c700c2017c75691f91dee136c8bd89550b76195c77d51f980be11b48fac1371d9d47ce308860f0b0616aa8f7c51b0aa547568ea91ef026e47cc1d883a708da0e7c06380bb090e43728f9d14123e6136c4b351f388da0e7c8f9517b89b6135449386c922f547ce06380bb00c6121c87445d98f2a0b322eac5d90d2e17528f7c46d073e031c05d806323de121c7bf51f18a6a12ea8f7c46d073e0e9c8f5cfd71ef5476e85783a7214d4756236839f23aa0e9c8ecd0a723af0e7c7eb51d5818e02ec0318487215d474e24985350971473632180a1086d471e393838ea38b0d841f851b7831646da8e1c851237b1e541634e79807601a41bf87af0e6939de0318e77075a0ee47bc4e7780c6017c73c83a11ced46d61d683b9214546ce39991cb070d0bbe36382ef111d46b63208712a34f12a43198d4e917b0abc45e51a58f2a468e3db91a185420d22286c35d0a19467e03184cca33b36d48cace67058d458606380c500c645828bdc063092613328b0c4cd0932154a8abc7af06f9455632a85d8a28313d43a280c7018a018c2a986c509321332896c2151d8d446e3ca82c8a17714b43894e759ee239d410f8f62a0db3ebc93b50658436085c7f9505f8c8216b2816c06300c2409e2c185d6a027086c8384fd7818e02ec2434cc38e16330a7e3c6cd06a13e868bd83469f3b1a8c35381de9f270c4c1844f8d86ba0e8c1c34f478f8e1f6a7a1d14b07391db622f839c8a3302fc32c400f8a32462a005d1830419000617c82510eda052c000800b001d1db63b691e30f161d0c414800301193cb618a911a801f0a0c0074f2b89360db43544cbd8a560fec65e4e3381b601ba718cd0f0dad1fee3fd88049af70c446bd4e2180c2083c01380ca8fff1ffc0b84db78c7a107a6d8c4931aaf1b3435448cd8c72233249ec71922a9242634282ca91df)) (q (ReplayFast.packedGroup 6 0x4dbe24486d4a6db0ae46b5536b83d64ba26b4c5291ad14da60818eb4a4af4bb43bc867b24ad4d9e97686bd14094d9635e8c4aa6c713ec25a53618a52125402984b8a6bf1acc986535d8d6631a47d98a66a6b71ad437882b90d8e1aa2932d26504894d6634d85d6a6af18c43c7472b8e561b4a9aac6e918c630d46368c170c5e1af426d92eca6a70ae4187482183de22f218cc31910414d3e1b5934ea6a3451c4774d21821a34829a7c4f5098d49962c39264a6831e749a0534d89aa0ddc2544f2d8de23cb29a5c6bd25d94d1e2468e0a9a4b0abc4238d24a68b07ac8895343a2d24d0633d82c6a67f1f3c7c6533d811605d299dc6e90d6232245428c97185e123431884d51a4d4ce626b8b509f6707c497444af9f6612ba99bc6e908454cd63e6884ea6670abc3608724a663399c166532f8d4a457a996c1e10b4d207627a881c906712644194e498d9a3922705c6b11c15470e8e19106a6531dd40b753278d9a132a992c2cd05921a1c33d84ad0b2e1b4a30cc6cd0c314c8626b92eca63f07c498ec2af058d4c5e253859e88470de431786b10f5a1de491787e51016108c1298e8499e714b418a8cf2a2ff45fc37a5315a60e3232989c1f1059929563168a54942718c43178a12a61f0c7c8b6530d9aaa1bd2985c45b01954c2618882b9066a0c2253bca770c7618e452c4a7794ee18f46214a558c6218bc52a425fa222097a983c4d72603043495e52ff80a2029297dc29704f14be626b92bd91ce4af297bc68709594bd63748ad7153218bc6d752f3889e1012978c79b0f3a1fd437a867f09594bbe91a84aca5db1acc67752878c5e4a1a975c36508ae1012288c1430a214ba637485770c5a4b9e8a3859ca3870abc8e152e58d921aa2688c6f11a214b8e2278486962349dc16482af16214b8615692aea5bf466c2278436a5bb1ab43578afaa5b7023448652d9a3e616b296ac14319f14b4e26b92a18c664a8268dc4d71a361b5a968c4d70dad44ae8958830a59f11b42ff866888f311e406552c580464b12966c6b50e2a1c4a965c29706914a7694e86d499d318b467452c98d6648bc65152c78346032a962c0c72335346e29c8859100e346a961c6c9098d4b0636485daa54f1ba42bc86bd108e4a9a70ec6ed0d071acc70e46738d0619c433986270ff6144a341c8611a7a45bc3414c1f89ae136460f52bf89ae33ba95ec6d5247721443ca87ef24754aee34384aaa56f07842d552b181d6121a957d1c30dad4aa623b8570a54f214436952a18be2476a94fc8510dad4a6e3c7877910a245a473b86d2a5333cac8cd52978c06160c9455295821a0b32948c6032425353e6a784aca51f20bc41d8668a5171b0c2e85289a2d20b32943c5791a794a0e2ec8850a50300c41609279893a1aa293ac6a309a149ce0868eb524e335f41a4526f86924a243694db99b723b42936c01b03f945ce67c91730f0949a63238c6ca4cb073c2d552418c564902930c46d1859497e6879106a4bb07d42d55257a2d20b22929c6ad0d622b72926c1970195492e34282fe9a7b1ba469e4c2b89aa135c61552498542356a923c8510da1490e357922ea48311b46ad523d81ee0482919c62b246548be374862d245d48ee25592358d0e0b2267fc6ed19fd48ce31989faa45f15dc69e52258c66327a8edc9610dad476635f8a98a39b1afc35d82eb153146768838a98a2f7135426b8ac8a1e71ba45824af98c6618ac57c45df8bbe4672000c2870001330e3838cc291d712644754bbd89d22ef2851c63321e51d9e35287669faf03a49124e858c5a47626dac0f323b500fe01f90a29b630ecc8bd4d6b8d7236c2215c0e1085523b606988ec909303d44244b8381a62e0a414c28d105113de29784f69a1314b46844d6188763f5a6afc19f1d0912066a384809aa714e48e6459f8c5a167a44fc62b113d35462ef8db49a3314b468c4a6b833629aa3a6c0e50e99141e06785068f1b01d437780791ac2456c6af80771aa64a7c6a892d51ad61a7434a878ca45b1bbc3788167005a46ec064919b033a0212007c19f001d0ca638a83289c6701247194df985e637e20c2c04f03094436378910c8d071a0c2894d0982b61482679c15b0a3e245e3539158912b13945de478d8b76176c4ad425d916a09744b146258972040c166442190a61b4a12ec6290f1a09742108cf3113619044a744218c521ba43598d0884bb1ba4359807900ee189403c807300ee444412e86610f121f8c210478d8f1a18fc48e478d929e18a43c688950c8648b448b478d8c5201dc03981f104be1e348b487910d660b1c34086f4912b18a444a922d99e615dc418880b21e50b8e15c82e2a1e707bc879522b89e6133a914c02b002e07f23b3c309061e0c4c3b3522586a606e290fc6330b35487635285d6a43719bc6d286d6a42f1a9c173520986ba0e2a902c45b0ca5480e23092018342154a8f7c053024147661bc859ea3af18ac31a8633188546d631b8a62a26f14bc25a51159852191c61650ed8d96160c2e840ff8bfe17f4612400f81fe003a660c0db1981438624a851e9adf067c6b750ab8b1600c27ebc35f081e0fc21a0c341067e0c448ac4ecb83aa0912742c45923dd39b636485d09bc307341084da1a306083a4aac6390b3524fe1579114924305e4052491f891a12a21aac1031a8d07166d0855c824748e43c58de0811b) (q (ReplayFast.packedGroup 6 0x4ddc29d851091771acc18a911908fa14ec0a1922b22b20c241c981ab1175232e35986eb0f5a1ff41f588cb0286503423e48cb85721acc8ac822f25da19dc69e480fa2ea30d22bfd17518c500463759119101e11f40c7857f01e600423f9c0211b6e284c8ba917b11962bcc54a8ad515922b745748b03091a0fac3f94a959b6e00848ba88cb15e6284c8bd8ae724a6441c54a8daf15192a565098ae724a64a9454a8daf150d2a5624683730fe6247c1f587f51c5a2a5299dc48d26761fca952ca131b5e2a22883cdb7004245d44658a1322f62b9c9298961220e2a2a579d17b15a22b0c5478af315b24a945704db7919600846db5413891a0faca08c4d50fe70dcc23384a9083e1f8c3f9539b83c24e6aa06c67925d9502637493a4a80f18a4a0686bf28214a961b98d2d8d7e34b26dbd175254a501ca0493cb1912314461784d51b6d50269c69408a81b503431e862f1459504624686b3055e1b544288795108e0b1c2b992b6a81b2ccc3188a24a813135c9d593a5169e135c9d29347166e0dcc5935407a2ea4a949aa94069a5b34b448f5407a80e325a008c14b23c60042952cc6314a231c495293ab222f4e945a24a5194a218f43178a6294a330cc3188a509437445c6d948cba2ea232c8bd80211856494c5098ae705721bc43d6878f0fea1ff442893e514362ba29f2c315091a502c255814302062b969fd915f26ee16ac00c8acf8e1a503a50dcacf15820dcc2f58e0b28122b92509ca1327ca286aa05cce515ae4cee1f58b049b6f0dcc9a34c2ba2ea2b7a465c021119630aa61fc2ed281530ae8ba8c71190a4f2c35982b9062a1eb43fa8c3f1b6e3b2ca069377003249943868c89091a503c08184ab267630aaa07c18701ba029aa06c2b906060ba26dbd3cb0d6632143d687fd057245640a18c891927339462883eb195130fe9e58c85187e308464983731b6d502e6bd8ecb27830cd49e052d1891a11f295fc6eb0dd231da465c02122ea232c31492d1257d50262458e48a5a34eac35986f50f3a4b442ee940709ae33bc33c867b0d7a382c16381e10b52160c9b2837318514afe35992bf0bf6305aa01d3fb22be169a724c6b71c914b469d5938d25a14afe9d5938d182e318c3c784db253d232e01088cb27561acc9c686f528121e742ee85ad03c20b1ca01867b257d50269d592d18f1e501c42892d0a7571ba49d55407984631ec9ff84d9268d5016682879d058e1a0433d8ceea80718046115355a6aa18bc3188a52a6ab30f431e8a7091971acc8ba8c59271a1bd43c7879d10a2232c2c1935518dd500634082c6a7ff31041b98c22a7fb183c2d253df8b0e16149ef48cb8b5616940f085dd11960b1a62cc6eb0dd231629ddc5a50b5a161c0fb409da2b6131a010c31500424fec29c863f0b56219c04e8053030d008631f815b057e008404bc0970b490afe29c863f0036027496f40218042025c15f51f5a3ea318c952c4db182d46d631591b4857f18fc18a85ab254a07dc15f830696af2d5c26a8b24a33b467458351f589ae13646114155855e1afc16d40218042025e0ab815502b601f42c38585229647d49ef4021a7fa0cd40aa815b00fa14e431f85ab03ee465c010802f25be025c06593bb27fe0e6c96053ff8c1e0e4c239863f0a7210b46af922aa77718fc9dd930308594ff638d93b2a7f71a942c39376978f2f1c5ed53f98d7a2c028bdd17b15922bcc26a8adca2f74fe48bd84db157d4fe656184d915b12f1e26d8bc6a7ef2cec26c8b22a76f03049db53f58042032a9f9c07d004e4dda962c0bb25894fc635f86bd16c54b1606392c5090e10b29f7c46b08da2af29f6c6ad0f1d42462bc86470c452b9e37586e915cd285650a8ae715622b04572829d08da191c84853eb8d7e33f29f4c46b0cd14bd635692f4a3eb154c8fa53e78bf62b0a8edc6ad23b54f9631e8ad2a7c70c24185807f05814f8603e807f06154f7e18a82c10062055c9bb4db79b6e31e2160c2bf058200c29eec07d00f6061a9edc58703bd45c63599170a7b31ba46d44c858dd61ba46424b4d8dd61ba45a64d0590b634129ebc6810cf64bb296fd2df08694f5621a80e1090d4f4e9c59184a7a31adc37882bf0b0e1aa26dbc6b3187e29cc6db8c20a72f18ac9cb53cf8cf2144a9e6d36525d948d691a850ea73318ac9cc53cba79618bc3188a5aa7972a0431e8c4ca793180c372538d8c564e329e3c63714594f1629b811d278713ec25d53c18d9a0b8a9dfc4d3097536de3c483eb0fc611a46db53bd83d20b1a997c5a5265e16b29ddc4550ca24ed424353b98a6e4e0e2499382a76f06848b653b58c7e22329d9c6b70c7e3cb29d8c10323a54ebe0e981f6a75b04340b753ab8dd6321a9d4c5030ec14e9e0f4931ca74b1afc97653478dd64d1a9d1c78f27431edc1a4539f853a19b29ced30714114e6e2ee85a8a73318dc54053978c6e2a0a9cac63f0b554e4e2949391892a4e3e27484b2a71b18d431b8a58a7171afc5b25257a4ae19d43409184a37b444c428868523794e2633d91948147013c0515283a5061b5a9c3ca830c7632829c2c6b30ee61ddc8b486f50d020b229b6c6f126d94e0e27384b2a7030abc5b3537f83e24d7a9bec6cb0b161aa29bdcecb060d4de63748778a6ef09148ac52578d5a495a9bac6ad19dd4dce81b821b1d9d33f63568cfca6e30f041dd83af21a5) (ReplayFast.packedGroup 6 0x72c6fc843285e70bcc447453f8dd21e3c41d853f08d6492229fc53f148a341452b453f853a4414335846d0c8e3032219c021062a245c219815b1a324edc29f8d3d0d364cbc38085b18dc204f436f453f82b60c54010852d10920ae4363937728060064380940f025e1b82219d3ab122e10cc359802122ea16c456e8d39127e4e3437a879d0a7e2d3c9d38a6e8a7f160c9d5938d128e1acc37a879d0a7e0fac40a85a903c24c745938373168914fe35986f50f3a2cdc29f931c95bb16c49d5891708661acc010917522be4e343c7886110761f4456e8e6d1b6e1acc9c6878f0f6e12346428a7f0ad2300a642c6b310c21f4471682af190938b643087d1111632167168b3695bb45d418a8add0286324c6424db79876320c5378bed08d6191c9cf4c938d8e15fa642d3ab271a1e3c41d8c85183a320c5378c9317d932169d5938d0f5a1ff43c7883b190a36dc9688c4b14ba324c6095107909201f4883515f857e18fc48b93baa20f0afc29c863f258a4f7c2d24c8598da305c2f38c848b634eac48b84330d6616c449f915e9a7300842c1935b05721b0c18a8d390e021b8436f84bd0bae3b2c16f8306927f160c336c63f0b4916c68ba93ab0d66441c8b6938d0f1e20ec6378c071506313c6528c8716ca0a7423586c1091a19bc33685b1127d45b631f82bf012e2122883d3ab0d66441c8afd38d0f1e1edc60385691505441e18a82b90c7e0afc04b94029927179c64948679a7a1a9c34d852308b2101400d940f10ce16ac38084f5025e1b8a736cc3518b631b4716c3eb113d36de5ec92d117d934f619f8308922f008448b86030c121774219862b0dd21acc3c7883b1a7a293c6828a7e9a7b1ba4359878f1076324c5e68c031a0b191c9674c93853a4414335846d2229321653386e90f1e20ec6368be30c8e2bce14e866a922f008415386090bba10cc3598c85271a11fc48b8af286f70084178837a922f49846038a83053a37921bdc31502b6008415c86c706f61c043718131122d321601082a70c1210cc359917527661b6436d8c6f1926321431b8a3f1496135415090769927301c5418c2d053a13546f54c858c121774579c78f10762a0c9309105180d10ce0108df908652ba62de88398f9a20e2219c6b308664d545fb8c9514ea1ba4572c78f0f6e15a256ed3fb0572457c2d4443388661acc0108c950dd218ac3c7883b17ee29d4424829d0bba180c3358acf8c8e3242424c63f062a4cba219c0211bf2056c95f81430d6645d421993550f5a1ff464a884918c5251e948870102c9250617886e091a707342eb484998824b4463d457f89e22122219c15b257e1acc010857f192a18ac3c786f50f5a20ec3c887fd02b60afc29c863f028601f45fb894314ea31ec14e93df19ca0f9421986470c3e324487f8603265910ce31b863f0cda19ac23285dd0866169c04181e104c1212617886e48043072c583884922ea004401081cb24a6346429d938d21e62b7c465c4d70655212657a81cb835a072a29fc1e10b51072e35981cb0a7e00840088d190b0214ec9e58c5108d645da3f9c33f22d916063748ca88a7f072c64b451188b210121bdd26522b1072e18a801102b64fec01091751a3214ec1bd938d0a220c7c0e5938d0d66299c63793d917c5144618a815b061601fc8b6437b862a056c3599355128e2fdc64a8a750dd20a74987911e8397135c35993d71a0a1e7424481ca82971ba43c7401180222bac008814b160d0dc62c188ba82970084008917515ea2c1456f84d702960ae497a414ba2ea0084008925314262b7c57387ad0fea1ff49f2401180421fcc008814b191108c61579170829732140a5837b1952134c24686b327961eb43fe83151926050c1188c5122324e0429d837116cd08c664293cb0f5a1ff46498143057245641178c51091a0fac88c92870a7608c21bdc14b0d6632149e587ad0fea123425581030ffa0c546548c930286245c15682b918a2446429d8b6709e60dc644582319092329a0a5d17518e10046010801118f6052c9c684d70d664eac3bc885322d208c433d86bd1906160c0e54231a7564bb20a5d17518b5004601087f30a22052c00841cb8dae4e6c16341c38b0616a20a5c4d7091a1bac359831502d60bdc4658acf0f5a21843bc93a5268e25043fa87fd06f60dc42558103020e2b740a18075122e0ab451888d316ca446429d853f029613cc3b488490e424fc40f285810462070c0e54add891a11f45b24acf8dd6501a4a0c4d70dd64e9459b48cb89ae232c9c682b9091a1bac35987ad268e1fd43fe84ab0206245c0a18ce5081e0712465d38d0572135c24686eb0d661eb43fa87fd0956040c48b81431195245e18a8ae49197135c3758db3279a14ec1cb922a91770e5c7364849a7f618141cb86c90bae131c7658916802332549aa86eb1176232c35986eb0f5a1ff4246847d00ea1de48b488610f3e05ac17b884912822d6415786bf05ba0b1c8b881c30086004254ad3a516b1232e35993550ef245a452993a7165922ee15c86eb0d664d543d687fd192a123418a8c4107d611f40a19159045e34f433b8685062a4ddc00c86b30ef2214c36991710bba040c56794028a2345d452886eb0d6614445338b45101f0abc3bc916927791446407917514a21bac3598315057231bc1f5892d0f5a1ff436688cb09a622ec24593d1264e)))) (q (q (ReplayFast.packedGroup 6 0x1e440e546258396072419b82b90c4a18b43748a948c4b219c0e541c9866e1a9c6848537039212e62698d0c83930cdc6158d091a0a072415c82ad0d4e12e408193d283933414684853718560cdc35381c922da2a042c086249a1330ac0e58d0909ae31ba684c3371856072c68282b9150607c48e18b649a0b2c14615d1751a0a108c19b82b902a2135c533862d0dd24dfc5a241519a0a108c19b82b9055a05446158a3082a318b4374815090cf0cdc15c88668f230cdc15c8a1f0f222a62682ca1f066e0ae454c84230f231afc3c84c2b8c5a5022433c62d0dd21abc4334c0589ae2b7a0a8c6af02a112e629b84b8866f45d419b4b03a7121672444c6c90d5216262c490aa866f0cdc64a81cb11120cdc581459f8c5a1ba435781f10ef245a4405859e960718b437486af18c629d43bc91691016451a444c33715e91e462bb862d0f21219e6d78a988fe734142ce4337a2ea0cda312c6af03e21de48b48624884745d40e543378396004421187f310ce0cdc61f93ab11122a0c5b2937f160922269d584d70d5a15dc44485f91f664fac54c488994de1234444433788460c549f9833691131ab450f8af11461219e31693868fe7072c0088c6f15be17e49ae47918bf24d12211c1cb0d5a108c9d592d30d5a299c6378adf0bf23eca211c1cb0d5a004421184d70f222a0c9c38d2516091e460e5842309ae0c540ad9159045e1ab4374862d245e0f94684853b0655108e18a815b22b208bc5f18a6718de222456f81f11855072e0e480110396328a19bc15b26ee0c540ad8309066e34642a781b127e9072e0d681c9150a07248b686af0b021bd43ce81cb05722c1c98f8b668397072465481c922be072c8b686af0b0221848b786f50f220c545838c09191207c42118c510a721fcc0a1886719c91fce8b69159045e3a120e5c1c90d5e0c540ad852d0fe645640e5822f150248bc1f28e188fe714b40ad83150d4e0ae46978e1b0aa21fca0e5c1c90b021abc8b686f50f22056c18a9159045e072c5818e851809072e0ad831522b208bc0e4916d22be00440ad8b0703e24b240e583e518a21264667516d8c7618b4540515f839231c28a3c6af0c7607c49899317280943fe357911e985717c461590fe9b6f135c35794050f1e4d1c2cb929e9a4b07c4a024d058fbe47aa091c28302452bc635f8d24958f4d0c3bc459f8b3e129c16648898c7618b453141c9839222240088c8c839337e46828889158e2fcc5388af1062a4afc0f8863b0d5e1e249af81c916aa36dc87f44238dd2108a563c889228e285c2bb862d0dd21abc563514783d61abc2fa92e8a2570ae49bd82e2a24b020498248899bf22222883ce67214538fe27384ba9aab181c0b24889802234149d588891aaa2ffc36c8e3ea12f0ddc61a4e8583e20a6412d442387d6108a6aac011111234147428d550d5e1b649d5909714ba2a0c1f5881506f24ee453350978d5e1b649d5829d212e313c23585f51ab5425e35793ab0db21e243ef857721462b5c1f5933727722b7a6aac0111a0a222435786d9275635545374e8597b2290c5f68c0707d64cdc9dc8be29cdb11ac0e24889911200446f38d0527562ffc71fca7b15fa2b963598ae49c5b1de48b887f1257536de11782b9060e0c7c6d44d5189e21b92444c6af0022379c68293ab1c5a22245418a1f0aee2b1e3c487df214522268ba84f50d5e1b1429c8de727560a746db86f510c21e243c8879d22de1f7c71f8e6d03e243fc130931d1aa208bc0418889028636cc672853b10ce32945b282b905e20b9c37285c9099d219e1f2829d0d5e1bd43c88261010643fc30f8867158d222618a9159030e0ab44444e6d8d5e2c142fa936a9c7f2b7c63785f526b936de35793ab1aab2bac0f886f51aaa36da716c6af1486301c55d85f51f65379e31593869b6f1abc6438b4f1f661b1c17885dd0be61b942818c1c9afb0a8423687d8981b07bc6064c2b9856449269cc6471601341635a831502b614b43628e1b1a3212642a88d0505721fca682c6f11bce4dda642c6e926a130ae3c88822981b4c74733912494db1bac3748a6c909321241a34a7783e229568ca91248fb31f6433749178dd61ba463e486788ca10ba424cd7d059116f62bc86c10c8e11e610385bc88e711cc23c415183e2054220fc3eb083d1b6652a8a7686f71abc97441cb8dd21ac48a38e848043132c266845d0aa5004600881cb185500460e58af50022056c0e5802106f64ecc38b88490c061b64304891686f70044010831502b64fec2968d19276e30341bd8866981b37e4010453f8e5a1eea15fc6bd2256227a04bc3e5231d004600881cb15d5004629f8c0d057e18fc00883150c12025c9974c0d8022072c8ba8adf0a7e18249c693ab03960c54358886122de502c0b281430e024cba56ec4590fa914fe29f8010942b0a6c335494789361aa249fd1af0f9d14fe0e591750a7e1c5c9d98adf15ea4e345758acb127e2b5a29fc9470c06072c8ba853f27661b6450a8af495a70a7441f4a1595be245e1538651160a287c5658abb1602135414e8647212d14fe4a386030bba072c8ba8af508fe4e341538651142a245c5568acd15a61ac429f4947a20e251a563c29d1c7d251e4a381cb15ad251e0e5917515ea2bac48bcadf081a284c49f8917158d24fe26a933a922f0fac2469411159510ce34d82f28397) (q (ReplayFast.packedGroup 6 0x6860cf81a0954f2a9c7568e9a954f2a9c10d821720012a9e7f582212055000e825904d204a000c79f4a1994322a9c1198afea85b124c9cd542b8d721bbc2948712a8531c34388827c9e8f0d7c1f98f4706fd029e02480a69a63124c6984d2d89ae34b2a13c6bf1265509631f85aca137426c2db902ea7f31b0410393f8a847508c804907b042a40f2a11d4230446086481054239fe608747f446738dd219ca873c0eb0ae14146358878ea093439c82485b320a1439e2db85b521cd508600d806e993717f464d541f83d207ac57d4da59b4a19ba9d7c04d275d326e2fa85e9193550764a5889903e222baa0dc873019550660e98ccaa82f14140b153df9bda090a196d22d06594a8e39c87b109b94a3e01a806885fb0adc17e51df833e05828dec07700ea3ca23a3c7c50e8d450e02681fd03ee359e32085a49aa3160c30185a690df075410642dd8ea2195a16dc2dd05b601644374b039aa219dc5814d51a37a1b4a578c6b315e11d4e38a93de888f1b146a843f58d46147c291836d0a210b6e16d82dd032249121f8c6a70d36132a11ec49d099902de9478620813b450c04e4093884a359a003c19700fa03ac8ef400586c2110c02e807903161d4c95180b72442489c1f89239028e024a001c61f0512111c208800704a2001400183f304761e2c3ee40078822094430f828901b2111c00380910e7a1e0c3e0823d028e0fd28e0c199238150560bd8162a827064c470541188923e32a07c75d235e04525b0c44306c20e1a3abc3bd082a2d82201c0370ead0386070844f084a029400d8402a81350243db50e18a524382a06c1ef0bbd205631a8814a8170c8448654098f4e24329b7c10d1d694d8e29b811d26c524b69b484b6921b0ac417e45eb921a031c06284e90e8a35a42a9448989b612242f5490d921a250ca0487450a761aec49684d726dd50263628966921b0234279890c9b4b3694369540789f635a2a01c06127f71a9434b82e69d9b3a8c2dd8ecca7f30adc19082daa7ef3de42d553f58b9a083a9efc6c527bd451e05091468f2318b43c8525d8c864972477c62d11dd00fe068803ea6f7149c9bd4e858a5a3a129c3c641270d4b7635992dca3171bc48c5527f8d8e1c5417893d691171ba4445485d81c22172218c6ad24fd060e0708182885f10c4386842ea7e70ee401d8068a36f01d48db5271a4e249da9f5c39709e60f826ffc6af1bfd4f9615180caa7bf13b436f53d9821a49da9ebc5010dc545ae0759258a26f45ac93b4d0f89f244da60fcd0f0da5305660f8c1509b6317a626c62b0c6a31329e9c24b04fd4f36131834b06154eee03d808108694ee603e80810a454ede26692e90995410e7d99042a73f1a9c17240a781b6029a000c0d100014e6e36684cc968713bc7584b2196422d0a9c4c40901094e1e2c381f30b4d4e060ac8117030d44968928c08a6ff0ae467f49478d9a251a0abc157022e040269ec1991a79096e119825aa6f7151c68b536b849e0d129aec6ed0dd22f0a9a8cad70f0a2e429a2c6eb0dda2eaa5eac63d0c622f5293cc6c924f14cee03e807f22b14cde08d80548343068418453178dde4c5a997c0b905494cb61908a98a62f3ecc6ab4e8582b23a126abc4991aad413e0b4852091db01044764cd58056335277ad04f1dea086c8454b7b96f62dfc26c8b9496f7135c5bd53138b0a16aa8d8c61f0475462e017802b0dde462c8d880c9261f4c6c0424b21a7ee136c59047978f2e0b1a982ced120ee086c81c52538d66494a97ac20f19fd4ba622e839ca5a70bac17a415382a60402953d2a7150944965e2832116cd2c9629684a102b22c942888522964b14b4892851f080a05648a54b2196422c8c26b8b24a5a31b2c7d986a8a59f00dc034519583d245ca832d1951d2e41947f452c983d208a25bdc4db16f54b1e0f48784a58b02f419e52a7995208cc5e250438d9a49e2523ca4909ae291a677c6ad27e233ba7d9c2bb208529ce0308fb2949b293453984d514c9499635692a6a32b49948ca5043857a00c276fd0851dbe086c82152bb8cf212a2952c4670ab94a7e81c9007042e3b42943c62f2825499611082151d45498676a907b043640f2917c1870346462a8f5d1f523d5481e99384cf09360e7267fc6cd05cd2f2e5cf878515bd0966050825896af1acc67f4b4396ae2d0a5e3cbc717962f8426a8bf4978f2f1c26c84d7179147ae6178c7109aa325a8cad02120ca3aea8c7c533259945b607c80fb0d5106ae0d592c6a2bf066419e4d0d9a1a408410f8ebaa28f14e465c51258a5a14721b7c49b06dd2c3e15882af161d42ae15884d7255d3ece062833d05c13a16250851e9c37136456f45d98bb220ea6d7c6351ab534969fc86d29a1b08741138ea29a1318d48984d05854220fa615c7bf0ad12b3616284ac95930ddc6424abf8d92174a54ad207058d2a062fb8b26919b15dc4664867845e0f9431347fb8be62b223c8c5770c41189622d91248b3f1ba463744fd8a8e346225cc1b30021108e0d78010866f2b341ba8abe83971b0c38a84fd0c0e1b7a0a8c7fb08f900460a88011191a00440a88ca122ea108c0a88011066e072c3568afd14f607a4a0243378c6229ea0e5c4d718d107269d28b5e82a3072464a83370d4e072c29b84b902a1072e0e5862503920cdc15c859f039229d22cfc62d0dd2167c9bf8b3a8397) (ReplayFast.packedGroup 6 0x8cc2c69459061a0d2c2b0869b111e255a119ce4b0009022605c801500de0224155414d8f2a4c72044c5dd118e2372002c5dd000a022406080b9002a01bc19f88c712d502260448005018201fc03e85dd067e0d042b0869b05e6255a044c005004e177410680c100fe01f43b38340800b0ebc040807b00e201fc03e85dd1296195c481887111a2257c47e830f061623c446b83211d163adc7358edb1d7a3a0c11a8233046e03442218361031603d400283e91aea0fac8f1808902990c2e03f807d06161b84387889c861f0ebc4af86e911fa234403f802700fa17744ab82111252254c478830f0616516445786a50e1e22642d3863103c24c324a9c8d7064216dc752492999b616dc6624903875e195c481895d0ac3030c32c802704221584a2d49038186195494b48d780fe01f475c8ed91d1915862db8560913b465c77d46579252240c2ee89530cae02e400a816500dd195e03d807f0e021c1413e88d7113a2594190829d0cad254e2ee88f700fe01f418594590e1e1c144a949039296240a4a9c0b9002a009c037850303ee3562494c94b125223f24a5c07b00fe23a40438641062e09f2494c8d10d6e17741a1894b11e20c84494494b803a030406180b92836443403f807d061e516417a86a70d364ebca1149298686007406080c30172506c2ee887312ae0bd484d48738172007406080c3283619542ea46578466416a1d7c3af0cae4cba3b3c69b24391b8603f807d061e1d9c9ac46578186030400e80b9283621cc2ee86e10cad21ce3618656875f0ebc2ee932f0aff1b1c05c80150afe01ba1d7c3af0caf17a44ae45618186195c013821101023aac03f85611d6616cc4a945619d3e187c75943af818201fc03e8873075e1a6c3658340875f15841d785dd1d5249d42e846e1818645522b0c08100fa149443985610bba1bbc74c80c3018202e4040807d02d21c0c29586c91d82121432a8db10baa174448586a51dd61b822b0c08100fa177429385230d321a8c75485d0875f3a6406180c10bba154c44986c91d120ebc27585611b62242a1d7c94b12520eba744c49309c61332494c5dd0be6242c23b83e0875f24a44a58e990bba246c1ef837912160ebc772487390e64cba449c0c301821d4c2a948738bba224c36180c310e64552449c6c3017201ec00a807f004e01f42ee82ef26a60bc437087010e0a0aac13e81fb11263adc00a802703fa01fc03e895111ee22dc0f78e8905f23a4a474c07f00fa23a2a2cc07f00fa0c4c18548e986220c2a449c07b00fe09dc2fa8949112608cc474532f8bea252a760c0c30172149c295848507b93a6674c8ec09db30be476c4ec19d82257a775c0c100fe01f416f83409d8301fc75c80811dd6187c7798ea98186195274cc07b0172005403f80270bba3aa417781fd1d32396c99782231d813aa6013820d1d520054a2c452589321492a2dcef30b6a3aa2a2cc21903fa3a62a2ac02f005a0b0a7bcc5351ef24e52a20c6e90c5e1e3a8efc62d1819333e016849f199e477c28e4feb8bf23faa2a4c3fb0a921472a1ac27f233f037c0524fd78b0e07cc9ca4dcb8dd218ac9ba42b5856a041416448ef86f223ba612cced184a395a661c3b91c6930961d68e4296071a4c385802700fe005403d933b1986021a19bcb03184a134c081868b0d223f5c19b814128963832581c4d3233d0cde7eb833709a6040c3458691160650d426683931b954b4e1c984cc96072c0c7eb84d30d6e1a2c35a86912882133270fc0d701aa378a581c1391606309435a8ced1a9637bc01b80f101aa387a7ebcc251f0204e4a2492d319d9372e384870b1fae03a49ee8dcaa5a700dc61286b5066e3e045818d4b01e24b4c72b80d71c3f01a439991e12872049c70f82cf069a0bd2969c68b09a61a4426584cd08ba4ac26e5c68b0d261ad46e5835326924b4a581c337184a134c3458691073e1334265845d1f0204e45818ced07864ac472b544f81e2049a7c0c6b70d6a18447064b038d6e1ad47c043378d6e1ae4a2a8c69184a0cdca2a945916065154a2754598d6e1ae40f78c68a8ab0cdc0d786b7021a5154a2bc1ef13fd51560d78337021a129c61286b7287a27faa29c6bf1bee4c7219bc1b7184a134c08186b528a60bd40a08e0d09a61c2434587070d22133426583d10ace38cc6fd8437094e0cdaa29c1b5035206dc6128abb0d6a2c1c35c8adf0d16134c34884cb099a117426c8acb072e349442d87bf0d161a4c1a3831f1c420baaa28c685058d513e35a86b918e151361e58610a5474a8c034544b87a21332a24c6b70d6a1842a23d1cb0ff1511634586910999510e0ad9308a8830e5c305543f83de50f631985a110461e74a009148960718cc581504b8c76412aa1dd1cb0f8550e60c888e0a86f035c9f94c858c5a321219bc6b70d720cdc56d4c1f8d7e307aa1ac68b0d22066c265519f8d161a448cf54338d161a442854c258bea17fc26986b70d161ad434885fd184a13341cb94318d6e1ad464d52c18d960baa850cabf25820e5c30844798d8211e27d5d03d1f560b54850477f8efe4b22a17c7cd0f25491e1909103068a08bc97d43578d720c6c1ab451786d6145c8cd504d9ade1472825c1f1160535266a4924688130fac20490daa08709041865025809e02aa7f5c1ef16053cfe37587789d5b19042d34e9b88d219ba57fd0430061))) (q (ReplayFast.packedGroup 6 0x18cc64645cf91f60ee477744838c86120a12fc63d0116097a2e5c62b2121145632385e70cd1118632085aa88bf03d443244418d62286a12cc64304b110e621f81950fad0aa607b9414847f08fc82e8253200108fe12a82511fe1075606f8267055100264a58f0d001208fc0048661196a3c820c4c5af240900260048f09127639a410d8438805314540b1400980c210e4494893b1cd2015c00481891e32479478b807900523c542218361044e08842208f071e1e3c846ef91e7051216bc7888f030322471a014c1891e3201840048451019600a40018f1f0b920f2c60d418988720a5c0c489411e3d062621c81890b8a242a0c4c1891e2a10e414b800912a6083c0ea8e20831317240c485c90012117c710443992963c321c6c86f232e09fa1a9c0e719890a0e21e83a110bd0756790845b1e2e118478e891506c201e402e838d08720754785828312be47220c4c18906a511064a58f0d1e3e1154004893b01d639a410d8f090b8a3882147c4830a62121a0ecc0ed24b1075e2e585cf0d51062667b8cf511ca3c740eb81d911d23c6c79081d51e160a3c03b8441071a00bc00c8d81073a0f447898e6900ae3c0c0c981889b033c8405f83931b0201bc7344d8187864452148c441052a4852095c28f236100260958f19001210fc0cd8f1c8313485439b93f2801304ac78c838d00123c240c4819703323c0c7828d991e2201d41488d80871b035c1c64da9839e098c12242d587422442095c38d02560664788412b9e06002478482d5031204a40048f0905aa0a440c48763028a086c786812b17112a9e6f6824a925303541c6c93b1cd10d4e2e4820e801324ec0044067809a07f42c191428013062473480091bbe083c6f982131e0e36a478582cf04423c8403b828f1e1a3c0c0338b891e322a9c06b81971b3248fa004cf031b623c7c2e28f210b923c542258e69001239a405e820d039a3c1c1108f0d0556019e7348f0f04420d4c78640099e2a3c842d78189059e04a43b292ab071a0e3c0338009001a48fc14a828f12523c426d8ce69017a089c78791271e1936a6783822525723c7a6acc76525560e32686c263055124a64948f0a99b710f43f5920f1f1933161e6942122412a9e67b8cf5087a10fc78a88e51e39257e0c98f0292af01dc146921492a71984786494ba51a0d4c78749418cce3c3249dc1391e1d24561d683a9122a39a228bc4590a2d24a643782df1e1d245678d813f1e1d242e3308f2092070bdc91c48fd8c0a19048f948fb91f647fc77248fb87420e9c77b48f983d22bf2478cc03177e0c845b148e9898212f435448e5898613148c148dd950a29d426b8a6691af2f844e0810d157123264648f83082a3c62464c41b081e3c5a324c6b70c91231e3ae9221105122be0678e169157013c090489d866e3972449cdf31bbe09fa447c42525d521ce006838684330864804903d042e3b5210cc873043e086474b48739fd2089475148719a1a4982393c19f0a2a46ea329c219043e3a72061c5530186032a187ce75061e3a0410d8f688b6303f40b0430f861e08747394089954e194c04485b1154e194c0448e948dc32d145cf832117c5195e36284e70dbd194e5538223044a086475045b1843a3a422bfc3b721d1158608692f722e1149624992e4800717f40014433862e01f417693cd1109101e27d8d4087cf18e43178948875f11ac2ae4389821a45c2186c63f06190d063868894861b14d49dd4233853a05a635693a28007000c11940c38dde030c060808100fa413a001c30d0006030405c8029004a005401385dd02d23d0c0b2871703721b1427a86df0dca1c0c382812f27b905a606186c3061a0304040802700fa177427a86df0dca3aa437b870305e205a4106913d0ba50c3e10f82271ec50c362ee875304650c2e188933a85df190c88e42a5841a174a119c8dd00060e5c2ff890a803b18dc6d44003800602e44b5823306160074155914e803b007411980b9054a08941138057010201ec038801500fe009c03e81f705de3fcc7fd8fb51ff23ccc7f7820f05be110c1b083b3019e16bc7ca8ff50712062c14687268617007436385dd0e0a2502177c0b9002a009c185401d803a030406180b9283608cc00a8027067e0bbca2c830b854a07dc04442ef85de177444986c5010201f418585230e0616c2185c49911250bbe040807d0a4a08cc00e80c1018602e4a0d821f05de0cfc040807f00fa0c2c7dc901b202e142447288f906422322185c233003a030406180b92836087c177807d067e332402b808100f601c41858fc11f7e3c9c7de84450766033c1468406861708cc060833f044e087c00e80c30172506c1f382ab20450bbe060833f00fe01f480e904107ce3f12119c5dd05de08cc44288ab0b1908ce06085dd05de01fc03e88e908660d02044c21f044e08947f340058dda4e8a001c089046600141d788dd24fe17742bf82ef0186194c06080b9000608dc29c81b8846f18fc9dd4003804e083c06180b9090a000c47d893b122a0a842358ec28007000c11b8eb285e70ae499d400380fe0bcc040904900f601f42da85b300063efa179c2f30b6a16cc80c42f3a0ce16dc80f42378b6e3bca119c0890466001211ac07f00fa0ae418642338172177415582ef11b9022600283af0bba3aa487640058bba21cc0028e13000a022403f807d0bba) (q (ReplayFast.packedGroup 6 0x355c21b809909e6151c2a8854f1f72030a6abc6cd09320f4c1e584cc993f0c5c18d88e914d60c6c9c988e90a8e327c13ac7110e161bf4382870f284a09d421b4d43941232549838c6e804723a42a7854706260c6c42486cd2726126438893b9062e1c140118fb91d1a13346a18e1906ca355c35284051d06327a6abcd650e0a3a3424c86fd1c92327a6a1c5510a9e151c36684990e161bf428d85b11aae0d449748583203e4b142438cd323ad008e01188e90a8e4e4c27a831b193d345e6a88ad690273ef457e44898c5a313a011c8e90e220c6c26985470a7621249c9863509324ee4385870f09ea008c68b8d430912160c96d8e828913204c4fb89cf09122812820cbe326022aea409d01d0ab2204c42986d50d7a4424614501d95ea4c046314d4386260c6c9c988e90a8e14ec5838a0b1a862f1493b810d18e1350e3cd88070ab2325a68bcd1718a1008e424870b004616146a18d569a2f151c29d8d170b064d9436a8859100e15646204d179aae16942ee8ad7256e345a6a8cc4113aa4c1c61a4d438d4a212431a84990e224ee438586fd0e0a1c3c2d581e104ea07d47d985a51daa177456b8d17a5c23142475c7110e1e0fd42d54429854211b421448e990921b3424c871127721bf4387851d264e350c0318365203a23a427888cf1c9241046a848e9a03a345c24c87110a3a21246a1836500c64c9c36693b90e1e23ac47483cf05d63ecc0fa91f291d71264388851d1a860d9403193b90dfa1c3c4758e491df641060fa8fb291d71c44475501d90920c6c9c9901ca03f1c2c37e81d705d5407624c932709ea13bc64fc6330c56327a68bc3130e22345c18b927ca03704344fb5019a26e4eb280bc6bf1d6645927fdc9b1173e4c1c5e24ff58c563f9c5824bb18c562ec2424c317109218ac603484986260c6c9c9862b10913fc63158a089fdf18ac5824fed8c56266a264c3fd1962151c2b8847709913f9e4d6810d173521265828a0917862d94637810d055e0c844244fc58e224e427e0c6c50999132624c84c89f7f1a6c2664fbd98d24c544ff4fb98bd6458264fc9fb160a322c64f930718cd34d60a18d34972f2a945cb8bad13564c1c5dc4aa78d361a4c5534fb58d5a1e3c42891db0da61afc54784db150d2a9e35086a7154d03f607e81669e13046408f803095e718dc5794ccf8a623c22285c6c90a15149635c852487fb0ff4667425b8c62096a592c02b164900060c680009ed3110c8e24837879220da787c4fb1e1d0b5621e82d48a93149c2a44f4980f64c8a7a2c0cf251d3d0e274942c8127113c0494f3b80c2383a6d8c17f1b6136ee0bb8dba9e6701cc8de4285850a175a796c31727a529563168a549e4f1acca024db78dd636da790c365269d3c7e35892f0964b005c5924a778c6229da6abc6ef1aad3c7615d937c906f114441b4f1ba416238278cc1f903fa073ca14492181ba24820bec05322f900a60cf80f702fa00a247dc699242d173e2e788fb076247f22e7c5cf1e320ef41da8eec9e33434c1e18ee08b9f173c86a4f178a6218fc23b842c9e2b0f546a94d4986f2135c6a442098dde14b41044f138022190c7964f118b1e182a787c11f096d3c3631a93e89e17082c0ef4da79b4e1b4a263c3970d92124c2634f0989fe4aa227cc4f91aed20b626c882c9e0f190c6884f058c6e1de2781c6b723593bce27784ce8b9f173c8744eef8c0e4ea2775c59d1cce3a7a76dcc89028e282a76ccca70c8e32a276ac52b0c7e0ff421a4ecb88aa121a760c6c909993ace5f1810d13853aa631989ba84c3022c8888260906f15b441b45bd8bd216f274fc2b1059536860f79331214518866d082e682a30fac0a88620998b15d46624d278d62349a74cce991d523a7c5338eb3149e182453d4eb389a63acc728c7171ca13ace15385dd1d66287a172c33505720b9275cc6bf19571ab46554eb788d636ba759c58f03de24240fc8d72921307bc31986b10f121de48a487df22d2129c48490a29d533aa474f4eab83de3a4a754c2a11bf2290a406c80d08f13a7e2aa88dc9d3313545334acd8fde1acc56688469d2f01041be8747011d3a4e35987890dea1f7c3ce94510b393a465f08e8d85e23a2e27a8e14952b0ac454a4ac98c5a2b22744c6e924813a0e35b925d262d17862f086bd24613a0606e80a89cef4aec36a4e75886e14ac8cd842e880703cc2014149888a0522739c05300a2061a2cdc7790cfa166a735c633038939a62d2858525bd388631c862f1941385e8268e189a6734cc8c0416381ee058a6ddc0f7032e058a6d8c0dd1b33013c0524d8189a6476a285c4f30a1533de68e85a899eb1acc88f46538ca6416480882171e01194e3298eb3044a3fb2662c37912a9286e33e911292bf1c0c21b495383de441c163494189360e64266493b80a601340a0492998f6080e575892909a6080c6bb8c5a840717f435e8c830cf61aec33b84d9183a0e5c5a189410efa252c63f8605204e24ec1018a6f05364b224a5c6331fd5250640d879521464ef463f8a6f127718146b349298bfa1af464186bf169e19dc36b885110361e548518c7f0b0624a462d8e77021a06bc4f649299a8e4db408192771755245633a91da92173b2c96048e9879e17246b248e581020184985424f810211646dd423f847e3d2479d824f1e892196380870f06b1217e23b91388faf) (ReplayFast.packedGroup 6 0x422c0708fa2800306a41898317067a0002070c18f0a11000627785670aaa008c18d824d00020384135827305b206342e0886b0f6641ac2848f9e90d7403c7cb85098a121114905827a8f6706f4414878723ee088413d8e8702723ea22e0d06920163ec40de88c704f50b6686890cd031e14242228541101247dc13d8fac80031c1427787110ace06a43a290e70aaa0004868818f1f5a09ec8f28765219a1ecc28484450a81000638284ef0e22159c0d490e70b82034400082d91f520a1c8db844521850b66000870509de1c442b381a90e8a439c8f290b880030344143818d052e1c1427787110ace06a43a290e70aaa008c0978139099e1144000886b05b2479477a486b9dfa086c82a400181a20a1c0c682971e7609dc0e693f522b621ac16c8f8b20d605b400042d980ea142422282d9236e015c743486b9f6224148db45c1850e3d547a881391e4639bc06a91b7088a113410d8f531eae23947a045618ac2270a292c4930a4a17047604811882210ec13447fb82de1dcc3b7916922de48d21fed06d21e10b0e1f58aac8047008c27787050e22008c9bd8547196215c43a2800680471c4424c938f0045075e9968aa882bf040c8ea4023862e0c4c18d802307fa057c36486cd03ae2bd44fb8bb518c62c3c376838883af0b0c92981d70dda3fec55441d783ae270c55d8d2117c5075e677884509ae1b820afc3fd062e0c4c18d802309321c440af851f0a763f14161925309321c3c0eb8af515522b7c37688ca83af1fec4fb8bb503ae318a3fdcffb0dda1fec3c7881110a234845f18b9f0ab200142d191eb0a1631b4415c6bd04461b4a3fdc9b113c21bb426b93210b46476c9a5867903c217745028e0b1df621aa195c1010b11057e18d831302be35bc1fe832b15522ed42768ffa86570cac189831b02be35bc0a1831700461bb43fd89c3157620ac26984e9208120ae4e186ad0f5a1dd46a693ad17c51fee011832b0d5a0c4c18d86ed0f1e20440af8d6f0a761fec57a855909a6135c6a68ade8ff70cac189831b02be15442d881430046126441584d309d21bb49a591db0b4607845ab822f0d5a218491b890d0ef21fc43c7885106361bf43fd856113c2281473b8e4910d7165c7de482b8dda008c189831b0656168c0f086ad10c248dc0a1890d063e2d5c117815f0aa216c46b78499099a35343fd89f70ac2278426b901f26cd1fee35687ad0eea05c40b480830f230a5c13b432b86360c4c0af8d6f0a76050c1fe80231416325c5838bc50d661bb419587ad09a61dd46a693ad18e113b62748d4c82bf126426584f302bd0b0e5058b07178a31c40ebc6ed0d0507263568e39155105861508c0882bf1c4418988cf02be1264268831702c249f480f416189320c6c18984d10e221474975815f06ca018c9dc85b11f6602f404f816109321344388851d08ae121a0b0c7110e1e10da0afc499099613cc189849926ba05840af87110a3a13441b284570996050c1fe870b0dfa233c0eb85dd0b8e0b0c0e988fd03922c1c0118fb483930c5c189935d09a60ff401186b30391075e3888313119e0c5c24c935d0996134c0a183fd00461c3c90992dd03ae072627681c9194513b69ae84d310c21de491b885309da1b5c9d28a8089db2d9c5e2940b1811075e38787110626233c909935d160a1c4446784990996134c28e83e507fa2bf40eb86450f2220c4429919c83af0c4c18b833b07fa008c24c870b0dfa002c55f86a503ad09d619082fc83af2c1c5658af5239a22420b0c4990e22147418d831309a2132c1fe83170e161bf42d881610d524bac2768275119e20ac2c181d715fa0cec3fd82f51f562a623fdc5f10ff509d61e78397079209d48b344ed89320c4c9ae84ed09960ff401184e909a6445c63844ed8d661c2c37e849906260c6c2d886a90e22132c269814307fa0c5c01184ed09e6233c2c18bbb1c5a1acc08692a1135d13b625186b305620e24276856110d624322b0c321133d13b64e0901713150ff61fe84678d8a12642a384ed09950ff6189831b07fa008c18b846715520c5c189831b00460ff4233871127062e7c382871108ce26c424c88971d1a158244bc10d270a1a045c88bb5059205bc3cd8f1f02ea050c403841b112e147a2b0c10d270a1acc37a87ad07121e743fa82af059a158459b816f03c20de40a188eb1621119e382871108cd21265e783731791119e9c188490dda119c56f86b1181b0a840024467955a2acc55786b10f121f7c2338aab1ada35540b28ab5156e17746624467a0a2204423384d50ab921269c18848958b26cc26a89b890931acc3768e8d103a21242d188610f3e270ca2b899f0c0623a69fc8a0490930ac435986ed07121bd48b887bf1d661b841a343fd8e0a207418b83130636008c27a83fc89931a9431043fd90921c4438283fd0c0613242ee8c0d15762bd44748d7d158930362ee8c0c94ab0ac40f78a54981b1acc9ae8c0d197a32346508c2705423a2265ed35d1d5530367558bfe87fb1c444248cbd07fa1b1424c839d09991a0e086868290931c140b285dd1ada2124606935d1a2e3aac5dd4d1785421acc0024c0d95fa23a635782a1000a2aa2424cabb02ca17746b68e8d163a4d745ff8c0d03de168c5ba40238e0a212474688e90a8e0c6c9c986350046345c6284c9f8c5630ca011c711004623a4424870f193e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a42fe828d90ea46820b4c711062e0c4c18d80e10046000408184d309760a345c986eb056e0a840b442b786260c6c081871109a612ec000828d153e18ac7f3428d89ae26a40868aa284e714ec332855a845715e423c40e18206268454d810d23aa2daa000c02306360c4c00082c304560384139828d268a040c6a3925305fa164435f8321056e1c3c21889ed13c212342538c1f068e1e5c42285dd0f6e078456685950ae6169c4ff447b8c6a2112218c59106420adc23d87a10f6e214421845918642224217ec1031a8e2c1c638810d14150a3607082c304e60c8415b822b00460c6c1468b0705921e4c91b8edb05f90a3607082c304e6008c189934506361ab4146859106422624575814705fa1eac3d386f50f6e22f22c8c6bf06421b4c42887a705fa26240a38aea851b0c8415b82c90f261e743ca879f10b61edc218427381c20c4c388822b04e62f1435f828d15520abc86b88950bf62e1a146c0e106260c6c1158273178a008c38792530d7e4d145d58aa913622e7c1578eb5091a435c1c487930e4a17742c885730b4a2eea139c3130636040c6a3828c81c30384189831b004609ca45ec663068908ae070802306360c4c1158273962e2d3c4cf8a99028e09cc3c0d27726521e6a139c1031a8e09ca115c2c300460c6c11583210f0222464c48aeb028e1e963d282fc8f030c843a98781054222f41a294570f72180c3d188e88f030c8423d87b70f6911ee15b87950f4e0b2417e8103028e351c463422b8ea61774161800100460c4c382934515521acc23d8d6d0c062e1c5df8207054208ac3158bc284571bd46ad8781078608aa23dcbbb0d6607bc98e91690ff61de2220c05f028109ae60b89cf1596170460e40e18002134c6bb87051d1a11ec376800109a60c6c388870f04d627845058989112e17f448489ff01c215c4267913d0a2d0386161831b05421c147468a0b08f61bb436680e113aa18d40b440e18046038478b426b88f6008c44888c7028e1c147468313063606a48dd86ed0002134c1358b0715be136425384a50bfa2b2c467853b0a1e110440186350c66214c56b8afd276a3492467c7110e0a15c426783cb1fb109ae448800109a61c14746925308f61bb41618711021a31c42fe82a104d615c42328d5b119718ac637426b9122043449883170626000426981a904d6152c0da80ca918f316c0868aea916f18d44ea489793c213644e74791845e1e42448c02306361c14746847b0586494c2aa8891112e1bb45758fef1a65225e37682b1059249c43cd87752302316c64489290712198c86b48919312220e150927090d7268c6b682d9135511ee18988f7035200042698313062e09ac0da847a8ff718cc5dd447b88f6152c0d480ca8f670a34166447b8352000426987110e0a15c4873874508f6133a094c013003e017c0944509a5d23ac2161c2c30002134c6bb43f18c062f7416cc6331d550b0e18b8be3062e0c4c18d802300020b645f684d30e221c142b8870b0dfa0b0c36287531d1a177426783f107960d4460d86030a12270c2e08b7116ea477c58445098d622c1455a8ac915550b0e18b83130636008c0008bed049a0b0c28487b3226a2ae446b91810ee645a49ec47b389b22da455585c1828e043480c42c3862e0c4c18d802300020b645f684d30e0a333c161451787961692161c7050e2215c438784cf227a0f2c2d286eb0d62475c3d687750ffa2de44e18147275a33941618b048a13270426c89b285b314ec011831b06260c5c16c444596124dbc54d43fd8d9e0bd216cc9c316f22aec5f68eb3028e1fea070c51722b62e9a000c317062613bc0d480e104d60002138ce9115722fac46b83fc84d71b340308063099a0cf435382e8800306a4382871109de00042b8854b036a038418d84f91d1a032c4b58931116e4c0444140e189de1c443828001036a15c42a5831300460c6c0d491bb062e0cec0708329025e04e46a3826b04e20a347ae8e7d1eb63e1413d91510e7250dc7be428d955226c40868b9e84e309c413983211faa433c7d68edd04f6454439c9437219509ce54c899f021a2d12138cf5d1eee15841908147169d09ae13288d911b6032a070c70503520cec27787110ae214ec8dd80e116f22c5c5548bc513620abc92f86bf230a040c13540e189de0384138832124be3b6c7ea427189de2d3c54c899f028e3f547e987fb025e09ae0868d470dc1038627780e1025e351c132cbed15762f8c75983fc81c33f4c84f8561028e2fb2000c31300460c6c0d491bb09de00047e980e10626470400084ef0626008c18d81a9237603841328fcb1faa0a341388f331e6203b418b8a6b025e04e43a28fe31eba3e446648e8f287201648f280cf23ee09ac7ee412982420502070c31300460c6c0d491bb09de00047e9831300460c6c0d491bb09de0004070831300460c6c0d491bb09de00041398fcf01aa04a47ea82df04363f0a094c31300460c6c0d491bb09de00041398f9100b21b341678317063e064409481b514d647dc3a28fe3099e0fc422882eb23ca3cec7ee8fcb088a255a139c4ef0626008c18d81a9237600047e7831706763f541438fd3036a29ac09781390e8a3f8c6648f5d1f223a3c8f288e100b203547ee91f700f209ae222921481c304e4747400180021c1427787110ace06a43a290e70aaa0c5c8f28b892126) (ReplayFast.packedGroup 6 0x2b642468377234d17b619087a4882f008c18983170e0a105c5b68ab10dda20742ee860305b22f9a20bc70504e6000401183130e22105c6aa8e8d103a177430185ed17422d1c63983210bf517b62f68ba316920a84939927102be31522f6c6b30c6630346be8b7c882f1c1455086ed1d1a20745468603064217b45714273862e008c18d8273136e25fc00289eb0626269c3828e8d103a264c30183210bf62792139c00500020c6c382841704e63a344fa42738e0a0c4c18d8005082e198c37582731aaa26bc2fb89fd0c6607bc2d142738e0a0c5c18d800504e6105c33186b30daa273415085ff1d12281a36ac7051d1a105a331ce8d130d105e382831706260c6c000800504e6105c4d48981132a27d4190881d0c0627bc2fdc2a11041105e382831706260c6c00282730dd6105c4c3897912ee20741908603130617b6150863321fd105e18d8005082e267418d80050e0a0c5c1898273135e0c8435986eb0542447c2cac62b140d105e3828317063600141398d55103a177430184168a1f0b644cb44178d660c6c20b89c905423a244fd44178dd60b62139c6eb12f6270440e85dd0c0605ce7548eab137505a635f90d6800b05cc0b4827305621bb40028001004649dc3c9916f246e105c287859521ae19e4494814722e233e4289861b192916562fd81728a1f49dc3ce885b2211105e000831b13ee05a4002827324ee1e7442d910902e71c445de8169000a09cc93b879b0eea05cc011850f2302105a287c00502d205cc18d92f904e60ac4376917124ee1e7442d89c50c6627642fb872f13b5105e97c8c5a85fb11ac337417385fa00040b48273000a008c93b879d10b605cc20b8147183217dc3978c74882f05a4002827324ee1e7442d82fd00020c6c4e385f70e5e27c20b9c0010636105c0b989f6882f05a400282730562008c49485fd21ad05ce0b4800504e649dc3c982b10f361dd48b782fd0dda0004388917102e6020c61188950a1e105c6728c628a1f05a4002827324ee1e4c158916f0002008c18d8711112a3544388870f1cd232e42ee83e5279e435a17ec001191a18cc0b48273000a3872139c2fd092605a4189800104e6008c5d086eb000a1c4444a8b7f0bf60c9431a8b8b09d21cc2192c6ad25350bf60b48313000209cc0118ba10dd60014356870f172a4af45bd82fd0bba0c945d6863325350c961898605175e1af45d8913085fb2ec4356878f0ef221448b487f1059a4c940f085ad175909ce17e8313064600140b4827309ae0c945cc86bd0bda0a84937432586260c8c00281690636000417e827316f61b3c2fb894b172d0bf6191831302d2001418b92f916d509ce1398349253a1edc33d911a84e7495c33192570dae216440382fc82d30c4c554800100461b3c00286ad0e1e1bb41398ae106462b640b487ed109e2184878917b0c662bb4446859482d31c440118001000a05a4139832315c22b6424681470d5a45bc672850f07ca14ec19288510ee238e40b98083082e32e45684325864a1b5491543258d9e45ec19246d5872e16563978aee864b4f9c36b43238e222ef2139c02315d60c5c00281690dda1ab48c08d330ee61ddc3ba87f110321ef41918abb068e0d24190827315be34c454c432389ae43c20b4c31b1311042e0718124800b0014135802315d62b7c002831b131205a40a380010d9e09ac002810b22f61bb4388870f0bfa476c36b88510ee21fbc400891f19ca104c1f28ad702e2020c21a410b84d60004002810b180a2bd2085c26b0002001418d810b203a2602085c00500462bac18b8005157605a4002826b15be0c6c12689891162042c0a385950dae38c4428885910b60c8c19287711002201c3df817119ca15741a480d11021165600285f90bda2bf42fb8b0084d71c440af400582061c448ea800506360c5c759400582d2040c35680230e2209ac9e18595021a001436a8431028e3fac62a47918c662cf236ac023020605a413587112786165408680050daa18cc62a46d580020c6c36a81ef10251b563c2879d10b61b5424586790a161b4c2fc85ed18c91b563c2879322de051c8b985130c36350a002c70f04d605a437680230e22040c9e186d50b46078439285950d5a38e4428810d000a10c40a3882b18ad1b560b486d503c246943c2472f8d7a17b436946d58e1e09ac36a87258c0a3bea36ac595021a040c135871127861b5431585ed18d51b5638893c30c5646843dc88530da61af46354665a00e41dc10a90388b2b040c000831b0e22165426984bb13ee135c4f04595863609ac2ca86d70daa1af450285f70bf227fa2fbc70f1119165618d8169004627b4158810310a21e543c281e106360004388870f23aa2784a2b87250bba16b2135c1690562040c000802306361c448ea85950cca09ac08689cf13da12342fb89ff0c021c9624692af03c211842c18d4324ca28122fbc5f70e5e4d3217fc58308c109ae388810323aa0c6c4f080230e22040c8ea8c5b0b2a05a4011831b0e22040c8ea814705fe17ec13542ff85621b5c957885110b607843b887a70f7e05c417f834901061e42332c0010636406c00087110206475463145958d9e0004388810323aa47aa2c8d409068d10c637680050b461bd45ab829703c21ddc1178277010605c217ec6650ab90b0e31591da856f18ac4d6416986260c6c388831701c2)) (q (ReplayFast.packedGroup 6 0x162fa8eaa80030c6c38880050122011c0008bbd13bd000604883130636001402389af0dda03f4501826b01a200044fe85e31d550006068809106260c6c0028047135e1bb413586890122011c002831b012e274c068802313d612341358313135e0ac400089f501fa280c3598461140e1a8c94391191116273429d86191339025e13586b30122001418d8047062626bc37680d110c21f4407e8a030e221c3c2d685dd140e191c44f80971ca903460488047000a0c6c2ca404780020014011809104d60c4c0238bb30e2203445de8c6081a3170463c4047800a008c04880e104d60c4c0688047234a041a023c0e1234a09ac0708313008e051c002809101a2043425180010636008c07e8eb505920b3458a82ad03c207bc5cb81730fee1efc3bb8347069205d418f8297010609dc6f982e882e71234359870f21e2134c26a8b850b5616b4758913d1782456c1e5853b2232334c5c7404784d6034408684a3000a0c6c01180910d660c4c9d687730ede1ddc8b487f122de48dc08386eb0dea3fec74f804719f1041e9ec8ba881a30c8c0028c710123038413583130e221c141269383020e05cc1328091173e1c1418b831304d603843889383020e05cc132824d01223a340a386e10b2102462e0810d091a1bac35982710f361e743ca87750fea1bd43db8175275a43c4256834901a2134c26a8041083a385404888af0e8247dc13d812f027239c2138c10d1d6a0b3474681ef162235b430d8b0a84cb05cc37580e106361c1418980fd04d63a3440e85dd04ca09c44c68d6d0a1d09c637582710a4a21aa138c9cb1ada0b644fc42658e0a3a34070831b0e220c4c07e938304ca09c43db899f05420d1419089b084e305cc246839f0e0a207474686eb06360c4c07e826b0d661e3c30682b70f2a1acc158878503c211842b988471fda1b043158a0084cb276c4d28525132105ce070802306361c1418980fd02e6269c4f38e8d0a4a264a0b9c711062603f49c180e1004605cc5c98c570e0a3a342928b3882e703840118705062609ac0868e8d11062c34087c2a124e5041e011800106361c14388831301fa4e0c070826b020e31d45d089e318a64f643c9879f27f23a345a341078e224e0c5da86eb0e0a05cc4eb89f1091a041c746899524ee1e4c3cf93f8820f21e443b82b10d66043c0838e8d132a1b0419093f90f421e8c3ca87a7108e1ee498e91030afa15ec2bc87210f0e36241a241738e0a051c2e08c5d1d1a2ceca0587a90f464fe2070c26b01fa0014000802306360c4c18b87110e0a1c3c0708b6f17ca26e45fa8bf1028e4e0c5ed810d02e62fbc6b693d9021a12343c9879b22de1dd43fa8ce51a1612b41f28083086a21220b9c57503de178c3198eea81c30384011831717d9038618b800501c205cc1918be082e7038418b871127062f8a070c48d0dd6000418b831b04d603f4189870501c2134c26a82650d8a1b7c2ee82710b822b146b6817284e32dcc5b48e8d1ada2c245b882af0d8209d2132c005062e3022070c3170636008c1268313000a128c388870501c23a34138913481c30384251826481c3268407084451f5e43c2135c31704d62aea13ac633110d09ae388831301fa09ac9c1800100460c5c2f687051d1a09d437586ed154109d6150865727421e9c2fd842915c22a3c0a3827488530a841a487b90f46198c6b684310852135456f466395224fe457b44319582051c218465785422a8c54f83490f6e41443198aa51ada2a7430dc4d5085117ee35786331c7117b6189831b12f203f44c2826b0e0a0a8474689770a7b0c8459893f88a4b0c847d093f888632a7455585ed150d105e3578c848827139c49a426b800a2c1a07ec00501fa2c1c18b800501fa09ac604427389d224d2135c32304d5011e24690f11b66339425684d50a7a186c2098599008e3d1a135c26b0002001401180fd04e60c4c387841717662ea45ce91a3091a1bac35987950fde1e3c16690f1095a13542cc8b85111a2ee220bd2770f361dd40b78147191109ae00280fd04e604341358c7087e318cc63440fd8a4a03f413984170dd60c5c3888705086217ec081810d1c7e20742ee83f08bf749dc3cd8775230110c620b82730a4a051c07e87810e22040c71f80fd04e6043420b8525028e1acc38285fb0c063a3421885ed0f2117ee382881c8a4b03f420b800106260c5c382870f0a4a195c33186eb103a177430185fa8cc71bac40e8d550bba180c21482d91701195e5b786eb1aaa2da423686b3252239ac5b8452581fa105c37586c906260c5c38284d30dbe1774301852505b22dc22fdc2d91759149638286c909a61b7c30180fd082e0c4c37586b305421fec9d140fd882e1bac364800106260c5c38280fd15462a6c29284d30dbe180c55285f785421abc31993a28a4b2a6c6aa8429153903f620b8273028e1c146aa831701fa2aac2f68e8d150d03f620b82730002008c18d8313062e1c1407e85250bee2ad2292c31706260c6c011800104e6105c07e87050a4a2bb42fbc6031039149618b83130636008c00082730e0a105c0a380fd08521b2426986df0c0617b47468a9081fb1c4407e85250d5e18cc6064525956613549c18aae81fb2aec2c781470e0a1b24388870b0dfa17dc24984e71c7e3f0432b876b0a4a50642e480fd1f6e3f0c10b81331d1d17de35786eb0852) (q (ReplayFast.packedGroup 6 0x32524bfcc6d09ae32424bdcb5309ae2cfa4bcc98f0c5e266a4b5cb5909ae2d12469c8d3145218b451648d38c6218ec5ad481191a620424b3c6e916c9230e36488c29213242413c44af821a12ba472c0dd04f91fde4728d4c8cff19fc522862f149519fe318863d181d10c6321843089531fdc33f84a892cb1bb43748a3692b30c6c78148eb91d6409a4abc635193d251e0188877128d242e24e890a92ab18dc31a8a5682b3045c0ac49518a661c648b1494d8c8224f2287ccb125d6143a4a1c62b0c6e29f2498c62b0c6a3122493c6e91949248e35e8a7e923f13cc969490da6aa135c528490b8d9a4eda484d2ff04f924164248d6a91ff042c0a043238b0a0c8a47ec0bf019206e2475c06707bd23a6293871283f700bc00d81fa91671bb445948e5892a14a470b48db85720cd44858d7a898f139426348d989ca12da25ac6b90d521bec25a48d79c42311a46ac3390195233e000827e892f14d42598535092e222c25d48c784f2164413e48338d46130c2e8450f8a8e20ca130c63d04c108ce31b823282b3056428748c59c124bb245ec6e9194122ce3748bb691630e5c7a148ad8936221a453c54704e1228e3578e4e91430d442e347ff82063502289c7ff0a25224608193be882322444508411081e3d2a450d0a508363d32448cf4f216e105485347f1a63a0784965810e8a130c6c3f8429d853a369a054c0df0151004e00985088eef004c3bb46578026195a250c01309410cae009832a8bdb004c2f645fb802617ea3c8c0130f2105f6009817c9117004c7844889802633da127c013049d16260098588910f004c4444883802647920ecc01303b121ee0098dc890f3004c968487780263472061c013018521d600993e490d7004c8b540078026001a0d5c013035521260098fb288e7004c23942c180260b0241cc01327c520ae0098dbc9043004c707481d8026336240cc0131465032e00980ca88eb004c23a4031802600c2408c0132215200641788268c2f3c1c21142d98bea0b621a2c345045e0a5c30b47fb8e5e476a3fbce0b0cf24dd218cc37909fe19dc33c831912a9164e2cc8593255d1fd625391708fe3190c050827e8fdb135c8ed47ab828e022c7924745949e4ef4565472f8dd230b22f5c3152175169e30785a68bcb0c546a2453f8ad214fc579455b8bd2081c6d6449f802633cc6978241093d120616f886e888303b49a443fd86ba0df21f0c5f120950aae85890390b76431a031c6a71f7d004e96d801300c505a63218404825318d48ed40c78d7e3692009c1b70025031618a90b280bf179402f406186424dac881401380261b34094801305e2259c062806112b1017e35e805e8177191c582406191fe0a84397885b0f7e4b6c0098061068a0c7c05d82ea818b4b6c00986cb018a181481640c5929a23fc15081290026031417888ff018e22b40f783450f6e048640d879528a2428a063c6331fd622ca062c01325b6018418f92c101771a9c1f0401380264b6a02fc62b0c8e369a00fc2af02d1004e094812f002604f4240401380be007c46a88ff018a02ec0dc8555025204f415083490f72214ca138927018e004c49140c78c0e031a087c31b021d007e00f81af00c5043e05086430501023618d8641231d018e2f5806309e64584915405f888206bc8a0401f87fa128c46a88ff018a02ec08789670a0606e42aa82a10027004c00f812101760aac046806100be081c7b1405f80c2017c1038f991d4240a4078803709c21fe43d891e10e7249140e5c0b100d1043e46a844111fe031405d81b9039621ec08788a689ff18e46a4444185ea04a21fec3fd02510f86031833f89e64e6a094c4ff0e8a250c19f812925b6018c030805f09e648ac220853b0206228c2f584cd11f6231435f82af1d6a435c3cd85dd100e0f84232855a8e8b4b6c06280bb09f6110408e81b889ff13fc96d852f11290cfe19f896689ff4b6c27f87aa82534b6c27984a30e8a04a40d78fb88f5706bc094433f80c20cfc47d940326b629ca19fc0bb055623fc0628061067e235415088a0818f031c03180610d8645523d4c52f0ae11e9631586470cd11d3e24a874e860b1aa418293de8f4737946ad47a19e3e0b2434086871a9d1e5e2de88390cd51e4635b86f127a24a023c0c04b00dd1dde03e924c8ee7383407fc5f501fd1dbe12482808aff0e942bf4731a1c643bc1d090f680cf019c08546e180e601e479746d59ab24912344c00312a20dec4b24663881a101232bc6cd099a3ac434f86a70bd9186e1ae861a8bdb251c57f40679bbe17b4033461b80ba112c90846199d62450a2fdcf09096d0e062538045070117b60e6820f009a17b2250c6ef0d52127e250849f0061019e0e6806686571a8c19545ed839a47422f1c64310bd16c602681fc8b2b47bc2d5459180a207f22bac6ed178908ee0e0828b04751586359810d22fd149630484468a1f1284080450980fe44fa256c19d060216c2243c0bd0192121a222c561136110c635c8a3488530c4418343238a1244f2174c4d909ae292215bc05f00da032a13bcc8d04eb07ac8f442718932132a135d15304f5099674c8a5e82e73da47138b60820f067c22c918d005a4c6a07ec69b0d4a174a070c0a10c864b7a068c0d1188a18f453c40d18c7618e452d409783de17d454a40918e621a8c9ca404782861642011c4fb23e1) (ReplayFast.packedGroup 6 0x1f7c26d89ab119a2cb212bc06102aa1ba42fe9175041325ac8ed41558c5a18bc5974061936e2c142fe945303d226dc58282af0bfa1afc10490d7020605540308973021a12a20aac1af00c301844db8209160a1afc2fe86d310a21e54427879f02aa4e9c51f4061936e08240308b050d7e17f43698853055e435c08188510f2a4c740f0801109fa216440385930b36095c2fe926e8b3718a45388973260e298c7bc84b70cfe136c4f04593936e082458286bf0bfa1b4c15790d7020621443ca80111d724e9c538897314da4c1c2768a6289fb1ab451f8bf3137e4c1c5ef8f7917aa3cfc2768be880c31afc2fe86d310a21e5410489b7160a0abc86b810300c206bc27e89fb26de351c63344fd855e17f435f90d702061b4c4288795209625cc9b784a99a8e298a030c9b7041212a458284fd055e17f435f90d702061b4c428879500c200442c989fb26de474c63345938bfa412c5388973260e474c53144fd8d7e17f436988510f2a213c3cf815480c326dc1048b0509521b64030801109f9018636c85fd28a61afc369885b0f7e21443d3879500c217f44b28eb8895326dc2548bfa89ff1b4c42888531036166a254c9b7041228fc2fe904b1609127e03f849780f63932104c49f041226dc35f85fd160a0abc254849721ae4a145044497855e1afc2fe849709a6435c39591c2895326dc58282af0412127c35f85fd0da6435c4288795095213fc0868a0289ff27ec35f85fd0da621443ca89fd160912a635f85fd160a0abc9d890d6893f26dc104849f0d7e17f436988510f2a2c142c986350d7e17f436988510f2a12a224fc49f0d7e17f436988510f2a26dc50d449f89fe26dc10486bf0bfa1b4c4288795160a127c31a8592893f1afc2fe86d310a21e544db8b05093e3ad227fc2090d7e17f436988510f2a13fc254459393a24dbc61944ff89fe190435f85fd0da621443ca89b7160a3ad4081945303c2216440386cf096e269c75c86eb0e5e4afc61c84db254912de27d85ab0d4612da27fc209136e475c27ec6bf0bfa1b4c4288795160a3ad40818419095320e475c449f820610662748d40841326dc35f85fd14be1b4c428885b0f2a1efc10487f1160908264db8c4f0c6a17f41048eb9275613f49ae43e786e61cba104c9b714be1afc2fe86d310a21e54507885b0f7e1e9c18d86cf22ea0f9c3208209187a30cc26b8b0528a610640f086f3248e29645c685eb1871106648c8a72841318d420c83e70bfa1b3c75c8209257d10668ba86bf0832135c35f85fd0da621443f789b70d9e2c149d284a906e61cbc27982f5118910662fe88b287cf45d44db8a5f0d7e17f436988510f2a283c1f38c3308322c143148c3d09ae246462186bf0bfa1b4c42d87bf10b2201c42887a706360abca29859303c234b49238916883326dc1f38c3d22ea30cc26b86bf0bfa1b4c4288795141e29f21f3d175136e1afc2fe86d310a2206c42983e71916317c31c83790b350f9e52f89b709fe1afc2fe86d310a21e54507917513062c1431c84d707ce18a435f85fd0da6216c3df8859100e21443d3831b28a607849238bb7093e276c69684190ab913fe8ba86bf0bfa13fc26b88b38b3e32aa27fc9b70d7e17f436988510f2a283c42c8807124a13fc4a488b325da2c12492d1750d7e17f436988510f2a283c582892514e71afc5394a7d960a30f448c8c430d7e17f43698859100e4e946db86ed122f276c24f8b8c916722cc24f891694e717f43698859100e4bb49ae93ab093e325252fc9b7180d296626b848d15e215cc2d54a5780fe01ec13f4a5183c2514a4c2c6051309293697592c2934f190400089a6949718ac9f642098c82000435b82088bd7190435b85ea80ab01ac02a4a478e221c3c9fb416f8ab234d40b74497861a3f5c24b4a378dd24d5a51ac62b195528ce31f91f3284928a60508d1a9437351c507d3691609281e0818324936f17f4374862b1d7105562fe8155274e26da4c1c98318cd280e63389fd83de4c724fcc6ad029718ac0a549f58d5a1de2395c1e102063de20aac6bf263a1cac10a815493d749e4443410fa51a043a4c5c605131517ae38d85ea93cf0f4c30849e58bfa0b0e37482c293c71ba475c41eb83de07ac50749e194e24a9452c4061a63e01824edc5fd18ee31f418c8c388c6318c43178a24939f09047ce4757819e1d5a0aec02502b90c8e2c18322939b1acca2048338d9220ca2f5c6f10bd50c6626b83188c2f14e430b49c18cea27021b8c60506e1230e30288c28bcb14b42f249cb805a2c924e4c5850cd91b8603a86e0938f486400b922d0dfa1bec37886ef0092012c91749c58d6638e24e1c6e91c81166e357859a8813141420440b78c5602da3abc0410ead0546317815093831bcc50d45158c5614524ddc6b32665168e37685a285d30ba452649b98d8a3c82030c061176d219e2848867228d26de1908a36936711a488242e9948e0ba426d8a5e93630e642ed49ada6ba476a4d5ceb916a126a637686e912ca344c4d6808b1719269e38d942a893f14b42f2809b0ab214ec24f49a38e021c1413c49a184de35fa4ceca8f09ae2a2a4cbd26306e126469ce8c94931b2d4459e8a91260e265a4c5d387130b083446140fd8d4e1a6c00580fc930718e461948398dd2259c2cf90f326de28220aec313005a005c41c815d01952606374859f09ae)))) (q (q (ReplayFast.packedGroup 6 0x17f40b18a8f21e61fb20b1c10d260e0c943748b54811302dc03085fd0d9e266c4c789950c56135c23586d70b66486c42b83170c820a5c39680890f4a1c944cc40b7810e17f435686bf0da6214c05b89570b3e1de205bc5fd0d7e1b4c4288795018e4dbc45b80c70bfa1afc36988510f2a4dbc03080b70e32214c15786b70d5a4ef40b18973062e19043ff8f3f13d1058e2fe89e2816f17f435f8087016e255c45940b78bfa1afc36988510f2a031c9b788b7018e17f435f86d310a21e549b789d5018e17f435f86d310a21e549b78859100e214c3569379016e27ca063cb050c5617f435f90f3195502de26b83ae810f031c03087fb09f617f427c80c7125a1e8c2698d69016e2d34030938d12f60d042d584b70d4a16142c38163010e222a4bdc5fd140e291a05bca8f15122a4c58280b7151924b635f84fb09a635a42fe86d310a21e544bd892d0d7e1b4c4288795274e4e345368caa92f71afc2698d690bfa2c145738a34925b1184351892c89f7031c03084fb0ff70c5c32084610d4616142c381dc85870b0c58241dd9e1e25ec0ee44fb8bfa031c9c68a1314e613ec6b48a6d23b51e8e30281c28b674e3435686d710a216cc5398a2d139a28922d9ca0d146e2c120eec4fb0bf5031e06386410d9e4b62044c28104f238cc43791f30111031e27c87fb0f460a5c2fe86ad018e136c39781dd163e16cc6d741dd89b61cbc0ee8eb8818f13e423f87fb0f4602a414b85fd018e28445138b2d132a2c8c0f4846901163ce2508c4d30d7e1b4c4288795274e4d5450b40c79436297c5478a7d018d1fee2fe84f9271a293427487fa8f4713e42fe84e9271a1e8c3fd8a11142f285c26d872f1d72288a50bca270d7e39fc75c81030dd635345344a1189f211fc2fe829b03d235cc7fe8a1109b63ae42d94a119ae6284475c8b22942335cc2348a288ff711fc5398a110ff611b472991da9423289c5248a53274a11a472947a388fe17f43568a4d143629f43d1829b1422136c50b4a7d88d24fbc5614a7383d23c9a526c5fd1427284c5264a5f8c6a2b4252cc6410501293687991da948b47646554a419d722d12514ceb91659286e56884db1579283e356878f0dd2313a501cc2308d231020eec6350c6e077452249fd833e032a4fdcc5909b21cba210c675084127966f9929293c3092c45646238e62255c3118b4108f231aa4d9cbe314ce30d44d98c1693b7246451849b78c1e16a24d5c7190ffd269e31593c69343064c78d498d843e40a2239c473086d128643b84a0931717d4896498380fe01ec05c8e5a92f701fc456489f8542227a482c637120925e62fa8a7886cf074c1b3494980a2268205bc579016d2496246884691a7476c4698caa816f191c1f5846b016d20061f58800913f0a6c520432b8d4a0caa400c89f100216f248cd427266a16f248bc2a10fb1241614d8da681c314e407048e98c6e2b4a46cc62b24492136357884c8ce70fac33947f18cee1fc2469c6bd0d7e25ea0eec4db14a5058e46c81dd26ee234c0b148d9a2b206740b148d3848a0676183819d22b1233631b863314f1231647e92b091834b8c21a48bf8dde42ea398d26918dd15fe2bf9371117e437c1d490d88aff1cc42bf90dd0756435245fc3b5074643aa456d43504f1229e75c8b5e8b6b43ec2da48398e2a1b8a408c36509a11ffe37788e88fe31abc97347ad8c8e3272318c4cb079e1342266d3f10da50d461a884cc8abb1bec37786f90aba02122d9c5b3163d162636485890bb5164e3188593078e0eec1e08ee28e5749e445680308cff03c4a0788e08c63164c31883bd076a3be2318cee70786437a2f5c4b30e1a16aa2dbc32308c1164e2c985b7076e0ee477f45b79dee0efc87b45b5982211ac61041df83be004c2ed45b388d62c8a2cdc59b0b6a16dc85a459ba06616cc81f4593a1c643741e28ee484a73fa479e82532029157621b87d48ab300dc01a800889fb1a8c34c8810881715141fb83a1081512a60758484845b1df411644398d9a13bc453435589d6143a1a3c87712090a7e35e897e84d318d459941558c6e32aa030c06116ca018413485fd053e06bc0aa429f8c561ba414f4333a3b62d1426c8b26861b151c658849914990a7e655867b133e2a641c48b4484d313e40aa425786aa0c920b8c30d1ef24e5408c811f10ed055612b817102aa01842fe86e90d9e0b0c59093b512f61af451a425782e2018437485fd04d2095c4ce862d1d5509a60b8815500c21ba42fe86ad0dae21443c786290c5a234c5a8898d14522cf20b8c27302ab0554374806102e22794254862f00c21ab43c4872d0d9e2c842fe8cab0d7a25ec1b886450cd63c341508b1a82e317f403091750dd205c431891db09a61ffc35687ad0eea0c945448977267a28320b8c5fd00c205540b88269050f134c6a042698dd2040c3158cab064a1af45478a9309b6262c54341958206101a0b8c24d0bfa01848ba86e923b61b5c317897910a2216442d8b19165a230445f8a890ee2201c3df8559068e0d242ae853b087e0654143829f07d210e495a873d09fa04241348171028643845958147066513f636b88510ee24a0c01f817489532ca426b8b2c84af4ce459e415580c2055437485fd04ae12a48ed898d1d562672254c0610dd205542fe91db09521ba454c8b2709260c9408188d889531ba435681550f12) (q (ReplayFast.packedGroup 6 0x95c094805506220bf40f78319188230d462784d70aee18b43f9431983de388418c85770fe6444c35f82e312d50c6664a831918dd0c4612b8055188e22f46468c691c421fb215fc2570252015415f829f1fd63884244429f988e22f46468e2123b63ae465584db16be1af414f8c26857f35447108feb117a0afc4ff42578252252c09481b300aa311c71088bd13fe095c45e82bf857e31a217ec2fd05f62e440f785a285fb18e46208b91186a07bc85542fb8c723faa14fc8b11939055e8eb8caa82a70de456f412980aa2bf456b81b715ea17e418c8adf0c7204a455490f305c617e431c8a4482531ab43768e3923b632ac42884db23b234944588aca822f27043f88caa818f1b643c740a986f20dd460b4089a8aa3caa043c1ef1609015602a858308c2021c26980550112160c24985ea810f01549c680890b06021c2fe936d1359022602a87a3018e4e3405480890bfa108c9ae86ad0f1e1de4655883b22d219ec4d984d90e89031e04380890bfa4e342b9938d05f60b92044c0550f46021c05485fd271a0bf426980890a1e47d2044d38d0d5a27ec655867b112e1e3c41d89b30712022202ac12902a60c6c32080c70152021c08b8153010e04a406384610d4608d415c805502ae21da0a9c0c702524f141b88129002217f41888340818f04a48ba86cf06e202a42fe8129018e054a14ec09b266d054e9c6801126ba476c36782e9178e0ccc14f829c822f260c4f284610d2e1a94351805510ee045c0a9836880ab026c08d805486e306bc09442fb89de143a172d3ab23b5077602789e082530bec2fe86ad02520b94203940702064eac192878f10a23492094c2fb092604a426980a9271a17ac4c185870b0a0cd2094c12905f60dc42fe86d710a2124c44a84e50e1a1c442f58a0f0b0e16140ee938c82530bec1b885fd280e4eac094437185f60b9627482e4866b124c27485fa85f70bec19a8981053e17f425b8caa86d30cf41754335810e0bec269850f0bfa12dc19a42fb8bfa0bec4ab8fef126202dc35e86351b9627421a7ceb315750cd69d58cab0d7a281458082bf18d90bf68ed86750d021ba4879859f05fa12bc5044311853e243418843338e62136488a4311930232aa17dc91505f50bf6368885119fa283c1f3859e85f733f437490f30b3e02dc504420984160baa054c1ad015208241b8839724b648aa104c0a90666021c188833505f6082432082a308c2161c1b4420985f60a5c0438311066a06dc2fe820885f702a4199808706220cd49ae85fd05f64e3417e8851080e040c1928d2486670c441a7808706220cd417d833289931a8c34e84c88667021c18881b706660a7c19a935d0bfa24346554333810e0c4419a81b70bfa0ccc17dc641062e0bec13c4333866a0cca104d38d05fa20ec42882090da50da67968d99080d0bf69ae86ad05f90c46054808706221c9430285831d5a0bb439188648623021c17682e1230e083a17ed38d0f1d0bee2308587049502a60d686cf018e02a2172c493064617aa054c0a906220bec17284d3010e4b5c17e832326d90c4617d82e50e3202a42698e1306d232bc41587a885f702a436781b723d50b960d686cf018e021c05484d305ca069c0db86cf05f60bf67a183f525d61fda17dc1a705da1bc415c930906221d3c72442e585ca02a426985b685cb1b3c04380a905c6134c35681b7182a45ec1748b7b05da0ac419182fb063e21942d540a98d9e031c054938d0bfa15cc0d980a884131af41049364815302a42c18461010e13ec05442e385da0b92054c6cf018e02a2122c33505da0b8a104c2fd192102a69c68209048a02a42fe86cf0c1e26a48ed4245810e1b3c6bd82450b0e26da2b9c01113590826104858308c2021c10484fb91b613ea15dc2bb1e15134639580310d4e0e6426844fb8bfa0d0225cc46918950fd624984e90d9a00821a0d38d135908260d6820886230c4419a912b10ca1a5c2d342098d9e031c1044333a6ba4e343568cfd0d7a4d947368c9084131b3c04382090c1e4e342fe91ab1d024d7411f892319f9082661f80c78c824b62043c08722ea031c0b183330bfa259c1044333810e018435b8533066619041a04333a71a031c4b385fd19560ccc3d193f0875f18ac1fa426984d21b4a1a0c4b9127909a69d5885313e9031e13480c7055e1afc04386b7075e19041a0806109f624cc42884b912a211842b985830b661afc35684d7257e249432244fb875e11842c185730bfa1afc36888570fce214441783410c82021c18d93ab09f6255c3118731045e4bec6d344fb8bfa1afc36888510d5a031c15783af08c215cc42385830682123427d8c39123230da322cc77123231d22d9c95718b244c227dc6bf1a1112e634e846086830ebc04386bf0bfa1ab4369885306824d743bc84b78c5618d462743f58c6a2e321d7c0c70d7e3f941fa86cf018e0ebc46e938d12ca4e921fac087036601821d7c087097201821a0c52d02b60fd42304269a2ea021a05bc10d11ce48ec368408989b22b2a043c087016e02245a2896702c609a42fe8a99057f0434192426992ce058c2fe86ad133625dc4c7826912da1de465581e9268509a603086b7062e19044d5899307d60bfc15f8998811302dc0b180870bfa1b3c356808916762d04594846b0dd2395446991db0c8a0dc459041638c5609a2044c089016e) (ReplayFast.packedGroup 6 0x33401d80690e6603ac81b91cb05a903760759037017e364c6cb903b01ba155c81c80e920420634819823b079e130425e88a0847703ac81b866720790636075903708d602f405f881d1e7a03a48108187017a02fc0759037103a3cf40718ea30a0e1d0490782d52061061e12682550319037681d80dd1e7a038c75180e9204203ac81b843f01ca03340cc84710fd241949138507049a09440c3419981d6066481b423981ca1cdc7a2423781d640dc3308667207e40f42e185188333106c81840e581d640dc0cc903d078a3a8c0728667204106660cc80bf10da40fc81880eb206e0ee475180e50cc240820ccc0eb206e40cc1d09030831b09447f48187a2ba40520a4cd5f1f75048e6958d290e2504060c3822f25a903b6190804681930a142e940858d861b7a01cc69d0c8216943788039010a07cc12540858d421a7434a869f0d5100e634e925d0dfa043c32080391b1e09fa01cc6fd0df619049dd80c9007209f465c8437089e03b406540398dde043c206824d244600e48d4873f224602141fb832d06c6118c34692631a0e0d7c0a491bf06621f7430f823a8073026408792230c821bec9dd86fd049a10b40808199007238cc09c93b511520d6411b40398dde456c90683e5065a0d8c1f78545007247b419886e7087a070422d887b05a60be40c681228203032437d8641085a02640879223277648b4350869f01960fe43f88101048e0fba080c12d020108de35086950de238cc17593b50c12018432891251c45066698180670dcd03260648237005a066498742378c821bec9dd87f10332066c34f869510220212087cd53035a14e411b8239021e028429c831b0fe24e040704239835e06b4050853906361adc01689c90b0a3b548a38461089e1cfc1f6823908f61c6a1f6c6f1245e04bc1f6447b8c124ac46a943458d661bb423d4047808e040c93b87930f2a48dc3db834511e5011e29c80a10636011c0c347a18d621e82354c6b70b561be43544847a0a6423410d8ef68e9717146ef462595aa07a452d44ed8d461a9408044918d5e13b2205c8770cd90d361a6941f03de28721a6d41f14f10b4600d855d07da1bbc37886251092211c00d855d0dde1a7434a834d23f21d2c8ad80390bb6102c1fb83a505a10d3600d855d1092211c37883ef092202141a6833a89231b9c377869d0d2a0f948ad80390bb6102c1fb865f05a30e8c16884910ac92126017820c908f006c2ae802f041a1bbc37888470c4b49549278cb50c4a0212423c69d0d2a1b9c4d891148abb1bc4719806f017e039c8cc855c90731b3c419ca3300a9202e3568ac72261201e38a93d6900b1b0c9e448038c6e28523ffc6b7128d1fee37a934119551fde301875282df1fbc3ca816f20a11dfe2f4829b040e1dfc9d342018536080212dc5fd120908060f4825b04024b1a3f9c2a10fe50826353869904111fce14d8a3c8fe307d40f980308fdb156403447e39dbe1f8c113821f20451f8e75e821d1d491f1e06e92fe8f53106c1d087410f8e483c1ae828306fe16bc78847a58e02257a3c5c5dd088d07ae0f58ab503d228f23b8ca6103d22b6a20fc6f11e3a082c4e741518aee18ac23e81511006201440587e3243e197420f474f8bfe3a6a3a2c6b322fd1cae2de942f1d69131626284c303a51b6627a8816887710ec2078824889347848e5844910e6210a368c21d1d89191669e8f928c731b1c41c456b8ad6176a310d033089240ea130c29904c10aee12082ba8b2b1654310462388b2154a310c8ff0b5517e635b86a30d3a16142fc45fb81aa39e22fcc6cd109218822f8c6410b0e07cc2d545e391ca24222dbce33085d16ce7a183911115169e0868af889c7138c49a459999524a9c6538579138515ce0b880548a1f3954334867d0cea2ba227fc609192508e629c823889f727fc57e810d18d113b635886b315b5131e2ee8c9b084203fa25bc8c108fd12be628837918e102a60549096892b37b4456415d91aa05721fed43b07f9122603f807b04f910861cb850b245612649cf92031065027e04f85e2881306a419e43e78d4e17b21cac15300c10dc6308860b072a0f6a0a9c1ad02a50afe0be8287805e49b20a9c15300c108ee3c5823a82bf057c00f41538be20afc1b8862d0dd229140a985350c5a0a1a15fc37107ce0dc4374862d036e0afa1f3c62d1fd50dc64a58b04857f32ac15f91da868325cc05b8a62864b21443578854853f0a7c02a8153188d0a7e0a98055068217f41f38371053e17f46a3810306490f9e02a815315f90dc602a91d6868318d402a81530bfa27fc634834115f90c76000831c83bb07749e942fb8d5a1edc3dc84210f1d0a1e37491db11220c920a9c1530c663fac56b416f821a0b342cc92ee82a717f40a9816f0bfa18e4192810309da4eac143416f8c721ab44c4837106ea2b2c0b78cab23b619e435e84d3160235a42638aeb0a764464582416f8dd619d457586d30a5212546b484ed10a2216427b84d302061dc4403816f15e9054e2fe82fb02a50a1e14391da82a718e40a98370871314142b743718d5a13fc33b86751c9d069e0d383f486d333041ed4341821a0c9619286750d02435a199c02d12150aee2c582ba81df1bbc8ad80ee863318144cb43118c0a23aa182d26b06090bf62068408812f18cc04b42bf8d7e267212bc4d9016d04a62fe82bf22ea))) (q (ReplayFast.packedGroup 6 0x1d7491388ed206104c63a091f7023b00fc0518f6481f702e43bb40f991c23e6a07bc0b91105038e46f875481bf03c42a140dd807e3d940799031282224fc43440a3a8263e6a020d437256610ea01fcf9b014640cc0208d931b2e00fc01680f901f603dc7dd80dd025a037c81b80e311c6091a071c4510796171a06fc12d1d4600fc07b8fbb2062238ca1b40dd81f603e401680a3206640c406f90391b26365c1cf83b50776038a01fd03101be40e405c803f073e0ef408e403f81ba3eec06f9039007e155413d876522a21f2c39c84dd0946076c0208f4511563cf206ed031026240ec0968ea3026a40dc21f80dc826b028c81980b908a21dda098c07d014640cc05c845d13f9028e01f84f91f36037c09a80b9008204c479e80a30c860e14818803f1b26365c26785470a9a0004154855f1f76063481b413181be0e1401f8131206e159c2674135817201046cc8f3d026240dc1c2803f1f3604d42b38620826b010406f903920620e8c01f855512221f4c8a887b104f613847dd829f01ee47ba098c0df207240c41d18041007e155421e813101a6336c23840e3a06e40f422885c681bf13bc01f40dd808200fc2aa8131286e4acc412404182fe40c402080cf03b5010601f8041207204d40b58ea3170615b481b404f88a249ea020cf9b008205ac06f87d30e86013c0479033081a105481a856f0a0a05dc7dd818b08bd013e1ae83a307160e1c5b085af089640d4902903e807f013c1cf81872062037401f816b01c610342128f3d008203a475183cd20663e6c0b9808f0e821cf48fb844904f6052481d4173809e061c1cf803f02d6038c20680dd084a3cf4818804101d23a8c1e69033026a40e47cd80b31f1a1f4c06fc17722a2037a074cf45019e2d2a071c18701d2037201fc0dd030e02e401f84251b3100fe0c380dd2062013c1cf803f1d460f541e6903d2066038c7f4859706ba3cf4020844f01721214206837f0f86472c6c3838b031240fa071c03f1d4602e40278187079a04d41ea903d0096037422780811b26365c24284471d6219b42638c9b0ece13f44f5403f9e7a00fc07b8fbb009e0e7c7a2873323c208da01fc18701ba113c02780e323de0e7c79e8f450e6a489c05c8fe9090a1034457803f049a094c81092d71041037681a8187009e0e7c05c8f9b04320f4c1e583d5207240cc751824301ba2d8479e87d31b324544206827b02e63eec2828197055108667cd9035047640e411c804b00a6086211dc187009e0e7c09a83c91d4640cc06e8b611e7a1f4c438821922a208ec9114239825a3e6c81a804f073e038c7518243048e1ccc8f0827b0471091e7518f4510e208649118f3c848740c40b5875702ff05fc79e423b82f6037a0ccd1cb23c20e1c0069244830f40c481b8187207610fc0cc90390aae3e6c11d81931f7636ec2828541025a20247518737286d08ee81b8f9b04f6454439c943703b5061e0968f9b206e3a8ca1b873323c21f040c380de833313cc027418d84d60b52098c0b9081a106c6cc8f3c809f04c4027818d0c2203fc81e418d81c6013c81c917b0206038c02790391b2a08ec0c6863705d106361268629009e06642c7903120723a8c1de92d90c6a22bc79e818d00f609bc3f8902106b617ea0c6c04f031a0c8c9fe423ba2e208c41568cff1641013e02790310172385438b912f206e066475194370e6647847cd819b04f606e40bb8fba809f1b3c05c8e150d8a1c0438187050e2e013c08ec7811d45013e81d90390172364c6cb811d0aae40dc25b8487009e05fc42e411da07240c41de84e10ff23e6c138811c847348f47dd418d81f2364c6cb858324f1038e0718ea3031a40dc2748f9b206235a4a1b8733023b478408e40e381c6066605c8780823b09ec6dd8fba81c7124c9b1818d09d20474071903314560e7c81b84a30172366479e8199206108de13d8f9a83330b54020841b07f9038e515839f206e128c05c83d11d4640c46b493c5007650dc2b78d990e6a40d420887af01c504761cf84e92072063481b84a3017240f4001811d1456366479e83d90722222c0cc87b10e723d140edc12d1d4506666c98d9709ba137c2ab829f098a40ea0c7d437081e0d7c8ab8734831b09cc23f818d206a0e7c818835f094622540c28f3d008210541be87c30f8a472c39d8b611e8a40cc1e68ea2831b09cc074c0b9089e1212072d44709bd038e1af837c81bf09ec7dd40dd86c2110c8d98f44819b391c15f40bd88363a5a05cc0dd2076033405f80bd103a03a479e902101723d94071876901ca093412880df202a3eec0c781db048605b4079886281cb038c3a080bd017e207479e80eb206e320481840e3817a02fc40e8f3d01c608e475140b9817a02fc40e8f3d01c63a8c01a80cd0d361a9c07280eb206e02e46c98d9701f206340cc81d102fa0d6c0fe81f70b1e0934818841b19021d1c1bf419981c603a4832418d81d2038c029906481bf0334352869b0d4e364c126825101bd037607590372062038c75194370e6647843e08f9b01ba09ec8178fbb28723d940c3cdbb0a0a146c6b0903481bf0c1480a40dd819a039405f80bd103a3cf47a2873323c23e6c13d8fbb095a0c040d8927c819b40c406e8f3d01be408411b80cc81bb066405c80bf01ba20ac81080e31d4603940c388ae81b71d0490782d4819b036c751903301ca) (q (ReplayFast.packedGroup 6 0x81c20a8b348087329c76c86510bd2432201fc4f3093a010c265803f072600b4012802b009a450c03681330027004c065404380561a5c8a1403f80561862006c00d09e205943808eb10b4900f675786d11dfd003600681650e0213c489e85a4801b0e4c3a9914d098605941c987030aa24ee415b81650e06130c35b86c50dee13c400684c507261c1438087170ea60f8c9dc86b70a2e1a9401e84a102b229aa01ec05114d612a47398d5f0869004e060819f09da00c2006c1650e0216b2003d031007a40e4009839f007e3d940068ea3006e010c00390351b26365c253818f206e11441e5903d044a3fa402487351e8a091c79e88710302060c4a481c70855012601f8f65007a40e4253800d1d46001c81a835f0086004c01b839f031e40dc1e5903d044a3fa405c87af235e0df420684151e7a4bfc0b58179011e21a201ec013073e00347518043000e40d41e483cf206e40f481880d7081e0d7c2fa8e78802700f481d9031001a3a8c02180b9002604748a88739286e40dc22892fc80270034009403d801a010c01f84bf0281003609d9039001a40dc0218007206a00fc7b29031008a0d7c1da840f094e0df43e487b1007a0f4481e85fd09bd00f601f8f652062001c81a800d206e103c09d9039094e0ed401e85b7181500f609d803f1a81003609d8f9b207240c402183cd017204947f4800d007e3d940788059000e40d41af804500f2012438f875d00790126003903506be105401f8f65094e011402e838301e2079c08a80490ea9017601f8f650f8601268f0803da82600f2021c0a31f3640cc021903b007e3d9409d903901be40c2021d033000e40d41b084431f360124056838f262240cc003903506c2110c7cd8049015a0e3c052875d1b860fcc2bc8f690ec605145b0839f014600fc7b280f100ba01e405c8d911b2a40fc483864f0b72184c0928fe900861c7c0df809508023eea04ac05d000e40d403c803f1eca03c41b080430e3e06ec0cd8dc31ed2141405c80af205e064405a8095037229ac2b19037075240e204ac03f1eca010c8d7922702d605e40888f3d03ca025205ac343065e0bdc0d691ba815f0c0c12540a5800e40d48198f9b009202b45b0839f06c2110c051803f1eca03c402e80790172513c421827b28720b3c81d8fbb205e04947f48043014a0fcc3ed8721037a338480a40a5817201f440c8007014902b601f8f6501e2001c81a8361088602e43e787d31b8645441f9944f108609eca1c82cf20763eec817807d10320296670890681473e6c8198007206a00fc7b28ea3006e34ec0518b60809300fc7b28f9b000e40d48198443081a40c420a8f3d00923a8c69d80451222028e3e992ab22a21cec0e588e0809300fc7b280f1000e40d422180491982248409d816b1f7640e40c583a310d206643aa408f81e63eea006ce331e79001e00380b9001a3cf4047844f084a15b4242408fa06e40c4003808f0e6650dc09d8ea2811f40c400391cb23c20b5405e9032801b001c09d8083007e3d9405c8ea3019e00340b68fbb011e115c3bb408f9d4640c401f8f65206634ec3f687332396478448880b501f1003675180cf007e3d948188045000e02e4006844f0ada023c69d80e9081a1212047c00d007e3d948188045000e20dc25f840d207604c40474007a062001c0b580ad1f7602bc81d803f1eca03cc81c886901461d52003c0071e7a034c02480af207640e401f8f6501720294212903720620ed42ab84a709ba00fc7b287f90147478405140d3815e40ec0568fbb000e3cf481c83e51d46034c07180d5206e4084212888f129240cc1d880d902d6037206cc03f1eca0a7c81884a701ca5042057c0b9049d02b604080b9015a40ec22c89fc815b001c79e8179015a001c79e83e501b640dc07180492072155c29d803f1eca3304213903123e2129c4eb8d3f0ae21c544da89df1f360a842fe80df204240f43a69032815b001c79e83e501b640dc07190390aae10fc01f8f6502d633042069031076a02b423887eb23ee028a056c0db206e40e40038f3d02d60f940718cc120620ed401f8f65008a10349288557087e050c05780ad01b2408413392231f3640547f481bd1342123c28940e39d46035c06940db832e03da003c007002700fc0a04007a07200fc7b29031094e004c7cd80071f76038c6da40138026115c01f8f65001a05b407d8fba802740c4819903900263e6c01f8f6501be036c01ec75b2075004e81c839f01b611941ea9031207a3e6c819835d007e3d94253805d007a01cc05c8d911b2a03c406f903b033604d47c69209016a166c470867f1172004c3ae8765056640543d787cb037a0e042f084de826b129c01e87cf0fa61ebc3d8837d09ba10748bb40dfa826454ca0840dba06640e401f8f65206e00340b68fbb1f36037c6af903b0aae036a06fc03f1eca02e42aa80db049e40ea06dc43d0326037a069d039206a00fc7b28ea3006e034c81b83c30aae01a439c87b11b3e40c2069d0391d4602e422780d3090a113c01f8f65006e02e420684251e7a40c41de80e902da1ddc7dd40d39d46155481c803f1eca00dc81883bd094e4a8a05ec4bf023a40ea006d037206200341d083b5206604d481c400da06e40c401f8f65001a40e405e8135206502f606d88ec801b23b43a0875901a6129c434800d017904d625f903b023a) (ReplayFast.packedGroup 6 0x41c881c3050e0a040c28368809307741cb83930722124c7878a2b22ea467c2728407280e069c08c88950e1a03bc000838d019a394432c811d009217f40528e3b1e6e09a2052c29f0bfa1fc49d593f102ad01260778ca7014a0cd42f88ed90c16326c02440a5814a234208ec0cd09ca39440ef81dd072e0e4420380ef000204cc1a583e3031a182c2f88334819b124c7878a2b22ea467c44a870d01de00041c681df03ba0e5c1c884e5080e501c0d381190e06047435c806103ca1b1400686df019a065c24f811f03b5079617a8ca70822029459a41df83ba0e4c27c8a2b1bb5077651581dd09ca13e426784531bb507762728407025a0f6a0d3c56f15ba48aa08fc0310582410a08ec6fb112903be08e8021034e124c27480ef023e077437d84b283bb3d0c1cc86cd09261ae40e98e470669047e6988f4308ba1ae45de839d0df63f1a077cf4309d2047401081a70d9a124c35c8a2b0a160e441b3869d01de12d46d891ce823b09cc2749175034e1b3400084930d723504259811f0e1a1bec52b88ad023a37b444541278416049a0edc1db03b900860d381df1ad6008427483228043069c0ef8d6b0b0e124c366840709ca13dca038021018216ca0efc4e92321076e00c849483974e0c3818e8c834f13e40ef81a703b61a8400081cb08620ae41ab88fd1a622a9c41585e2834f00040e581a703bf1c345de41a7a856069a0edc0c11f1e0fd435080010396351c2978f03036e0af435086cd09261ae4066898283971c0c5de41c7823e10620e1c58506dd06fe37a91710f3a0ac416681e9147104463668397022106f602683da824f1b241cb8019024e32d42c4419f91b231340879398833b1ea46404199839a16420cbc0290c61063e36087cd137616fc2459188831b4f84442418b8662271c2ae41898bb2200a0c3ca05021a31b20c1c2d1261d060693b8bb482ff47ec76741738dea21343ce945082cb0de4a1e41598f0a2ed20a4c67b1265016631585e900b105160f485a2826b18dc036409181220152012c7030975005e00b8024822b1a5c08a41318d921342093c58b03bd04969dd8472823b126c1a841158d1e1322088c3110f45040630181c281f71bbc168938881f318bc07bc6ad0ff503ce1f2881480731bdc01c40f18d663c140f4928881d318ac89940e59b4219f416c40e38bd241ea06fcf730dba3e1206ec2a10e9d036e69c866a81b333b472183a71c69034e9ca8054801b182400640858c060212063c5311e0d02f610386690a1e20f4338880c8173009c00a914f03ed02d608687a0816718f43bc40b184ea23e453d40af8a9e3462056c46b166d029e35b894c814b081c00340a38a720c6c05081010a1102563af8b62811f3b5c10d907c80ff3b3476b406d8d66203a002c63303de001434085de80b3191c1508796807f07bc6bc88230f3a0b1c3408e92806f07bc15086331bfe08b2011c037004601b401f8633022d00de13a8023807e01b496e81f9054e1fcc03f80590c1618442d7802305ea0b3c047812f02723d7c7ca8e9501e200dc1cf944f22a21ce403480b10166374c36a83cb1ff1023e96e803f00da1fcc0f583490f72214c3698675011e4e8a011c7f303f20a9c7f981eb06921edc3dc879510a61b4c33d80230206028a011cdd103f23fcc2698f6d012a09dc26b87710046031a04ac1f9035e0252051c2c915f9025614f91f109f5023e31b8a7a80b301b415387f320f63e9417a81f9200207ac16781391d8e0d240978f7101e2049c10b902b05be42140c891f700b21eec3968a7b03d214fc88288a501ae0a4203fc7f3007e01b436b885b0f7e01fc1a481ea80ff1fcc0fc82a71fe604f47ff406d8bfa00fe0368979054e227c0fc834d1ae6233496e86f5185600fa036c2a703f2227c1a68d73119a4b7437a803f00da1efc2b48a7880db0a9c0fc889f069a35cc46692dd0dea3a4c01f87bf0ad2287202ec62b0c6e29c201fcab905b22ff2009c03f002621c49fd82e11ace2e9201fc05d1bbe00fc02ec01306324faa01fd42500aa003476c801300ba194401f405da84a0154006905f00ba004c96b8caf0cb24cac329403f807e01b47808221202101b611382231d3900fe84c8ec9044a400a009c00d007e509402a801300bb01fc03d805d0c82233a02ec00300f601fc709823f1131004e01f85a90b0e161434b86a300ba13cc035806d0266132c48f801280bb00fc2d6806b09e600fca128055001a1904053805d1186329c2d488890d461a5c2c2891f047a10141e684110c4a17a4804405d807e01ac2d487a30b0e17e410840438002296201fc0671186010c328803e80870134033802700fe397c0008641229e125c8a184330d4a33fc185858c807f00fc02688770816359c02183cd00da13cc02e848508a6133a02ed19325e60f3465891231de5010e35b800d009a019c461806d007e102c43b8d670b4a1be4380870d112a029c27981e107b20e4c1c892eb006213142b8808f0d321b3428e93ab00ba010c76c85e90091023e380870d0df2013401884c50ae2494c0e781d10e1e4e340f081d309324eac02e80cb033a010c76c859880874e34021405da71a329c580897f1e4d010e35e9130804b00940158656807f00b40158025066a13cc033803f1186003402185fd0ca2432486290ad0e62129c0968f74809341648728f5921ea))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc2fe86d700c625fc636821909b230a406580731939032e319820a80e710e449986bb0d6e01cc06980550d461a743528f17123e4a62039c9330d7a19d40f0880b0c563292031c217000205242fe86d709a624cc35d82251282032c1cd80630c82127c03986b70b06049c43c879108124c3a039c6910d3e1a8c24e84c3024e17c409840638bfa1b5c0318073126619d40c283f10465061626c81b4819724cc35d85fd0dae134c03189410292089410b86cf047a3bcc9cd8b430a96153406581270c2206120dac2d9184d049e0fa925d00a9032e3488001030a1844320849f0cae1fc4104841f0679018e2fe86d709a60e5c031849b2735018e1128217019606d40008a57072e17f436b84d312661aec9158063047a153411c8127006108e6035829d013e0a7a0dac225042e190c0d7829e819708e411281e10d120e5c91581b50a9615340654239842e08de320888c846731a47f58ade844b17f436b84d3126619d436791eb0222089426b822d98d20b6456f4225991a0b6457a4217a72e052449986bd0cea085c1128c03046629fa112c5fd029203dc0f086cf0046160c06942198bfa349210bc5fd272e0bec0a48a1f0ad22aea105c7f51145052617681b70bfa1b5c26989330d7a1aec36791eb12fe0e5c210913b022248ac11e849909364e7c47d92010416114c8a5806b06e102ce0a480b28407309c08b8a4e83cf323408b8a7483cb4d841a341df8bfa03da0a4d16910a6052416340f781ee19d4340923080e301c430d41dd80e20b6a0edc0711ae9069e03883e8832f01c439041958cce380a009c6050025063614d82a11485061636586550ba1059616c81ef2801046e0f78164803f007c6448185183a046c0c640f995d603e46418195000a31fa0cac01f1912061427f8c1c831b003463f40f9830a307400f8c890c0e324a00fcaeb003e29bc07c83e118fd03e607c89ed030a30740c685fd032e316c0ca818d0bfa514c5a78185183a4a0c16684d30f3a216c36986bd0222320a07cc18d0bfa03e20c6c01f03d229ba07cc01f14de03e410186d310a21e5442986370d5a0b1c340877881f3007c5378637030a307463d80f9278a316a07cc4d705c9007e2fe8185183a24e408d8c7f0d6e063462d80f9021e27b42f880b7021a4c1c269801f18f62d3c04f8f1722b6195a0cbc10d260e0b344948df681f3046c63f805503c230ec9d580f9190d06360c28049183906160c2818d1912180436b88511036065c63f8aeb03de44b46434197831a322430081850dae21443ca8197034e078498e8aea834f065c0c68c890c02061436b88510f2a015457593a703b5065e5a7818d191218040c286d710a21e540ee819715d601542b98c5b016e27b40878a6f05c6069a0eecbed031a322430081850519076e2b98a6f18b6043c05b89ec832f07840c68c890c02061436b88510f2a2bac3c282e31755063627a818d03b61c54042819683b739445f6818d0bfe0a840c28aeb03b64254301819683b7063463d846d0bfe39440c28b891ca643dc16c860318fd070e30686d8831b06340cb41a7a58e2eaa0c6cc83031a31ec280927f1ca22d3c0d38bec831b320c2f7818508da06345378637053619bc41d8df909ea0a9c6f58de90f1d06362368555190606141cf8df909ea2fb4150818d211a35743a88553240e2d3c1099178831b15541cf847f021e23120c2c1851912136426d818d18b506160c28197823631fa0c2c4d31ca22fb40c28b4f032e316c26a8c7b0e2a021464181a780b2321a0cbc4d31ca22fb42098c3b0bfe18d42348916831b13e463d418589a649fc36382f118f61b8c26a8703177a316a08dcaeb05b219f43408952820f041c10d822720ad041e4c6909481c30d941b685da814703342d840a1a72a182a03cc103014501de35886f480eb2b544c3808b143901ce70d8aca80e301c44b1807900ee490a038c96300e217f403a807900e60284418883510a61f943fe89330dae253c33c86bd09a6256c070891d08fa24dc68f830d128903862698071276a24d448784d9125d028637480710d5a01e403b862b0c4e19dc880409390a21ab4700407180e206144808ceb0eea1ef48d04071910225a4083809300e20042049c071113623d403a8077232a22d2038c0710126451c0d1862300e2024c8a389b901c1024e0cb8071812601c403a807300ee02840ad85e50dc23ca4120818d139606ac08d83ff229506361fd81aa81430284087807900ee253c9218962814306344a240938142024c0cbc07500f2065c4a24093834e14b44a280930142070c235891c83870c6c35a807500f201dc7ed8fc904da099c98188bf1f9a3f8432f8fd10db63f7a049c0931c31069e0d3894502b602840c641a7928a028403a8079032f01cc48e9175126e24bc68f8cfb19c9063648e896300f201cc68f87e10fa248dc31a807500ee189c92588f4820f065c18d818d0f1a462c378824b0f1a01e403b8dbf103e041c6e2419780e601dc0cb878d24d6499c6804197916a063418a889b00ea01dc8ca88f4831b09748c741859bf225a208bc58f022e093405841178bfa18ec08b418183022bd20abc4f908fd04761cc860e819b4ab414040a5859a3fba024c4e51456000424991751e1e225420394070e1a069c0248489014a0cd42f8870d019a1f1c78c40cd800236c414040a58e1a) (ReplayFast.packedGroup 6 0x3992038c0870d6e1ad4038860b193637cc6768def01b2021c35b870b0e0e0734089407180e2036c02b817b0d6e06440b781f900e2036c2d78057026e17140c980d71c79064e33082211b09064603880db00ae17242e68e570cc239920b7c07101b6015c0b7817b99da1714678866119c505be03880db00ae05bc71e8e430b8a1984722416f81b6015c0b785c5026f309409b416f849a01c42d780570d6e035c0b78e3705061f3c9138c81044234540cc8d8482df198403840d7810e387c72c82471c5101c606d85af00ae021c38587071bde378c66685c90b8a035c6ee8df5075a05bc0bd82791b9e12046ea8d37052a06440388dd882f7021c02b80db1bde17246ee8de302de35c435b80b082df021c35b86b50c9206640fc8dd90066340c126819c81b7021c06d8ccd00ae378c1e282390bba19746fa85cd07b9036e2ee805701b6197c3338e590b9a38f41d9813787ba08e206dc0570cce338a02bc16f00ae04dc2ee83df072e036a0b7c24f00ad04de02b86b70d6a13cc07f40dba862015e06d805719da0f4ca24405781b6021c02b816f07a604da0b7c0db289204f4706405781b6015c35b86b513ce360a06dc16f2866036a0b7c16f0d6e1ad40bd86111cb905ee11c8ed304720ef41d88e2482df036c0b786b70d6a51320b7cced1cba0e5c0b7823882470cdc0914137844237ba06dc0570d6e1ad4305808719da37bc06cc2211b050336043821f043a333202bc0cd0d6e1ad464d80cd00ae090c1cb85dd027a0f7a066c05704861c2438586ff0e0e03341e580d9025e048a06cc057019a0f2c1e4889c819b015c1cf82430e121c2c37f8707019a03641ef81370246036c6a54113918e07e206dc0871bde0354967873323c2036c167944e81b7036c0898de11b55044e043821b1bdd036e347868b232e175a06cc6b50d6e182c02b83d32865033602b839f0d6e1ad466e8cd719da0d741e9860b19ce16bc65d86b7245207e4043870b0d721c1c19b838b196e1f4c66591ef22a2033413d817b197d015e11c944901b2512411c80870d6e11441278ced1bde05bc0898287073a12fc7308d4b00ae173410d8daa80af064c0438def01aa015c384868f0d161c2c37f87071cca174c144844d01b6069c091915111c1093e35b86b501fd090e6fd80870d6e1ad46e78cd104863834308860b079616bc6fe824f0436001a127c0871b9e03543a58e11048f112c2864243810e089c6e7416f878e0ef471a41139c5e0efc72e40d981b205bc0898cdc82df0e941d98cd681b7014c32440878486036c0b780870d161a4c173834b2581090e06d80870486172435b86b50d220cfc308424381b605bc17680870d6e1ad43488e0d0a1603fa06dc16f0d6e091c0a985fd15fa2d7c528816f1606090c043824702a61adc5af942710a21e54127887515fa1ae4634936f13fe1a3c35a81290a1221bc85080db08b60962127c6b715fa1ae4634936f034a27fa123c6b70d6a328c2fa82471c1a1844043824b8d22142a123c6b50d6e328c58381ef0bea05bc12182a3010e1a4c1a582471a1a10a45e28a551951091e35b86b50d22360c2858610848705bc35a8243048e2c1c5b38a85055e17d453b8ca8848f1adc0fc86b5069a32b446686ab15f629e44078b5c84871adc0a985fd16be02c40ecd45315f905be0438b8904921a4428586b50d6e08e430880ff1cae330c67640db8d1e1a2c0ec856a810f1adc35a860b0d6a1adc64d80870d6a194476c8e64810f1adc2fe86511cca036c6d48d8302de0754323808683ab191c650416f8bfa194473286b702de06e63d68c9882df17f46d48d83045e1ae43288e650e621c24383839500c6214440d882f010e23bc6748c4b07ca075421a40db8bfa19447328cb3052e371c0dc8ca50d6e1eb430a86b90e6217f41ca806310a2215c40d872d11de312c121816f01b5090e30a85fd0c3a0e540318851103616740f0882f10ce108c53f83e1143105be0b782d68373191c35b8ca10bfa32cc0dc41458a66051211cc2391bf22f3456582430c5630b2121c6b30e5e1e3c8d1423f8bd234120a2c6f1028908f60ad801e84771f7c6b14239985e30b42fe86ad0e5e18ac0a58cab10a21afc0318b26837306e41ca42338a5a06c40614225897230a210cc2a71fe5085e4f9936f16a9082e2fe84d7260e0b0a0efc6ad0f1e1bcc37481df160901ce26c8072837318cc0dc420983c21e3c101cfef0f0a0eba0fac6ad23ae1e3a050c6cf00aa0284756405d80ba135c8da41e79fde18ac0f4834083731ab44b08062829f11540a741b59fde470c4d341858b0a19043f885ac82cb018c266415982b22bd20a4c31311fa1ddc0dc864506720c22093c7850f65032e0658583057208d437886b7024e17b2049c09300c5051618a92cc826318dc0a24117a146399c0b24107a2e21a1c693403d820e00f207cd3ab23b63fc405b88ca819707cc15d40b38a6200e4053409180c62144356878f0dd603e2031c06309f2018c07785fd0dae134c05981e714ea024431b81e101ee2bd2059c0cb00c603bc2fe86d709b602cc45882028167032c03180ef0bfa1b5c26989330cea1ab449a80910222304c0f08a4f01662b2a065c06301de124c35c85fd0dae134c49986bd0d76257453f8c91022e136c64e8c290122464420381d30b6501ce26d8c6280c724cc35e867b0cea)) (q (ReplayFast.packedGroup 6 0x15c35680a52756004c05780a72756024a057c06100be015c00881f3041e4f02009c05f00ae004c05780cb002102be11c93ab003e018c42887ef0f2a015c35680af03c22f2c053882d021e4d42057c6cf1066015a052c06100ae510c9ae806310a21ab405280a7a72e1e3a052d44326ba024e03188510f2a1ab4087809184120152043cfef03910186367805f00c2015c38d80930c820294043806310a21ab4048878f0a5606649ae40a58126017c02b8fef014e018431580a5137e2fcc983802117c5029e030806310b61efc8d040a58c6a18ac0878c4e813f17f4356814b0681024e030806310a21e543569397013d021e03180af10a1017e02f84e300ae021c9cb805f0d5a024c4288795013f1e3c04cc6810dd22a0c9de90f2812717f403181650da61b5c9da867502dd021e02f805701660184125805f00ae02cc030806310a21e54043810f0d5a3fc47f7809f012610e402b805f016617f4043810f01f2134c31f8001093e018436680a500c621443ca86cf024e078404c80a10c1e0ccc0c240a580be015c059806100c62144043810f0bfa1ab406593b526ba08e43c78ff11fde095c04fc14b18dd017e02b85fd00aa078404f80a500c621443ca80b700be032c186935d0406360202fc057013e149c37780b7014e029403188570e5a01540f0805f0c6a0d5411c80dd08d2301c28a8c02816f4e34052806310a2015c057c05503c2077a052c1b700c1027e02b805503c24eac04f80a50c6a02bc8998a98815f18d440540a5966e03a4627405f80c621444178795189e2b5c625878500be172c5c882a1045e35ec5ec409f80c62144356809f0296313a04fc63501210276323825a813314c406984770e3a13ac351809c8127015c06581f3057208d437886410bfa095c08680b704720294269809f1e2e217c0f086cd023a1ffc989809901ce15240ae40879456008405c405784a2021c02b88bd0162202c57e40879bce015e02b806310a209444fc8ca080af024c043805700c1021e1288c8d018a02bc26d8086815f09442fe80c5117a476c46b8a2b015d03161288812815f03bc0914093818a094465081b3191a02bc0fa8251012502be1288ca10c562bf406280af00c6510c0998850815f15541288afd018a17f45af8137284e21443ca87a7025201e45dd815b034a02bc6eb412984a203142fe812903c20762057c0af046507d6128823a818b1b3c01181f500c209440628093803e32843158092818b0184031885b0f7e21443d3879504a22ffc57e87b500f20c7c0628bba83eb0184031885104a222f40fa40e78c7e039c2d541b580ba06d2128c39504a2018c06c885084a30e540318b050dd20c92127c20718d9092e21c8090848f0dcc11c41d983b22d7a120c6b310c108ee2fe862b0dd2229a0f9c64106260ae40f9824127b635ec4f2417b847605ec651423b8dd231c4358810f141618ac58386f50f3a0b8c9b78b6682f72c1c31686e9047607bc0bd419180020642121c467003d08863598d0481b7173c1ed823880f31e1493b81e100f1022637480da8007000c04440178006005a10fc003098903f600180fc83ef000c30b417d800605f20e9c0031e2506a60018f06834f000c177419d800645b20ccc0031a21002e001800a832b000c6f641938006074a0c8c0030e2505ee4c58ca8823b000c35183e682174e5c04840b982be042c13984f900c202e4367847f047213a42c9811d0b9d02e623f81c702be048c36782390926106427481190b2612cc37d87110172000c73181f70c1e074444340b99ad2173c2b787f100f602e42198db90822136c4894171a36a1e3a0b7c23909b246d4520415f9072048a0a9cb4118d61cc423c413b8a56007a054c0a90471048e0918060826727145dd41238266048c36780ff02a604de5af80b128a504ce0918153047204cc0d68137053e078409d84db16a217f4a29413b853e07840a991c316bd04de0d681530266048c11c81370a6a2d7c300815e826f054c7de41338366015e38c83170246054c2fe8b5f055e1afca2990d703c2040c27d8057053d048e0a98afc8243179c11c40378bea00da089c4690471041e1bb8238813b161404e40e78d46027206dc62b020d031e00180c681b307bc09040d785da4bd2066c171053d021e024823880af443c687400381ae021c26980570d161a44a258057019a04cc00180d70d6e1a3c35a80d91176326a066c0cd01af1adc35a944901fe035c02b813301b3021c384870b0dfe1c1c091408780ae04e404380568007000c09c80568007000c066c0cd1c1a1adc35a824b1935033602b83d707a25112001c00300ae036470680db1c06039c6fe80cd010d039e7018239074237ea06dc0e71d95036611c80571bf60eec043c13b1c0d000e0018e03010e08e406c83b71bf503667c0808780ae021c70683d10d161a445d34087810e373c0ca800380ae035c1ea8e0d000606a423a40d78d6e1ad430886b50d6e1dca066c05707a237ec038c3b50471015e06b807100ae1adc35a80d901b6331c66880cd19da1844089839719b9044e1c2813d07b5036e35b86b5044e086c6d18dab0c2216bc6cd94370e66472c14183971b39036604386b700e2035c02b86b51bc633346c58e1f019a37bc3088dd90b5e021c1cb8ddd087a143206bc0570d6a1adc64d860b1cae021c6f786610ca2) (q (ReplayFast.packedGroup 6 0x1f415c8d31005a0684a0b402d802a00b419a407d8a6e1c9c698407b977a14d4077853700f6409420c40758a6e03bc29a807480f72ef429a80ef01a214dc008807b00eb024403a80dc80f703bc013c163004d01d607381f103721bac03a4027977a14d407780d10a6e00440dc86eb0e22009c04980f900eb1d140b981030141009e06892dd0dd6009c03a82b906124c248ac831f045e097c07440758dd6022c0538f3505da0984088402781a2051c79285a300e900565de8535037214dc38880ef00fa009c00a807b05e607fc0e580cb11ee049c0a987ab024503de308900c81e7082c0e240a1880e061204ec09d021a0282070c0f715e901ce12380728187079c089866e8167015c211405da3260172040c309060e050c11e822f0ce501ce0f6934680af06bc03980b90166015c00886af0102030c0df8137036e45d40ec816101e5030e03980b3010e02e41f5805700221bac05c86af102a45d40b04081847a050c03980570022021c8ba80b9015e05840a8407383a61c6c8ba8171010d015e039808700ae1ba402f86b30dea1efc8d080c480af06cc04081bf00ae06c40e481d5018502068ba8081021e06cc07080870c8222340b286cd03b90386364816502b2194413640818be203846bd9309021e021c03980810171038608781b3046e077c0b2815f08fe021c05c80af048e0834070423783be08dc0b241df8b5e077c6bd8df3048909b623f815f0b5e183c09090f883bf021c08781dd8172200403140e187d60bf486d81df08b60382040c22f028619ca02bc1bf047a077402b801f01021a8c1b586410fe216aa0eec23d037e0772135c15d018a055400e408b814a022c053426980be043404c42559e9e41d412a900482e71abc0b94267802207bc02f4151891a0542034c39f00d104761cf811c84bb0e7c1c34239874208e212dc3ab04710966237823884af0e9c11c4253875a08e2128c3b90471092e1e2823884770ecc11c4235877a08e2119c3c1047108ae1db8238842f0e9411c420f877e08e2105c46d047108261d1823884070eec11c41f5878608e20f9c3c7047107b626a823883cf17fc11c41e58a0a154a0efc5050fa9059e2828166803f147c00f41dd8a42007a0ecc523003d07562a7801e8393154400f41bf8a5a007a0dcc529003d06de24c801e836b1b244a041a59c32154a07ec6a101f903de23580f6833f17cc11c4199956e2fe45b98a55180106161ba823883030f642bf823882f704bc6a040a385620abc05140e9908a03a2008c011194505c6008817a80eb004403a416f802206fa0b2c011194d058e008834c82c30044257415f802216d20aec0110ae9056e008816081a30044068415980223b620aac0112249054e008941c826f00442c0413380224f2a094c01111b1049e008891a8247004443f411d8022137a088c01116ed042e0088b3481f3004452d40f780222b52074c01117ad039e00889d281bb00444ba40d380222a5a066c01114c9032e0088898818b004460440b98022314205bc011178902ce0088c96815f004463840a780222e3a052c0111471028e0088b14814300445ce409f802228ba04ec011135d02660088a0a8127004450e40918022261a03cc77910c245a491b8078810f004465440738022067a031c01116cd01860088a8480bf0044583405d8c7e4c4a02bce85003d01560ea81b880430a8458e40139c661d240514011802245d4009801100ae0084008805500ae03340088f8f0dde004c02b8cd52326079202ac0550216004a02ac0130022008402b4013802202e4024801327e2015c00880b9145601540f0938d00e5004e02b8011017228ac03080548023015c02f80130022017404386e90bfa018c7f78af5180a476a031c0570026004402e80870c82018c0f085fd0c5603da043c64100c607842fe938b160a1b4c428879501ee514c1668b4102c60434087899a80c71c940af405d80ae004c008805f00ba021c2c18062810f057c58281e10bfa06d407b405d8dd2015c00885830026017c2fe862b00ba018e0698061930a0734461405d8d9e47ac8ed40118026017c2fe801126ba018c02e894311a50176031805d00be015c2fe86ad021e01840b28851029628041058c8e80c70174008935d0026017c02b85fd00c6043c030816510a2292c4c88b0480c74fc403180871505018e9ae93f10bfa055202ec01100ae17f40b2885126ba1ab43ca80908023004c9f880570bfa004402e810f00aa0784039816328a63fba02ec5fd00be0594428879500c6004c356814b160a4e7410b40118026017c2fe816510a200442fe86ad01261e3c02e81e70369024e3ca8098810f02744ed40738bfa32ac07b90f280c717f4356816510a2018c2cf817080c717f402f816510ae1cb43f38c630026015c3988b4500c2043c7868c31045630ca030c013168a17f40b288570fce213c3cf88510f2a004c9f889f902a62c144ee8c6b0d0a15ec2be931d03da0ad410381dc8027004c17180608027004c02f806310a21e5402b85fd010e024c04f84d300e6135c11c8159176a060408882c527b212944f8926513e5024e02b806310a2021c9ae87950d5a05c40a58b9b0f0a078417f80610126015a04fc05700c2018c4288013010e4d743ca86ad257a1e3c7fa8785258e078404f82ff01270284176811480270184176806310a2) (ReplayFast.packedGroup 6 0x20ea00dc7530021004e03b897c801f0044009801b0c12181c0079005003a430400f81ef00a9007e008801d2182004c00d860701762c0200ec0110026006c3038650803700442238012801f0044009801d217e13c400784cf0022005400984f1003a42fc00d83d1214e3b3c00f814102ee48f200fc0110076004c27890bd00a2014c7a78f73019e129c0348cdf0239003e008801309e20ca43628609003638146af90b7001e087c49d81fc801f07e4126801b0026381485781bd08860d840fe825d0376073c0e681930f9e4184003800f24420a2c481401d80221e2c009401b80221b6400880130c12006c80280b100c2006c802801d000e08540bf824920e90076008801b00263bbc00e800100510076008801b200a004c30485031dde1c0438686430dc6194434c86c72182084402a802f03de007c00e8b04805301844f2401b8022004c3048e47050e48a40fc801b023e00c40dd81cf039a418401480610022004c3048e4724520a1c00d8031039a001c02d81cf20c207440dd81f9023e09347e883d1214e42bc1ae8035008a065c3c38829213a33fc19d4045808a04b47b9403581ea3e9a014c061049a004c7e88ecf26e641d46ae826f067a3d3c84e80cf006a20a498c8068803700440098503217a3f44035805100a63b3c8538f4f00523dcc06784028027004427a801100c2006c36188050dc61c04382804b1c66004c3b7801100c2006c402804b0d861b8c38087050026401471988070ec242f4153827704aa07b400a82648027004c0fc404b809642f200dd0bd0036012e7678235214d006e0258091003600447458701017e0e7498981c2809700440488d65002a42f41948e8b0db21c043818841085a38cc28c841121821cc40f68acf1879006e0488015217a01bc853801b00961db47b990c1094e1cc2048d0af217a0824853408b80c2063410c402780c207e4058818d054e009c043408983da03ca043c06103f202c40c682a71ffd020627a801080fb005403cc01100f22bd4631807d010e4ffc087863f14ea4a446488121010201845fb86b311d2191c64a408780c201e403e8bf715ea1acc043847f14063104715802a810f02040308bf7021e29d457286370c6a29d40878c4080fb318c57a8c8d020e067ca1f407995ea27dc00a8077021a01e43eb8c8d020e1e8203cc10d00f2021c0f0807c810f1584040c6e9192901f600886b30202325464886e90c8e18ac04481210f4201c472a40798c563252015c1e70c6a00aa03bc07918d201f456f8b450022018400681e717c60a8436286b3125613d4465807718c601ec3fb86eb049e31b4118935f048233d49248d05031e192c32681050212078c19382590af6076a03bc1e700ed01f6008800d05e23a3427a8701100a0ccc08a859480f7090c008407980c22f8c2cf85f680ef082c48b40758efe267a031c329002101866fc801080bf4f5423f400b8022084c00586a32515015e10782171dd9011e023824b0456096c7704047808e3b9c11c8ef0809343ac12b8ef8808f094412990d8805b3aec11a906e8057044c924402384622d4200eca991602200456b401995ea0b644f74011802a017c02b804700220294030809d00910046359802d026e1bd43ce801d05c60064015806100460b2c0f0801080af093402380610d6600b402b809d02ba05ba02bc24d0055011e023806302620332023c06300c2011c02b406385ee0184011804880c306b400e4049805a057400e874522e2078413382ad01460bfc2f880d6808f1bb40168682803b00b400e80af008e017c35880870dd21bd43ce809927b202da023c04900550076016804700c6031405780b90d6201d40308087026e007418f8077016e0c5415c808080ef01e403ac15b009203140ae877b00ed018e9298075005a01ec031805e80f701d403cc061010e080402f4075816602da031c6ed00f1011e059805f008e1acc1358060808f03140aa80b700be018c1a280470215018e07683450171015e09880dc803f0764288801e8023017c02482e30d66018c02b807505fe004203ac13705b1015e043814b104e16f40b24049809204a409b80870092004435787890fbe15dc851805e8093017c00a8057013204dc057802d0ac2078417f905f018a05642ee8220805b18ac043402b8166018402f8015026e03c4011c269015d00661578062802b0064011801501fe006401581e1004600441bd8086805700ac00a801909f209cc0af402b84e600ac00a81568057006401182670046005400c80f68047008c20c40299e9e3f440b68f7280472ef400c801509620c8c38685a50b5614d40dc852f0df6124c30786c91d8206d4265819d02fa0e241cd80290182008a00ac4f909260054272913a802b00640b28407020601245158015112a06e401686b300560b3475a81e9013d00b609980e101a617a405d80bc80571bac00c8049145604cc8a240279ffa07d474a402383ca06e40d24019a7061c0c273817b0ed500560e581c7083213a400c80150646124c09b810304e603bc2f581e102661d1402f4019802a124c27b8407112a1bec0dc8d311e86046422e839103ca03041a34015977a1c0c74680ef00460054015801909262ef437d80ef0a6a14dc05586cd032606540688011037235ec0b3802700e900560778015005a07ec19a402d977a14dc0dc871100f6)))) (q (q (ReplayFast.packedGroup 6 0x2cc055800b003e010406f86550086001c05180b30156007c0058017004a011c02080df017204e432a80fd020603ac1f1804900fa07b401e40498b3e004a021c0a30085011e0038047003e477405180b3017204e400580170fc50096003812f014600940594047800e028c0598041017204bc09c801f00161c0c0698111002e0c3c08684bb00ed010e9c385830549010605c80a30166002c00f8017000e04bc005804102f2026c05180b30e0a1c04070832b0191010600f80a301661c14005870104fa21bc0d180e10082060443585d48083028c05987050e02002c070839b0355002e003813900160e5c1ef400b803e028c05980ab0dee0104958845508a2002c2ea4041800e04e439180ff0082010c84781f31d85010e0fa82331d8d0106762908d04964252016c0670b86053c016401f816e001a009c01305b2007a01fc6eb00f500b600380db00a6011c024402980aa19b2003c081000d005e382870110de465c084400f820e18cc3d04007802e00b404380f501f21c8c0078015017a031406b80010e021774020800700522c046368c9d03de0394253943c8053081c01f802880833d24449403f85c24dfc06a4029953200145af400f802e00b407a80f9020200a400784411c12021c06680c501ae0f2c1558036805300b400b8087019a431c7048723049a119432e865b218a015400a80bd00c61c040148007052600dc32382ab040a047c1e8846b253e3b440f0826304de418c7a887a5109630d42b08ad6806f2c0416c8c9c805b005c031807d0196045200bc017014603bc05d8067009a02ac03e8015005a0a84019809d020e07b4854402d802e02ec03380a3009a02ac00a807d01de41dc6e881ed0459005e00b802f006e0a8483b803f20e235940168e3306a610bc112800e807f0824837403781ee177400b8b01005e015464e82a10c6637447554017802e04641098ddf014e03b4028865101fe41f483b8ff30162015403e801503da1cc200bc007040e005c02880a70042038a00bc007040e0104032804300aa0f541e8800f00be029c076804d002e005408f846b006e2bf403582a11ba217da01bc0550bba00dc0198633007d00de02a808b07aa0194150803720ee41bc6348c47094e3c543d288ab1ed9017e54c8b5f006e00d2021c60d1c66017c33285dd002a018c0218079023a03fc1058e990c6e37346ad405f8e7e003c031810a808319449828871000e081c047807f00be3aec01680550796003c8378041000e081c05280bd00c61c04381811f0aae41e40cd881d024a0374056411f95ea0014646404188ba115c83c90730aae010202fc021014e03b402687010e06198400783cb00bd01fe003808f00fe16ec809408b83f202c4045411d8e4603fc6e841199be6084c6ef80a713460132043c067017500a638280871bbe00a202fc4511aca017a06ec2e705c20ae406e41158416003a088c1d700d5042e105807c8153082c42340578156306c05440498216015c024410b9dc6437c11d90d281534ba42b84091815231a2030c09d020e091c048402180c20082084c06125250416030819880230514008410380c20522080c0611c950216042801081ff01840c640f980c21d4207bc817002103d60308d5c81df201400840ed8c720042074c0610639039e030834e81c3018424f40df80c223f206ec06122bd0236046801081af149400840d580c20cf2069c0610889034603088f0819f01840f540cd80c20b72065c06117110316223801081834a4400840bfa59a004205ec87d002102ee3b080108173018494640b785e20042059c6df002102be36d801081571c5400840a78d8e0042052c6c50021028e3618010814301844de409f80c22c6204ec06117c502660308bce812701845e9409180c22f42037c06112dd01ae0308aba80d3180c00840678c0e004202dc06114410156304801080a71b7400840518dca0042026c6e30021012e0308a42808b018451f403b80c22c6a01ac061163900ce0308bfe80630184603402f80c2300a00ec06116e50026004812f001d0026008800f005e00ec36e86090c0e011400e80311ede00247c18033006a39ec14381fd037a115c000821b1ece37cc0b488c6806b0044019801d005e00ec30485b08067003c01a801d039a3d9c018821b1edd00260188f6f003a012c73d8009039a086c7b34009802200bc01d8609003a012c73d80311ede03541f28045049a07f401980511ef6002446485070e821cdc034404b80220074017803b0c1201340fe8011005e00ec1e88f7f0886012c910801d008a093430381bb039e3dac09586511f11012e008802f00760f447bf8f7b267e037a018c06100620074022826f001200bc2ac80cf00d20184008802f0076182400e82870c0e0b747c48ddf1ece01141318f6b038209bc0048751049a1ccc39a8783244e04ac28386631f0500767b0804b1ede00ec2ee80151a46014c0f7801d15bd014e0308011005e00ec30382dd1f12182402a404b80223d84017803b0c0e003c10a8f6705e2084a022c061002200bc01d8609054e3dbc0fc8f6100c20a840f5403b9f0e018401d928d1edd00ee10e822704463d9c73d80671ec100be008800f005e3e1c06f8f7b046a00d609c8e7a8063092473d402f801e3dec10782031cf604fc7c2400d801a004200fc07713b10076319866f20a2) (q (ReplayFast.packedGroup 5 0x5c2ee86b30efe18dc0118b64804f29ec3bf8b5e801f003c00b4005800a0062010c60d002d006600b801915fa01ac0348b01003e2a6402c8b048033005c0108067160218cc00c85dd0d5e2c14011c6e90c8e20fa010c0150042041c56f4021802e177420b8b048037019c00b4019854201aa00bc015002e2b7c03586b105422c14879862b2745005e01380170046006c00f80190e464e1c10680210ab6249a010c0210045006615080191be1009e00d86e90061008e00d86e90cfa045c650401b8036008c00180368047006c00b802303de00cc012c0591941008e10385e9055e05343be822905425034019401b801a02041918d670035008632080c08037005c040801b0042021438080c0804300849cb806c804317a453f401b80361c8c07f8081212a003400a801700f200540f6813514cd005e00b801f12cd005e00f80170c562d9200bc01f006a006c16c8b5f16b2008435980170b062d8c04a823e802f007c00b8019801a079a00bc0351d6e492459b80290415004e10581130131001e8dc8006801f02bc003400b80a6001a001c015000e005c00580670272014c06d85c9001e004c00c800322523afc0fa9086803341140fa8ea68007001c007800b0272005c001802d04363b8c3308ee88027001c007800b00a604e400b80db0b923b9482380b904364222007c0070016014c033813900d2000c012800f002609448948ec48027001c007800b00d2019c001802500a6005c894908c801f002c03480670006005c0388009094e0242001c007002e002c033813900a6000c2b2854500e20fda001c0070016010c00780030a62005c09c8013000e01a4033803c8027190c07480be8007001c021800f002a005c005813900d202e406f80b70082000c03b80130dda2692001c00700ce01a402980a3000607b406d85c90151000e3218af5176a1bb400c93d9021a17043cd813b0eea10b40ba8003010639d2007c007002a005c005806700d202bc24880b7004e01040d4813b0dd6004c3758049009a2bd408687d7001e008a026c6eb041607b400485a701e5012600c92330111011e03b8970804f001c0058067002e04e403480af00a6031c0134043800e002c05781a70083001c00b800b00ce04e4034803d80a6009a012c2a100c1005e003800b00a6019c0758017009e1d6c2674017800e03ac0058067015e005c228828f004a120c0d480b723ba060c0c84025804a002c0348de6804b001c0058dc100ce119409c806900a6177407f803d03f200947ff82351d2900f600380ff0016370423280690bba07e47fb80258fb2033a00bc0070016019c3ad8053099d002e003813d0146) (ReplayFast.packedGroup 4 0xc0104009802a00cc00b85dd013a0024083943f0031002600a80170bba0274002801900ce046c0494007803e001a002c023000a00cc00f800f004e00a4087800d00122564003c00701f5002600a800d0046009c014810f0012027c04e86350a6606fc039803a8013005400b800b021e003404e85af059e081c109818b011a004c23f800920a6129c8224029802a00a4011801901ce1cac01840298046007c01a4025848e02d2011c029003e008c4cf8023005201645044023801e0064013801f004a00342d7831b021e084c01182070316023478181bf0dd60034103801700161acc015801508fe01f40858c3503da414a011c0190d660a8400b85dd003e008c5b24025803e0092014c019004e007c012800d0052468a011c62b004500a600a800f02d601dc08686b30f2a1fbc0a5936f059249dc9778687048e12ac59981ed1626031c5aa4025800a00945af4027805200b4013801f00ea0062016c0150032009c01481e900ee043416687990e52007c00b85dd0b5e00b414c90fd03d2005c2ee8095031100b600c8029003e1dfc01a4029803e00540138047003200a4037810d00b61cac0224029803e28c402c8a82804f007c0078723000a16bc00c86b301fe009c00680291462012c103853d14764ecc1098a5d1b1a00aa014c01901fe))) (q (ReplayFast.packedGroup 3 0x29fc00a803f01e1003e00b800b21064204104907e8003007429880030072000400740138006005c03480050025007600f8003002e01a400580190d660014017801316c601f415081ed041649cc5028021003a312c23f8e5300550086001801700d2001403e820b002607b401782a1001603448ee90830196433a00ac015030d003e0078f02803b003c9d94013802a31b2004c015001e005c2ee8033001202740028013020e019c00e81f70209007600a801700660274009810700ce001400c80a1021a0392009c015001e006401981ef002e17743198009013a001404b85a110461e740018067003a07dc94a80a08007) (q (ReplayFast.packedGroup 2 0x234009801918960094502400b801e0004001801700d200144aa800b14fd003e00f8003002e01a40028b628017000c00c80010542005c0348005274e312c3cc872d0185000600182a1003e007400b80690016001431f853100021c8c02e8057002a004406891dd001d0056000801d0006005c0348019000a) (ReplayFast.packedGroup 1 0x400d8005000632740018019001203648d14003801a0006001801700d200140178003002e01a40028001126200140008003002e01a4003801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35781 : (runProg 6 (evenMask 217) (s35781,get4 s35781 0) p35781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35781 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7520,(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5047 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1918 u117 117),(R Z5643 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u20 Z2686 20),(R Z6548 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4119 u63 63) u127 127),Z7698,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5308 u117 117),Z1128,Z1128⟩,⟨Z2078,(R Z5828 u117 117),Z2078,Z2078⟩,⟨(R u57 Z2944 57),Z6746,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4467 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1485,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1485,Z1485⟩,⟨(R u76 Z2287 76),Z6056,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3201 126),Z6883,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4945 u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u57 Z2525 57),Z6392,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3515,Z7155,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z982 20),Z5209,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1948 u46 46),Z5691,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2740,Z6596,Z2740,Z2740⟩⟩,⟨⟨Z293,(R Z4260 u90 90),(R Z7739 u28 28),Z293⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5332 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 Z2128 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6807,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4562,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1554,Z5444,Z1554,Z1554⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),Z4966,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z5559,Z1819,Z1819⟩,⟨Z2586,Z6428,Z2586,Z2586⟩,⟨Z3574,(R (R Z7238 u28 28) u75 75),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7602,(R u1 Z42 1)⟩,⟨Z1054,Z5245,Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6644,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4327,(R Z7762 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2223 107),Z5968,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z4669 u63 63) u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5469 u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2423 u43 43),(R (R Z6204 u75 75) u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3375,Z6967,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,(R Z5582 u117 117),Z1835,Z1835⟩,⟨Z2642,Z6476,Z2642,Z2642⟩,⟨Z3620,Z7326,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R Z7647 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),Z5271,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2888 56),Z6702,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4382,(R Z7812 u98 98),(R u71 Z364 71)⟩,⟨(R Z1388 u75 75),(R Z5390 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6008,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3119,(R Z6856 u98 98),Z3119,Z3119⟩⟩,⟨⟨Z646,(R (R (R Z4718 u63 63) u117 117) u127 127),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5499 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6272,Z2485,Z2485⟩,⟨Z3427,Z7090,Z3427,Z3427⟩⟩,⟨⟨Z864,(R (R Z5020 u63 63) u127 127),Z864,Z864⟩,⟨Z1869,Z5615,Z1869,Z1869⟩,⟨Z2668,Z6512,Z2668,Z2668⟩,⟨Z3671,Z7391,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R Z7529 u28 28),(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z5053 u63 63) u117 117) u127 127),Z943,Z943⟩,⟨(R Z1922 u117 117),(R (R Z5652 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2706,(R Z6555 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z265,Z4200,(R Z7708 u98 98),Z265⟩,⟨(R u7 Z1139 7),(R Z5316 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u120 120),(R (R Z5837 u63 63) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2948 57),Z6765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z457,(R Z4500 u117 117),Z457,Z457⟩,⟨Z1496,Z5418,Z1496,Z1496⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨(R u126 Z3205 126),Z6888,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,(R (R (R Z4951 u63 63) u90 90) u127 127),Z705,Z705⟩,⟨Z1788,Z5534,Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z6404,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z7166,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7584,(R u65 Z30 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5216,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1965,(R (R Z5701 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2772,(R Z6610 u98 98),Z2772,Z2772⟩⟩,⟨⟨Z297,(R Z4296 u90 90),(R (R Z7744 u28 28) u98 98),Z297⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2157 u46 46),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2964 121),Z6811,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4584,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1564,Z5454,Z1564,Z1564⟩,⟨(R u126 Z2380 126),Z6162,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3331,Z6920,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4972,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1823,Z5564,Z1823,Z1823⟩,⟨(R Z2610 u98 98),Z6440,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3593,(R (R Z7253 u28 28) u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,Z7612,(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),Z5251,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5743 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2828 56),Z6656,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4340,(R Z7768 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z5980,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6838,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z615,(R Z4680 u117 117),Z615,Z615⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5482,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z6224 u75 75),Z2429,Z2429⟩,⟨Z3382,Z6990,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z830 1),Z4996,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1849,Z5591,Z1849,Z1849⟩,⟨Z2649,Z6488,Z2649,Z2649⟩,⟨Z3637,Z7338,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,Z7674,(R Z163 u12 12)⟩,⟨Z1108,Z5285,Z1108,Z1108⟩,⟨(R u56 Z2042 56),(R (R Z5778 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6713,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4400,Z7823,(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1392 u75 75),(R Z5395 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6016,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6862 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z651,(R (R Z4731 u63 63) u127 127),Z651,Z651⟩,⟨(R u65 Z1701 65),Z5509,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u80 Z2490 80),Z6288,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3445,Z7105,Z3445,Z3445⟩⟩,⟨⟨(R u20 Z875 20),(R Z5032 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1876,(R Z5628 u117 117),Z1876,Z1876⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6517,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3690,(R Z7491 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7566,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5196 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,Z5661,Z1928,Z1928⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6566 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z270,Z4228,Z7726,Z270⟩,⟨(R u7 Z1146 7),(R Z5321 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2952 121),Z6793,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4524,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1530 126),Z5425,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2319 u46 46),Z6092,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3209 126),Z6892,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4956,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),(R (R Z5541 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2561,(R Z6409 u28 28),Z2561,Z2561⟩,⟨Z3534,(R Z7184 u75 75),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R (R Z7589 u28 28) u98 98),(R u65 Z34 65)⟩,⟨Z1030,(R (R Z5221 u63 63) u127 127),Z1030,Z1030⟩,⟨(R Z1973 u98 98),Z5712,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z2781 62),(R Z6616 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7750 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5344 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,Z5930,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6816,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4588 u63 63) u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1578 u63 63),Z5459,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2388 126),(R Z6180 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,Z6928,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4978 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1827,(R Z5568 u117 117),Z1827,Z1827⟩,⟨Z2614,Z6445,Z2614,Z2614⟩,⟨Z3611,(R Z7279 u75 75),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7622,(R u65 Z67 65)⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R (R Z5752 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6672,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4364,Z7791,(R u7 Z337 7)⟩,⟨Z1352,(R Z5366 u90 90),Z1352,Z1352⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5990 u28 28),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3092 u64 64),(R Z6844 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z625,(R (R Z4692 u63 63) u127 127),Z625,Z625⟩,⟨(R u80 Z1646 80),Z5488,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u107 Z2440 107),Z6244,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3388,(R Z6997 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),(R Z5008 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,Z5602,Z1854,Z1854⟩,⟨Z2660,(R Z6495 u28 28),Z2660,Z2660⟩,⟨Z3645,(R Z7357 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3966,(R Z7690 u28 28),Z194⟩,⟨Z1116,(R Z5294 u117 117),Z1116,Z1116⟩,⟨Z2052,(R (R Z5788 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u57 Z2935 57),(R Z6731 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,Z7837,(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),(R (R Z5399 u90 90) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2276 107),Z6026,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6867,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4927,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1717,Z5515,Z1717,Z1717⟩,⟨Z2501,Z6358,Z2501,Z2501⟩,⟨Z3452,Z7126,Z3452,Z3452⟩⟩,⟨⟨Z882,Z5037,Z882,Z882⟩,⟨Z1893,Z5633,Z1893,Z1893⟩,⟨(R u56 Z2677 56),Z6527,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3710,Z7510,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7571,(R u65 Z22 65)⟩,⟨(R u20 Z974 20),(R Z5203 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1936,Z5680,Z1936,Z1936⟩,⟨Z2726,Z6584,Z2726,Z2726⟩⟩,⟨⟨Z289,Z4248,Z7732,Z289⟩,⟨(R u20 Z1193 20),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5853 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),Z6799,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4540 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),Z5432,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,(R Z6104 u75 75),Z2334,Z2334⟩,⟨(R u126 Z3306 126),Z6896,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4961,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u107 Z1805 107),Z5546,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2579,Z6416,Z2579,Z2579⟩,⟨Z3568,(R Z7216 u75 75),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7593 u28 28),(R u1 Z38 1)⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨Z1977,(R Z5728 u117 117),Z1977,Z1977⟩,⟨(R u62 Z2789 62),(R Z6628 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4313,(R Z7755 u28 28),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5350 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u98 98),Z5960,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4648 u63 63) u127 127),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1591,Z5465,Z1591,Z1591⟩,⟨(R u126 Z2394 126),(R Z6192 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,Z6954,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z808 80),Z4984,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1831,Z5575,Z1831,Z1831⟩,⟨Z2630,(R Z6456 u28 28),Z2630,Z2630⟩,⟨Z3616,Z7320,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,Z7632,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R Z5264 u117 117),Z1095,Z1095⟩,⟨(R u71 Z2018 71),(R Z5764 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6686,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4370,(R Z7801 u98 98),(R u7 Z344 7)⟩,⟨Z1360,(R Z5375 u90 90),Z1360,Z1360⟩,⟨Z2256,(R Z6000 u98 98),Z2256,Z2256⟩,⟨Z3114,Z6849,Z3114,Z3114⟩⟩,⟨⟨Z632,(R (R Z4706 u63 63) u127 127),Z632,Z632⟩,⟨Z1654,(R (R Z5493 u63 63) u127 127),Z1654,Z1654⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6256 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3415,Z7036,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1865 u98 98),(R (R Z5607 u63 63) u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2664,(R Z6502 u98 98),Z2664,Z2664⟩,⟨Z3663,(R Z7375 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4095,(R Z7694 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z5301,Z1124,Z1124⟩,⟨Z2069,Z5821,Z2069,Z2069⟩,⟨(R u57 Z2940 57),Z6741,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4440,Z7848,(R u65 Z421 65)⟩,⟨Z1461,(R (R Z5404 u90 90) u117 117),Z1461,Z1461⟩,⟨(R u76 Z2281 76),(R Z6036 u75 75),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3197 126),Z6876,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4938 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1729,(R (R Z5520 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6368,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3481,(R Z7145 u98 98),Z3481,Z3481⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5042,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,Z5638,Z1898,Z1898⟩,⟨(R u20 Z2681 20),(R Z6536 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3725,Z7515,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7521,(R u1 Z6 1)⟩,⟨Z917,Z5049,Z917,Z917⟩,⟨Z1919,(R (R Z5646 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2694,(R Z6550 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z247,(R (R Z4120 u63 63) u127 127),Z7701,Z247⟩,⟨(R u7 Z1132 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u120 120),(R (R Z5831 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2945 57),(R Z6755 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R (R Z4468 u63 63) u127 127),Z440,Z440⟩,⟨Z1487,(R (R Z5413 u90 90) u117 117),Z1487,Z1487⟩,⟨(R u76 Z2288 76),Z6058,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3202 126),(R Z6884 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4946 u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1737,Z5527,Z1737,Z1737⟩,⟨(R u121 Z2535 121),Z6394,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,Z7158,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z7579,(R u65 Z27 65)⟩,⟨(R u20 Z983 20),Z5210,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1949 u46 46),(R (R Z5692 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2741,Z6600,Z2741,Z2741⟩⟩,⟨⟨Z294,(R Z4274 u90 90),(R (R Z7741 u28 28) u98 98),Z294⟩,⟨Z1222,(R Z5333 u90 90),Z1222,Z1222⟩,⟨Z2136,(R (R Z5862 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4570,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1555,Z5447,Z1555,Z1555⟩,⟨Z2346,Z6151,Z2346,Z2346⟩,⟨Z3322,(R Z6913 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4967,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1820,Z5560,Z1820,Z1820⟩,⟨Z2590,Z6430,Z2590,Z2590⟩,⟨Z3575,(R Z7244 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,Z7603,(R u1 Z43 1)⟩,⟨(R Z1070 u87 87),(R (R Z5246 u63 63) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1990 7),(R Z5739 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z6646,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4328,(R Z7763 u28 28),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),(R Z5356 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2226 107),Z5976,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R (R Z4670 u63 63) u127 127),Z599,Z599⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6208 u75 75),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3376,(R Z6972 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4990 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1836,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1836,Z1836⟩,⟨Z2645,Z6480,Z2645,Z2645⟩,⟨Z3632,Z7328,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R Z7648 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5273 u117 117),Z1103,Z1103⟩,⟨Z2024,(R (R Z5773 u63 63) u127 127),Z2024,Z2024⟩,⟨(R u56 Z2891 56),Z6708,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4390,(R Z7813 u98 98),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1389,(R Z5391 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2269 107),Z6010,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3120,(R Z6858 u98 98),Z3120,Z3120⟩⟩,⟨⟨Z647,(R (R (R Z4719 u63 63) u117 117) u127 127),Z647,Z647⟩,⟨(R u1 Z1674 1),(R (R Z5502 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2487 80),Z6276,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3428,Z7096,Z3428,Z3428⟩⟩,⟨⟨(R u20 Z866 20),Z5029,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1870 u98 98),(R (R Z5616 u63 63) u127 127),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u20 Z2670 20),Z6514,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3675,Z7392,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7553,(R u1 Z15 1)⟩,⟨Z958,(R (R Z5056 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1923 u117 117),Z5653,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6560 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z267,Z4212,Z7719,Z267⟩,⟨(R u7 Z1141 7),(R Z5317 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5839 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6770,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z458,Z4508,Z458,Z458⟩,⟨Z1497,Z5419,Z1497,Z1497⟩,⟨Z2313,Z6076,Z2313,Z2313⟩,⟨(R u126 Z3206 126),Z6889,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4953,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),Z5535,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2548 121),Z6406,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z7167,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7586,(R u65 Z31 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z5217,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1966,(R Z5703 u117 117),Z1966,Z1966⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6611 u98 98),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z298,(R (R Z4300 u90 90) u117 117),(R (R Z7745 u28 28) u98 98),Z298⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5340 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2159 u46 46),Z5890,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4585 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1565,Z5456,Z1565,Z1565⟩,⟨(R u126 Z2382 126),Z6164,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,Z6921,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4973,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1824,(R (R Z5565 u63 63) u127 127),Z1824,Z1824⟩,⟨(R Z2611 u98 98),Z6442,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3596,(R (R Z7255 u28 28) u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,Z7613,(R u65 Z63 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5254 u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2831 56),Z6660,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4348,(R Z7772 u98 98),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1312 u28 28),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5984,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u121 Z3059 121),(R (R Z6840 u28 28) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,Z4688,Z620,Z620⟩,⟨Z1637,Z5483,Z1637,Z1637⟩,⟨(R u107 Z2432 107),(R Z6226 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3384,(R (R Z6993 u28 28) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z833,Z4997,Z833,Z833⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨Z2655,Z6492,Z2655,Z2655⟩,⟨Z3641,Z7339,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3878,Z7682,(R u76 Z182 76)⟩,⟨Z1110,Z5287,Z1110,Z1110⟩,⟨(R u56 Z2044 56),(R Z5779 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6722,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4404,Z7825,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1393 u75 75),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2273 107),Z6020,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6863,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4732 u63 63) u127 127),Z652,Z652⟩,⟨(R u65 Z1703 65),Z5511,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2495 80),Z6292,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3446,Z7113,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z877 20),Z5034,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨Z2674,Z6519,Z2674,Z2674⟩,⟨Z3691,Z7499,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7567,(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5197 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1930,(R (R Z5662 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2722,(R Z6568 u28 28),Z2722,Z2722⟩⟩,⟨⟨Z271,Z4232,Z7727,Z271⟩,⟨(R u7 Z1148 7),(R Z5322 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5848 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2953 121),Z6794,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4528,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1535 126),(R Z5427 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2320 u46 46),Z6095,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3210 126),(R Z6893 u98 98),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4958,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1796 107),Z5543,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2572,(R Z6410 u28 28),Z2572,Z2572⟩,⟨Z3563,(R Z7185 u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z7590 u28 28),Z35⟩,⟨Z1032,Z5224,Z1032,Z1032⟩,⟨Z1974,(R Z5713 u117 117),Z1974,Z1974⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6620 u98 98),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7751 u28 28),(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R Z5345 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2183 u98 98),Z5947,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6817,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4636 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1579 u63 63),(R Z5460 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2390 126),(R Z6184 u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z6948,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z800 80),Z4979,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1828,Z5570,Z1828,Z1828⟩,⟨Z2619,Z6448,Z2619,Z2619⟩,⟨Z3613,Z7308,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7623,(R u65 Z69 65)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z5761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6675,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4365 u63 63) u127 127),(R Z7798 u98 98),(R u7 Z338 7)⟩,⟨Z1353,(R (R Z5369 u90 90) u117 117),Z1353,Z1353⟩,⟨Z2242,(R Z5992 u28 28),Z2242,Z2242⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6845 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z626,(R Z4696 u117 117),Z626,Z626⟩,⟨(R u80 Z1649 80),Z5489,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2451 u127 127),Z6248,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3390,Z7023,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),Z5010,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1861,Z5603,Z1861,Z1861⟩,⟨Z2661,(R Z6496 u28 28),Z2661,Z2661⟩,⟨Z3647,(R Z7358 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4056,(R Z7691 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5296,Z1119,Z1119⟩,⟨Z2057,Z5817,Z2057,Z2057⟩,⟨(R u57 Z2936 57),Z6735,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4418 u63 63) u127 127),Z7839,(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R Z5401 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6028,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u62 Z3181 62),Z6868,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4933 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z5516,Z1723,Z1723⟩,⟨Z2507,Z6359,Z2507,Z2507⟩,⟨Z3454,(R Z7132 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z897,(R Z5038 u117 117),Z897,Z897⟩,⟨Z1894,(R Z5634 u117 117),Z1894,Z1894⟩,⟨(R u56 Z2678 56),Z6528,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3712,(R Z7512 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,Z7572,(R u65 Z23 65)⟩,⟨(R u20 Z976 20),(R (R Z5204 u90 90) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1937,(R Z5683 u117 117),Z1937,Z1937⟩,⟨Z2729,Z6588,Z2729,Z2729⟩⟩,⟨⟨Z290,(R (R Z4251 u63 63) u127 127),(R Z7734 u28 28),Z290⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5327 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5855,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),Z6804,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4548,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1546 126),Z5436,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,Z6108,Z2336,Z2336⟩,⟨(R (R Z3315 u120 120) u127 127),Z6897,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4962 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u107 Z1808 107),(R Z5547 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2581,(R Z6418 u98 98),Z2581,Z2581⟩,⟨Z3569,(R (R Z7217 u28 28) u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R Z7594 u28 28),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z5234 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),Z6632,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4316,(R Z7757 u28 28),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u98 98),(R Z5962 u75 75),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4656,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5466,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2401,(R (R Z6195 u28 28) u75 75),Z2401,Z2401⟩,⟨Z3359,Z6957,Z3359,Z3359⟩⟩,⟨⟨Z811,Z4985,Z811,Z811⟩,⟨Z1832,(R (R Z5576 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2632,Z6460,Z2632,Z2632⟩,⟨Z3617,(R Z7322 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,Z7634,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),Z5266,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z5767 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2881 56),Z6688,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4372,(R Z7803 u98 98),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5376 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6001,Z2259,Z2259⟩,⟨Z3115,Z6850,Z3115,Z3115⟩⟩,⟨⟨Z635,(R (R Z4707 u63 63) u127 127),Z635,Z635⟩,⟨Z1659,(R Z5495 u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6260,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3422,(R Z7049 u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),Z5016,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u98 98),Z5610,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2665,(R Z6504 u98 98),Z2665,Z2665⟩,⟨Z3665,Z7383,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4102,(R Z7695 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R (R Z5302 u63 63) u127 127),Z1125,Z1125⟩,⟨Z2071,(R (R Z5822 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u57 Z2941 57),Z6743,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4452,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R Z5406 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2283 76),Z6040,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3198 126),Z6877,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z683,(R Z4939 u90 90),Z683,Z683⟩,⟨Z1730,Z5522,Z1730,Z1730⟩,⟨(R u57 Z2521 57),Z6376,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,(R Z7147 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R Z913 u84 84),(R Z5043 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,(R Z5639 u117 117),Z1899,Z1899⟩,⟨(R u56 Z2683 56),(R (R Z6538 u28 28) u98 98),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3729,Z7516,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R Z7526 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z921 20),(R (R Z5050 u63 63) u127 127),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1920 u117 117),(R Z5648 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2695,(R Z6552 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z259,(R Z4192 u90 90),Z7703,Z259⟩,⟨(R u7 Z1135 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2080 u120 120),(R Z5833 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2946 57),(R Z6757 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,Z4472,Z446,Z446⟩,⟨Z1490,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1490,Z1490⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨(R u126 Z3203 126),Z6885,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z696,(R Z4947 u90 90),Z696,Z696⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z6398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7163,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7581,(R u65 Z28 65)⟩,⟨(R u20 Z986 20),Z5211,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1954,Z5696,Z1954,Z1954⟩,⟨Z2743,(R Z6602 u98 98),Z2743,Z2743⟩⟩,⟨⟨Z295,(R Z4291 u90 90),(R (R Z7742 u28 28) u98 98),Z295⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5334 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2140,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2140,Z2140⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4576 u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1556,Z5452,Z1556,Z1556⟩,⟨Z2347,Z6152,Z2347,Z2347⟩,⟨Z3323,Z6918,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z787 80),Z4969,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1821,Z5561,Z1821,Z1821⟩,⟨(R Z2607 u98 98),Z6432,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3589,(R Z7246 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R Z7607 u98 98),(R u1 Z44 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5247,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6650,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),Z4330,(R Z7764 u28 28),(R u71 Z327 71)⟩,⟨Z1296,(R Z5357 u90 90),Z1296,Z1296⟩,⟨(R u107 Z2232 107),Z5977,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6835,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z606,(R (R Z4671 u63 63) u127 127),Z606,Z606⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5472 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6212 u75 75),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3378,Z6980,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z827 1),Z4992,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,(R (R Z5586 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2646,Z6484,Z2646,Z2646⟩,⟨Z3633,Z7329,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7650 u28 28),Z141⟩,⟨Z1104,Z5275,Z1104,Z1104⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨(R u56 Z2894 56),Z6710,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4392,(R Z7817 u98 98),(R u71 Z366 71)⟩,⟨(R Z1390 u75 75),(R Z5392 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2270 107),Z6012,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3121,(R Z6859 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z649,(R (R (R Z4720 u63 63) u117 117) u127 127),Z649,Z649⟩,⟨(R u65 Z1698 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,Z6280,Z2488,Z2488⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z869,Z5030,Z869,Z869⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨(R u56 Z2671 56),Z6515,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3677,Z7489,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7559,(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5193 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6562 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z4216,Z7723,Z268⟩,⟨(R u7 Z1143 7),(R Z5319 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R Z5842 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2950 121),Z6772,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R (R Z4510 u63 63) u127 127),Z459,Z459⟩,⟨Z1498,Z5423,Z1498,Z1498⟩,⟨(R Z2316 u46 46),Z6080,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3207 126),Z6890,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4954,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),(R Z5538 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2556 u117 117),Z6407,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3530,(R (R Z7178 u28 28) u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7587,(R u65 Z32 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5218 u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1971 u98 98),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 Z2777 62),(R Z6612 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4306 u90 90),(R (R Z7746 u28 28) u98 98),(R u7 Z302 7)⟩,⟨Z1235,(R Z5341 u90 90),Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z5899,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6813,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4586 u63 63) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1574,Z5457,Z1574,Z1574⟩,⟨(R u126 Z2384 126),Z6168,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,(R Z6922 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4975 u117 117),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1825,Z5566,Z1825,Z1825⟩,⟨(R Z2612 u98 98),Z6443,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3609,(R Z7261 u75 75),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7617,(R u65 Z64 65)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5748 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2832 56),Z6664,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z334,Z4352,Z7783,Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5363 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z5986,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z621,(R (R Z4690 u63 63) u127 127),Z621,Z621⟩,⟨(R u80 Z1638 80),(R Z5484 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2434 107),(R Z6232 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3385,(R Z6995 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),Z5000,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R (R Z5597 u63 63) u127 127),Z1851,Z1851⟩,⟨Z2658,(R Z6493 u28 28),Z2658,Z2658⟩,⟨Z3642,Z7348,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3879,(R Z7688 u28 28),(R u76 Z185 76)⟩,⟨Z1112,(R Z5288 u117 117),Z1112,Z1112⟩,⟨(R u56 Z2047 56),(R (R Z5782 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6724,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4406 u117 117),Z7827,(R u71 Z370 71)⟩,⟨(R u76 Z1426 76),(R Z5397 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2274 107),Z6022,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6864,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z657,Z4922,Z657,Z657⟩,⟨(R u65 Z1704 65),Z5513,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2498 80),Z6352,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3447,(R Z7118 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5035 u63 63) u127 127),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1885,(R (R Z5631 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u20 Z2675 20),Z6524,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3707,Z7500,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R Z5200 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1931,(R Z5668 u117 117),Z1931,Z1931⟩,⟨Z2723,Z6576,Z2723,Z2723⟩⟩,⟨⟨Z272,(R Z4239 u117 117),Z7728,Z272⟩,⟨(R u7 Z1149 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2954 121),Z6795,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4536,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1536 126),Z5429,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2325,Z6098,Z2325,Z2325⟩,⟨(R u126 Z3302 126),Z6894,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4959,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,Z5544,Z1797,Z1797⟩,⟨Z2573,(R Z6411 u28 28),Z2573,Z2573⟩,⟨Z3564,(R Z7204 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,(R Z7591 u28 28),(R u1 Z36 1)⟩,⟨Z1038,Z5227,Z1038,Z1038⟩,⟨(R Z1975 u98 98),(R (R Z5716 u63 63) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6622 u98 98),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1245 57),(R Z5346 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2185,Z5956,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6818,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4646 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1580,Z5462,Z1580,Z1580⟩,⟨(R u126 Z2391 126),(R Z6188 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,(R Z6949 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4981,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1829,(R (R Z5571 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2620,Z6452,Z2620,Z2620⟩,⟨Z3614,Z7309,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3861,Z7627,(R Z87 u98 98)⟩,⟨Z1088,Z5262,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5762,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6680,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4366 u63 63) u127 127),(R Z7799 u98 98),(R u7 Z340 7)⟩,⟨Z1358,(R Z5371 u90 90),Z1358,Z1358⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6846 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z628,Z4702,Z628,Z628⟩,⟨(R u80 Z1651 80),(R Z5490 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2454,Z6252,Z2454,Z2454⟩,⟨Z3412,Z7031,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5011 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,(R Z5604 u117 117),Z1863,Z1863⟩,⟨Z2662,Z6498,Z2662,Z2662⟩,⟨Z3651,Z7366,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5297 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2061,Z5818,Z2061,Z2061⟩,⟨(R u57 Z2938 57),Z6737,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4419 u63 63) u127 127),Z7842,(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6030,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6870,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4935,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1724,(R Z5517 u117 117),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6360,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,(R Z7135 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z909,Z5040,Z909,Z909⟩,⟨Z1895,Z5636,Z1895,Z1895⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6530,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3713,Z7513,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,Z7575,(R u65 Z24 65)⟩,⟨(R u20 Z977 20),(R Z5206 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1943,(R (R Z5686 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2732,Z6592,Z2732,Z2732⟩⟩,⟨⟨Z291,(R (R Z4252 u63 63) u127 127),(R Z7736 u28 28),Z291⟩,⟨(R u56 Z1197 56),(R Z5328 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5856 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2958 121),Z6805,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4551 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1547 u90 90),(R (R Z5442 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨Z3317,Z6898,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4964,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,Z5549,Z1814,Z1814⟩,⟨Z2582,Z6422,Z2582,Z2582⟩,⟨Z3570,(R (R Z7228 u28 28) u75 75),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨Z1047,Z5241,Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R Z5734 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),Z6634,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4319,(R Z7759 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5352 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2217 107),(R Z5964 u75 75),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3020 57),Z6830,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4660 u117 117),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5467,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2403,(R (R Z6196 u28 28) u75 75),Z2403,Z2403⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),Z4986,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5577 u117 117),Z1833,Z1833⟩,⟨Z2635,Z6468,Z2635,Z2635⟩,⟨Z3618,Z7323,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,Z7641,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z5267 u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),Z5769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u56 Z2884 56),Z6694,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4376,(R Z7808 u98 98),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1365 u28 28),(R Z5380 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6002,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3117,Z6852,Z3117,Z3117⟩⟩,⟨⟨Z637,(R (R Z4708 u63 63) u127 127),Z637,Z637⟩,⟨(R u1 Z1663 1),Z5497,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6264 u98 98),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3424,Z7064,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),(R Z5017 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u98 98),Z5611,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2666,Z6506,Z2666,Z2666⟩,⟨Z3668,Z7384,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4108 u117 117),(R Z7696 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5303 u117 117),Z1126,Z1126⟩,⟨Z2074,(R Z5824 u117 117),Z2074,Z2074⟩,⟨(R u57 Z2942 57),Z6744,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4464,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2285,Z6048,Z2285,Z2285⟩,⟨(R u126 Z3199 126),Z6878,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z685,(R Z4942 u90 90),Z685,Z685⟩,⟨Z1734,Z5524,Z1734,Z1734⟩,⟨(R u57 Z2522 57),Z6380,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3509,(R Z7148 u98 98),Z3509,Z3509⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5045,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,Z5641,Z1902,Z1902⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6542 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3732,Z7517,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R Z7527 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z926 20),(R Z5052 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1921 u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2700,(R Z6554 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z261,Z4196,(R Z7707 u98 98),Z261⟩,⟨(R u7 Z1137 7),(R Z5315 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u120 120),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2947 57),(R Z6760 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z450,Z4496,Z450,Z450⟩,⟨Z1495,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1495,Z1495⟩,⟨Z2308,(R Z6064 u28 28),Z2308,Z2308⟩,⟨(R u126 Z3204 126),Z6887,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z703,(R Z4950 u90 90),Z703,Z703⟩,⟨(R Z1787 u43 43),(R (R Z5531 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z7165,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z7582,(R u65 Z29 65)⟩,⟨(R u20 Z989 20),Z5215,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1959,(R (R Z5697 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2744,(R Z6604 u98 98),Z2744,Z2744⟩⟩,⟨⟨Z296,(R Z4294 u90 90),(R (R Z7743 u28 28) u98 98),Z296⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5335 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2151,(R (R Z5868 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R Z6810 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4582,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1559,(R (R Z5453 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u126 Z2377 126),Z6160,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z6919,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4971,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1822,(R Z5562 u117 117),Z1822,Z1822⟩,⟨Z2608,Z6436,Z2608,Z2608⟩,⟨Z3591,(R (R Z7252 u28 28) u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R Z7608 u98 98),(R u1 Z45 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5248,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2826 56),Z6652,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4332,(R Z7765 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5359 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),Z5978,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z3048 121),Z6837,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,(R (R Z4672 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5481,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6216 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3380,Z6983,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z828 1),Z4995,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1838,Z5588,Z1838,Z1838⟩,⟨Z2647,Z6486,Z2647,Z2647⟩,⟨Z3635,(R Z7333 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3876,Z7672,(R u20 Z160 20)⟩,⟨Z1105,(R (R Z5276 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2041,(R Z5775 u117 117),Z2041,Z2041⟩,⟨(R u56 Z2897 56),Z6712,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4396,Z7822,(R u71 Z367 71)⟩,⟨(R Z1391 u75 75),(R (R Z5393 u90 90) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2271 107),Z6014,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3124,(R Z6861 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z650,(R (R Z4730 u63 63) u127 127),Z650,Z650⟩,⟨(R u65 Z1700 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2489 80),Z6284,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3443,Z7102,Z3443,Z3443⟩⟩,⟨⟨Z873,Z5031,Z873,Z873⟩,⟨Z1873,Z5626,Z1873,Z1873⟩,⟨(R u56 Z2672 56),Z6516,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3689,Z7490,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7561,(R u1 Z17 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5195 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1925,(R Z5659 u117 117),Z1925,Z1925⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6564 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z4224,Z7725,Z269⟩,⟨(R u7 Z1145 7),(R Z5320 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R Z5843 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2951 121),Z6775,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z460,(R (R Z4511 u63 63) u127 127),Z460,Z460⟩,⟨Z1499,Z5424,Z1499,Z1499⟩,⟨(R Z2318 u46 46),Z6084,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3208 126),(R Z6891 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4955,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z5540,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3531,(R Z7179 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨Z1023,Z5220,Z1023,Z1023⟩,⟨(R Z1972 u98 98),(R (R Z5707 u63 63) u127 127),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 Z2780 62),(R Z6614 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4308 u90 90),(R Z7749 u28 28),(R u7 Z303 7)⟩,⟨(R u57 Z1239 57),(R Z5342 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),Z5902,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6814,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4587 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1577 u63 63),Z5458,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2386 126),(R Z6172 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4977,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1826,Z5567,Z1826,Z1826⟩,⟨Z2613,Z6444,Z2613,Z2613⟩,⟨Z3610,(R Z7262 u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7619,(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5257 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2838,Z6668,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z335 7),(R Z4356 u117 117),Z7787,(R u7 Z335 7)⟩,⟨Z1341,(R Z5365 u90 90),Z1341,Z1341⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5988,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨Z3071,(R Z6843 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z623,(R (R Z4691 u63 63) u127 127),Z623,Z623⟩,⟨(R u80 Z1640 80),(R (R Z5487 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u107 Z2438 107),Z6240,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3386,(R Z6996 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5001 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1852,Z5601,Z1852,Z1852⟩,⟨Z2659,(R Z6494 u28 28),Z2659,Z2659⟩,⟨Z3644,Z7349,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,(R (R Z7689 u28 28) u98 98),(R Z190 u84 84)⟩,⟨Z1114,(R (R Z5291 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u56 Z2049 56),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6727,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z387,(R Z4408 u117 117),Z7828,Z387⟩,⟨Z1427,(R Z5398 u90 90),Z1427,Z1427⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6024,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6865,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4924,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1706 u98 98),Z5514,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u80 Z2500 80),Z6356,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3451,Z7123,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z879 20),Z5036,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1888,Z5632,Z1888,Z1888⟩,⟨(R u20 Z2676 20),Z6526,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3708,Z7501,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7569,(R u65 Z21 65)⟩,⟨(R u20 Z973 20),(R Z5201 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1934,(R (R Z5671 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2725,Z6580,Z2725,Z2725⟩⟩,⟨⟨Z288,(R Z4240 u117 117),Z7729,Z288⟩,⟨Z1182,(R Z5325 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),(R Z6796 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4539 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),(R (R Z5430 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z6100,Z2332,Z2332⟩,⟨(R u126 Z3303 126),Z6895,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4960,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u107 Z1799 107),Z5545,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2576,(R Z6412 u28 28),Z2576,Z2576⟩,⟨Z3566,(R Z7211 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨Z1041,(R Z5231 u117 117),Z1041,Z1041⟩,⟨(R Z1976 u98 98),Z5727,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6626 u98 98),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7754 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5347 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u98 98),Z5958,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6820,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4647 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1582,(R (R Z5463 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u126 Z2393 126),(R Z6190 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,Z6950,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4983,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1830,(R Z5573 u117 117),Z1830,Z1830⟩,⟨Z2623,(R Z6455 u28 28),Z2623,Z2623⟩,⟨Z3615,Z7316,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,Z7628,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1089,Z5263,Z1089,Z1089⟩,⟨(R u71 Z2016 71),Z5763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6682,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4368 u63 63) u127 127),(R Z7800 u98 98),(R u7 Z341 7)⟩,⟨Z1359,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1359,Z1359⟩,⟨Z2254,(R Z5998 u98 98),Z2254,Z2254⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6847 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z631,Z4704,Z631,Z631⟩,⟨(R u80 Z1652 80),Z5492,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2459,(R Z6255 u28 28),Z2459,Z2459⟩,⟨Z3413,Z7033,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1864,Z5606,Z1864,Z1864⟩,⟨Z2663,Z6500,Z2663,Z2663⟩,⟨Z3661,Z7367,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4093,(R Z7693 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5299 u117 117),Z1123,Z1123⟩,⟨Z2067,(R Z5819 u117 117),Z2067,Z2067⟩,⟨(R u57 Z2939 57),(R Z6740 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4420 u63 63) u127 127),Z7844,(R u65 Z418 65)⟩,⟨Z1447,(R Z5403 u90 90),Z1447,Z1447⟩,⟨Z2279,Z6032,Z2279,Z2279⟩,⟨(R u126 Z3195 126),Z6874,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4937 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1726,Z5519,Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R Z6364 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,Z7141,Z3458,Z3458⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5041 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5637 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2680,Z6532,Z2680,Z2680⟩,⟨Z3715,(R Z7514 u98 98),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,Z7577,(R u65 Z25 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1945 u46 46),(R Z5689 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2735,Z6594,Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4256 u90 90),(R Z7737 u28 28),Z292⟩,⟨(R u20 Z1199 20),(R Z5330 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2126 121),(R Z5858 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6806,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4558,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨Z2344,Z6136,Z2344,Z2344⟩,⟨Z3319,Z6899,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4965 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R (R Z5550 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2585,Z6424,Z2585,Z2585⟩,⟨Z3572,(R Z7234 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨Z1049,(R Z5243 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z5736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),Z6636,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4325,(R Z7761 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5353 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2220 107),Z5966,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z3022 57),(R Z6831 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4666,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5468,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2405,(R Z6200 u75 75),Z2405,Z2405⟩,⟨Z3373,Z6964,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z819 1),(R Z4987 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1834,(R (R Z5580 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2637,Z6472,Z2637,Z2637⟩,⟨Z3619,Z7325,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R Z7646 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),Z5270,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5770 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u56 Z2885 56),Z6700,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4380,(R Z7810 u98 98),(R u71 Z363 71)⟩,⟨Z1372,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨(R (R Z2266 u12 12) u43 43),Z6004,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3118,Z6854,Z3118,Z3118⟩⟩,⟨⟨Z638,(R Z4716 u117 117),Z638,Z638⟩,⟨(R u1 Z1666 1),(R (R Z5498 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6268,Z2482,Z2482⟩,⟨Z3425,Z7084,Z3425,Z3425⟩⟩,⟨⟨Z859,Z5019,Z859,Z859⟩,⟨(R Z1868 u98 98),(R Z5613 u117 117),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2667 56),Z6508,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3670,Z7390,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,(R Z7697 u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5306 u63 63) u127 127),Z1127,Z1127⟩,⟨(R Z2077 u120 120),(R (R Z5827 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2943 57),Z6745,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4466 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R (R Z5408 u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u76 Z2286 76),Z6052,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3200 126),Z6879,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4944 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1735,Z5525,Z1735,Z1735⟩,⟨(R u57 Z2524 57),Z6384,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3512,Z7153,Z3512,Z3512⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5046 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1908,(R (R Z5642 u63 63) u127 127),Z1908,Z1908⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6544 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3733,Z7518,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35781 ok35781)
