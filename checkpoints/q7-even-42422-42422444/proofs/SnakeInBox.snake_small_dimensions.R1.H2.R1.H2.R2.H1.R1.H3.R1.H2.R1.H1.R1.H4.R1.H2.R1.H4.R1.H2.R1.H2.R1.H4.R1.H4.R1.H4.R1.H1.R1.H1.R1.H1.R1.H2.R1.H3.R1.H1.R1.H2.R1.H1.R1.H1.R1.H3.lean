import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28550 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026932871938015243) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 112157300195380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040845519) (lf 828759097586614280) (lf 16040845519) (lf 16040845519)) (lf 3326217)) (node (node (lf 110510650499205) (lf 9371972893730832941080) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719399) (lf 954875278302806092) (lf 3288719399) (lf 3288719399)) (node (lf 69825498701855) (lf 891789697402585100) (lf 69825498701855) (lf 69825498701855)) (lf 3506485)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (node (lf 855786745484361882) (lf 1103469879568367636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130857387704486) (lf 8191237156723686408214) (lf 130857387704486) (lf 130857387704486)) (lf 3539307)) (node (node (lf 10404224882845061103626) (lf 1117009263874179112) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12027736546106338197510) (lf 5534653800828964536328) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 991349) (lf 1071946878650482724) (lf 991349) (lf 991349)) (lf 15033491552))) (node (node (node (lf 1138823) (lf 94568200896536) (lf 1138823) (lf 1138823)) (node (lf 126455045701766) (lf 136347495776308) (lf 126455045701766) (lf 126455045701766)) (node (lf 12544308438262509764628) (lf 882780300735184904) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3211543)) (node (node (lf 9887652990688889487364) (lf 17046683688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879678096) (lf 8486529211176512684116) (lf 11879678096) (lf 11879678096)) (node (lf 17114587295) (lf 7305604288900155785236) (lf 17114587295) (lf 17114587295)) (lf 3178821)) (node (node (lf 116558434312338) (lf 126458870415456) (lf 116558434312338) (lf 116558434312338)) (node (lf 175926223028256) (lf 1103489670912180246) (lf 175926223028256) (lf 175926223028256)) (node (lf 13282196222757367775272) (lf 765696606027989018) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375485)) (node (node (lf 10805829787) (lf 1008900880973856812) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874249) (lf 7305577260705321746440) (lf 57729796874249) (lf 57729796874249)) (node (lf 140754200461496) (lf 999890383721447462) (lf 140754200461496) (lf 140754200461496)) (lf 17046757502))) (node (node (node (lf 1409392645) (lf 918817891967893528) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1026937269984591936) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843353) (lf 6272559594774731063308) (lf 1843353) (lf 1843353)) (lf 3277089)) (node (node (lf 647199) (lf 13690830900) (lf 647199) (lf 647199)) (node (lf 12416606359) (lf 1103458883646619656) (lf 12416606359) (lf 12416606359)) (node (lf 15504023779) (lf 7010510426915794632724) (lf 15504023779) (lf 15504023779)) (lf 3260753)) (node (node (lf 1237139) (lf 900814488306286632) (lf 1237139) (lf 1237139)) (node (lf 46734412161093) (lf 87969185464352) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 101165807829024) (lf 1957999) (lf 1957999)) (lf 83571943735320)) (node (node (lf 53330676293649) (lf 918828889097732140) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535388921869) (lf 6272613635771236352008) (lf 44535388921869) (lf 44535388921869)) (node (lf 14093884496544902529118) (lf 108863999836230) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 9328656436))) (node (node (node (lf 1105927) (lf 837753100688637976) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 8412670170690432434248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14899970250) (lf 6051252709085342334988) (lf 14899970250) (lf 14899970250)) (lf 3309867)) (node (node (lf 3288473613) (lf 139650460008506) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 1103463281961631756) (lf 34638576050203) (lf 34638576050203)) (node (lf 134155788370116) (lf 828750302432985110) (lf 134155788370116) (lf 134155788370116)) (lf 3490145)) (node (node (lf 12416393367) (lf 7114063912) (lf 12416393367) (lf 12416393367)) (node (lf 125907571875973) (lf 134702926594110) (lf 125907571875973) (lf 125907571875973)) (node (lf 958563) (lf 8191102056431446442020) (lf 958563) (lf 958563)) (lf 1138740)) (node (node (lf 12013838499) (lf 1026922976333217844) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 8781388844198808289288) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 108858631127110) (lf 3162371) (lf 3162371)) (lf 1035930178205564986)))) (node (node (node (node (lf 155659) (lf 1026937269984591883) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 1035944469373550644) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750363153) (lf 882806691161735176) (lf 53331750363153) (lf 53331750363153)) (lf 3260685)) (node (node (lf 900803497552822404) (lf 11543085096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228243499) (lf 1008918473831350348) (lf 4228243499) (lf 4228243499)) (node (lf 1576329145188204574) (lf 1071933684510949388) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3440955)) (node (node (lf 10403094675) (lf 125358016593996) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 1103475377126588436) (lf 35738356244511) (lf 35738356244511)) (node (lf 66527500755045) (lf 909809593470238742) (lf 66527500755045) (lf 66527500755045)) (lf 3342703)) (node (node (lf 837756402512576650) (lf 1117015860944044072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15503843527) (lf 6272523563778688778248) (lf 15503843527) (lf 15503843527)) (node (lf 2040053) (lf 855785095410728998) (lf 2040053) (lf 2040053)) (lf 15301640203))) (node (node (node (lf 1204363) (lf 109961363914776) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 8412616119798322495546) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098999269653250196) (lf 891787499989942280) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326231)) (node (node (lf 95117487743109) (lf 109962706092076) (lf 95117487743109) (lf 95117487743109)) (node (lf 1532083) (lf 9150621005030519259220) (lf 1532083) (lf 1532083)) (node (lf 1585320401457348688) (lf 6125039689778361270292) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211591)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 134700241584150) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 828752502127362080) (lf 61030076604459) (lf 61030076604459)) (lf 3473789)) (node (node (lf 10671579287) (lf 1116987273641361452) (lf 10671579287) (lf 10671579287)) (node (lf 13490512009) (lf 6124994647185017716744) (lf 13490512009) (lf 13490512009)) (node (lf 1007725) (lf 8191237167718802685994) (lf 1007725) (lf 1007725)) (lf 102263909990440))) (node (node (node (lf 4630814725) (lf 1143997876691861528) (lf 4630814725) (lf 4630814725)) (node (lf 837764100167843978) (lf 1117015860944044096) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101239497) (lf 7231790286609372577804) (lf 15101239497) (lf 15101239497)) (lf 3211559)) (node (node (lf 1187975) (lf 15435874356) (lf 1187975) (lf 1187975)) (node (lf 12819259559) (lf 1103469878763061256) (lf 12819259559) (lf 12819259559)) (node (lf 15504007331) (lf 101165002719252) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 13745439023113) (lf 4295393320) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926090784102505085681668) (lf 101166076616740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503516619794991923246) (lf 7305793446681575456800) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1026904286984699928)) (node (node (lf 88521290481808) (lf 9150539918246993887276) (lf 88521290481808) (lf 88521290481808)) (node (lf 59928820162629) (lf 720650712538939400) (lf 59928820162629) (lf 59928820162629)) (node (lf 141304358887647) (lf 12348883024) (lf 141304358887647) (lf 141304358887647)) (lf 125353654517812))) (node (node (node (lf 581639) (lf 8486403077401597247512) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8412724213885960978504) (lf 97318390292621) (lf 97318390292621)) (node (lf 1810525) (lf 6493992581253686394892) (lf 1810525) (lf 1810525)) (lf 3440941)) (node (node (lf 5435957257) (lf 15033172032) (lf 5435957257) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 1103469879031496716) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 6493992586751244533782) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 101715094446217) (lf 1026930672914726952) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377182341) (lf 16443179088) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 828759099465662500) (lf 974899) (lf 974899)) (lf 1105984)) (node (node (lf 15235080355) (lf 112155286831156) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 7010510420318724866056) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 130849266532432) (lf 3252619) (lf 3252619)) (lf 109960223064128)))) (node (node (node (node (lf 548883) (lf 1035953267949748324) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1026943867054456884) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502259728) (lf 999900281473581064) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3211535)) (node (node (lf 221195) (lf 13422362664) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9371972922318135263308) (lf 7449600047) (lf 7449600047)) (node (lf 17114603743) (lf 6272568606372032331796) (lf 17114603743) (lf 17114603743)) (lf 3277119)) (node (node (lf 801725406134829203) (lf 139651667968076) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11732696719070832476190) (lf 134700107366420) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66527500754985) (lf 6125039693076896153626) (lf 66527500754985) (lf 66527500754985)) (lf 3408249)) (node (node (lf 4228128799) (lf 1117019159478976552) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 630578719991365640) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147495) (lf 101166210482214) (lf 8121147495) (lf 8121147495)) (lf 1106026))) (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 8412724206189379584058) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966907031) (lf 74773770665992) (lf 14966907031) (lf 14966907031)) (lf 3162395)) (node (node (lf 774698310208405636) (lf 125355869110316) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 9371981940512506298464) (lf 12550824083) (lf 12550824083)) (node (lf 15101321377) (lf 7231844334202947633172) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 1252017190694215686) (lf 15435907174) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 15235326147) (lf 1103473178908606496) (lf 15235326147) (lf 15235326147)) (node (lf 109412288167125515646877738) (lf 828753601639006240) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3383707)) (node (node (lf 14966579351) (lf 9371783753541599313964) (lf 14966579351) (lf 14966579351)) (node (lf 12175202411205714526218) (lf 675614716265152520) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2105565) (lf 93465468338218) (lf 2105565) (lf 2105565)) (lf 126452897726504))) (node (node (node (lf 13221568645) (lf 774702705905336344) (lf 13221568645) (lf 13221568645)) (node (lf 102266058326154) (lf 136347495776320) (lf 102266058326154) (lf 102266058326154)) (node (lf 16711852185) (lf 8191020978444014092300) (lf 16711852185) (lf 16711852185)) (lf 3326247)) (node (node (lf 1695883) (lf 12482773050) (lf 1695883) (lf 1695883)) (node (lf 104465954128038) (lf 134702523547656) (lf 104465954128038) (lf 104465954128038)) (node (lf 57731139018789) (lf 882786897804951572) (lf 57731139018789) (lf 57731139018789)) (lf 3342685)) (node (node (lf 1261021641035644936) (lf 126450682724392) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 125907571876035) (lf 134701180911652) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114718415) (lf 891800692518862880) (lf 17114718415) (lf 17114718415)) (lf 1143997877296545816)) (node (node (lf 1008894837821472912) (lf 9150593961442522431532) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114947084) (lf 6272631650169745866760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140754602934462) (lf 104460584615998) (lf 140754602934462) (lf 140754602934462)) (lf 102263910039610))) (node (node (node (lf 1630343) (lf 8412634115505134338072) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 9150611991234194735176) (lf 97318390243469) (lf 97318390243469)) (node (lf 1567305453124878412) (lf 828753600296828940) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3211569)) (node (node (lf 9731940489) (lf 16643981376) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 1103486371706159116) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808136231) (lf 8191120063133374562326) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 10805780617) (lf 954875276826345512) (lf 10805780617) (lf 10805780617)) (node (lf 8412670170696942895236) (lf 134703328395332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811091) (lf 792723701350400036) (lf 811091) (lf 811091)) (lf 13422911560)) (node (node (lf 1351717) (lf 954873077803057204) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 747672310303211528) (lf 6375989319) (lf 6375989319)) (lf 3449251) (lf 126453166161984)))) (node (node (node (node (lf 1138821) (lf 1144039659006836836) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 125351439925300) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12544308438262509879364) (lf 855758701360300040) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3326223)) (node (node (lf 1269899) (lf 15301640232) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 1144026463994724428) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2089183) (lf 8191029990041315360788) (lf 2089183) (lf 2089183)) (lf 3440961)) (node (node (lf 10182981044251920580612) (lf 14227947604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17114325151) (lf 1103473178237517846) (lf 17114325151) (lf 17114325151)) (node (lf 57731139051561) (lf 828752501724708890) (lf 57731139051561) (lf 57731139051561)) (lf 3506553)) (node (node (lf 6375596059) (lf 94562295382060) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 6124985639985762959368) (lf 57729259986953) (lf 57729259986953)) (node (lf 1693419988264583272) (lf 882796793409601574) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 16644104312))) (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929636) (lf 1144016568390074426) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 2040021) (lf 5682263784414951669772) (lf 2040021) (lf 2040021)) (lf 3326235)) (node (node (lf 253963) (lf 139649520484396) (lf 253963) (lf 253963)) (node (lf 11363716796102272647188) (lf 9150621013826612281444) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6913040483) (lf 828752501322055700) (lf 6913040483) (lf 6913040483)) (lf 3490125)) (node (node (lf 10268893331) (lf 17046683754) (lf 10268893331) (lf 10268893331)) (node (lf 1017924579749298371) (lf 1103489671583268896) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7315742765) (lf 7231889376796291186720) (lf 7315742765) (lf 7315742765)) (lf 123154362793995)) (node (node (lf 35736342749209) (lf 900814490588217388) (lf 35736342749209) (lf 35736342749209)) (node (lf 13758980291) (lf 7305604282303086018568) (lf 13758980291) (lf 13758980291)) (node (lf 1810621) (lf 96764003221552) (lf 1810621) (lf 1810621)) (lf 139647305891880))) (node (node (node (lf 11074183301) (lf 1026904284635496472) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8486421118188385828936) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711753881) (lf 7231799293808627335180) (lf 16711753881) (lf 16711753881)) (lf 3162411)) (node (node (lf 927828394321723526) (lf 123157785346106) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 104465551376534) (lf 134699301863432) (lf 104465551376534) (lf 104465551376534)) (node (lf 107598678058756990325784612) (lf 81370840432660) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3277151)) (node (node (lf 88520954929289) (lf 1026922976333217832) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747322053) (lf 134702523793446) (lf 117111747322053) (lf 117111747322053)) (node (lf 17181819056) (lf 1071944679627227168) (lf 17181819056) (lf 17181819056)) (lf 11543085067)) (node (node (lf 2885984291) (lf 1116987273641803820) (lf 2885984291) (lf 2885984291)) (node (lf 120960038027460) (lf 7305649318299359805448) (lf 120960038027460) (lf 120960038027460)) (node (lf 17249067233) (lf 1071964470836330564) (lf 17249067233) (lf 17249067233)) (lf 954865384912748602))) (node (node (node (lf 79791760533807327459983364) (lf 9371864807339775852568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846773498580123788) (lf 1144024264971468872) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101305037) (lf 765688907835981836) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (node (lf 855787295844221098) (lf 134699570298892) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407143526567) (lf 1071957876451164182) (lf 131407143526567) (lf 131407143526567)) (lf 3391851)) (node (node (lf 1269787) (lf 1008922871206674472) (lf 1269787) (lf 1269787)) (node (lf 12027628456416746422278) (lf 134703731048522) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2007219) (lf 891802891542118436) (lf 2007219) (lf 2007219)) (lf 14228185172)) (node (node (lf 55528357437477) (lf 954875276826345524) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 828755799051681800) (lf 14966972619) (lf 14966972619)) (lf 3211529) (lf 1035937874786959432))))) (node (node (node (node (node (lf 155653) (lf 1035940073810214988) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 1144026463994478644) (lf 125905692565667) (lf 125905692565667)) (node (lf 1071978770998051014) (lf 7010555456314998652936) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3178765)) (node (node (lf 684626317392527492) (lf 9371981900930087698456) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228259887) (lf 9150539935839179931724) (lf 4228259887) (lf 4228259887)) (node (lf 1576312652513787934) (lf 891789699013197836) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522869)) (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 1103472078591655956) (lf 12685107373) (lf 12685107373)) (node (lf 127008761233574) (lf 882787997316579350) (lf 127008761233574) (lf 127008761233574)) (lf 3260783)) (node (node (lf 10671579283) (lf 1144030862041055272) (lf 10671579283) (lf 10671579283)) (node (lf 127007486189767) (lf 5903588682303826657288) (lf 127007486189767) (lf 127007486189767)) (node (lf 958565) (lf 828755801064947750) (lf 958565) (lf 958565)) (lf 15033171979))) (node (node (node (lf 1204359) (lf 10200973336) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 139646433312820) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832804037) (lf 7453376393276635529224) (lf 14832804037) (lf 14832804037)) (lf 3227927)) (node (node (lf 9887797105876965343236) (lf 11543150636) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 1026937270387376212) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 7453178241490100633620) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 954846693886673028) (lf 15033253984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926222913568) (lf 1103492969447112726) (lf 175926222913568) (lf 175926222913568)) (node (lf 13282196222757233557544) (lf 101165405372442) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391869)) (node (node (lf 10805829783) (lf 1026915279751774252) (lf 10805829783) (lf 10805829783)) (node (lf 12101532530700077006856) (lf 666607517010395144) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1040507) (lf 1071947978162110502) (lf 1040507) (lf 1040507)) (lf 17046683659))) (node (node (node (lf 2483134469) (lf 1026904284635398168) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1144030862041055296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2040009) (lf 6493920523659648335884) (lf 2040009) (lf 2040009)) (lf 3326241)) (node (node (lf 647215) (lf 14227767348) (lf 647215) (lf 647215)) (node (lf 12819308711) (lf 1103463281693196296) (lf 12819308711) (lf 12819308711)) (node (lf 15369789635) (lf 747678908983590932) (lf 15369789635) (lf 15369789635)) (lf 3293521)) (node (node (lf 1302679) (lf 1008900880973791272) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 1103473179177041956) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438324327) (lf 999900283084193824) (lf 69826438324327) (lf 69826438324327)) (lf 837753102903230488)) (node (node (lf 10625756950164884619280) (lf 9150503889449974857772) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 51132458688581) (lf 828750301493461000) (lf 51132458688581) (lf 51132458688581)) (node (lf 14093884496544902529086) (lf 108864000032838) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 112159514787892))) (node (node (node (lf 73735) (lf 9371783742546483036184) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 8486457146985404858440) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14899970202) (lf 828750301761896460) (lf 14899970202) (lf 14899970202)) (lf 3326251)) (node (node (lf 5435957261) (lf 13422362688) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 666609718919331852) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 134155788370084) (lf 7231844335302459260950) (lf 134155788370084) (lf 134155788370084)) (lf 3514795)) (node (node (lf 88520954912905) (lf 136347495432232) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377247941) (lf 134703329247300) (lf 125908377247941) (lf 125908377247941)) (node (lf 1007735) (lf 747687705076613156) (lf 1007735) (lf 1007735)) (lf 12482723847)) (node (node (lf 15235063971) (lf 1035930175722176564) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 6272640657369000624136) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 999907975907491910) (lf 3187075) (lf 3187075)) (lf 102261695397899)))) (node (node (node (node (lf 286731) (lf 116557293109332) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 116555346772020) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553310987325458780586000) (lf 891813890416492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293453)) (node (node (lf 900803498022609030) (lf 426024) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449468971) (lf 9371954907919625748556) (lf 7449468971) (lf 7449468971)) (node (lf 1843423) (lf 5682272796012252938260) (lf 1843423) (lf 1843423)) (lf 3473723)) (node (node (lf 12013707411) (lf 126457528238156) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 134702523645972) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498697) (lf 82470352060438) (lf 57731273498697) (lf 57731273498697)) (lf 3482023)) (node (node (lf 1302559) (lf 1144037459110920232) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 828739306377019400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007269) (lf 882806693175001126) (lf 2007269) (lf 2007269)) (lf 15301959780))) (node (node (node (lf 1335435) (lf 112160387203096) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 8412634134196832010298) (lf 57727649128487) (lf 57727649128487)) (node (lf 1827015) (lf 8781541966586139164680) (lf 1827015) (lf 1827015)) (lf 3408153)) (node (node (lf 112709673787525) (lf 112161729380396) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466531) (lf 1117009263874359380) (lf 1466531) (lf 1466531)) (node (lf 1585320401457348640) (lf 6272613642368306118676) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227975)) (node (node (lf 10256524826167014998022) (lf 15301689444) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 1103472078994309146) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609034) (lf 8191093047033168429088) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506557)) (node (node (lf 12819095707) (lf 1144008871808237612) (lf 12819095707) (lf 12819095707)) (node (lf 13490495625) (lf 828744803935240200) (lf 13490495625) (lf 13490495625)) (node (lf 893021) (lf 882798992432857130) (lf 893021) (lf 893021)) (lf 9328656424))) (node (node (node (lf 9463472261) (lf 774702702281457688) (lf 9463472261) (lf 9463472261)) (node (lf 94569476931722) (lf 1035953265466703936) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101239449) (lf 7305577262904345001996) (lf 15101239449) (lf 15101239449)) (lf 3227943)) (node (node (lf 1302673) (lf 868404) (lf 1302673) (lf 1302673)) (node (lf 12819259543) (lf 1103472077786349576) (lf 12819259543) (lf 12819259543)) (node (lf 1035953273856082082) (lf 7305793440084505690132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473749)) (node (node (lf 18143619768329) (lf 109955995041832) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926681079912863791333380) (lf 1103489671851704356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503584176538181550126) (lf 8191237162221244547104) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1035911486239457304)) (node (node (lf 1008894837821472912) (lf 9371900847131911159852) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388872717) (lf 8191075019440519381000) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773386943) (lf 130854232637544) (lf 140203773386943) (lf 140203773386943)) (lf 126453166161972))) (node (node (node (lf 1122439) (lf 900803495471939608) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 8486511190180933402696) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510321749) (lf 828752500785184780) (lf 6510321749) (lf 6510321749)) (lf 3457325)) (node (node (lf 3288604689) (lf 15301640256) (lf 3288604689) (lf 3288604689)) (node (lf 105016045559979) (lf 1103472078054785036) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029942616135) (lf 828753600967917590) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 10268876937) (lf 1035937872303685672) (lf 10268876937) (lf 10268876937)) (node (lf 8412670172896167502018) (lf 134705074077790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007715) (lf 7010555471708161441828) (lf 1007715) (lf 1007715)) (lf 524299)) (node (node (lf 12013887651) (lf 123151745286196) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 7231871349203642138632) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 125353386082368)))) (node (node (node (node (lf 548899) (lf 125351439925259) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 1117015860944044084) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632368042000) (lf 101164197412872) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3244303)) (node (node (lf 352267) (lf 13690830888) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 9150621000632472748108) (lf 1450033) (lf 1450033)) (node (lf 15101321375) (lf 828744804740546580) (lf 15101321375) (lf 15101321375)) (lf 3309887)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 1103466581167652886) (lf 12819325087) (lf 12819325087)) (node (lf 57731273269289) (lf 828750302701420570) (lf 57731273269289) (lf 57731273269289)) (lf 3424633)) (node (node (lf 6375612447) (lf 1144040757645852712) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 630578721601978376) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800679) (lf 999900283486847014) (lf 8523800679) (lf 8523800679)) (lf 868363))) (node (node (node (lf 1597603) (lf 126454038577176) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 1008908578226700346) (lf 57727112224777) (lf 57727112224777)) (node (lf 14899789974) (lf 999873891047030792) (lf 14899789974) (lf 14899789974)) (lf 3195163)) (node (node (lf 918813498284261508) (lf 126455380754476) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 1117015860944126048) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101304993) (lf 7305631310497920057364) (lf 15101304993) (lf 15101304993)) (lf 3490121)) (node (node (lf 1252017190627065862) (lf 136354877866086) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 13624729795) (lf 1103475377931894816) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176132714901618730) (lf 8191102054232423186464) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3408255)) (node (node (lf 14966841503) (lf 1026915279751872556) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 675614717875765256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105533) (lf 101166881767472) (lf 2105533) (lf 2105533)) (lf 126453166161960))) (node (node (node (lf 10000375941) (lf 9371720692151699734552) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 139646433312832) (lf 1417261) (lf 1417261)) (node (lf 16711950537) (lf 666609717644263436) (lf 16711950537) (lf 16711950537)) (lf 3408169)) (node (node (lf 1302663) (lf 109963645616186) (lf 1302663) (lf 1302663)) (node (lf 104465954128022) (lf 1103486371437723656) (lf 104465954128022) (lf 104465954128022)) (node (lf 59930162274341) (lf 891794095449096212) (lf 59930162274341) (lf 59930162274341)) (lf 3162463)) (node (node (lf 1261025489527668744) (lf 136347495333928) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 117111747289283) (lf 1103503965503078436) (lf 117111747289283) (lf 117111747289283)) (node (lf 139654017630414) (lf 891800694129475616) (lf 139654017630414) (lf 139654017630414)) (lf 327691)) (node (node (lf 123156108083344) (lf 1026915280154820652) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939107644646129676) (lf 6493992579054663139336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203706269886) (lf 891820483728162884) (lf 140203706269886) (lf 140203706269886)) (lf 900822189384204346))) (node (node (node (lf 1122313) (lf 8486421091800106762264) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 9150620998433449492552) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843421) (lf 747674509326467084) (lf 1843421) (lf 1843421)) (lf 3244337)) (node (node (lf 10805715085) (lf 17046683712) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276699) (lf 1103489670241091596) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798886) (lf 855785094336987158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309929)) (node (node (lf 12416458905) (lf 1026932871938015272) (lf 12416458905) (lf 12416458905)) (node (lf 8412670172895966150788) (lf 134703328591940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811059) (lf 101166076264484) (lf 811059) (lf 811059)) (lf 13690830859)) (node (node (lf 29139809902627) (lf 1008916274136809524) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 8191102041038283653128) (lf 7449731143) (lf 7449731143)) (lf 3514795) (lf 136348770959424)))) (node (node (node (node (lf 1204357) (lf 1144040758518464614) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1117018059967332404) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12544308438262509879316) (lf 855758702970912776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195157)) (node (node (lf 1400971) (lf 15435874344) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 9372062994310682837068) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826975) (lf 675621314945531924) (lf 1826975) (lf 1826975)) (lf 3473729)) (node (node (lf 117108257235091) (lf 136353669906516) (lf 117108257235091) (lf 117108257235091)) (node (lf 139650796044446) (lf 1103475377260806166) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500509225) (lf 738675006653104154) (lf 66527500509225) (lf 66527500509225)) (lf 3539321)) (node (node (lf 4228112407) (lf 900814488306352172) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 828743704423596040) (lf 57729796874309) (lf 57729796874309)) (node (lf 206716307161204) (lf 891803991053746214) (lf 206716307161204) (lf 206716307161204)) (lf 16643981323))) (node (node (node (lf 1409359877) (lf 774702701744554008) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 9372062984415078187066) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1745049) (lf 5903624713299868942348) (lf 1745049) (lf 1745049)) (lf 3178785)) (node (node (lf 385035) (lf 12482723892) (lf 385035) (lf 385035)) (node (lf 1387172460461588500) (lf 1117018059967381604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181475939) (lf 738671709728833556) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 10671562903) (lf 139654620758136) (lf 10671562903) (lf 10671562903)) (node (lf 1613893) (lf 134700912476192) (lf 1613893) (lf 1613893)) (node (lf 7315693645) (lf 765699904562872352) (lf 7315693645) (lf 7315693645)) (lf 10201653272)) (node (node (lf 53330676293663) (lf 7822338316140471222316) (lf 53330676293663) (lf 53330676293663)) (node (lf 927853687049044106) (lf 693629116385280008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753864720572) (lf 104465953521726) (lf 140753864720572) (lf 140753864720572)) (lf 1026915282369413164))) (node (node (node (lf 13221666949) (lf 1143997876691959832) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 918844282260521032) (lf 26941055082509) (lf 26941055082509)) (node (lf 1117015867118911640) (lf 7453160222693544607756) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3195179)) (node (node (lf 1187857) (lf 125356808634426) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 1103503963624030216) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076771388835266596) (lf 999880488116797460) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163)) (node (node (lf 10805780631) (lf 102261695397928) (lf 10805780631) (lf 10805780631)) (node (lf 125907840344261) (lf 134702523826218) (lf 125907840344261) (lf 125907840344261)) (node (lf 1949872) (lf 6494001601647080685604) (lf 1949872) (lf 1949872)) (lf 425991)) (node (node (lf 2886000675) (lf 1144008871808679980) (lf 2886000675) (lf 2886000675)) (node (lf 112713499443340) (lf 738665111048454152) (lf 112713499443340) (lf 112713499443340)) (node (lf 2105593) (lf 999906876395864132) (lf 2105593) (lf 2105593)) (lf 1008908580441292858))) (node (node (node (lf 79791760605864921497911300) (lf 9371900836136794882072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 9372062992111659581512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832804045) (lf 765688909446594572) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 11879587985) (lf 125357748158536) (lf 11879587985) (lf 11879587985)) (node (lf 855787295844221082) (lf 1103503963892465676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 127008828350631) (lf 7305793441184017317910) (lf 127008828350631) (lf 127008828350631)) (lf 3441003)) (node (node (lf 1270031589404983306) (lf 1026937269984591912) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 98531217785703672605851654) (lf 16442523728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 891802893152731172) (lf 1859763) (lf 1859763)) (lf 14227767307)) (node (node (lf 55528894308389) (lf 1008918473160097844) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 7010528434717234380808) (lf 16040714443) (lf 16040714443)) (lf 3227913) (lf 109960223342664))))) (node (node (node (node (node (lf 286725) (lf 112159515033676) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 1008922871206674484) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750412361) (lf 792708308187611144) (lf 53331750412361) (lf 53331750412361)) (lf 3195149)) (node (node (lf 7379382255801213173892) (lf 1116976278525526040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 9371900864724097204300) (lf 7449485359) (lf 7449485359)) (node (lf 12913288357932668928030) (lf 76972793921548) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3359035)) (node (node (lf 1812127763) (lf 116561923440716) (lf 1812127763) (lf 1812127763)) (node (lf 12685099180) (lf 738671711003901972) (lf 12685099180) (lf 12685099180)) (node (lf 130857387475110) (lf 891795194960723990) (lf 130857387475110) (lf 130857387475110)) (lf 3285391)) (node (node (lf 12550660251) (lf 1026943867054456872) (lf 12550660251) (lf 12550660251)) (node (lf 15503794375) (lf 6051162634893771505672) (lf 15503794375) (lf 15503794375)) (node (lf 958549) (lf 828759099599880230) (lf 958549) (lf 958549)) (lf 15033524320))) (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 102261695447098) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832803989) (lf 891787498379329544) (lf 14832803989) (lf 14832803989)) (lf 3277079)) (node (node (lf 81000834017446539126980612) (lf 102266124582956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 9371972926716181774420) (lf 3959857203) (lf 3959857203)) (node (lf 53332690051105) (lf 693635711844433940) (lf 53332690051105) (lf 53332690051105)) (lf 3342661)) (node (node (lf 116558232961156) (lf 136354475212896) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 134700241387542) (lf 1597507) (lf 1597507)) (node (lf 61030211084331) (lf 891797393983979546) (lf 61030211084331) (lf 61030211084331)) (lf 3416479)) (node (node (lf 12819112095) (lf 1035922479140732972) (lf 12819112095) (lf 12819112095)) (node (lf 13490512069) (lf 666607518621007880) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 101166479114282) (lf 1007723) (lf 1007723)) (lf 94567328481320))) (node (node (node (lf 4630618117) (lf 1035911484024356888) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1026943867054456896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646745) (lf 828743704692031500) (lf 1646745) (lf 1646745)) (lf 3195173)) (node (node (lf 81605370723245044590002182) (lf 15033172020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819308695) (lf 1103464381204840456) (lf 12819308695) (lf 12819308695)) (node (lf 15369789603) (lf 855785094202769428) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 1253401) (lf 1116987273641295912) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 1103475378200330276) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 101165808025632) (lf 69826438324303) (lf 69826438324303)) (lf 900803497418096664)) (node (node (lf 10625756967207516225552) (lf 9371864818334892130348) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336231399437) (lf 7010483398720960593928) (lf 42336231399437) (lf 42336231399437)) (node (lf 14093884496544902398014) (lf 1071965575314260038) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 116557292929076))) (node (node (node (lf 188423) (lf 8265042148516679974936) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 954873079279550536) (lf 97318390292645) (lf 97318390292645)) (node (lf 14765605018) (lf 720652911562194956) (lf 14765605018) (lf 14765605018)) (lf 3375405)) (node (node (lf 2214731785) (lf 13690830912) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909018) (lf 1103464381473275916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1099004218327990436) (lf 7305631311597431685142) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375461)) (node (node (lf 101715631349909) (lf 918844280247222312) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111747289221) (lf 134703463465030) (lf 117111747289221) (lf 117111747289221)) (node (lf 974947) (lf 8781397866791225835556) (lf 974947) (lf 974947)) (lf 12482723851)) (node (node (lf 11476983971) (lf 102261695397940) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 6494001586253917896712) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 1071967769371410506) (lf 3195139) (lf 3195139)) (lf 1116994971498381370)))) (node (node (node (node (lf 548875) (lf 1035951068658057312) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 1117009263874179124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396576851988690042896) (lf 909828288926007304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326221)) (node (node (lf 1138699) (lf 12482723880) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1026932872340865100) (lf 4228243495) (lf 4228243495)) (node (lf 17114603743) (lf 6051207677487115059220) (lf 17114603743) (lf 17114603743)) (lf 3522875)) (node (node (lf 10403111059) (lf 13691076684) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 882786899080019988) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731273498665) (lf 999881587628425238) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 2214846491) (lf 1117018059967332392) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 7010393326728413020168) (lf 1646665) (lf 1646665)) (node (lf 2007253) (lf 891813892429758502) (lf 2007253) (lf 2007253)) (lf 15435874315))) (node (node (node (lf 1597579) (lf 116558433779736) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 918836585679126586) (lf 57727112241161) (lf 57727112241161)) (node (lf 1826967) (lf 909801896888844296) (lf 1826967) (lf 1826967)) (lf 3490073)) (node (node (lf 112711552868493) (lf 116559775957036) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 1144030862041235540) (lf 1466515) (lf 1466515)) (node (lf 1585320401457250336) (lf 828750302298767380) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260743)) (node (node (lf 10256524826167014998022) (lf 136354743648356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 134702523695130) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609002) (lf 738678306798600224) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539325)) (node (node (lf 14966579355) (lf 7527109346167288709164) (lf 14966579355) (lf 14966579355)) (node (lf 110514207752328) (lf 7010438362724686807048) (lf 110514207752328) (lf 110514207752328)) (node (lf 1711434936395595868) (lf 891806190077001770) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 109960223064104))) (node (node (node (lf 10000343173) (lf 8412490000317058220056) (lf 10000343173) (lf 10000343173)) (node (lf 102266125508746) (lf 1144039658134208576) (lf 102266125508746) (lf 102266125508746)) (node (lf 16711852233) (lf 7453151215494289850380) (lf 16711852233) (lf 16711852233)) (lf 3260711)) (node (node (lf 1695889) (lf 16643981364) (lf 1695889) (lf 1695889)) (node (lf 12013854871) (lf 1103473177297993736) (lf 12013854871) (lf 12013854871)) (node (lf 1876069) (lf 7453367392674450538516) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 18143619751945) (lf 123151745187880) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681115943860034904068) (lf 1103490771363348516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114718439) (lf 882793494874718240) (lf 17114718439) (lf 17114718439)) (lf 83571944275992)) (node (node (lf 123156108132504) (lf 8412724198492798189612) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114947140) (lf 720650714149552136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140754603065566) (lf 891817185193279550) (lf 140754603065566) (lf 140754603065566)) (lf 136348770959412))) (node (node (node (lf 1237127) (lf 9150485864056349065240) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 9150593976835685220424) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510321741) (lf 738667310071709708) (lf 6510321741) (lf 6510321741)) (lf 3522861)) (node (node (lf 5436088337) (lf 15435874368) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559963) (lf 1103473177566429196) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029942616103) (lf 747680008495218710) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 12416393365) (lf 1117002666804314152) (lf 12416393365) (lf 12416393365)) (node (lf 7822338331541218279556) (lf 16443179112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007699) (lf 7305703376888051138596) (lf 1007699) (lf 1007699)) (lf 13422878792)) (node (node (lf 15235113123) (lf 125351036977204) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (lf 3326211) (lf 125353654517824)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018061242564708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 1144037459110920244) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1744981) (lf 1071957875511640072) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 614411) (lf 14227767336) (lf 614411) (lf 614411)) (node (lf 26941189365801) (lf 9371981929517390020684) (lf 26941189365801) (lf 26941189365801)) (node (lf 140202833862815) (lf 7010438369321756573716) (lf 140202833862815) (lf 140202833862815)) (lf 3350935)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (node (lf 17114325179) (lf 1103469879702585366) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738633) (lf 6125057707475405668378) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 2080595991) (lf 136347495776296) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 5903624711100845686792) (lf 57729796874311) (lf 57729796874311)) (node (lf 2039929) (lf 101166210678822) (lf 2039929) (lf 2039929)) (lf 1138794))) (node (node (node (lf 7158066364012550996100) (lf 10201415704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 9150593969139103825978) (lf 57727649128457) (lf 57727649128457)) (node (lf 1843413) (lf 1071931485487693832) (lf 1843413) (lf 1843413)) (lf 3244315)) (node (node (lf 385041) (lf 11543593004) (lf 385041) (lf 385041)) (node (lf 1387172460461703204) (lf 1144037459111002208) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1153045214564941984) (lf 720657311219318804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195211)) (node (node (lf 87421443301523) (lf 139653412798566) (lf 87421443301523) (lf 87421443301523)) (node (lf 15235342531) (lf 134702523744288) (lf 15235342531) (lf 15235342531)) (node (lf 7315742821) (lf 747685506053357600) (lf 7315742821) (lf 7315742821)) (lf 3441023)) (node (node (lf 8191210140627843104918) (lf 7527172396562072010796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12175328513094859710474) (lf 6051225685288554807304) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2007261) (lf 891809488611885104) (lf 2007261) (lf 2007261)) (lf 136348770959400))) (node (node (node (lf 11074117765) (lf 900803493190074392) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 7822338331533634011208) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101141145) (lf 8781316788803793485836) (lf 15101141145) (lf 15101141145)) (lf 3457321)) (node (node (lf 1695879) (lf 112162668904506) (lf 1695879) (lf 1695879)) (node (lf 101167016493206) (lf 1103489669972656136) (lf 101167016493206) (lf 101167016493206)) (node (lf 107598678076773038304280644) (lf 891794097059708948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211615)) (node (node (lf 101715094462613) (lf 139646432870440) (lf 101715094462613) (lf 101715094462613)) (node (lf 125907840311491) (lf 134701181108260) (lf 125907840311491) (lf 125907840311491)) (node (lf 17248936113) (lf 87967910199328) (lf 17248936113) (lf 17248936113)) (lf 1138728)) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 828752500516749320) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249067257) (lf 891820485338775620) (lf 17249067257) (lf 17249067257)) (lf 918836587625283642))) (node (node (node (lf 40134926082057) (lf 918817893981454360) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498580123812) (lf 9371981927318366765128) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1810645) (lf 747674510937079820) (lf 1810645) (lf 1810645)) (lf 3309873)) (node (node (lf 11879456909) (lf 112163608428616) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 1103490769752735756) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214755541699262988326) (lf 999900282413105174) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342697)) (node (node (lf 12416393353) (lf 1035940071326973992) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167501956) (lf 134703462613062) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 679987) (lf 999900283352629284) (lf 679987) (lf 679987)) (lf 13691347020)) (node (node (lf 55528894275619) (lf 1026930672914726964) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 747672311913824264) (lf 7449862223) (lf 7449862223)) (lf 3383707) (lf 954873081225707592)))) (node (node (node (node (lf 1335429) (lf 136348770959466) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1144039658134208564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12544308434414017740820) (lf 7305793433487435923464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227925)) (node (node (lf 1663115) (lf 868392) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681310224) (lf 1008922871877861460) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 17114587343) (lf 6125012668180596998164) (lf 17114587343) (lf 17114587343)) (lf 3522881)) (node (node (lf 83572884127876) (lf 139652204838996) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356162593) (lf 134702523662358) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282196222757368004680) (lf 738675008263716890) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3187075)) (node (node (lf 6375596055) (lf 918828887084269612) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 7010429355525432049672) (lf 44535120437257) (lf 44535120437257)) (node (lf 206716307144808) (lf 891803992664358950) (lf 206716307144808) (lf 206716307144808)) (lf 16644137080))) (node (node (node (lf 2483101701) (lf 83566373699608) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1026932871938015296) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 6051198665889813790732) (lf 1843401) (lf 1843401)) (lf 3211553)) (node (node (lf 385031) (lf 524340) (lf 385031) (lf 385031)) (node (lf 12819308723) (lf 1117019159479009382) (lf 12819308723) (lf 12819308723)) (node (lf 6778806339) (lf 6272640663966070390804) (lf 6778806339) (lf 6778806339)) (lf 3211601)) (node (node (lf 10671562903) (lf 837764092583575592) (lf 10671562903) (lf 10671562903)) (node (lf 55530236715075) (lf 1103503965234642976) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315693613) (lf 855785095008075808) (lf 7315693613) (lf 7315693613)) (lf 10200743947)) (node (node (lf 35736342700049) (lf 8265060173910305767468) (lf 35736342700049) (lf 35736342700049)) (node (lf 1679437) (lf 6051252706886319079432) (lf 1679437) (lf 1679437)) (node (lf 2089087) (lf 891820490707484740) (lf 2089087) (lf 2089087)) (lf 1035922481624170540))) (node (node (node (lf 13221798021) (lf 7527109335172172431384) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 9150503904843137646664) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832722075) (lf 675616915288408076) (lf 14832722075) (lf 14832722075)) (lf 3244331)) (node (node (lf 1140957193) (lf 12483117114) (lf 1140957193) (lf 1140957193)) (node (lf 16644513944) (lf 134699302060040) (lf 16644513944) (lf 16644513944)) (node (lf 107598678076773038304034852) (lf 1071938082557460500) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342687)) (node (node (lf 101715094462601) (lf 1116994970222805032) (lf 101715094462601) (lf 101715094462601)) (node (lf 112713432342661) (lf 1103503965905731626) (lf 112713432342661) (lf 112713432342661)) (node (lf 17181819056) (lf 828753601907441700) (lf 17181819056) (lf 17181819056)) (lf 1105972)) (node (node (lf 11208532131) (lf 900822184887795764) (lf 11208532131) (lf 11208532131)) (node (lf 120960038027404) (lf 8191093033839028895752) (lf 120960038027404) (lf 120960038027404)) (node (lf 17249018081) (lf 8781650085962545086532) (lf 17249018081) (lf 17249018081)) (lf 1026922976333217803))) (node (node (node (lf 79791760605869319544422404) (lf 9371954879332323426328) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 846773498580074636) (lf 8412670172889455689804) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1826911) (lf 101164465848332) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 792721505079361672) (lf 126457259802696) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 855787295844155546) (lf 134699570495500) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407143297191) (lf 7453367393773962166294) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 1270046982769172490) (lf 1035944469373550632) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 12027736542807803314182) (lf 134705073422430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16376414386) (lf 90166933454884) (lf 16376414386) (lf 16376414386)) (lf 14228217940)) (node (node (lf 55528894341157) (lf 1026932871938015284) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 7305676339897124077576) (lf 14966972615) (lf 14966972615)) (lf 3260681) (lf 1117002667811340360))))) (node (node (node (node (node (lf 548869) (lf 1026937272333533268) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 1026937269984591924) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750395977) (lf 855785093397463048) (lf 53331750395977) (lf 53331750395977)) (lf 3244301)) (node (node (lf 900799099506311300) (lf 1143997876692402200) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 8412724216084984234060) (lf 3154468903) (lf 3154468903)) (node (lf 12913288357932668928030) (lf 999876090070286348) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3391803)) (node (node (lf 10134659219) (lf 123158993305676) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1103473178103300116) (lf 1564735) (lf 1564735)) (node (lf 1071983720075411622) (lf 891795196571336726) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935)) (node (node (lf 12550627475) (lf 1035951066443415592) (lf 12550627475) (lf 12550627475)) (node (lf 15503777987) (lf 6124949611188743929864) (lf 15503777987) (lf 15503777987)) (node (lf 958517) (lf 792724800862027814) (lf 958517) (lf 958517)) (lf 15301927012))) (node (node (node (lf 1597575) (lf 10201071640) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 7822320309438543102010) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295802005) (lf 8191246156226359771144) (lf 14295802005) (lf 14295802005)) (lf 3293463)) (node (node (lf 9887797121270329483274) (lf 11543248940) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3557187603) (lf 1035944469642133588) (lf 3557187603) (lf 3557187603)) (node (lf 53332689952801) (lf 6051252713483388846100) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 116558434312324) (lf 139653010145376) (lf 116558434312324) (lf 116558434312324)) (node (lf 4765294659) (lf 1103503964563554326) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 6125057710773940551712) (lf 59930564976683) (lf 59930564976683)) (lf 3441021)) (node (node (lf 14966595743) (lf 94565113954348) (lf 14966595743) (lf 14966595743)) (node (lf 110514274869385) (lf 5903633718300100444168) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007675) (lf 882798990822244394) (lf 1007675) (lf 1007675)) (lf 9328558120))) (node (node (node (lf 4630683653) (lf 1116976278524985368) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 123152416636992) (lf 102815948431523) (lf 102815948431523)) (node (lf 2039961) (lf 7010429357724455305228) (lf 2039961) (lf 2039961)) (lf 3162407)) (node (node (lf 1187979) (lf 15301640244) (lf 1187979) (lf 1187979)) (node (lf 12416508055) (lf 1103466580228128776) (lf 12416508055) (lf 12416508055)) (node (lf 15504007363) (lf 891813891221798932) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 18143619768341) (lf 1144008871808172072) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 134702523777060) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438291503) (lf 1071957877122252832) (lf 69826438291503) (lf 69826438291503)) (lf 918817895927611416)) (node (node (lf 87046201075363972919787536) (lf 954857686116761644) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 51132727140421) (lf 7305631303900850290696) (lf 51132727140421) (lf 51132727140421)) (node (lf 14093884496544365527102) (lf 111063023288394) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 125351036878859))) (node (node (node (lf 319495) (lf 8412616101106624823320) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 9150539933640156676168) (lf 103915728511147) (lf 103915728511147)) (node (lf 14899822746) (lf 6125057699778824273932) (lf 14899822746) (lf 14899822746)) (lf 3391789)) (node (node (lf 3288473609) (lf 14227767360) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957843482) (lf 1103466580496564236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 134155788124324) (lf 720658410730946582) (lf 134155788124324) (lf 134155788124324)) (lf 3391845)) (node (node (lf 10805780629) (lf 954873077803057192) (lf 10805780629) (lf 10805780629)) (node (lf 125907840311429) (lf 134703731900490) (lf 125907840311429) (lf 125907840311429)) (node (lf 974931) (lf 6494019616045590200356) (lf 974931) (lf 974931)) (lf 12483387450)) (node (node (lf 12013854883) (lf 1116994970222805044) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 828753600028393480) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 122052770775120) (lf 3227907) (lf 3227907)) (lf 1144016569262653498)))) (node (node (node (node (lf 286739) (lf 1117015861950873696) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 1144030862041055284) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632502292496) (lf 101164197216264) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162383)) (node (node (lf 106507) (lf 524328) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 9150611993433217990732) (lf 7449468967) (lf 7449468967)) (node (lf 15101321423) (lf 6124994653782087483412) (lf 15101321423) (lf 15101321423)) (lf 3211583)) (node (node (lf 12013756563) (lf 136353133035596) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893935505438) (lf 1103503964429336596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66527500755017) (lf 1071939182069088278) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 2214846487) (lf 1144039658134208552) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 7231754255613330292744) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523817079) (lf 909828290939273254) (lf 8523817079) (lf 8523817079)) (lf 15436177510))) (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 8412670162993851039802) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630359) (lf 909801898499457032) (lf 1630359) (lf 1630359)) (lf 3522841)) (node (node (lf 112711552835717) (lf 123156845821996) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 9150621011627589025888) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401323032608) (lf 7010483405318030360596) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3293511)) (node (node (lf 1252013892092182534) (lf 139653278580836) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 13624713411) (lf 1103472079396962336) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261412394) (lf 6272640670563140157472) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359103)) (node (node (lf 12819095703) (lf 837764095804915756) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (node (lf 2105589) (lf 909820590197129258) (lf 2105589) (lf 2105589)) (lf 125353654517800))) (node (node (node (lf 11074084997) (lf 8486276976612030644248) (lf 11074084997) (lf 11074084997)) (node (lf 837764100167843978) (lf 1144040757645852736) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295834777) (lf 666609716033650700) (lf 14295834777) (lf 14295834777)) (lf 3309863)) (node (node (lf 1302667) (lf 17046683700) (lf 1302667) (lf 1302667)) (node (lf 12819161239) (lf 1103475376321282056) (lf 12819161239) (lf 12819161239)) (node (lf 59930430971941) (lf 882786896194338836) (lf 59930430971941) (lf 59930430971941)) (lf 3539285)) (node (node (lf 1261025489527685140) (lf 125351036878888) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 112713432342723) (lf 1103492970386636836) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040911055) (lf 8781532972581023940640) (lf 16040911055) (lf 16040911055)) (lf 1116976279532273688)) (node (node (lf 123156108132496) (lf 1008900881645305900) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344237589254090412032012) (lf 6125057697579801018376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140754603065534) (lf 891817186803892286) (lf 140754603065534) (lf 140754603065534)) (lf 139647305891892))) (node (node (node (lf 1368199) (lf 9371846792941266337816) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1026930673317609544) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241820749) (lf 738667311682322444) (lf 6241820749) (lf 6241820749)) (lf 3178801)) (node (node (lf 5436219409) (lf 868416) (lf 5436219409) (lf 5436219409)) (node (lf 103916399648923) (lf 134702523580428) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731273252903) (lf 765694405394120726) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 101715631349897) (lf 1144024264971190312) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412634141899923931268) (lf 134706147819630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007667) (lf 7453277329477995986980) (lf 1007667) (lf 1007667)) (lf 13422362635)) (node (node (lf 8338730055520019054755) (lf 918844280247222324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 7453232278088559411208) (lf 7449731147) (lf 7449731147)) (lf 3350935) (lf 126452897726528)))) (node (node (node (node (lf 1106053) (lf 1144039658134208523) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1035953265466703924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995510293) (lf 7305766411889671651336) (lf 51132995510293) (lf 51132995510293)) (lf 3293455)) (node (node (lf 1155211) (lf 15033172008) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 1117004865827848268) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827023) (lf 7305586274501646270484) (lf 1827023) (lf 1827023)) (lf 3408193)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551866527) (lf 1103472078725873686) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500738601) (lf 6493992588950267789338) (lf 66527500738601) (lf 66527500738601)) (lf 3473785)) (node (node (lf 4228112411) (lf 139646433312808) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 6051198663690790535176) (lf 44535120453641) (lf 44535120453641)) (node (lf 1693419988264583272) (lf 1071957877524906022) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 16643981319))) (node (node (node (lf 1089541) (lf 136349643374616) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 1116994970223198266) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1745097) (lf 5534689831825006821388) (lf 1745097) (lf 1745097)) (lf 3277083)) (node (node (lf 647185) (lf 136350985551916) (lf 647185) (lf 647185)) (node (lf 1387172460461703188) (lf 9372063005305799114848) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1859683) (lf 6125057704176870785044) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 10268893331) (lf 16643981418) (lf 10268893331) (lf 10268893331)) (node (lf 15235375299) (lf 1103486373048336416) (lf 15235375299) (lf 15235375299)) (node (lf 7315742797) (lf 8781397864592202580000) (lf 7315742797) (lf 7315742797)) (lf 3539327)) (node (node (lf 1318945) (lf 8412616112101741101100) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 6125012661583527231496) (lf 13893214411) (lf 13893214411)) (node (lf 2007229) (lf 891809490222497840) (lf 2007229) (lf 2007229)) (lf 139646432772107))) (node (node (node (lf 13221601413) (lf 918817891967991832) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 8412634141893413404744) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950489) (lf 6124994649384040972300) (lf 16711950489) (lf 16711950489)) (lf 3522857)) (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (node (lf 104465954029718) (lf 1103490769484300296) (lf 104465954029718) (lf 104465954029718)) (node (lf 107598678076773038304280612) (lf 909808493958610964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244383)) (node (node (lf 10268893333) (lf 1008908577555300392) (lf 10268893333) (lf 10268893333)) (node (lf 125908377182403) (lf 1103512761596231716) (lf 125908377182403) (lf 125908377182403)) (node (lf 2097390) (lf 999887085186564128) (lf 2097390) (lf 2097390)) (lf 11543085063)) (node (node (lf 2617548835) (lf 9371972904725949218860) (lf 2617548835) (lf 2617548835)) (node (lf 121509793800333) (lf 7010501413119470108680) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105599) (lf 107759119499332) (lf 2105599) (lf 2105599)) (lf 918836587893719098))) (node (node (node (lf 79790579942186610048679940) (lf 9150503878454858579992) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792728653582860428) (lf 1117002666804592712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1810637) (lf 828755799320117260) (lf 1810637) (lf 1810637)) (lf 3326257)) (node (node (lf 10805715081) (lf 116561655005256) (lf 10805715081) (lf 10805715081)) (node (lf 102816351084699) (lf 1103492968776024076) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143526599) (lf 101165136936982) (lf 131407143526599) (lf 131407143526599)) (lf 3359083)) (node (node (lf 6789122479188201341064) (lf 1117004865827602472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56629748359235) (lf 134703462809670) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007267) (lf 101166076461092) (lf 2007267) (lf 2007267)) (lf 14227767303)) (node (node (lf 29140078370853) (lf 109958276907060) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 8781397851398063046664) (lf 13893198023) (lf 13893198023)) (lf 3178761) (lf 1008916276754251848)))) (node (node (node (node (lf 1597573) (lf 10200875032) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 126450951569460) (lf 15503515811) (lf 15503515811)) (node (lf 102762974726246480931749908) (lf 882780299124572168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162391)) (node (node (lf 1155085) (lf 16643981352) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 9371954912317672259668) (lf 11879686289) (lf 11879686289)) (node (lf 17114587343) (lf 7010456383720266088468) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 954846693886673028) (lf 125359358771296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 1103486372377247766) (lf 175926223028272) (lf 175926223028272)) (node (lf 13282128667113555558440) (lf 828753601236353050) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3219847)) (node (node (lf 6375858207) (lf 954857684640104492) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 7231790284410349322248) (lf 57729259970569) (lf 57729259970569)) (node (lf 17249018041) (lf 91266445082662) (lf 17249018041) (lf 17249018041)) (lf 17046683655))) (node (node (node (lf 4630585349) (lf 900803493189976088) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 112157300195392) (lf 58827831877675) (lf 58827831877675)) (node (lf 2040033) (lf 6124985642184786214924) (lf 2040033) (lf 2040033)) (lf 3244321)) (node (node (lf 385055) (lf 13422362676) (lf 385055) (lf 385055)) (node (lf 12416606375) (lf 1144050653250650218) (lf 12416606375) (lf 12416606375)) (node (lf 7181492323) (lf 828753600833699860) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 1253527) (lf 94562295316520) (lf 1253527) (lf 1253527)) (node (lf 55530505150531) (lf 134700912672800) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315497005) (lf 882806692772347936) (lf 7315497005) (lf 7315497005)) (lf 10201686040)) (node (node (lf 53330676293657) (lf 8412634126500250615852) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388921925) (lf 6125039683181291503624) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438225983) (lf 107764488405060) (lf 69826438225983) (lf 69826438225983)) (lf 102263909990452))) (node (node (node (lf 7231862348606289805445) (lf 8412553050711841521688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786292772) (lf 9371864833728054919240) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966939803) (lf 675616916899020812) (lf 14966939803) (lf 14966939803)) (lf 3260715)) (node (node (lf 2214731789) (lf 136351925076026) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 666609718516678668) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 6125039690877872898070) (lf 125909316706469) (lf 125909316706469)) (lf 3408225)) (node (node (lf 10268893321) (lf 125351036977192) (lf 10268893321) (lf 10268893321)) (node (lf 125908377215173) (lf 134701583761450) (lf 125908377215173) (lf 125908377215173)) (node (lf 2097328) (lf 747687703466000420) (lf 2097328) (lf 2097328)) (lf 425995)) (node (node (lf 11476967587) (lf 1008908577555300404) (lf 11476967587) (lf 11476967587)) (node (lf 120960037978252) (lf 738665112659066888) (lf 120960037978252) (lf 120960037978252)) (node (lf 2105569) (lf 1071964470836527172) (lf 2105569) (lf 2105569)) (lf 1026922978950807610))) (node (node (node (lf 79791760605869320014209030) (lf 9150611964845915668504) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 8486457149184428113996) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701903) (lf 882782498147827724) (lf 69825498701903) (lf 69825498701903)) (lf 3473717)) (node (node (lf 1204243) (lf 13422641224) (lf 1204243) (lf 1204243)) (node (lf 846779546229620890) (lf 1103512759985618956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 130857387704518) (lf 882787995705966614) (lf 130857387704518) (lf 130857387704518)) (lf 3506539)) (node (node (lf 1270046982567772170) (lf 116555346772008) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12027736546106405347334) (lf 5460866824533992112136) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007157) (lf 999889284209819684) (lf 2007157) (lf 2007157)) (lf 15033171975)) (node (node (lf 55528894275589) (lf 1035940071326974004) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714439) (lf 765686710423339016) (lf 16040714439) (lf 16040714439)) (lf 3293449) (lf 954875280248963148))))))
set_option maxRecDepth 524288 in
private def p28550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4639485ac8bdb1c9c2d644718da211c200ac5ed0029179e2f380148bcb179400a45e18bc2005272dc0671cb539ee08280651cf53c66078804b010539562c38e549c5b026c7164e298b1238a270fc0591c3d092604d824889c7162c27143bb813a0eea110c06f0441094604d82508497026c125424f8136093a1c5c071071502160358084811701ac04540b3812e02ca058c097016113862c584e089cf162c27344e58b161392214c58d0851021e03580868b4316242d04189813206226fec04f1bf938060288e009e2f17642dd4f1584a6081a789c67f0cd71c2c3354e5981ce3962788c1a30391197e35d840e8c6f197c31b46938db61a4a787c1af063538860278e208c63180c38e8630825704040a3812a9e1b00c41b94f0b83f637da784c1751c413c1e0d180d89e0b00cc1b94f0383ba082a748c137022118561ca8e90818b031430a87050db2120a780c6150189380e0278e029dff129c2414e6980c603140318e689dfb0ffc2194ee19ce617da307c0c51dc2183a77dc69f0d3a0c8a729c05b1ca5396e1438e5a9df31aa435ac71f0d693bde04d80d89deb03ec0e44ef381ea0362778c063018a183c38e85f700f600141074eef853e036230fc61f0e3a39ba353c6a70e3a1aec2084eed80de0362775c39d08153ba60cb8091020a17a2773c03901493b8e1f1806306563b8a772c0631dc70e5c1bd46138c260312770c71d0d76103276fc063072e0dfa76ec0f50abd3b6e07980d88c27184c2fd807a8c3318640624ed981960a8276bc5bf091104b6031814b02593b562538dfa9da705140e64ed18bf61afa767c60f0189192e06286130e1a192c10a431185c20c42107c20f042d3b360318225007a01da73cc06300f239e42fb4ecb80c600fc1cf80789d930c7414e4e8b894e1042732c5bf0a95193e03185ff0db6193c10a800f000a39922ffc0630bfe189c7454ec780c6052c09846918e0a1a42762c6230c6939d604d8e748d631a543584ec380aa09b4760c1df040d37ee06284111bf6183a75fceab06453af607a82a082cb059416e4ebb80c6037405080791d7317ec303424385c2090a75bc1ab06353ad604982429d4716047514eb3852e0c8a758c30b063d3abe39986878e4a1a1a756c6230c7d197e382865e8cc31b1434a860c8c17198436d860a9ccf025c07a82711ccd3aae38986989d53232c753c835022e24622ccc5991d4b16b438887250e45195638586549d47163c2cc4ea18a82140274fc2931d3b15042ac47138e2a1c4a30bc61701891b1e39286c69d37161c15282b69cab0a9415a472f81e6395232dc7310e5e390a323c0f10c8d184606286110cb5196638e86589d331c3432545fb8e1a17ea72cc0670452396274bc065025917a603285e88d0b1cc43424e958b0e0ad472085988ce3196c33882989cb300ec03b46058e3e18122face59053117162fa85c49d1f16042fa8e428c931924743c71f0cb53a0e0338e8e8c8f025c74145ef916623240fe89288bd71ac406285ef0c31178e323864f0bc617ac2fb86af1d0d3a4e30980c49d0f3a1c03d4e91818a0dec30986ab8e1a1aaa747c1db042d3a3619583809d1701dc001812a8ce31c7c3384e899d120312311c70d0c453a26311870d0c2517a606286130bd2188c09946758bd619d2743c00706f5395604b8e549d0b1c7430f4e83809602c2736c0651cd93a06032803d01ca052c73fc0771caf031472b85f69cfb1c1431b4e619cc2191a73dc195025539e62f1861f025939de38e8646810701ac04146338e3e18ca73ac1df04a139ce38e86a69ce3031430985e90d560de2308c71f0c2139be31d81c29cdb0414735c0c51cd3184c2f486230259399e02a80b08c4b1894382864c9ccb04ac03b8e638c3e398638e85f68c371c7c30d424d8136093272fc5eb0c9d397639986f98e4a1be2107c64f018a17ac30b4209841200741074e5b83b6085272cc0c50cde395e38e860e9cab014c058408980d60222729c427024539462c785c31be2165a727c01f0066081a2fac72f0bea1c8639085ac9c9b035c18d4e4b8bae15342e74e399c721a12724c1e703d215f2723c13f05a939162c8850f0b2d390e2c78e3a9c6b38d43424e418e2219ee392867a8be31c4c2f88699063d38fe0f180349c7b06fc1904e3b8b46171233ec67d064217c434c4e398e6219e271bc2b71c1f16b4707867c8b3716042cd46c988ee16ea316c7150d9117ce2f9862c9c6b1cc43874e3381f60a82717ce2f0af938c638a867c9c5f00bc01884ca9c5b07b41254e2b88f60d8c1ec4e298baa1682713c01b00620db2712c1e103be0bfa711c2ff04d7026c0ef824a8493077c13582489c4301ac07c80829c3f042c08e4e1d823a00bc1054e1b8532191c38e866e9c330c0c17f4e178d5a385638286248fb3026c17f87d881ab034406a80349c27160c26e8e118b5a1ba4707c7150e4d078e0f081e30af938360ac81c89c17155c20080d89c1311e41ee4e0787c6103a702c0f7034605640e54e0381ee01ac0b780829c0303dc0358171075602126ffc16708b51b4e38e86d283a711e41ef41cd83a6032c0e64dfd80d603e40434dfb8e3a1aea6fcc5ad063e1c8c39286969bef16042cc84d71beb1c44373c7250dcd37ce23c85ba9be31c3c6f7c7310e5d37b62c0851b0b3937ae2c0859b0ad20ad22cbc5810b2d) (q (ReplayFast.packedGroup 6 0x40ce7db85eca0633f3c20c502f83ca0882765cecb12f7398c74b497192f625c41a18966a05b16bc815c1eb03da15f2814c57d03da0bfa813c1dd0441178603381d70bc14096278837ea0470eec810c47708c5407e11a8d94a03b06ac17a8188a037164c2e1501981f6069406c501781f6069c06c501584ca404e0ef824e9e3703dc78d501198fa0104664500f8d2e1a6433d87131bd5403602780849c27142c709465b8cb61c3a805cdf50b2d402625d84daa00f3bdc06c809905fd40161e083bf18913dfe7bf8378a0070ffc2e6500181e6313a7c5cf8b06fd3ffe21583350b9a13dc1c54ffd8a5219c27fdc0390782028a7fcc0590245182e0ed80a10c163ad27fbce7d0c12028a7faced108193fce37087269fe304040828c389cd701947354fef80ba00d27f6c5d90b993fae263857c9fd302b413c4fe784fe076412a82449faf0fcc275837a99330fdc7eb4c97993210ac64b4e89831e3a240984fe585ea093a7f1c23d05f13f8621a843d06d93f7e71886989fbb0aa417c4fdb8972135a7ecc5db0b41049e08481888243049c00d81209faf0ccc1c54fd58dd21bea15cc2b906eb15cc26d436b86d6007c1ba4fd38bb616ea7e8c05707aa0cbc1b64fcf8d9a1c9a7e6c5351f413f2e36386e709aa3f262b884189f8f0c2c1734fc586c610a2297c7210d2a14ba7e1c13f08653f0636886f70a61199634a86649f7f0d8c2724fbd8d1238c474d4fbb898a00d27dcc5b30aad3ede316841a9f6b163c2cd4fb38e22166a7d8c7130836159c2cd4faf837e12ba7d6c4c5098600d27d5c3030b75098633682609f530bb42dd4fa78dee1b427d2c5ad0ac6166a174c721054a1a141744fa3854a0ba27d0c09501263e627cfc7130df53e76752859a9f371c4c2cd4f99897614c27cbc0670d5e1aac72f8e930016085a7cac09507de1a7a76dc0971db53e4e00d82069f2311dc2324f8f80ae02ca7c6c37b1f173b8403d471f80ca1c7c70b81329f13010403280df014204ac7c3ce850c050c3e141831d061d3e162c5820a9f0700fc0738235073e01ea7c0c03f07260dec7bfcee100f13df602580b29ef7125c2304f79835204340c44f7789d6152231ec0a10c7a070a7bac57d03c600d4261820c9ee7066c74b4f7188e6122c2304f6f82123db60d081889ed7038c02283cb014919c612a86709ed313dc2be4f6788a60b727b2c3350af93d8e35883789cc3398410b4f6186620db27afc5510b993d760eb8ecd1eb7398410a4f59875202127abc3e70d3d3d5603681af01b13d4e2ec84910ba13d4601c839d079601e47a7ceb901453d3607c8f27809a3c9a325c28703b6024c033864a9e0f01b47834f4b85163a4a7a4c47b0b753d1e15482fe9e8b0c9c1bc4f4380ba0db27a0c1c3014618f6302863c9e7f0cc41b84f3d842e004c1bd4f3b859615f230ec61d0c0d3ce615282e29e6f3b2403b4f358796028a799c3ab01113cc634b831e9d933b242fb4f2f865a0db2796c03306dd3cae00383789e5316cc2af4ead9d5a3a5a70dc28109da386c10b4e6f8d3e39ba793c16901053b1674b8ec502f53c960f1820c9e47398472d4f218bf601ea78fc3ff1e3b0cb41c54f1b809e020a775c4ef1dd30c9c1bd4ee787fe0362772c04101413b5e70884da8c4b396c3128e7a9d9f04140c68e8e9d933a140964ebb865a0dc2747c6070c463a5a338c27f03b219c41224331866215f2746c1990d3d3a2e03b8e631cf53a0602680829ccb193470a81329ca3052c73d468f9d0e1a3a70ec10502651f661fa8e64841f019c10745c58b4617122f1c0690bc51cc60c78e808487024c121472d81d23baa395c3e71d151ca61418ec88e4b0fd476b4723851a3ba238fc3ed1d191c762d18e8e8e2b023c75d470d81321f62385c0591c3904ae0c7812a825b063c096470987ca3b92383c08f1dcd1bf62d18e5080f7018c03d407780c601da03ec06300f901e6031807880ff018c03f45338b4a14ca297c5a50a5d14c62d285308a5b1694296452b8b4a14aa26cc58309b1136e2c184da842b019c10a40a5811e0292122c093048905ee048817a830302440c0437d80d20df21bdc06906f5028604780a0876702541d9437980d20de21c0c06907010dfe034837e82fb02440be421980ce086210ec0670439085e03382168437019c10d413380ca04ca097c065025d04c60328130876302541d843b5812a0ed2051c08f0145029e04780a68573161c15c42b78b0e0ada15dc587057510762c2841c88431614210441f8b0a107a20dc58508350ad62c382b48b83168c2e042e38b4e0b8a174c5a705d10b9e2d382e685cb169c172459d8b02167220cc5850831170e2d185c28b8f168c2e3417f812205fa26ec58309b913562c184d489af160c26b46e98e2a1ba2371c7250e451ade39286b68ccf1c9433345e78e1a179a30ec70d0c391a7e38e8ece8bc31c742f0469d8d3e1a72346c69f0d191a0e34f86828cdb1a7c33646578d3e195a317c69f0c5d1b8637186e08d9b1b8c36646b98dc61ae2359c6e30d651bde38586fc8de31c2c37846eb8e161baa34ac7310ded11c634a84708e0b1a5438446f58d2a1bd236ec6950db91b1634a86c48d4b1a5435246db8db61c1a379c6db0de51b6638286d88c831c1432045e58e3e1792351c71f0d45191638f86448b5b1cb42d647278e5616b2391c7230b59) (ReplayFast.packedGroup 6 0x1c46498ba09d8b0ef42074c9399261012663c07100da10ca3a2c68305751016038806b080a109c3a28b9a880b01ac6638405181e0e646e44405998e01ac1cb84051735331e0388405198d3a0e2cb8e41056d375e073822905021a7c73585f7000601da6bdc1db041d35261438e8299f708947ae4ce58cb63a8a669c223215132ce01380170b1a162c1b84c97a0ba3a6a649c42702da431208fc42702da047a604cc1307223022641c569056d2e860358ba119a60e8466a4c2b9d923b32613c6ad0d56385474980091d2d307e1c88c1e984712ec29a84d697fb130427147f78fee2fd25f6c16d21912eee146864e8ea30e4c6eb474f8cf60aea3a4c18f186d1d16663839919911026204839f0726370a204cdbd073236fa202c023002e04920e5c07100d62eec0e58c0b0742370a0e5c405073a2eec1c6874500e201b42048145039643048678cfb029635223a3c58b0b75072e2048145080a2eec06980c900da1d240e587468e9305340a58c968e8f01c40368ce5029232ca283c4bb09eb421c2ce4409880a2eec203840917da13d41d0807100de01b400b80251b3a341c66a81730202354c09686211c2a18142fe8ecd1cb235ec6db820704a609c43838c8289eb0e741d08bbb080e0e343a280710e9e1d1c2ce87110e2e1c3c37386f11bde13d428387488e9711ec7e245079baa0d8c22d44f589ea1d2c28385410a9a1d443a6c58f0b8113d62c884b909ea136411287408a0f01c40378507096e135429a874c97db05b439d4bb9851a3a22202cbbb00d601c46138c23080a1024649814502da05cc5d08bc700d601c40368baf031e04040378bed01a639ac1478287051a30ac5fe8c170b960c6c17a8ec51771308e0358071012a0244611845f1771324e0388bbb00d6034c0648c9303962f1a649c38d0e8a01c45dd806b08b601b45d7840718520e6c60e90cf1742051c3a787470a2a0d8c3a44bbb872e0e542028407071a1d140358c131926116c0a28bba99271d140358395072e10ec1c78c21071a42248678ba521823e040a38bbb872a0e5c0358745071a0e3c61090cf174a422464980d301922eec8668f80a19f05b4213845a9777063c0808ec51d2e2eec310845f0d6a431c61750cd82e60742865c30b1c85432601180170239431e19583b09cdb065473650bf8e2242f633d82b4a16f07ec72a5061a0c2167230ec0a30c3a0462858c07100d6302c1ca8c129f1b004c0028f8ca11301c4036806b17660e545d74f8180e201ac5e68395178d378e1de837299c30d2c35185f8973f01c45cf8397073a332a5cfc07100d62e841c78b9e993717dc7398378992701c40358c931bc60e846134c93872e0e546194bab822e10825ccc3271f01203682b82b48fdf051c5d547ad8f5a052c0a68c928f5b32b40a48ce08e8b42f40a28443218210e4038806f00da1d143d6814d0292339467390bf19bd1eb685e84430872051486090c50e8a01b43d68c9b0ed91eb60388cb3196a42dc3d64745828a4314860807100de01ac013801721122e545d28b99174213bc3a28391173e0dc485887ef037e2032732ce650439431601180170245430e0a58d428f5b0e643d650c181a603240e850bf873208b43d650bd888e1cea602c31f0d3a1cda3fbc22318091d163fb8745037e1fa264dc14b029a326c1cc8c96a1770e646854d33873233625e9c22b17a52f2e6998bcb045a355a85cd0890e7542de037806b196a32a41168b949abf01bc03590b721722f6e6af822d17b542e6037806b044e08cc5f850b780de01ac6188d9f044a35f285ac229044a35a2859c225186142c6038806f215f130428150438b6e410a856c5fd0d5a0e5c1bc800700f10c3e0c8830ea157398c09850a98502083a2f1c5e3042d429e128824b0552429618182faa147075c1478216a143102c790cf210d7d427e02580f101093cce0288f32a13b0ffc1c54f5f8bae3d7a84dc10302f538760ca8e1c8c2f01940ce8616a133066c099509788ee0edc7bd4ec5832a04140a38ec4a12b03c40434663848a198c3828548a12715f4848c3fb066e0eea847c6d10dee14aa846c3af0a55422e4638831022e2452844c75d022e1de2843c7110dce1352842c54d0b99420e2c88596a0ef14ec83b46cb809a022215cc345057210742b8857509b6415c15b42b98d961b3c3758683057142061a2907f8976135283ec13f088a41e283dc5670ad2412a83cc461193210ca83bc3430a2a135283ac1a51ded41ce26084e0a0e31b9434a852aa0df0d441b080349e1b006c7864e0f8b0e383a836cbe71b160e4c6c6506b9b06363c2948d96a0d31304730c3850a053176730807a98b341a462e83bf18b141a61e083c519fd419e143869ea0cb3fcc255505388f2414a831c6cd08314186388867b1d35417e15b905d8d061c6c2cd505b812e006404d802b041609ea82cc097013609e282bc6eb0cfd41567188e549c1f383c72a47c98e2219ec72a47af8f9207dc0fe87ae8f931e9c0fc87c8a0a7027404b83dca0a312ec26b4fb188d6160439385ed0d9a3ec2827c09d013211d4232504d8e7e1d8408b877ca097106c824c2b7208f1a0c3675045803200ac10350439f0a09ea820c6d10dd6135281fc4c10af940f613d903b803200ac1054fa79f4e14b281cc09d013240de24c8466a06b027404c84649d7300e403c8eb90e0d))) (q (q (ReplayFast.packedGroup 6 0xbc0c450d182120492867c4c120f143261db8477218a4324133855ea19b06840e750c9813a16ec2bc90c91ef209440f282d8a18b09b423b83b7077202741818187048e331c3d090c1806a0f7c02e9087853e09f2136c3b707720f5405780ad04d91e860c280d884db09b43d090c109ce08f41d790c50b0e24642d290871229432680e81ab00460362862ca07141627942c19086a18302740c38247198e00d2850c5a5210f14d484347a184da139c13490a10f4142ee20d8575056d1e863d0855e85d3169c174508789763f023d0c5af013a175c2ed87a10312034c84347a18b0a061406c878721761e442d287a121521e6285dc5350f2142c649c90ad8b4642a62c78f9c9d4b3a942ce50a1805e42560c3825093cb169c2d289e48a5f169429750898b4616945115087a05600d2842c0e9214118f606f863c8c3f039430f45e18a1217820e5c0df0395420607490ac853b03bc14e471f833a1c7a188c28906213dde1f98f769c3708ac70d4db78a6a36da665c04319952e7e1cc8b9ea0bb06640c050258a6a4202804c58d0af93fce1f990249e6b038c79a4fdb8bbe157a7a8c0e31ea1090e14482428e5703b4395472981d61ca2392c19f0e491c5601c871499270f8c6494fc58a6a4022095c06502551c1e06e87069f43175c8424f8d8096425279bc0b300ae3cda130c08f01261e4c3ac82610f113e061dd8f7d865e10a27aec4f10bc53c86790872a9e8302440498fa29e6f014c21442619f4207f413087009e2b0aa41684ecf8a1a07e429e8fda9d9b00bc00d820a9d5b00341bc4e8f9f3e166a10ccf8d043139662bd85029c47039c2f14dfb9cc601e22f1cf8d0bc5375624c84629ba717642e84db980b204926dbc347201136d66f588ce9b5b0e5c39d4d9d898213fa6cdc2ff04ca388a4b2c347068a25926afc0f11ef9341e0d6812699ab15f41988cd3899200d2649c329077e0ec2640c1e50495187e0ca814b0c3e3942639c049073613441a54c2b985631cc45181fb116131ce0fb81f9118d30ae444889903fa222a5d8c01f02392e8614180ef1bf5203e02b80b08e731aac1bc460b8a7613522f0c5910972421c2cb43cf88da0f3a08fc53b1bed0186030811f00da01ac8448bb0823f182c030806d072e42ea030c0611a0e0b7403084392172047a1bbc5c11be2166a0e5c0411e81071e0eb8cd280c3182c08f8d0706ee1784615817300de01ac0308c93177e072c035806f02e62efc0c7814517410186220860b023e341c1bb85e118560e541f28173028a040403084471f02063c07681cb1d2e1ce44078623177239ac31f8281038e31b62f8859c985b3fcc2574c2b82e60514080806f00d630b45f88bc907d60cac0c78e970c521ac41c084ef186117862f0838d004e005c615843b06d930ae2f083771a0e05cc0a2811f020201ac1de83d518da31cc5e4818f185531ce08f804106ee341c0b9814501c63e040c781cb1e8131b61bb860b00d62e441ca8b9298573a3c5f6424985d60922604c20709c92e860e1818f02023ab22f0cba106ef182c1cc8397023e341c0b9814500de17841bb8d9f181203941cb803b0202357c79b4c0999020e5c1cc8db904e230221bbc39707320ddc64280e50076005c0128cd50c42181478a80a086ef0e641cb803b020201bc6158d9f06ee35f2615c0e5072e01bc6398c2b18d917861cb83991aa90dde0eb8225011e037476685f71d0a39dc2f08e9706ee02fc10b4d798bae16ea683c06b1a0e42c46074d3388960722692c3bd06d9341e3058399072e3722682c1011d2d2ebe0c981c29747067474b460b975e01c43058dc307423702305cba30c151cee39d839d073e378239dcdd307423752305cbaf0c1601c46a983a11aa1182e5d7807100da182c39d818f1a0a0e84683473b975e047c0a6807100de01b439d8d9b1a0a36d4640c1011eb91cee5d7811f029a0394038806f0742072c0e1863f0bf61cec72c8d9c8e7701c46db41cb8946072a305cbaf023e01c4305873b1a4a01b40388d05029a00ec7e2806d00e234140378d9b01ca03247668d79054209c41298c811d9e028239dcbaf023e053439d460b975e047c0a6860b0e771cec699460b8046034c0c482df00e201bc6cd860b051a0a1c6e6901d1b59182e03680711a0a01bc6cd814d01ca00ec00b80251f8a3b346bc820704a609c41328c810c1636b27e2c1011d913d767648e589b7b11dc1ee473b88821cea699c1cb0f013356080812c983f01c400b80251f0a2d32604c0c905412ebe038806b023e302c5d18bc718123094251806b00e201b45d7818f0202051c74b86230c7e03b40e14c0980d601c40368baf023e302c5d18bc7031e04040a38e970c4618fc61280ed0386072e25381ca97db010406f80a2974705cc06980c90391187602080df0c39102629c8f9c872711ec214411f8726047c038806b081230246054409823e0e4c5f68408974301c40358ba1183a30941cd8c2897432e7c610838f18612e7e1ca8c1e881301ac5cf8ba287272e841cf8393023e01c4204807117da3352665c25b01492e86038811f072636f45f68cca8727047c0388409023e0e4c1cc8ba102da33425d0c11f07260e648648cd0880b120c36e8628823f10140118017023e2e82649c06f00d62fc40768bbe9743324c5d08d3300d62e8a649cba100d60e5c1ca8ba49743) (ReplayFast.packedGroup 6 0x285a554c8cf0b1e166c3878def06060aa417c83070b8615042a18a2311912a3e29b8535151d2a9e46388cf118212ec1a3913d0c1637d47514a9d8b0a16b439386e31f3a1a0c36687110ace163c2ce8deb083213444974a838a6e14d44844a7f8a6a3ec2532cdb707a607c404f827a944710cc1678504879b0f343ffc5d713ed0f361e6826d153a288c5328919048e2a9c54e823d227243d43ff4a6584da091c1e68a9d144608f42d8852f144224643ffc3af1556161c3ff8a8321ee2aa23ffc587075e1ffc87b89168fff0ebc5428a7f0ffe437c53286fb14aa1c4c7224aaba19227e487b8a08953b176c2af826509c642442ab4a23944624dc1e68a230b16091c54e8fab08ba24e42c788ef0b361c6c34e855f05260c7c18390a6953b09b41e68a231196162c405824706060ebc2d8852f144223bc3c88939121a248c498858f0b361c4438d867b0d6e1b1c34e8a6511fe0f3c2878407052615546f48de70b7e0c7a532c09d20de13842738337040a00d21e7c92311fe0d0420383cf0832027c2ba827d03e20ad2511c3cd048e09b45328a23154e0ebc11e8585153a2aaa553ca2117fa00c413285e107752a761d7823d0a6e16942c28aa704ca2ff454e4aa7875e178455383bb00622882511c23d075e2c341328bfd14451c0677d8700961b178488883ba94cb1614123823d075e16c42978a2114ca2a9c555d0f712652a9e29b85a50b0a2a7654e90a912692a762c290f694cb091c2d8852f144208f41d78a23942e243a510c4c109c61384102832f01aa0eea50bc911210e242a4bfc17908c5202e2ef84731f5517861fd855c8a5f061c23143cd847a09b41d783cd142e3e84297880b100e17845558a81154e12e42c88509023e07ec4bf45e1900e24341a3853b0bc224da50cc6810d061b342d6856d083d17867d088070bc224c2405cfa1144614be4058a210b0a14bc4038a01143e0d1c29d85e0942f175c2c485d10b9a0bc484949f7862a1742297c9fd143243dc50b43cd847a09b489c83af13ee161c586852f100e2a04556853b0b461c9c35c8aa31556110c21f8a65153a0d0c1e64aa38b462a862c790fc8a5f161c53e8aa321ee14dc5508fc10a5e12dc2a084fe961b27dc11e826d075e3edc40385872162110c1b5844702423a9c48683470a762c347e750b1900e161c486853b216224da7dbc9f7047a09b41d785871446111c8458909125616947db4a23944624aa87ec5871f3943de29b90fc9f6f14dc7db4fcf9f9e1082511c9090a6e44224fbc23d04da0ebc844880b0b0a288c22189f7088e43da1e6c407079943de40588cb0b0a43dc850872713fa422c36683410841288e1d7826d047a28844058585211244e489b8a19144628042c7853b1f3944de89d91372142150425b84bf09fe285a89fc2a91fd544f628b888aa27743dc297513986660fdc1dd51379f8243de29b880713f927de87b89f69443286c4038a20a037150c80d513587f6154a899c09d07f63fa2898c5350dc544be154831305f144a67779129040609d2136ccc7013a09b41db84770606118c0c28fe8a25b169425d85351c22135a895c3030bbe43847d585791fd201b403780c9039205cc16a51299dde00d40578278a11f169425d8535211d3fa67778fe901b1449e1fd8556a24b168c6164f7d813a00d408e8f7c8237046c7485123815e0f7a890c43b02393e6e344858f1f35447e2c085831435446623d835922320424214511b88f61634231911b21ad44762ea85d0a2370edc1dc809d030e445c00b9119208d1ff603087fc8fd301843f447fb80c21fea88cc47b06b210a4227811ca22f061c123847b0f4200d4056836507bd17762c485dd0b7544562c3823d21413e6629a8f98a2270b745a34e3586163a8c71a8f389c833a6c7208ea2a21f443c1285111866e0cbc270510f83da077c271510d86b641ca885c59b0e2219ec36390baa17f42fc2ce4fb79f8217b42b88fb6a21316942c390a10dc63f0449687110aca166a641c6e30bda1c447188c830b2d441e2238120a20b3f3c20f510386260b4a880c6fb1c620aea87fc117107143f625f8fc0a1f71d3c38850f98a2e223a87bd0a113e943ce47888f321e623b287ac141086543ce2a186fca1e3050408850ef8b8643b62a08556a1d73f7c19150e98aa6155a22cc4590105439e18b8fa2a1cb176c2af4f0b8a2e3c2a871c53514893f4e2c48fd2a1c3177c25a4fa38bae174271ccfa31c723952136c47704da118a32dc65b0b35437e25f85430a6543761b3820509c9436e1ad83aca1b31c4c75150d39c620ada860c0c9015a4302864c5810b0a2832862c1a101b13a260328e888f0f045c417426d84da1e1c8624fc18b4a3f02843c58f0a8612fc74785329f3f168c37187111d451fd67cf90828f0f1e1c3fa502d8e22165a3fad02d04a11f161d581768f0f11dc1ef83b7077208f404e8187048e1e1c3e287f521911e1e123818708ee0f7c1dc809d0f0e0d6c1b38035208f01843b6478788ee0f7c2d983b7077202748438585048e061c23b83df077208f404e83af06ba00d43c390a10f21282e210904705751fd61b3803500c21fd2405ca071416201e2c190a08f8b02741d7835b06ba00d43e2880b100e161c85050c98b660274843c371002e017484387a0a18b431486990c8a1af40ac12850d583ca0942869c0cb04a2)) (q (ReplayFast.packedGroup 6 0x42ec33f4fc983fa14d42d285852181302608b8828960b14d42d2858508ee0edc04e83af0bb61e64492846b211e1b442a086eb1fd23f140c2833b0ab63bcc1ef47018b0a22dc38088ae953b161446688c50e03176c60444178b0a247c49688b108d6176c29c85a1118e0b6c615820921162c121bac26d200e1c0449c88b51256168c2c781fd0a7a2a742cd87110dce19ec15d82b5082e0dd2380d00707a611dc13687011f9223ac25d85350bbe0ebc45381fd215342a43324fc98e0209b48588fc8a1cf11ac47450c18da242ee3758664a16314d42c288e911e611ac87c8f9e8e03401c1e9847704da0ebc85885df21c206dc85d853509761c02843c7110dce421a85dc92f1162163c2cd871b0d3a3acc44c50b19f9214d42d28a9d08d6249c457858f03fa166c38886e70cf63f1420b82ba9f9316942c2891f125e22c42358fc8a00f401c46550879856135a803c3d3076e09b41d78477118e228c80385df2162421c33247018aae157c2a082930e01199625d85351f8a0cec1ef85570abe027c2a082930a56199413150b1897614d4854c6e50d2a3d1a803c8a32112161480385b3118a30262358c08a00f401c853c46b1189401e2c29007210f07e44455007897614d415484770da23f0484786eb047a15047e2912f06761d741ef9007169303d42ad4b0585761a0c2d68b49160a0b6c09050838d9e18bc0a950718b0a14547cf50258a2a40927e4c58f08110f4e3ff83d2951b150483843d384da0f4c546890508da244c2ef85e104da0f4c5468915120a11b4489891908d216ac1d788e70976177c7ed855721c20a4c2a081b70e031c042954a8d88de37d446085df151a17861e685e107752a366fa846f121a0ebc546843f121d2a362378909097637d42ef85ab151a1bec7a3d0ed0a550f4e13683d3123a168c4618587123222b429c9139075e1b4437b8fb7122e3d1c48a83cd07760fec6ce4f47875e246429c85a30b0e17b437484bb03fa423c26b85411e8e41ec48d4a938526156a1e9d13904da2a4c1e9890d127222d429f85a31f9224ac1e683bb07f6367483d8931126e16441fd907b21fa24da7e4c5a30a7e07f41a387a18b0a1c9c2f686cd0dd23f2426d43d384da2a4c2c29139075e16941e983cd07760fec6ce907b0f4236de4878aa1927624cc29b90828f4316943d0853915422aae2c289350b223e7254dc9111f6e242a3d0c5a511562aac45c43d384da2a4c54d8db70b4a161454186d10dee0ebc84383d3125e24b47db85890f4224a4850d13f0775421e2d28a830da21bdc89c83af121e242448887a1211e3edc1dd854112160cdc27f4db78b0a0ebc45888b70bb6302254dc5a515062a72549c58522720ebc84488c1119e228c465853715260f341dd83fb1b3a420c4644a93919642241d788c1118e0f4e1a385370b0a1c9c2f690a10d721ba41e982591b6d1d163a285ac938716944e18a9b152614e4841c6d10dee3eda83dc5db0aad3fa62d884628f4303343d04fcf8e4e1b342d68683217526fe29a89be879b00cc00f83cc8bc303342f04fb7897e150c2954fb18a7214dc4ce4c09a1da423a546c7131c6211bc45581fd1bd5274e149855e9383274c29e853b1381274e4e9853f151926fe29c8537137d1e862ed85e1854217821e6c337065e3022136c3cd076e09b42348303013a1e8423181851f621de47f44fb188d211ac181809d22561e047f44aa7a266156a3d0c3cd076e0ee413684690a5e0c0c04e824721821e843bc8aa68f4309b423583cd013a11a4181852f0772091c86083b71f62438423181850f42072422a90469f631e04553c7a108c50f36136846906060f347d190e708c60bd45538efb9bea241423689129beb11bc2358906879b0c0c13684691fa60ebc1e68efb1232246c47385ab0606241448e846d1226202c2bc858b05f2245418384bb1bea3a8c7a3c51711293bee18184691fa616ac237846b120e2434488890f11ca202c2c785790b160be448483070976166c6fac5df0e221c6c37c869d0a563a7c18f4b0d80aa02ca1e6c26d075e08f418184691fa62c3448c891b120a2474236858f1226202c2c583cd12292c3618184691fa611bc2358907121a2444487880b0b1e162c48483cd9d1e3e62136c303079a09b47e9845d1e8d0f3e270820a84db0f3c1368b0d1f42246448d85a51186241448b85371bd3164487e4b0d879e246413683cf0b4a2414461891d12362aae29b8aa0879f1ffc1e74aa9852609d2553c09d08e63d7c1dd80271dde09e476d90e094cb142484143cf84da0f3c53288cb126e24e448689230b46202c2c5892b0a762a72532c3cf04da0f341d785a50b0a0c0c554880b0b162a0c55387270da21ae43758a9d125a243c1a38a64954f2a9c4664aa98b4a16144928927120e163c29b8f9c944714dc29a8a3c942f41ec88546b78a6e14d44fe43cf84da0f341d78a17119624e448688ef126e163c2cd871b0d3a1c4436386b70cf6128c18182a905f20c1c190831f037e0a4c41a8445079d285e1e6826d2272285c47988f10b1e166c3878def11e2163c18182a905f20c1c2e185410a86288c4764a178b4a161450b890f0a6e16b434e830305520be41838321037e10cc09f8836942f16945548a1721fa3ec42c78fc321fd285e29b89110b1e166c3878def06060ebc15482f9060e170c2a085251446) (ReplayFast.packedGroup 6 0x22a475a85150cba41fc19d833d0852179c08982a7056d261623a846306b223ec4c2859b1c8a163c4948fa1125d261623a8463002e16ac3888c2b0df219ec23a852f0b1a02741d782bb056a044c2b982a3085214ac1b2854105de24bc7db8cd5125119962ef866521c1202e23a880a8edb07dc4c2476988ea009c40384bb0b5610dc3b6846d115e23e40fe85150ed2047a3b6c8ab11ea07f43b6480b8dce19ec06acfc501aa0aea3b6c5151bee1da62b490be8bdf027c23a8463030a14bc2f7858d08ea118c1ac88bf118e0bb44678515118e12ec2d590871d4519962258b05039117be01390ba84db018413686b70b0216942f68e310e2617bc33246b78a6a14e445842ed8bae0bb22f7ca65154637ac0fe85ef1f4222e2332caa321fa37ac49785911f4217ba136c58100c2027c23a84630b4a0ebc13688c70bda1c4c35b88c91f42233c2c7866506b222fc28a85968ccb0ebc35b88c90b02423c2a086648d6f16942c087210d2a3edc3ff88ce8ccb027c2c6866521410d661ac91190852014c1ef40278d6e0eec0198027003e112c7be46b7819a34cc87040d58676044c214406181aa027c23a8463076e0ee41818185013a005c88b8eef154d005e00b806122321db206ac09f08ea16347d585d7101614bc35b876901aa288e487846d124903562c685a50b0e2a3c3908695075e0aa4511823d01aa24ec7db893294972adc7db8aae81ab0aa418184750b1a44fc2be83bb0992033485880d49447161c7e084b70af91da635b8769013d201e48f846d12111da62c6880b100e1da43fac8e90fd711b4472476988ea14bc40383af060616347d585d711e61fac154809d0ed21fd4476913f0afa0eec26480cd006a3cdc854911504f51fae51182a90b0e11d42c683030b4a02741d787eb0e421a547db8a4b227e15f41dd84b7099203347e080351e6e08f483b480788ea16347d585d71016201c2c78f810b56430448f84bb1e16225a860c5ab0b1e11b448484bb1e16224a7c0c58f0b0e16945418f9c900f201c779c92708da2442403cef30552161c18185a5075e17b43718e310d2e24bc403823d05f20c1c18f829304ea09e40f88f37057603340898f808d6f233404f858d101642ec88f86b6a177231423688c0a1633cdc83bd0a904f51ade35b809f20ee231a854c4752113017402c8428a0ef12ec2d285ed0dd2230483b8437117d418e14b8df8a0931624818c2a90af917c62f88596a0173a3c7db500785520c027f4c535201641fa3fac5351f6e14243fa4e5d9f6e39742e04fdd8a7a1b8a7e4d0630dd924fe0fe81fb127d3846708907e9f773edc464441b822e106a663c8b7198e24b27d9c5df0aad3d1e02e83709de714dc29a8a909d4312fc2a1859b0e221c3c37c8def0a66170c11e83071fb917062a185930b8136d608b8a16998f07f48964aab8af613fa335c66b0dee098c15c852a951b412421049a38de61aba4a3c1fb128d199606683d38542156a176c5bb1baa0bb42e8409f8ffe027a177c5d70b9909b629a85391345027e1e984770a5e0ee4136809f05de24744568919118614e4546866512352a363bc83b9013a2a32332c779013a0ebc2c7859b0e2219ec37c8fb71b6a245a177c09f07a611dc13683af118619942ed8fd3115a246448a853903fa0bba549c5191a59199604f891904da027c1e988c3115a11dc1db891d122a246c2c78fb3097607f43bc8539013a0ebc37386f91f8a19947cc852b067616cc11e854107be44bc779855a951b10242ed858b08ee157c73383df06ce38fa204c4e709c60d9c7dd42ef897619945468fb885731504549409f87a611dc7a3809f05720f4c23b8fd3013a14bc2c583b908c60bbc2be84c5198e00d41b384e700aa0f7a1bac1bf18590ae6204826d07a6027c04e84770a5e0ae41dc83af15560dd42d5846b0f022494491858f0b361c4433d86f91f6e24846dac4c117fa13840f88367056a00d42b9821f1d4214aa1bac4771b6a168c2c284770a5e0ee404e83af126e1e6445b85390da21bdc7db8933098213841b38035055e0dd26dac58f142e045c2d190fd1f9214e46da88349f93285c08b88211b6b1e8483e4aab8b0a22e4493893b127211ac2d285390b5a17b455586830e262ff40f88db488130f4c04f84772112233c2048f478bbe3f24870440984da228c46585390b0a0ebc462846b08121c9c36885db0d9a1bdc7db88c920e60cec20c85711e8d102613688cd0b0a163c451840911950ae623b82b89f932c142318441030a0722582c0fb0abd191e15482d485730d6c1ef84e10c8e15ec86d807105711e8615484178b1640fa1bac58b08b640fc83e42b98b160d6c1ef84e700aa3dd204fc3d308ee09b41ba809f057223ac45e88a703fa23bc29e85df075e12ec85442b9875e105c3d088cb116a24dc29e81fd08a6115c47f8ea705711e862ef90e10a6a12ec3d08b0508a6115c7e481fd0cca1b9434a852b0a8238cc2ae4fc99152208408b8c2b05712c160db88b703fa1994377869d153b3acc44f47a1897614d42ef88a31e8e1bec3748c2b0cc91c062c29030882f10fc496409f86ea0f4c23b826d082e24ac2c288cb124624e445a893708d6168c0fe853d0bb61e842d6833b0cda157c1ef8293013e098a20bc37507a609b420b8477075e2a7438081fd160a3f24235892503fa168416d87870576)))) (q (q (q (ReplayFast.packedGroup 6 0x384e2c18e129d4303b4307465b8b1e196a26dc6e91c620aec15a81130ae6136c2144e8f8cce1a5a4ecc53d0a6a2762722c661081538de077840c9c2707f44de49478bae251a708c5d70b9d37c607782850be9251e2a68556889f0aa42278f148ddb07f44a346b38d661bb24a3c947135537ae16d85a09b6f045c7e74d4388d6045c3a244db8676136a699d02907a534ae2d28e108cdb19b4377483d83f220f2406c80d20a1331e71e8fdf056d27060388ee6937f26fc4e04c2d8b0644b2602c05302452a3608b8a8c960b138402e8206957f166c6f885c2957b16048564375880e0dd255bd06f09c12abe2d185a5157d2a9e37187330b8d2a861fc83ba951315442ab465d83b2179c32e8eb49403130427249c788fa17424ddc9bb0a7e14dc4e349bb950214e44dd49a79f6228044d34a63827e0b624edc01d00660db24e7c5670e0126f64ed8683056a15bc2b48f9c92fb25f429b8539137925f6544853f139d259e4be850f0a22259a4beca630a3625f254ec297063d2a6e15782f8952b16047524a018a7e2802525c2fb05fa026c157c2af056200d2510c5871c6d276e38d8fa4938b0be4716857c9387162c6bc4985865e0eea4a1c58f20bd24c649885370a722712498c9db0a7e2a623ffcc050b851ff60fb82b48ff70aa47f1476983c6081a397c2a9062a0bea2f0c46d12190bbe17785630ade417a297cea306b337dc38885732179053e2b4880c823f43ec2ce402783f6227200bc09f086a1cbc00b88cb013e005c01384750b1a053c2eb83591f5624dc7d0892b116a243449881fd097214242c8811e86b33eac2f0414f802e027c01384750a5e053c49b8923127224ac48685a30b1e14ec1ac414f829e0d7c3fd832f013a0da401a84c50b1a0abc2be435988da43f20a7c4750852448485484e6804f027c23a84630b1a1da400b809f08ea118c1ac87fb076e0ee4297809d0ffa053c1b283d5006a0abc3ff88cb0676163449c86650b46009c4a18abb13b229dc55e853d03fa384a4a1caa3101724ac29e88b48fff06141818eef222e09e20a7c09f08ea14bc0a747fd88ea0d8c0a7c14f0851009e2d58931125622d449b88ff0972164c0fe80268fd334f439acd470b7e350a397c439013d005e04f8439002d19ae0fe81fb12851996264857c8be707f40fd89448b3314dc460444f99020be21e9c24b05fd0bbe2c0866485db16047ce426d880e12a206ac8ed0b82223c39a851121b101862c08598804f14546fb4017813e11d423181850a5e018400b8027089e23342d2858d075e161c1368fab01aa175c6db426d8b0e44e42d283af079a17841dd85d707f6367455089c2804f005c466809f08ea118c1ac83b70772005c030852f013a009c3fe87e8804f009c2c3836320e616941d788b7126614e425f87210d2a3edc295826d1275053e1ef80532241009e23a8463076e0ee4297809d004e1e643f4402791e211d41b1842902260ebc01387ff20e624cc45b85ab12760bbc72e8697094a2a72013c47506c610a439785ab022641cc1d789d1004e440455784bf0a5609b4525402783ee262200bc061013e11d4231852f013a0ebc0a7802707720edc176801708ea0d8c214811320e616ac231858d0ed20bbc388859b0b1e19aa177d0730cf61be415d82ef1f6e22cc0fb889a85df22e40fb88a0802f005c3f442ed88ea0d8c839846306b216ac2c683af117e232472287110df23edc17688ce84db15041774027813e11d423181850a5e009c13683cd077603341fd83d284db11d42c683af1f5603542eb8ef30b1e3a3c77985ab15363edc2368920829f01842d2826d029e17ca3f4c1850606445c89445f3813e11d41b18429022616042f98665a1fa17b42b490d28be7027c1b1907308ea118c1ac85810bda1c4c45f8e451191053e030826d0a72053c453809f08ea118c1ac83b707720614297809d0606446c3f49128829f14e404f847508c609b41ac806106c641cc64c84290226199439788b3115222bc72287190be610ec2198821025206fc0a747698bae3ea42e8472fa1c21cbc0e94665813e11d423183b707720614297809d0606446c00b912884db018404f84750a5e09b489c85a50cca202c1e685e10776175c1fd8d9d0ed1202e2d284750b1a3eac06a85d70ed32a8c87e866b8b2224d2332c09f08ea14bc13691390b0216941d78665079a17841dd85d70e420fec46786951b3a3eea332c09f08ea14bc136858d075e3eac06a85d71192233c2c8900a84db16341d785370a7222ac1818fab01aa175c48582611d422442130c58f0b222a5206acbfd04062882030c09f00c20984466826d0b5624b41d7847508c6061433288b703fa12ec335852b01aa1bea335c09d0a820bbc49d8925116e07f43cc88f108ea14bc2c6880b0d2e10ec0e68837037e0c842df8d2b055242a47ba444f804e288a136c09f00c211d42318261119a161c136844f06b224046638519113d035671886e901a9113e13684bb0a6a027c03084750a5e118c0c28261119a161c2d283af004e243c49288f1116e07f42f686d10dd219ac7e28343079624042278c2d0bdf06fc41b426d925a0986030826d0bde16ac04f826108ea118c29781850ed20d6416f83af130a2a9c3888a650b3a166c28a858f11fa3e844814aa7897611d4373867b0df2202c7cc852b03ea07f40ff828b0eae) (ReplayFast.packedGroup 6 0x26404d9007019e031c00c802b05b6082c5c687cf0f561f7c3d487430f7e1f4428c81fb0fa6114c3ed81d1037e2ef23d5c0190056082c04d809906161fb43e08b9d0f551f3e00c802b0416026c04c88190fce1ee43e78b9d83f6476a5c6c0190056082c3aa809b17f6025c5c68bd704b2033c0148019044e08c45f48c03058e3bd45d68bc51f1204745ce48158132026c80387e5102a006401587b50f9a082c0fd8bd723b72ed41708bd0903b20747254c0d8136026418182fc903b476c714881d013a026c5fc8c0d0a9a14a460a51db8a9a0b0c2824bd9803200ac1058bd90ec21e2c0fd8754a3b3205428687b4a3af16e42d9835b07be139c733855ea3ab236423588d6a3a700c47c8918fa31e11828e8c91b08d624928e7c5ab1ac7145c6b151cd88d6245254dc3031496091c54d4a4b806a061c52551cb88da23628e4c27b01ea02ca2e6c4990b994586185916121b1471656e91c516f546fe1cf83a107322dc48df8b74a38f16d4232809901b147161cb8b76939b14ec0a7412f820204ba4d0c92f03f622824a6c3d51f1d1db64a68a1103f22682335c66b0eda27328e1c573056947062c58c2a9dc33b848b74fcb8a7a3f2a8dfc05d236946f61ea8372a37703a47bf51b983be45da8dbc01708c134ae29a8d2aa36b162c2c68ebaa367246c08b88cca3632f7c2ab51af8b1224028d6c1fb1f75446e0899060a05b341c230502ba056092a7e5c1fd029d3cb67e5902c9b0f00747964d71885614126b1c1fb029d2f7e2009016894312842e84a1f835a446a4f1c47708c11fde4f187f717bd278e4f18229044a35c24f1cd63045e361a2cfc59f05b926964d289e3047e287a0e2c4a70389046e1548187023514be2c7853d0a5d46ae2c684750b7546a62c388cc8213042423151a789de4622690c093012234827aec3f31eb9338601f8329078a33848d2c0dd00f5468e0c880ed0c3146864c6895303fa251250dc1f703f2286a8cfc23500fd467601e8078a33739241105199820a05ea8cbd02b049d465619583eb06f5464e01c8078a3230ebc230518d803646328c7c1ad03114636018836ea317051c62246a58d4a18321e7c04f079d048e0268122a3133e5c1bd9187801a004c107518591e6249c0df8838a30714e42a44853865e2a82254c3f507d212a2427c8531c96213a8c0c473091a118a1acc4751ba9053e1ac8565029d0d661ac8596a2ff39544d6517d87c610328bdc4c7070e140a8bcc46308ca0cdc5505083a10610828bbc05d21f145d627884ed1b85388e1408e22952f2aec29d8a968c27018c3094267802e099c2da846284cf15541fd8251049a00cc13386c9077545ce01d810301ca05ec8a1807898e70efc6395171833a34128b7c3eb06560de28b6c103031a05ea8b5c19d0265317e5f68c579f0e04aa5c0cc5f170208b462b5161a2c21a5a8b4c47508c5271e18389c6a2cf039c03d516588d6285a8b1c2a51285430e23686e299eb1c6c34e87190dc2070425680ef0645304667a90c318214586343915f854a0b928aec4990865456e2bd82d4a2b301c4037806d0a0615ec16c51578b66155413e508189fa088283fc3e521010a76142829c8623065c1884f818a6a3e02665c53520fd03860708cca9dcb037c77247ef88e61fba51cc5a31471447e2c3911e8fb30a443ec4bb980ce2ee2613c065184d3dfe1ce803f00f104b60a59081072e3854096801100063dfa736c0911cd945560278e3ea1d743ac74d4fdd8b063f728a9c04d010945462a880d8a29f0144044514d82820b528a5c3892293153c27f514789860d5c27051458af60b4a8a1c6330bf145060d9831aa27b094413c513b898a080c2715137898a138a899c2a91c8d44be128827a973708fc12f47ef8916118a3d6c7ad17861fbc5cd512d854a4462895c36307bd28e62d385a5147128b629f8539145938ee2b48e3a947f14fc29c8a3ea25308f479c4fdf8132026c17f4a8b86163f7a542ca85153e11bc54550f9813a43e288dc1b305f515662d98558a2330c2c172416982d20b7288bc0c7054144561688a6305b93afe75f8fb49327146c2878992a2170f341dd510980ba1382880cc01054143ee06682a09e6b011479a4b058af607845824f93805e3e4a87cc32f00693e7e2c08f9ea1ef3a5c004869e8cfb19f415a50c98b0e4322877c2211c8d436e1fe838aa1b30c2c1904fdf953a3f7c72a50d3a13a156a860c96d1312101c4bb50b5a15a15f24b7ca750a2225ba1bac46d06e9088e1118bd5216a357211cc1f7047142fe0fb8e54a17b0e541d08c0aa15b0aac8564fb180de3ec2858c2c10af9300606685528447088c60050ad855a00d255fc58f157d0dde2c783769baf019c6eb50a18ace1062257c46d080e12ba542c46b08da2a12111c22f04462f9a843cc131b6608a46ca5077855a15f24a8c95120bf143c4a550519f86116a174c58705d140a618582e29803361485a8c00a017016c0914fe3821615f27e0c40107fe43d27d2cfa51b0a08b46004fbb8f923a8a7d8c06d01a60c6c16b449389263ea60a184329f4b08ac11a8be68a5f07f42974f9d85ba0b527c0c4bb0a553dd62c7873321dd3cde18a8e4a9e170c547a94aad8b4616945564a5d868e2972773c4911f4119b6336826294bb0d1452e414f829e135a75ac57d19a7131c669435386a610a2752c6c50c85)) (q (ReplayFast.packedGroup 6 0x6b42d7829f071a43b420947f38272008c0148eef0b5e0a7c3f98efd0aad200e3e7919c8fef03a40728b3b02e62da23f6c58905ba2c2a09bc29f003615fc09b801b0f9b1114043413795b216342c58137003600c41b887cd053e15fc0b387ec826f1f3414f801b0afe04dc56280650b163b34565814501fe008c014802f0b5e094c56a804915ba155c2688bdf15b6067474b86210c0a19147b58ac104d22b3c04981d90bca0804193822715ae420456647cd8f9a0a7c3fb801b0afe05b456847f7853e1fcc56480ed003615fc0a28adb0e56129c36087e58c822eba2bfc0830fc1104e2c58ecd082600f43f2441381d2162c766801b0b1a15fc12987f7102217dc2fc86010cb2181432286c510062df459e8b531dca08cc57d826901662d741de81d9081a104c10080c307c61e948478244902301e43fc814d167d200e1f380310036162c2c6872b081a0ef4059837315d20f2c59c47f98b1201e403d81450466444a3fbc0e916222c0c5808b0f04663c823f9c023005215e42d78e0b036206b408847ed8af21fb40d181a102211fc6330840c8fdb072422a81ce8fcb00ec58147cf853e0e343e687e50f9e2dec5b88b7507321d8456c47e78b1616dc2c6827b0fbe3d1a3e9d02f204e09ea3e7c7e700421f3c3f287cd071a16d42c585b70b5e163414f855715b22dc48df836b0fa209ec3e983dc8fcf1f345bd47e58f9a1f941cf8b7a8fcb1f343e78ad88fc3162416e8ad08fbf00cc00f90428fb73e1c09847cf871a1f343ba8b688f9b0e343e6839b073a2b743ba8b6c8f9b0e343e68f8d0f9e1f445b983a115a91f4602b91b48f9f47141ca83a115ad1f362d78557071a16d42c585790b6e163414f87cf06d61f341ee827b19660cbc1fd8ef70fa20dc23e9c5790b6e01c41ff91b501b21f4600e8251143e005a3e7c38d16e60e8456a877516c51f362da858b0b1a0dac02e83dd065e0dc23e5ce6b184e00441bc47bf8f7a35dc6ca822518251ef63de822d044e2f523decd5d04662f9a3ddc833122e045c46447b99f4a421a3dad0ff119d1ece58282088f5f089c1168be08f2b1e5440f47ab8f4e1ea6693822d17791e9e1198227177d1e9623588948f2b225c0df888e8f1740d406c469b821e0622244c7f70f161a6c244478f929224fc4af478b8fee08c4119822717c91e1629d89b48efb0e5c1c78c208eeb03e40ba808a8ee303e43b0c051010d1d563fc870d10051cee2c08df880431cec3b0877100421d54288878e8ee30084827873f0b022ff40f887950eaa146c3b8910d0eea14dc4de42fd813a026c04c82fd0b72119239fc77d08de11ac3ba90530f091cee010878b0a2e1d52386c09d012e0d6c1ed40218042027404c842b08cd1b561448e6a8c2b160c84745eb8072148c8d286f50c01116669e814b19e509661cc873a8043008406780970052006404d802b0f3a1d5411682330f4a19542f590590bb63f4c13d85a104160b6c77a811d0c2a42bc22c86d504b2413465e8ca905c21cfc660814b058a323a12cc7550f4a17ac82c85db0b420b6c0678ef5003208cc7e9802b0136025c13d820b0c2a42bc22682588dab02646888c9d029a1cfa30ac019005204742348655013a025c046802b0132088415f82c7058613a4839833b0846413436a870d0f4e30e46518c9f194a328464583eb0656066c14486148f4f1c3417087a68e1b026c655870d19211e9e6578c950e1b052c39f46d58e1a282c3df45eb8eaa031c1508233046a018c04e8097011a006404d802b0132081c36a8d691ade345c6b68c691ace088416382c307d60cac1cc80dd09d233a46b5837b032a0a242f547a58eaa16cc2d082db0e7e01d422187708dab031c00c802b0542081c34dc22d046a08cc6ad468f8c0e1aac8b7465585523f7a010c0210f3a110c12c44598fc21ea428984430fa508de04d809905523862010c02117fa07c426085030d1e0a4c108809b013211643da87cd0fe608dc32986550cf61a6c72a831f0fca0c1c80344599b3a155426084590a051a3e04b809b17fa411413c85b30f3a11662d082bf082d09663aa878f0a261dc2010c25900410ec661e84d1189109663ce80c700321164043420d8136026412c402181360264106802104b30c548034021841a00845ec86d523b213ac27785bd012e006404d802b013238a4110820b179e2f8c5db8b8717ee076412c83b117d20c443478242876316f416285cb17520ec45f946d58032026c015809910221f843f882210f66082c3e581fb1caa2ed45e88bcf0cf60b841158f30841b0084067820d0daa206c3f0831b0fe20c2c00c802b04421ecc1058be9044e2f5a36ac20d00422f6427786d50a1a033c015831b04421ee43d487ab17d11b56067802b10321f7c18d87ed061608845f4420d80422f6400c809b005602641548e19041a1b5427787a50f761ebc1108bce8f4b2f64277801900560834010850d005608843d387a503fa2f3a36ac0190056026c04c82a91c32083406388110f961ef40fe82210f660a84244cbd3179d114e0688552876302645db8195013a2fbc19583eb005a006424486d70daa1aac35a837907620e341c883bd06de2faa010c81d08a603440678021018e027404c8465238e16e406787cf0af63f7c18d47cf8a061f06164857c8e87109c1b84453903a114c40a461580d2038c30a44539fb2) (ReplayFast.packedGroup 6 0x2ccc09580e51c2a17f43e78078876716240ad817305b9059604986d482b702cc01281350b1a0a7c0b28a0b02b61fb47888b1d039a05245b480e90765056e0b2815b0b1a04d40598165141609a45ad8025053e2c2c58e81d901260514031825316d21fdc1d981cf219a062c0d381a5165a2dac5b083e70512184412143b3894612c45b583e70e2a17dc35d8ec507651c565b5819d1d0a34120b2c0b3026a16340b28a0b1615059638a8073022605dc03681650b6a1c540a280b304d2009403185af16b62cd40ec80e516d212d40d8813707c210041fe8b6f16ca1f441cb85f723391c562c681350166301459a87ed029a1fcc01241658166009409a85890b1a2cd40728165180a1fb40a6845b071a2da48ce87150c023a1436287df0e562daa3efc42d02562c7238ac03d0d7617dc07285890b1a116c1c680790e56052c5b5842d16390596012871502c91f46145809304a6196434f82450316064c294813716d60fe45b343b38b1616348ce8f7f071a0dac5b14165828a2cd40728025016609a45ad81d9007a0a7c12980770bf2180432286c504020ecc1de816516c620745b38b6907c610341c683970fa22d921d9cf8f16c605962688b6c82ab1f3c03e40b3804a00f43e780b301d21f7c03c85f71d0a0ecc577883302aa2b840b9816115d204ac57241558b1220cc0aa816515ca1f9c57443b38f9e1f7c1d947e7831e04c23efc0b301d21f3c012803d0b12094c0a282dd1066028430385fb00f61c561198b6c8167162446487cf04a61c5457c40258f9e1f9c07480b30ff209943ef858b2076200c40a8833028a2b9c0128af31efe1804362840d07c20f9c1f28afb183e405a012c8150b5e155c05987f90b16017410581dd15da1f9c2da858d04ca1f7c1b983dd004a20cc0a280e92076200c14f83fb15fa3c1c09b9019045a2b940c58bbb15e12b9e2c5858d077a2b9c02e837295cf0ef40a280e915e60efc7bf8af70bee2b9c57ac3fb07752b9e7398aff22720fa47a28af4902b1f9c05987f904ca1f7c2c5903b100604d414f825315ce20541e58819028a1c5240cc5891031205607485890b1a3ae438381450c1a0b747fc881495cf03a42c585890b1a01741b983bd1d721c1c0a2860d05ba402c40ac7ed0d8a05242068b1d07c23c1a3f3c0b30ff209943ef858b0b1a094c57388150fce01741c68373077a2be406e8eb8902b1f3c0598af915ce094c06e88151d712b9e2c488c9828a0b745b448158166205457c48338b120b745774815877a02cc3fc82650fbe04d440a8b79078a2dc240cc2dd16c520562da858d013f0eec55080d7013e062423147f981662bac3e78329028a0ece12987148653162488940b384e2206446480b3071a0e743e88b4a816723240388819102a09c41348b450126025c4018063026a16345058b03007602cc00e80af00ae2d2c19483ff17be42045aa8edb16a62d0c3fc818b07ce0a1c72b4329968a2d5c89c83e9169e0ca41d940b384e20a7c0598b55119201c440c881504e2025c40181350b5e20cc2ab83e717be2d4a464c819102a09c40398135053e2d341cb8b5511920eb42c591af11f6145c44848c9872e0f9413880571f1e20ce2c683bd081a049435f8b030bf600ec3fc481d80ae162c2c688c887670efc4a485290d7a1ad41d9481b802e100a40cc27116a1205613880e916a1200e40180e501ba2cbc7338ae890071f3c40c81350b161634129880316a22dc459d8e6704ca017440d8af90fbe378c75c4803903204d412988031066205459c881d15e5205613287df0b1616242c6825300ba0dcc1de8ae715d2205475c4ae78b16017410580250b1a09943ef8373077a04d4129881b1b723ae4570803b00f21804362840d161e03048b98ae6961f1cac2068afb07c206b409b483395d620cc38a4ad580b60492401c8190b1616341388b4b00ae200c464c32f2379200e40c82711696015c5978833026a16345a7880300f200ec0928b0290070f8c2fb86011ce61b14395840d16a60ef42158803169a3b8c5aa84e909de08845a1481984a600fc40c88c904e22d441ce883300f217ec30086bf15aa25245a74ad584e220cc5a881350d8a1cac5a9845f15aa2caa419c58910652b560c6858d22e62c0c505c053024923261298819007e04d42c688c915f22bac1ce881b00f21804362872b15f6252457b845f15ce06348b98db915c125261df917c919304d412987cf007e162440e8b511ed6181c2fd807910670514889481d8e2a206e2c68145029a3fe43f64819807e16245978b3b1cce0e745748f6b0c0e17ec03c8815828a0b7459a48118b7e297a401c58b0b1a00747824167851e08b477841378b1616dc14f8eef1dee025c81e41358b1204d409b816d05b904de09b816701d22da20b3c135020e2c7409b858b1d9a2d1c0b38b35029603fc764880282cf059c2c681208827051409041358826162409a82dd0b163b345a387ed0fe7162c2c6908b104607ec40f4413826e162409a82dd0fda0a7c0a4814d163a3c4459a4135826e162c76680ff0af205143f9818b026a04440d0841316062c5c597803b1d2e039470a85fd0f9e2042209c137007a00bc3f98579026a04440d58589026e068416c81ad0316051407f85b50b5e16343fb84b5102a41441c6841300f225ec5924815a102155a209c7f30af204d408881370342))) (q (q (ReplayFast.packedGroup 6 0xea40ec8c4a809301243ef4ac39eca0e2a10ec38d073e0e2c1968c48801f066c0328a891d2617a474c800f04392a26004800b1cc929f62158c509483063c0c88a2f986e0b3c6234a0b9cc63b1a4fec3e71da9268e35f86bb0c4643da483c06b01f20362464c09305123a4a419cc45058e30fa410c3311fdd20766228815858e30da401c37b09d213bc61f8221003a020a3fcc77518891fde1c78c4900a20e3433880888fe70dec3e6c4ef18a51bce0f281dd04ee313c1f2806918a6076461d81e503ba09dc01580f91dda313c00e8087071a3104049806f04f616cc1818e0b1512314418d872b188e1b1414491a28a3f2b84724445d834a3bd2024c3270fce0f941bc84d100920c9c35486a318e61174626451d846608c45bf81d91885117635886010d5e1bcc3f385e516fe14740ec83fb1886117428f45e581d201ea22ec4ef187e01bc35886010d5600841f2806901de3e0c22e8b7f01ee03640c581a51d260a0c62342678f9a0dea0ecce01189205c47108c3d00921474035802117be0c9c3f383e500d23bd40d081a3187230dc048810506f21aa435185e518e607646268267188114767008c49064e05c43f38c55053613ac7eb8c430d5e388437983b10a3a165416e8c448fdb03bc20847e7872e0e3c5bf87df9c02312222ec4e9012230e404a8c4d01263104570829b09de315461f83fb0aa6435464085d708ba3eaa3e9c2c718891f461f9837e8f9f13ac62483b107223f5c3e6c9a30a3d198e14586628e3b0b0c6224715812635ea381c22b18a51b5614d8c528ce305d4622465981de0a3c11483971eb918960d38c50853b03ac0c9820e849f0084629424d849a31046a486510e0a1524294845f189909361fe81b300d63bdc07b8c3b031e0a72124c3e9189d083e276822b041e024c048800b188230e470d82f504a60932107c28100ce083c0e385f503aa076c61e8253188209247f2824f05e20f4a0b3c4ed02ce00040058c5c8a4302541f18ef0853b10c461b429b850a03bc1f28069072a1894290829d046a08ac1188b7f188a30fc61e8e03058630ec623819105363f5c192800d06562e843078c4d094e0ef45508c5085371894290829d046230f411a8b7f188a380c61d822b187e0b0c623819101de0a1414d825307ca01a43558e930126320462045218a4208d4115823116fe311461f8c3d1c060b0c61d831d188d148631284eb072a0a1407783e500d22b7c57182990cb20dec35786ab0de61b6c35f851f0a423ddc2a591831c6e10442368fdd0e421ccc34a8fcd1d260c342408e428cb30a140778625053213ac1ca83e500d200341bf86af0d561bcc36d86bf1d2614842a591831c6e1044186848108da1c72312c4eb072a0f9433986ab06fd18461f28c4e82bb0574045457f8db21c0a0aec15d18891286520830b145d0ece22282dc82c71ed443d415ba15a0b4a0acc821115a045c45141558bae128209ad005199d048e0918cd7078a313a091c3cb077e3132025c0eb0ce10096012804b02461f845648173004a2b44091c15b0246012c2da858b0b1a2cd45858135168e05c47008f19106620645b68b6907be13441e58a7d10e2045c4fe41358af2388402784b102b20b52091c04b026a163414f8f270246058c59a41378c4604aa025c1b7004a094c0aa806f0766012c3f08ad9158a0514076818f0afe05dc56182c31f1204040958ad31582188413482711d0e2b3c56581d902ca090c1f083e7158e04dc0d68ada8aff15e41d9802500961f840b682d302aa04d42db86250fa6087c2bf80591f0915fe0aa85b70fa6087c03785af0cb1012e0aa861102b60ecc03780250af216dc2d7829f05a615fc00e804b0442196613d85570a9e094418981368aff1f342bf4611809e12c21d9c02507661842322c383229118962c68a0a8963162c7814155804a0554566815b16b105560aa84b1004a184609f87e0896305541d9c1b70b6a16bc0af842d02b63c64799881916d612d45778b6907be0f2c253890682b716241d9415582b600942c4825302aa0b742588ac515823e240b68ac2896316240aa83b382ea0b72100c16b0245056e2bc815b05aa15e42bb827104d207bc2d782d90aae009413882010b120b740a2807104d204d41ff813703560ecc5628acf15ba2b1c1138624876701c404b85b500963e341d3803506660f646af420195960ea47c6415b8f9e09c413480250b12055416e814502b608041138175159508060ba8ac5159e2b6456b818f050e03b41f291a682b72b745af8b2916f62ddc7a68093050e063c07683e501662c420aac57905a902ce0808e6a804b0554072815b0b12080416282c305ba05140598269004a04d43e7919d0bee3a1473b83b319f602fc1128e5b02622c6a1d9c58d163204ac5058b0682ab056c2c4820105860ecc16e8145016609a4012803d16662cc41128e5b1cee17dc0aa4201876616240ad82dd028a009401e816102da080459b8b01162a066c0808e971c2a17f43e78b3f046601f2100c4b102b6162416e81610c222c7c144819101ca00940ec80930af20b640378145016600f412987cf1652467411985f70bf2184c32c864507c2090c1008137162613440d68b21164e20741f68b228c230394012858902b60b740a2818f0f9e42ac8ce44b18b12056c16e816102da0ecc0a280b304d2009401e8b1b1612) (ReplayFast.packedGroup 6 0x62c06b80d302ce0e2c64c832d189a0254802860e81a702d461f828d0426034a0b3c4e904ce312c05a8c3f0316035c1d28c53189208b40b3803f18aa184c0488c39035605542a94267816a30fc1338c37035e311c146818b035230e40488c4f034630ec07681b118a2019c1708b7f072e27f2170c267186e0df40af82e08a3f0e3c7a2437d989e099c61b81a9187202440c580b5187e019c0d18c3b01da06bc623828d036231441c689fc86230e341d58c531dd63122170c0cb0115099e62782e1187603b41f280b5187e019c0c580cb025a2dfc1888c47035630e4048837d0a3e39b474986ab06fe0e34133451f86fa313c1708c3b0622311c0d98c51094e0f9407680b5187e0a04621851f071a1a9c1bf451f989e0b8461d83e501da04b43fc8b7e86fb02d43e68c3e8623313c1708c3b07ca03b405a8c3f051a1f3400742e1989e0f9405a8c3f03b206840d28b7f1872311c074872284cf05140454243851a034e623824301a6398c03f4243834a06bc61d814b186d059e116828f02cd039e07580e702df30ec0248b7e81a7062c0d781ab0f6e30da05ac7d301a6090c62a80b50196314c1708c4b09d6099c0b742e18a3e088427d8c4515c2086e15f857c82df314c0248c3b0486315461b816f0f8a310c07585ff03cf1c74623416f8486315405a80cb003a0774041817502de313a069c24318aa30dc5bf821b01a6079a121cc37016a032c170822106fa42042748c4b04ce2dfc0a58c3b0342069c0d28c391fe23144623824322d5099e62981450106022c0278051071a31241d88327189e0f9413342e1819600743388b7f062230ec17086248623034c61b42e183ba30f401e81e51882024c05a818b18760694623828918a6313c1d080e907ce184a121c6210c523a1c35882e103aa07740f28c3d1882090c12982551c66310a170c221210213a46258c5307e20e641bf41e79876069462381a718a2068461c80b503ce08841be84e918aa39ec31386db0fb1079e61d81a5188e068461c80b503ce07941708c4081a72dfc05a80e502960c4462a837d03ba30f401e80770bee3a14069818b10051ede7f88e9686232dfc0a580e5031609241888001000600f47358c3d050a0a2c0698c43159e3102188c14b016a03940c5831100ee00244bd43118436018c05a818b01ca3a2c73f8c39052206ac62342e186020b8444640b5903a1f7c5bf80b50436052c03a8c5518761edc0d081a703ba409c7f88c51210213a4625916b07e20c42401ce9703563fc23efc8030196087c0948c530f8a310c1188c45187a013c3ef48038196088400e86718ce2020a05acc5316fe062c1198235187a311462182c7058630dc62380b5187606847198c391fe2099473d8c410c420b84319818086fb08846299081189613a40c580cb06fa20545bf839915a231441f887d3186e200c1bf4ad1836206cc0d38c37016a30ea40acc5301063ccc0278a010762210a1bec13b186e314c11084e9031604c43148e150d6217f43388b7f073201f4003837c8f6f30f41198c52862318a4358837e8437314c6228249043630fc1888814843713b4116828f0316086c61b81a3187603940b383990d2310bc625421b851e052c61d81a7034a3144623821b0ca21c143ec4311829630ec032831101d2313a188c1a5188e0a440d38c510b7e0fd40d08c390122062c78086190d221c142a584e9205e0c4462045ff83160a441f98c271d12024c0068c41070213a481740d398a602d65bf80e5016a31540698233187a409c56984e918960e645688c51035a30e472886291c2a1ac42fe8079000e1c2462740d396fe03940c580d3187a00f4505807681a702d462a8b7f01ca2b4c625839915a201fc62885f7035a3a147288c38816b2dfc07280d3187206b462880b515c217fc1198c3d188a2b4481382bf18961cc627d857c8bff311c62885bf07ea1504072818b0bfe1b6c3ec84e90ba6409c3db873118792b4e27e902695a303941f8812d189d034e05a8b7f04920414048818b1cd102d606b80cb01a62dfc05a828b05220a146208c47188641d40d781ab187630dc61c814b159e30f401e82331d152b3e1899014959b01c401080d88f9f0a3c11683e107fa0fdc2a58c51189e31341d080e90a421204208416580e601a41f280e902ca17dc2fd8e731cee2b340b08c37043230fc161902f188e1f3c6204219873208b4277821882cb0e5c0748145233e01fc8ce8c43045a30f461f81dd058e059461b4acd87ca2dfc2748ede82cb03a41ca802100de05141f282c3057e088462384e903362e646248165187a46742fb8e731d0a1c24563c0111d2d05960cd8ae11042017410380ff04ca059462047cf833623223e2cc37009230ec52080f9044213a43e78083010e05141c68f090f8a0ea46248c4f18960c9c1f2837b10071ab470a81308fbf05d404147cf809230ec5208c53003e00dc0278051076231140ba8c4918a6313c1cd8049187603e404583a918960f9419388030d521ab435186d906960ef40918aa11dfe314228ec0fb1e0d05be024829b188603e40b780510ec21f14041416f98920c9c3e74049809231140b78c4b18a6380c61e851d189d05be07b8c4502de0ea4045457f8afe152a0eccc3f03b2310c629822b0093314c07b817101163c6c62783a9187a012462541d998a603dc0b8808b189e)) (q (ReplayFast.packedGroup 6 0x30ec007829d01690306629802101a6012461d820f018206440c68c47049a30e2107cc530042034c0248c3b035e310c073866f0e52311c124820e8cdf019c629802100d602dc339866f1d323e5410b90a3189a075461e8333009e00d2187c30f03111c260248c3b0e5219c2381c28107ca0e5427787ed0d7e1aac74c8f3c8db70fec48346d5809230ec25386388bff0f941c78ee8890b312c61f828100d2059c1f086d518aa0fec2008c4d18a2025419584851ce2064c61d804916fe45bc35786b11cbe18043ec4549832630ea278cc4301ce0ffc1fb8c55189a08840ee81e5187a31041188ffc86f706740cf8a2e86232b848cd430f85be0c3a163c14b1039079e62780bb988a0b1c1618c3706f6311a05bc0b71896184462781e7017630ea0f3c0b71896079c61f87e70052008c2788c55100631445ef8c43062201245bf87cd1c450c462788c5503ce30fc4018c51004600a405d8c3b00922f7c5bf8229188502ee3fb813d03ce30fc05b8c4b028230dc03280bb01fe006c0c7812d1cd63a4c5bf81450d560c42278c80318a204f405b8c4b028230dc05d80ff003600a400787031886313c2788c3b031e04b45bf890701f20fe40418c4d028a025473544f18e12200c62880230e06310c62781e7187e02ec05b8c4b09e200a402490170fce2dfc1fc90fb1fe6089462686af187a1b6c13285ff0a911c2662780b71896079c61f84f1027a050461b80bb102a063c61d80490e111c0e05b8c4b03ce30fc278813d028230dc05d8703102a063c61d804916fe196462741e7828230dc05d80ff027a1fdc2f4819b03cd200e3fb880294173bd461d47f78fee30e40178093212a3102401c13d028230dc0ce880286230c44044497b8f9a20567cb91870701200e07f80bb0bd11fde05b8c4b0c22050409e8c37032a024403280bb1e02385470e47f388561f7e62783e718a10df617a8c408267052c61d40b7828230dc05d80ff016e0f841fe83f718a23134627819d012a059c2f440b7989e29f40b38031016e0e2c2748141186e02ec07f8ae1033a0f9c2f48091151230e461f810f0e6102de0998e150bfa0ea45bf80b7187e0df462183a50f8b1c7c624437d805e1f141be40b787522dfc0998e150bfa189c72f838d01760b843ef8c43016e0df23efc38d017605bc3ecc7d900f50b8611482e10fb3001410a4133828230dc09987cf833a29f2099c141186e03fc099437d828230dc05d80ff004600a400780d9120e036c07d8c4f16fe30ec0a5818f1d2e39ac70a80010bfa0df23e2c249210231523dbcb7f0e3f3e0c62947098fce3d745bf46a78bce314a338cc47058a311231cc42d18a1179e007822b045a310c4838b7e827b059c62740bb817604f462a829103cd16f60998e1722dd12161cb87f716fd0bae38f8c36827b02ec017813d04a2310414481e6827b00a401180bb0062006c0178ae1055e0884061c4f90af902f68528c81060102ee0118029005e003c61f8281050e310c62080bb1dde092a05dcc3f051a311c007813d06360a3c62a83fb189a0ffc625832b080231440118c4f050e31041408c43051a311c06180bd017603fc018801b00520b7c15782f505d630e482e86350d56366c61e81d70bce00f45bf87f70fe504f61478c5507f631341ff8c4b065610046288c4f050e31041408c43051a311c06180bf017a02ec07f802f0b7a092c128826505be0bd461e8c3903ae417431a86390bce1b7401e848516fe129c09e464d87f6408a314c19f058a311a312c19313f9183e276828f045a085c32886c50e0a1f3a2ffc52918810dee0cd814b06f6282c0b3837d834a01e21bdc19b00ca059c0008007000600f474b8c3d0c52188c81386b109d21c2462584fd18aa0fa41488e9285c308a48b342679896099c2758c5284cf312c19383e5071a093e1bd82438d561afc39541d9813a0762109c14503a107661fc800f120e0eb20e3c3ff035f003c127890683430a040c781d7042e193436c842b18a20f9c77f415d984e0de2069c00f050a02d64838c42801f06840d78b7f01a60e3462780cb001e0514042805118920e6c629400f835e2dfc069838d0196003c0ae8c36801f313c1f381af16fe012461d80d3071a059c1338c4b016a30fc0e381ab188e0a3400784e91932313404a8e88838f06bc5bf80d3071a02d461f81c705021fe462141c79872313c1f381671cd906be0698c4f034b0e8462940d3989e034c1f381a198a2099c0c5c42b1895034e62781670316034c0d08c3b034a2dfc1098c47035e06ac0d98c371fe231440e38e970c521b1439541c783b2313c0b38267189602d461f818b019605148c583a9201a1dd461e81c71885084e627816701a607640d08c3b016a30fc033818b051a003c61b81b113fa3142007c0b5187e313c0b3828d001d07666278167016a30fc04880bb187206a40d58c37001e311a0d2c1a11876313c0b381a5012200040048c39035206ac61b8c47029637ec7b941a5989e059c06980b5187e062c629822d04863bc20d0cc4f02ce034c05a8c3f031607640d081a516fe30e46238091051a3bc40b7c22d18a5059e07480ed02dd04f60248c3a81a713a41338c4b01a62dfc1d480491876099c62580b5187e035c065838b1932007c6268085012a051409e8c371772311c0d581b308cd034e27482671896313c05a8c3f00ce) (ReplayFast.packedGroup 6 0x400461d814b1d2e189c349830e827b0a4c0038c37000601245bf839d01fa04f47428e97028a059430086c50fda128c0e6416580921eda09ec04916fe17dc38f4133800e30dc0cd800301b601245bf80630d3e17dc62780bb02661f146214133800e30dc0cd804916fe000c06d80c9018e02dc57080bb1886311415f8133187a00f411781a50c2504ce0ee88208177000c0248b7f01f602ea073c003000e30dc1088c4701b602dc007872305b230e4154818881a7110c16e406d894e121a003c83300922dfc0b78003000e03ec61d8c4f085e10b46258c5107ca064c069828d0ce1001e34880070bee310c3e98c3f05021f34216806d18a1001e62187d3187e18e4140804916fe08a400183f101a6064c61d90010fce02d417080071ec61942069c00301b625ea036c3f11ce6000c06d804916fe018c1bf8381072e003480085490d3d000e0998c4b000601b41fe80d318a101b60998c4b001e0592001c1a11882026c0998c4b00e2003c06c806d000630fc14080e700922dfc031813d0266312c1fb8c4d012a08a42fa825303423104570902a834304f40368003187e01245bf822901ce192a0b3c03f073a17920b2cacd18a504f63ef818b0267313c0368003187e0a040248b7f0452039c1cb83e50f9a178a001c003189d034e0698c44800701bc036829300922dfc0078c53004208d41d080d9026613c4625829b18aa10041fd8c51189a0dec40e85bd22de000c3588601016904ce629806d052604cc62584fd0ab504ce27483e100922dfc1d0806d01ce003c14d8c5508020fec6288c4d1dc61aac35886bf0c021fb4395919f0946084c61d406d988601b462940d38c52067461b40bb817630ea05ac3970bc901b603684e9034201b4010800f09da13bc62a89c1189501b60248b7f016a01bc61f822d0f6201245bf80b500de30fc11680d300da30dc0248b7f001e04cc3a040d380e201bc72c806d05aa312c0248b7f02ca313a05ac02100922dfc05b800f15c202d40b3822d0466034c61f8c3d188a3bb40ee82c307c20afc09e882118920e7c0e38c4b173205141638a0a838f31246238c5507fa0fdc1c18c510ba60f6c091881082cf02d462a8021001e059c61f81d901b1059e0e380b50042003c776838918962aac627804916fe0e6401080b715c2059c1078c3d03ba208462485ff007e1ac430085e4838f071c0d0420f80922dfc1cc803d07c23e2a0e3c0b518aa01245bf800f051e076477b8c41027a352473b85f7041e312c1f981c6841f01245bf821d00922dfc03d803f18920cb41d2838a83b30a3c0248b7f07c204f40e38c4b07fa0fdc6278c51189a0e84290860f0332067c0ed8c39188e310417a901503ae30f20e3c3990bc502d6010800f016a0362069c04916fe08b41198c3f204e30f205ac00f0042313c0248b7f07f631341ff8c4b1dc61ac430086af1cbe100462883e10742059c05a8c3f01a61f4c03c8c37028a04ce77a813281a701245bf80b715c2000c01f803d189230f40ee8821059a0baa05ac04904322dfa024c00f00d6314c01080b518aa034c024854f01b1012606980b518aa2b840248c3f188a030615f80c2809303046258c53189e0e541f280f91886036c06680d309d200840248c3b0bce0a040ec870281a703046258c530042012461d80d3187e13bc0e380cd01b603e42f38c43189e1c0c14083e5072a076636a87492311071e0608c4b18a6034c61f84ef016a31540108049187601ac00781c718861b6c62780d9189a0f941ca84010656093c62841c7987e0304629802100d6003c11580d9090a313a0d7c0510105034e0608c4b18a600840248c3b00d6003c8178221204e2904620801d187a034c06c8087071a1bcc0248c3b016a3154627840118a2059c04980c1189601a44fe827f21f6310a069c0930182312c0348c5301b603e46218c4f04fe095411883e50be9030606080d303430c4461f40d398a602d462a81c71886068461e823101a61afc74c828103ae08520d0c0c118a602d462a81c71886313c07380491876013c8138c3f00ce0a0411580d30d8619d43848c37031e0ea464c8089189a05141f189a281a7030462980b518aa071c6218c4f01ce0ffc06983a90715030662980b518aa071c6218c4f01ce008403580b709d213f461f82810456030433986771d321b1410b81d503ae30f4027803501a70cb41998c49189a0e6c4a440c18182310405a8c55038e310c62984fd187e08ac14084e9189e039c0248c3b0e120a6461b825301a6068461e40d3809e3b02060c0b518aa071c6218c5309fa30fc115828109d2039c0248c3b1a923a643398709186e063c3f98714816b314c05a84ed187e13a418840b5989e02d46258c530536310c3fc80b51896314c14d8c43072a059c0248c3b075631242ff82670d56314435f81d91292313205acc53016a03341fb8c4f189a0ae462180c1070637f43b08c4907b6401450083b10736295a060c541016a313c0248c3b07fa31442538fb3124102d6629802100d602dc05a81af188608ac1188c3f187a013c0ee8035065a0cd41e740b598a6008400780b5187e0ae462180f91dd902d6629802101a6012461d80c118a2064c05a8c47041e310c073866f0e51083e0608c51016a311c2df83f518a60084069806b001e03e477b8c411a921944382854a816b0fd462980210092))))) (q (q (q (ReplayFast.packedGroup 6 0xdda3f3c1cd05ba1eb238fc5b906061df421b90cf0b72118c35383030efa1f7c1b1835706d210dc2db84330afa043c38f47df8b720c0c21c842908761df42db84e709c2387c26087a985ba115204fc3030b720ef43d4809f228e10ec3ef84290efa083c89c8aa108651f7e3d4809f06d2451c2dc830308720ef43a185b70efa0b743ef464b8c96248a3efd0351f6242d485684c108a91f6641487d391c606fc47c409f8f5216cc04f87d28f234244230409f8f220ef418185b91c4e1c54197809e85670a9418591191d62432c0cc82b28f231ea42d987910fa71f2427347918f520d441b08537077a16e481a85b70fa6137c3c890b48fa716e42d984e317fa3ee484884611ef6126487447cf8a6e24da3e6c30b0cb51f26137855e8f8b10cc1d284e08f6f12646ea85d10afa06ac34d47b18efa41e23d7c9df13d6432c50a47a98a761e9e29b892a8efb10b47bc84628e93432c49745599dde15623a1c49906b21a9c3a0cf79227210ca394ca450342257a391c57921ad1c7e2bd807106de43e40f084e28e3b127c8014715a31e1192337c18d0cdd13ce2c984f28e1306fc314464d866e1932382c18f1d8d1c0e1ca877c8de70ee48e946db8a722e6a36ac517235908a6114901e8da30fac86345e58742179228fc3e50a3d001e0b5800686a711ec1a946c381ba464a357c039234901be0378ef68d4f11d423046a580d64552349c53510191a462c389bc8cef0fa46f846758b0a2862332c2ab0cc910162028d048ce703cc7c7467180b238fa337c0df038519b61ea8d5e8cb3015c19783d506dd179601e82330bc9193e1858fb5146d192e41a81bf11dd18e623683471e5918a686c8eab1f69189e24c911d058a41e230bc221204e44da24ec49d1ebd184681782f883df087c0f7460f8dce12dc26a45ff88f23c5a2f3c4c11f7d178e2ef84790969174e1b190728b7b42a4792456b8b6643a222cc459180d152e6a38cf9029630522a4c2a9021e3db2279c4bf0a8613ca290c5830b0a2982278c5890af9136613e827706060942252d1b10abd121e02d8742890b109c0904455a3360b521ffcd3119d6052c5f343f18b0a40ca1edc1fb06690ec624c838188ee41f2159c2b32232040c03dcf39223201ec7f3437d87ca10321bdc04506921a9405143358b0e1b442d686eb0d060cd21adc53d03fa1b9c33d8335a386135a188c30b157a3ed432d871b094a0c42187c30b061e196a188c69d21b10c3e23e84a508c605e48b042eb8b0e350a170c7c91f690b1e23590fc857311ac2c38db6853b11547b3424987360922136c46d04d90a6e06f80dd178104b61f2812c8533063c0e142678aaa16ea132c57b055a0aac55b4255822e239a127c58b21ba42d2126c35b09cd08c662c8cfc845708ac118897284930f2c2688a56846b27bc1a389f0846325c4115834112d108be02d8f3e845725944b8421da142166a10cc47707bd085e06380cf039d084e2f6856b09a9083e8168464827b07ec09e82ba83cf011406f8ff702f50796027808883b319b426b41d783f60a9474a41d58bbe37ca0e3c5871bf106960d28da31b02089461a41a58f5e2fdc1198d64834306840d287a9038e129c5ed41c79ac208b45ee41a58f4e08cc1138bf3094e2fc20d0c1a11a5a35fc2538d7c834306840d282251a6a129c6d041a5979a129c61941a1a166367a09dc13b0552440a0c5c365072505be2b58df682cb16c41ef413da0ae1362099c4c7070e13fa073c42f05a903262b18a94817700c45d840b98b1e10a419d8fe8816f03ac2fa407b8c6e05ea024c57b05a1003e1f3819f0d3d002e0a281210f59001e0268f58800b03b47ab40038006001c61f4003988a000c002828718820a34623828118862b8414f8e2d057a15f2004c26504d5001e0038c3b0092079c5bf4007800603ec62180050506311c140871d187d00160028c4f0c22312c1f38a7c800b001461f871d001100160028c3d03ae02ec7ad8005187a01245bf803d0176001c61b800301b601dc03d814b1876069480040058176001c61b8003019201245bf80b7001e052c61d9001001617dc0b38c49000a194472f86b10172024c04a8c412372313205cc04916fe000c0038c37029630ec80080db0c2e31442158c4b072e3cac05a40058176000c0038c3700922dfc007814b1876400400585f702ce312402e821500922dfc0b38c490006032406380b703aa001401a80b5065a312a005c00900922dfc0038c370176000c06d8063016e39dc005869f032a396c61c901d1881002e0058214801f039c62180bb0012001c61b800300922dfc00780b9026606540ce818f1872314461d9001027a17dc73b81651896196462a85cb0636396c1be4165800e1f3c61b413d8006001c61b818f187640040ce8c5101b601245bf807f0fce062a099c0e71886001c61b80491bae2dfa05cc007186e000c06d804916fe02e432740e78176001c61b800301b601245bf80fb1876063c32740bb8006033406386a68013311c0738c3f026604f46248c4f016e024c62081e5012a313400180c922ee30f40048001000e30dc05d8c4302ca17dc742909882cb01245bf822f0006036c0d2807a827b04cc0048001000e30dc0cd800301b601245bf813d188603ec6278c3b073a052c73c413d8266024461c8009000e30dc0cd800300922dfc05b800f027a) (q (ReplayFast.packedGroup 6 0xcec46d85151fd2237210ec0890b6e0c0c038849b0d3615f425b8d07066e017c2dc821d1de6249c235891d086e10a43a58903067624bc28a84f4843b0c0c19b88e106060cdc4798303066e233c2d380890b020c0c038849b0d3611f419b805f043a10ec8c29065124d08762d38de9152a383c2c085ed0c5a1b8c3998711123a24d410e8417049f13443a44089860601ec19b893b060601c423e817900f6017c04441638616168c39085c50d0a15a488c40d3860e0b4a044c0890876237c47888cd22c217bc49240898b4643248e886e30e421ccc34288df11e20c2c71d911880e30c0c0bc807b066e017c0388437088a034c8e8893b01120cdc49d85a313ce1d0c50640d386063de42198071088a0ea421b81cd02f201ec19b805f01a6461416e81210016043e0b18cac81a7168c7da8abd0e2247542bf831103061ca450240898b46161c390868511e244b446f40718b720c0c7bc907908660cdc06983031ef210cc2dc846122720cdc51c85b720f219941998071075e01ec02f90350af6043c2a490ad049e02bc88f83df1f720d9402891770a8213f426c80890526171c2e18abf23a237e430a8a508b8f249c0d087a50c2a265a2e1c7150dc62af430a87110c9e29422b5c0df0149152e2db854a822b37746a784a71bb101ee181843f066e0c0c2b5805f00f622ec181805f0ad601ec2d9843911c2236446b85a3057237ac412407b8b66169c21c807b11861ca434b8deb0e4901ee21c8443088e161c2d3807b120a239c48988f706ea20b203dc2a50b0e169c6fa8e0f0e4216b4510878b1bde1a1434e81150f76045c87f8593104e0c2c2e285c31d6243640c9854300f515ae02f83030b7216cc21c8447087e28e42b5871f0cfa1d0c3c5857f08d6249c3c387151d3619e433d8def0d0a1a5c8968eb102f20a4c231847d1d3a171a3c5c2a50b0a383c2d68a2103e21a7408b90ff17fa209c84590d903f61e523a1c7290d2e1c9641188cf118a1c9445e47298b0a429c371467d9186161c33e85ad0d3a24744738913105a1c961858e3c8cfb15fc152891d122620b438a81bf0cfa07c45fe889503f6245238fc8d723aa22ec2c2809f1f9d1c562bf830b23a915ae84b856a8e1715ec22a46938d3638bc0c445bf854a07ec349457fa1ce239a269c5250489017e02f849b092e0c0c19b85b9206a16cc269805f092e0c0c19b856a89a7157c18d91591ddd034e75b80d286b3240c47189010fb218a446940d591e60354477405f8b7240d4181846308c23de421980710666017c269844306b241e2269c05f09a60ace2dc84610606118c7bc8433066601c481a82b306b3105c5fe820521590ace2dc84610606118c7bc843307ee0ccc1c5907d0f8a0b748a2405f89a616e4230830308c63de4219833300e240d402f815b05ae0074159838504410ace02f85b3060616e42318f7909a6168416982a302f20cdc2bf853511960d6449b88cb0e2a1c44387871b0cf61a1c6f7869d056e0ad446e82b303f6265a1acc53506b2294451286d512c115fe46d88eb118e24b413bc92f03073e6c89640d38b6e1cc416c405f9e5216dc2dc805f20fa0c0c2318f7902e605d4220844708660cdc2d9826f0aae3da427e82a3011214d4465889d03f6068415a8ab504ee2acc519867b06163dd2044c8990342247a02fc3030b72118c7bc843308c2022419b83f7066601c40bc85ab206a16dc2d9812101a641e42bf866521160b7421f81cd0abe0a4c139826f1dde1dd40c1803500be0cec2ab8f6909fa0a8c39485bf056e28440d0894e8b7f1a0433d86cd0d2e108418f84a1154915fe29a88cb060614d446e8ea71d3619e4342915f12720c2c47744d3860616e423183371d6d12d64ac853512b50cde2dc85b70b6612642e68dd50ba21edc18c846107f63de419b9091031210cc0178fff09ee475c2654459891612d21acca4d0a6a294a13bd0e3148d027e46b81171049022621c809f212e16e418184370b6e16cc044849906b21edc7bc8fff0865022618187d51f6216dc2dc809f0de6134c81a808903161df401a90ad02b63adc08840898fbe1f542dc8303086e10ec044870b08b209da2a5c73105a9116638f86cb022613a43be842b0e86118c608812703560b5c22c84fd0a9616fc39283f5052215fa13bc09f06061f547d885b9212e40d43be843309363bbc3f38277015a1e2a3f3c31b21aa0b5a3efc3030faa3ec42db85b9013e10dc379909709a640d43be907908aa126c85680af21523bbc26c47d588760b723a1c7430a6a21ac465888510c2221c28a8e408e87216443f888122c6217a38ac59d1f6a145453c4459828a10d43be81cd08b21b2c38a471f839a3dbc3f74715998a34f40a38cf289a70aac724877d05a9027e21b84390112027c18185b90e8610d421d81cd0e2a10a4089890f0e3e1f548c28a5f140614546a684d3023d1f567da87110cf6235474d89e913f61c2442b471f90e228f45158a910e122a1a38ac0890b720c0c38a84350876073404f84390efa1d0c213832f06de014416e87ad10ae21c443c887710ba1b544204715841e1c548c68428811310ec044428d851a0a246c14089813e1f7c1b185b9060610e421b874306ae0da481a85b7086a1df4213871f08fa0224488890f0cb6239418587d52169022623e836306d2130404487e710ea21e443b88730a86) (ReplayFast.packedGroup 6 0x2974538474d8b4a23fa3a4c48d1fd91d0e24c911c8e431c8422190468e530c9c1a44721a08e10dc39047259a5235d42538d728e4310f422287810f3242e43bc846b142e1d7238fc475085115762d8855c8e131eac6968bcd044a34d2381c3e506f11bce24590788c7314ec31c46eb88860eca17bc57d05ee465a285c50b0dd62ae428c8a728dd7144c2868a708a1725b44c6850b132119d633a8c310ea2378233acdad0e0630a2242c675056e15bc2ba9104879f16347f1867085d313140ee84e284ef0c640aa41b587821c1a035c17500d504ee8e6891e80d710ac27e855b00d603e41c480870032036409d813f1f1a0574342844709f60f3c5008fa1087611040b887c1036a05e41508fb904f6155c11e85b107be3bec13b88c71182233437588ce84ef3bec13b890f11be121449642779df60ba446d827711d50ba6174853b11aa244436a889285d30ba446988e120e2235a375c53b157919ae335876c8d0b16bc2ab467f8132431233ecd55190a3e2466c46799a1a355c6438f8919b512c65fe8370879f01441d38087065a0e9c02891b500d6031c06690ad0e620e2a0aec06b009e0774258867d010e031c813815d09f60f3c19690b482bb01ac02781dd096219f404380c7204e057427c8dfd04160f3c33f82071f1a1a147b082a90cf11a16035804f03ba12c433e8087018e409c0ae84f904160f3c1aa90b48cff0d5c85a467987de44f20aec04f0cf2409a006c7cb001a057217cc30305f119861f183c108161984052467d8756077481383cf809e082c26083ce846331641188c5b0796342233cc1dd1b3a082a33bc3e9082119961eb8f8e8c9f0154105462d88da225a2f7c5a30b4e28ea242c53b05d109160b6848483b7076c143824480ef45b48a180768bd3061c08845c781223a32179c1ab05e61a6a2e2c58d1e91170e00b86a68ad315a444f8509113515a62868517126515660c9819d19cd152e032806719d91526376895503f207ec4d5454588de23da295c91b08de243a283c5cf17be174203bc03b01ca053403b4501812609fc74944f58da23be48b744d98bbe11e42af83dd01ea12a20b1c163227641ba256c57b0a0112a61ee880f07b110764ec89d50a722aea1f7c5b30f922ff21b2c2ad1d210d6619d84e6866f1f3c487430f8b0634aa186c32d0e3a0e2a184c58119050b9621b812085c7088453142b38b2214442cb41bd861606f212ac5371209087636f8697037e087471e424f91fa1444448421d938e12aa0e0c51120bd06f61908eab1d45058e0b184e083771ed448e41b98af643c20bec8e30a2a23aa0b1cfad040a139a06ad13b156d027e7138ad480f70fbc2f4405f920614544974023860601ec19b8023086a017c04f88f311e2234445e8827054a09544a1409f8882008a02fc02308820c0c21a87ef02f2128c19b805f02c603540be809f022e060c48e416380be008c22083030fde05e4251833701aa058c0bec8cf11761d7c3ad8fb506161f34314871b157e0fd40dc81bd0d3a03141428eb082c70c0c19b80230fde05e402f8f7900f616e421a843d091616dc0b1891d11c2240c1528e9b0cfe19e4375868512720b948128307056624ba0b1cfb51286060c38885750546235c46986c7083a0d142be90cf11b5035641c88230306209202fc07b0b720c0c0118435088210f43f78f79091610cc83c82dd00bd01c68d9883680bf04847bc854b0d361524065808b0f5a20da011c07b06060cdc02f85b90046118c23e807101aa24ec8648337119e249c47088f3123a169c23582c70dc6383c54a8de90ace1ccc0f889350e022ff412740d580e216e4011846308fa119403d8303066e017c12980d5087610dc8c28581075e249c46788e10f3e1e8c47988391206169c1ba89111272058c08984290e960cec49785150a0d058e1528e9b21d6325c663867f0d021a0c2b283090dee1b8438d852b095a37b433b40d5866e24ea038c02300f601c447880d50b7201ec181805f0b6e237c231847d2352119481a877d0876058c3cc8a230de6249418583af119a20dc49b82a5198e39740898933031619947be90ad0221058e2d189250bde419206ac5b908c60c0c02f807b08fa43242d191d10e421a1446f88f102c60c2c55385c50ace15a4171828b124a024437186df20ca12a40dd81c10f2e246c78090331cfa45b2038c5a30b72008c231847d00be16cc2c0807101aa15fc371873321da1d3206ac071060623440be80710b72008c2328303066e017c10e811308521df421b832f157a1fac823818b0b72118c23e90350b6e42b485a80d505230444669421d80e2458c45e417d91d201c62dc802308c611f418183370b6601c40be87af13be1cdc185869d13a60c7a0bec0710606017c044c311117501c62dc802308c611f403d830300e20224235830f11ae1d8c3b288dd1f6a0ddc32d8cf5052215141868f01087639f40e6882502fa06fc16e8d12811316e4011846308fa1f3418188d880e3017c55140238606017c2dc903502f201c423e84970936341c0c480230112160410e85a306b21b8c399874d0a8215621acc07b06060cdc2dc8359118a236447490cb1d5e44b21acc58f08da0d94472857f087610dc214874b06b20cec47585151fd223ba1b2c46b06ca22ec46187090876208a1b2c46d0b1e0c3c8ea88d5087610dc214874b06b2))) (q (q (ReplayFast.packedGroup 6 0x13a4010838500160aa415682cd057e0b2455582511c96150451c837700d61ed424d8021120e1934055885b109e21f4431887b11021bb429e846b1c1d01ae23e854106ee01ac04081a7041246146158d288103150401080d9055211f41bb857b004202043cf810f06720ebc1dc8a85125e185449c410f94720cec1a78a85137e067c2b38701141e272c7098aa4810328e42c08081075a0cec02b835d01fa2a144df819f036e159c8328701153d002e02f838505da034c05e810f09fe10b42a6854108fa165401082dd05a60b1c1bb800a821f034c01082ed09f2156c216847d017a165416e82d3060e196c4a3800b8366241c3c581210016461408742ed81a6017c2ca83851cb208ae2168f9c833f2a1451c89bf05d905f618980d881a702f402f817d01a619142a7838309f6155c2d8877c81a7017c1c280d3033e0b34219419f81a6017c05e817d0456165416e8385071a067a144c02304f5067e10f82511f4200847d484330636036406d82c70a3a030c5b08b6b16ca2da45ad8b35033e01a4049828913f90b1e06182a38b5e157a035c02300d508ae069821f00be02f40be838521ea3e842c08021026600d47d48a3901b202042ad83ad0526193419d835d137e3bec17686e3157a159c34b91850e020c8c52140d380be02f41c290f51f423964069417d870a05f42a7881a82fb0aa41c290f51f42165416e80d302fa08ac167843284570aa406185af0b6e157c012844e82fb0e1401084ff09f63ea41678fb90ab6193422740d38b2a0b7401085050a060b4416a85410fbe0c1c7aa8abf01020eb402e87bd131625544c187f3109102f621e805e81570eb480587ac80d709d4327827880bf01ac2c680ab0a82153402f837708fa02f427e8433059a030a05ec06b015615042a6805f0b2a10ec16e8814815701ac21d80bd1f6a1c6c34e806b086a02ac555842b0b2a0b740be81cd05461cd419040ab8b2a0b74055847d0cb610b406940ab80d610d440680ab08660b3c0e682a30fd102ae2c6873080d701ac23e80ab0a8215341bb805e815702ac05ec94700bd02ae03580ab08562aaa055c17d00d611f432d83070f9a163c2d184a1027e0b1c115802105a610ac0b684ff0aee02f405585e90fa902ae24b80aa817b236c28b8514815700840d880bd01b2117c05580211df60bb44df84ad8c9a156a250c22b0b2a116a163cd7100d50a8e0be87950a2e146c3b18a6880d73e8402f85a3045601ac256854105460aa40be858f1f6a2afc388830b094219ec40182b5096a0b1c4ab8517146112d625a84cf0d0912b6035822b0b2a12b427e90508d0b146c51444ad80d615047d0822b0b2a12b440782d8895b04fc22d406b9f4208ac2ca845b027e12b427d84ff00d61a1439882a305520afc02f8fb50e2219ec2d1817d0d3206dc0bb8113056e1fdc46587f914fe231a34cc6990c52475234ccabd0c5212d428b88da8bc7009476c44ad8456165422d813f1f4205f425682d9060e156c149831f0d321c4c7da805e8a2b475425a8abc8457122c220859505ba3ecc40884fd08663ecc220859505ba20442a785df0042050c16680d90456157c07d85e284570dac28a822b1032030a408c5411022205655f830705ae0b442178e5890233b9c02f480f860e2afc02f44fb89f610ca406c505095a039a28ac5170a36219c52b8a610a2a27d23c0c78111f514562378db48943128428a8a268ce319c4214480393ba14544f043838a9e0e0c28247f993e6145450847f793e2145450347f388d636d22dec58d0b791e16807831e8ef30a0c007476d8eda23da2a2c7790a8a29523aec9010eba23ec46988bf0daa22422fac3f50be91d760d5890283630aa40d881ad017a0b620d5c1ab0872171648087850ff21714181875d0f0a1fe42e28303136e14e453745c58bae06ac2e287810bae06ac2e28a570a6e29ba3c2c5d7035623ec3fc87f30fee1e123f9c5d70a761fcc47a47f991f622fc6b188908fef0c142e247f3804617123f7c111031600d23f5c8f908da23d23d8c4990f611f9e06680d70391142e4a581fd128113c63cf82d4835723dc0d5850b11f61d6c2eb8deb09e11c86326855e879f1c841e7467f8e4219fa148c721052119c639086708a0f1c8428341638e42058a06ac72101a9129639084a484cb1c8413247df8e42334a3eac7211d691f3e39088208f971c848bb415b8e42056a3e4c72115351f163908a4a8f831c847d647b78e4245423dac72117bd1ebe39090f88f571c8485a479f8e4242b2157c721055d102639084088f331c8466a47978e4241ba3c5c721202d1d463908ef68d271c8480c464d8e423bba305c7211db514863908e0a81b31c8406c40358e4200d20d5c9010356142c29088fb0eda1d6c3a685ed0e26299479b88fc8a173c2c0d544f18e9a22fc47c82b9105106ae28585890bae182c23b84990b9a44747d081ab08ce193489c84f1059610ca0d5c1ab0d25142e28584770c1712643c5450b91ee1de43cb88fb09323e843a685210f0217b4389860b0a421d4453b850b1a55182e5328a5914d625ac28b860a8f0b14f43c24797891a11cc3c5cfa10f611e0629d853514b51de623788f48edb11ac47c4763837e219a31cc7010ace0bb2305c46f068e18e42b285671f92182a3aec53d11511d6e29a88fe815702ac6de4139856204e42f4475194ce) (ReplayFast.packedGroup 6 0x46a20ecc53d03b1075e28b81d682df16a40b7400583260012036c19300d90bf617e87c4838b064c0e2462d8b4e383a25ecc0d0f910cf619e84bd09a9185632585350c2323ac41881bf123d049e2ef8faa817b02ac1dd80d7024e02f21bbc377230117fe19d8cca8bd340d43ea45e18b6609d22cdc1130e3d15a648b846b1241159e461846f1181119648c846f12190d7e1af84e6830b0614232454d874a10ca18bc31702a915162ef855f22023eca28dc2b10bd1145644985371139144648e846f1221143e473846f11c913663168892899f24542378908896b016401a44958d6e202a248c5e11245113e2d184098b4a24e21f7c3ef1129086e10d87a512f1027e239809e876703cc13c4387870e26d429b89b8870f14e429f8a5a86ef12341798dd284e309c42ad425984b22e7c60e839b18490d7685e8c0f07323702191c47508c21194804849b0d350bb631c824f8ada106210dc46b112d07062358926821f0ddc13a409f891a1e443a4400b8016043c2ca8021228e0c8c04f858b06d2153a04fc10f086e002c270857b096e162c04f8595021e0c8c2eb851b049e232c2d281e3038210d42c0843b0f5205041ae849504360c54162820508d2269c2ab82ed0a8216444d28fa6864707042c584e3099e0c862bd814108761ea20e0c02103810b8e85388c2821f1444087800b0b2a008413282e306c212d41d9832285c7002c04f810f0a22175c01082770abe127406c80f90b2a1022087c00b0b160b8c227810f0642137c79d4321821e050422780210016027c17183150a22093c4f283070bae13843e0851b040a269c190855f05261cec45e410f889e027c288800b0b1616541c384df0afa0aac0874387893a13842bd84c3098a0e2c1c3444f85c6027c288800b049e165427384e3098a0884227813f058a453c3df8950889f175c27184c50af6139c1868387886612442a242e38a22002c2c582e306ba078c087435d813e175c2e8800b09c210b41c342e38a22002c2ca84e30af6131427f82e305b9093e1ae824f013e002c2ca80210bae09dc24e826501b2157c07c840906c212d4191844f05b912d62c58021028212863e0857c889f11141274409875a111421784d886bb093c25a800a849f1444005858b0b2a00841ae843b228e093c1b4879f201212843e0424f801614441ae843b0b161654270857b0f52050404f800b0b160d7428884e703c6175c8a3851b03e2008401a821b040a11a412786910a1e113a1aec09f0a22002c4b3835d1ea60c54220851508110d76288809f0bae1534186800b0b2a0d744ed9051021e138c2bd8544821f027c24e82770bae0174087820686bb144404f85d70a9a0c34010800b0b1616541b383550f3e185c1ae854f89be1eaa1aec5d70aae0d7487a845b0b96298a2a6c00b013e14442eb84e70a36259c2a68441081310241908db48a9b002c288809f093a1384261838b098a15ec2ca90510a8b116c2eb822114c614762e585568a37157c7338218838341cc1ab81c08a2b162c2ff8023060914464a3809e89273edc23e919087df11bc449401f8066007a1e7c4df0af9007e018801f0a210706260836900d5027e04f843d013e10d40e0421ba28e162c01086708383002c04f851507de0f3c249833b04360c842208fb50e221b1c0e044938a2a002c04f85df092608142ab83ef079e008427085531f821f02249c09f0bbe002c2ab851507de138c8488f70879f002c2ef84c1079e157c0059073065a36742a78021092619321f7c5df0b163ecc2af83ef226a382413981d487df162c1f781d486430c842a245158016027c2ef85150abe44042ab451597fa393c5fe907300ba13042c580210f55144601087970f82138226cc02104ca162c3d444a182821ea204fc4d909421654005809f0042099416e8323028210bc0b185111c9e162c01081e30d4a1e5c1d645118042139c89b879689ff1314110804889b3002c04f84b58042099420b44a1888a027a227c8b30a7e242a1e7c4e11e86138a176c4090016113c0e691470b1600842cd87190e361b8434e82ed079e050426781e3006a081425043cfa28e008426c84b5079e1eb2176c51b0a1e0bb43ca84af12e9027e04f8321049d13f6550801686ef2c3413c41c188120ddc210811703821eea1c3c57b070d13662bd8322899f008427384e306d21f0225ac58b0e16138a19cc57b067112863ec88e311523acc44844958b1600843e087cf09c1113e0f2914f09cd102620485110a3621a2204c83f0a1e21121c3d02705b10e0e1aa84e086ef23dc28d889486bb00841a7c4e706aa102219ccb0509c50c8e30b82d48643146c287889a85db146c28789868437264c4b74133819a035c0e7409f8b2a002c8398bfd00ba13042c58021013e116c8a387aa813f10ec09f859500160bb4260914b20e62ff402e858b0042276c1b6917b02660e1c89f8e7502ba086c828809f040e05dc01181a70c161ed413c42ed80420b368398bfd00ba0d543cf841685930c6424a85d0858f3ecc26c85412119087e2a08e10841f14ec861417982f24082069c2a901a5067e23985ba821f008439040d38c22298a005c00b01a62264288892881a716542b440bda2d20fe4055c475041d020624d8fa880bf3de4233400b801610dc02f406b8b1a1eaa005c05f088a034c24b82ed043e034c23e80bd00be)) (q (ReplayFast.packedGroup 6 0x183c8044261801614ec0a781ff1f9611b416f833b06860cfc1e1826106423bcc248877f0b1e3a8c38f871102261be474182a70cb90c862c68469024d098645784491151090629d800b119e42ec75187110dce090426a84b7201109061a18320817b09841f740bb801602ec287853b017902ee0058357001614ec7cf8d6304260d1c4c140b7801602ec05b82410ac60ddc23084910b3a418438881130dce165a2b1c2410176143e29d846580160c24109811306761c7a120c0b70482118477d4241817602e6005853b1ac6084c1a38894816f02ec00580b70ac602e42b2824108973fa42c784351de5090621a84908173238440580b911b902de29d800b0896358c2b18fcb08de119428888d70eee1dec2c78e35061606f41208ce50dfa17c40c980b6889714ec2878f9f11e502ee00589e50176112c23090ba889714ec3d840bb919614ec1ab80bd2176233c05cc0b9089602ea04fc58d013d0dde2c6880b013f027c1bb45998b4e2a522b2c33b086a3bcc2cd8e408ac714ec6b1800b04260c2419d81130e3e14ec0058213068e19d21abc53b0ace3e7c1ab82138b02084c2b285632081165e2ff871e8a8b3e7c0dd8308899314f429d899c86130c242b1856f1d0507be26481ee895f0d4c3f740b988ea02e2245c0ed0c49079e0c681e68833466c16c4409950624aa1facd6307de3e7a1abc347141d0c8622488be862727fc1a38a0885db3f2c467426d868e1372130d1cf0acd093e752872a83733e7c49740c988de0d04064404997fa01220b1c14108a904e607186608093012409c83f50932170a09cc04906be002c2c58595086a138c21d859d0e221c643708163049e06e409c424fa30a3bcc498881d04c220442d284af1569058e024843b09c6162c2ca81630372165409c41b98046162c1b487d501360c8403541638016138c024835f086a162c2ca8163209e06e421d81398272208421685c283730da43e08141084610ec21381b90b46061c83c847d04da1f3440541638fea3e7c51f864a82730b7438540c98b02032438885970ac6273a064c6c7049d02a6239877d0de5012617680230b1601242eb8277093a126481c89f721ae1a62024c0a9019244dc17682210b2a0b7402482a9046e0b540a0816308b5032617680230b16067a024c0230b1644bc18982210e163c3c02440a985da008c89b840901920c6418a85d704a244bc3ea80970b9a02a43db40c988823bec00580c905da0d5c89b81388813008c1108a6301a615ec34d912f1f1e13921c3c599119504e60118221027e002c09c912f070e15ec16c830704a22aa4636438780460c4e2c584e50afa1a6c7c741398046002c2c582a9046e44cc069857d060e0c4c2618c6d09fa05b4149813904fa09d43e080a905ea1d4424b846686af239429b88ee85db0d5c176800b1df610241c38f9f039a46143fb44099376269c2048db5105510264d385370a7e36d442843578b16067c2458f71002e0c12176c445001611041ab8efb05da0e1e2eb8a950b4e169424c89f711b90d5e4dd83870b3a1c4432586c70a7219c448642ed89ce0cec2a2800b05d9032606480611f3e1022176c59d0e2219ec363835705da269c20c85750ffa192a1abc6ed101901ae1b4835700d5208605d871e83df0aac0f7481d870e203a379c4730de5206e2c590308c97192c45a48198d0a232a40ac0f904f902f67cf88ce817702ec05e48118b021b8c7cf85a51531203e3a687eb15290bb677d82ed1f3e2472406c3ef05da19d2376c8930a7e2222127c24f0dc512b62a984ac833f177c0cf44198b5610644dd42619de60982322c645145a1bb2202c19d0809202e8e588d484b309641d681aa8b6307a411044ab8b6245e2136c59d152a1c644be83870dc212ac0df826d1055200e18c80d88ff3002c2ce464985b210b42e841db9cb619240ed47f796822a5212fc25f1d1e2a723f9ca8f152d0a462bd82908b8300740584493892617023f4c5831dad0dd62d385a5146d02d66c38331099500f601e80b484c316047cf80610b2209844418a4f14ea0dd455847df813a031c25444639d6e450423147b180162a520e0c1c112390fd623a84370f6102de1fa80b68fb323c40df89248d4f32643538f6521b50e5e60d8dd1072e373a3ead1c904e91f3e233912720451f26235882c8f8b35541cb8d528f531ea45d941358a26227a091c123026a33321c4c38908050dc601883708f7b131427247a99a160e7468144ed8f522f9a275c4eb09da13bc6e244eb9b1a13ac6cb47bb9b9236fc1e58c7c8f5336341cb8d908f4b04b46c846759f3e260a12cc2590ce914a66178bff0a5230d21aec35d182637241cb8dc28f2337146cb84ef1b951d2611082d480d71f040354461859211cc785848d0e9211841fd83bb230200c40c4411f8b36047a3b1c91908d6248a109c5970e221c4c37382128ae315c420f473b802e278a39ac09b012e09ea380cf8d17cd19767e68f811f320a2c32e46ed8a6e26b21bbc3770af91ade2d2858122611a6e14f872304e91a6632682748d0b169454a4677927e1e3c0fc89988ce314fc237834105d9193e60488be8c9714dc4554645945a26ba0d8c313036103be077867689a70a2c269416f8ac605ba036c3e700d9071607681c4825b039409642c98bb20b221c1c4c3070518e62d28fa68427160c10945178b02) (ReplayFast.packedGroup 6 0x363c19980c7018a2f9c07c80f71b0a34c4142827f1b2e360c57a83bd01c22fb423b8d5d197e04240ef84b4818b01746c78d9107ce0b8c6c280fb01890b8e1998263050a0acc6cb86bf15ea17ec1de86af052a1c1a062c0bf1b220f9c06285f703b31b4c24140c580e6098c0ec405d9b220f9c13180c50d7e1af42fd86b50c0a01746c280f501f603e46388be703b30b8c361405d84c636445ac828504fe365c6c1831f18e20f040708d5d03be324c6c5805d04522f9c07b835b03b234c21adc0cd018e0cb41d38035071613dc7f1422984521aba18fcd831b2203c45f38d950bca3b0c6ae40c584c6364406d840b078231c407a87ed1b0900066c88d9307ce031463880f101e60acc5f38d311b22098c06d800105c710bc1ff400180c61afc35d85fb000a000403c42b384c6364406d8410818b36446c983e701b6023c2178ceb00ca067406242a797ce00e40318d85011e36441f3826301b60f0409c840b210a094c12b86bb0446360c2e3800f2026347c17a8d8884c70e346c880cd16b2098c6ca83a107362f9c6c580f901e203dc196842b1b0a31c4698838b085e364c253819319d601941598283050a09fc6c48d971b063da417882a6856736441f3808f01b60312153c27f0e46360a131cd911b1a0e546ca423b9b160e7c6ca423984d6360a10dc0a504ae40746c141d997da32fa0e0c1f7151504ee36d90550cd103260058fca8173032409d846901723f4c8e881d905c5032677d873f0b161d8c0e080c90ad1070623480b91fa6474400589c303823a8c38886f90b5612fc2a18abf0a5a0c1c3fd871483b3473c10d40c9a0e613041aa857c81730b8c064857f047215a477d83bd04360a5c0fb80b9027612e42868ecf03b21bbc34187fd05760a9c18f40b9847215a42bf821b03ee0a5c77d91d70eda144c13186530e2208ec159807523a23f6416d80b884c708e42b4821b0afe3bec8eb876d0a2607dc14b83bd08d216ac333867b0df2098c3fe82bb054e0c7c38d8737056647447ec87630c4e124c0e0431f852e1a7432b8a9d1d6608ec0a681910c3a11ac0e542398afe08e4064c023019108e610d82530b560b8c18285f5027608246b185f323a211ac11c8519088623e211cc46b05c616ac6b191d103ee0a5c1ad86530d2e08ec11c831f00e608441838f1505b604843c385848be7094c2f983048beb094c18282a90b6e40fa2f9c2e303ee0aa4129891305c616dc2d985ab0afa130409d82091ac6246c6f58443039a1f243b681bf152517c632788f68b0b32ec5d28225198515c60b981cc88ff11fc33144858b0a12121f9c6cd0ae1097e185825e82f7040c048806907e60a147808e7d02f504462bd81108a5f11dc31343778b060dda284c0931e950eee1dd850907320e545e445099aa20e845e344a1a342128450d85f3135112864c68a1b13a9106e2c584a0856f11ac08b821d03af19ec36382b70aea106a0dec297095503ae18581d70a1206f471a8fcb0dfa33942f880eb03260a2c2fa44bd801614ba255c1f70db63c4c85f42fda2220bf457a855a84070814101803485fb0bf4255845f222217fc10284bd0e8117fe17e84ab0bfe3b647c981888bff12ac2e2c45f002d0eee3e28bcc86d30d7448042fd895602742c584e309ce2ff417e83690f82043420c42fd89c6424488883bb01ae3ee426284e70956117c17e8e27002e062217ec0cd09ce0d8417e8f8f225e43ea20cc57b083112ae25584e30b8a12ae8888aa109561f3a2e2d11109c201742c5809d0f550c0618287b30601166e072807e8b3329cc53d854314ed0eb689c83ac8b2f176c87440c18182466a05ec0bd0f1e27b40fb89b28a17017402b912e86430c842854591a13a155a2b2c5870e89158e1f183bf0e590df61c7837c8a23024c833425f852e097a287c3a1072a305a1b8c01b06e113c678c8815011513560318069181509266948c631a7e09246a0446588ca1e5a248d13b006a08141a741638f3e058c01a446584420c22230c67d1a150ece1d9810e8813161c204444b855a43c2175c5870e4e1b341758bab03e20d62204c4bf0c710fd62c690a90ed10f0e027815f09e10d561aa83670f3d0dde2c28587140d0d5e181872e841f160c107433f8b46169c4d8432183f607e44cd431383f630b2064c0c9115d084e109883b03f6212a184c2ad22990986323846305ad09061a289f8842707f441e40c988d622b205ec4cd0ced02ee13b849d0bae1c8205cc7c9105d02de18a8f14813f012404f8909016e02e421a809f0092201c0058685125502de05d800b013e012426780bd01920c2405b908a8193002c40c40bd813e012420440bb8016027c02484cf0172231c1848441211502e604f80490f4d02de04f8049001624540648445101d027e05b80bb013e02f46b184d908c9027e04f80b8817b027c46040bb886a02de04f800b016e3bec48685a50a6a2a5205bc0bb016e118428840b78176027c05b8f0b122102de04f800b121a14d405b40bb813e002c05d85ab07ea159a05dcf9f017314d448640b78b32235204fc0b7017614ec05c846d013e42ec6b18896817302ec02485950a76002c10983430b8a10dc05bc0b7017602e47858efa817302e42b380b701760c5429d800b0426232c2d280610b22392c18940bb816e0aa429d800b017602f412082610896002c49c8ea30e22)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c07786a080c7051403140738c56054a02ec3e907ce365c3da8d92801b0514000800d17ce017467581471d0232fa031c001010501766ca8145001a2f9c6c8842f1e6610b46c68d8b1b260e44121851e807b3c64638400f8002022a006c1b700e60ffc2178073036e053465f83ff020e03940a28d8d024210542138d8b20da0c9c08e805318e20dec1e58d90800336440068d9307ce098c06d80f118e2023c01e8d3101ee03ec5f38d8500c600e4053800f1b1a032c2178ceb01e6466468f805d000202846c487790c0503ce01c8063011e18d473e85fb0c123c043578295014100061798000819700340078d8d1b26067405fc42f19d5029e01e8d3101f603dc0788c71001a364c06580bf054e029c6c740cb81b63644131800d1b260f9c24186d90d82104201ec0f118e236440068d9307ce000413180db036e129c0c9803d1b120b2c67580f31b16120c36b86dd0c46190c09581c3197e032c1ff40f38796391479a403d801a364c0c98d91094e06dc0788c7101b603cc0e181c5063a361407c8be707fe10bc01e8d8c81e700346c98d9104c6093a078cd91001a364c1f3800101ea03cc6c28d31094e064c07882cb1b120c740e281d90c7503c66c8800d1b2603cc69884a701e2036c67583ff053218fc2fd810881970eac0b586ca80bb00042bd8b5904a6095c086400d9b2200346c580cb00ba2f9c8dd85f71ce6147c0b340cb819601760b3800d1b1603c463880451b220f2c28f86a90c0a0172065c42d001a362c6c8842b1b1a033406583ff0c1631c41e58238801b364400683e502cf10ac6c6410d85ee360a084cbe704c61b0c2cd8c7101ea1ee2006c0011b220424215842d1b1a33ac0b3800d17ce41fc70a810c801b059c6c6800104c6036c06580f901ee3614698818f001a0a1413f8d971b06172c178831a82cf0514799814500022f9c0a48cbf0216394a086ce7b05e6347a084cd89018e03340868d310f163614141810918e203dc5f3803900c6023c000826301b610ac2168d8d19d6066c00686190c2605243588223197e45bc0f0810b0f96363a086cd8904c6036c0c8810d17ce03e46c28283085610b46c68ceb001a0514799410d818a3642084cd9101e203cc5f38d31018b10ac0848d8c80db0f8c6c7405d81e231c406d80a2800300040368d8d021a31c4062805d02ce362a0bdc2290815059e6c883cb064e098c0b38d1f08be13d46c741679b220f2c07b8d3104c6036c0f3837b01fe040c20a8201197d017606280f71a6203e46c2810d18e236440368d8d0002036c02883ab02ce0ef41e08d8f065e117c1b68d1f084e063465f817b00ba365a0b3c0c501f236140868c711b2201b46c683e504c6036c0b38d5d0fe203820b3c0c50002098c0638b590756014421681e306621a942be84df1e7e0dbc24384af0872061c3ae40c5821a31c46c8806d1b1a0f9400080cd018e2f9c0b38d310f1636140da80c48473364406d837d04531afc355851e843717ec11441b5877a00040868c711b220f046c783cb10a6362a0b3cbe70212364209ccd1f08be363a086cd91000201b46c680f117ce03cc6988109885a04b467540ef9ce6147a036c42b0003364406680cb1b260f9c00084a71a6203dc30580fb17ce31c46c2806d018b098c6c880db1fea08a2036c001001e363406580cd1b22364c2538d310c1631c41de83c12272363a007c0cb019a36446c984a71a62182c63880c51b1e01b406580cd1b22129c698860b18e203ec6c2800f019603346c884a71a62182c63880f717ce0f9c13180db0fe21c1a062cd91094e34c407d8d85019603343058c7101ee2f9c131800f0d1e06d2007c25304b6001612b82391ab900066c88d9307ce098c0008d8d000a31c40078d3101ee03ec5f38d850072029c6c783c1054e04e414a9084814f03dc5f3803901f636146c883e704c6036c036840b210a1af411186050e0e094c12b823880db364406683bd079626146c5400f811e01a46c882630916003c6c883e704c600f45f380f91b0a09fc6c182b30d7e1af4355860500da45bc6c7406d9b22036c02e80e11aba09ac12980a680bb0ef41e58af5065e362a01ec1931b220f9c01e86d7090500f603981b704c6364435585fb0d8605141ff814d197e041c28f8e531b15003e6cb800f1b0a03ec698806904c6364401e872b0d7e1aec02e86d30a8e01b202ec2630d561f4201ecd31011e3644131848a801f023c0348d9107ce098c06d8b5905260a14077848b0d7e1af435d8d310bf6181434f800f0b8e03dc01e819d1b12347c5f382a719d600e46c7810d04360f2c6c581e30f9500160008d8d1b2600146c98d8f065603cc698819301ea36140348d9107ce098c06d805d1b061ce4280405d9b1e03d40788d9100ba3b0c01ecbe7044600f46ae405d865636441f382631935001607a8d851b220f9c13180db000a17dc3008e730d8a017420580ef064a0ef457a8d96800b36441f3826301b60014208405d84c636441f38378800b03cc69880691b220f9c13186bf0d761aac02e8ead0009017607a8d8516b20a146cb909301ea361413f8d8301e22f9c0848d90800336446c983e7000201746c78333018a31c407880f517ce3614142827f0566365c6c186bf15ea17ec084c0ad07aa09ac6c5822302cd03166c98d9107ce031430686c5056503166c9800100ba) (ReplayFast.packedGroup 6 0xec0748050807b00346988011034600042518e0d1b22003c6c78d8d07d62f9c276800d1a62003c6c78007197e001401d80e900fe01e46c586010d8a102c1de83c10ce631c2008c011001e363c6c6803d0c421ad436840638802172c2a9403f85ea094201ecceb000e32fc002812e802336441de800f1b1e003469883c1077e31c43398d8a801b00040068c71007e362c00883bd1f1d00460318ceb002210bc01e800d18e2363403484ed02be427a034c00f1b1e0cac35587031b2100460088d91094e03b40078d8f0d7e381a031c007197e00446c884a701da003c6c783ed081e04dc35f403f807a003463880111b22129c0078d8f000a01fc380403d80223644253800f1b1e001401e8d8d007e362c03f83a917cd00fe01e8d8d001a31c40088d91094e000401f8f8e807b0e340068c710022364425380ed001e363c000832b00c6362c38186ab0079018e0078d8f065600446c884a701da0fb41df840b0d7e1aac381403d8d7e01b47c740119b2610ac01e8011001a13b47c68c708023364c2158d8d001e363c0038011197d00f62158d8d001e363c0038cbf071a0046216916f014e33aa007c00f001a31c2007c0a11b2200f469880111b26129c1f380ed077a003c32f401182ce00f469880a11b220ef40088d8b01c2347c048818d00d2032c031809d000203640d98d89051a0a0c6c282690b82092a034c38f07ca01a475040e18196018c04e8001035a0362065c0a11b2200446c5838f07ca00f469880ed077a364c253817a80c7364401e8d3101da00141fc8d9300c6064c25381c2814f385c09540a19b2200446c580051abe2f9c8dd800f0bed018e007863a807b36440088d8b000a003c2fb91bb17ce05c401e400f8022362c7398e850a3e003c6c6403d801a00f2008c00d002231c2028cee100f1003e21580a11b2500366c880e3000e32fc020806300a236340078d8b1c023ccc0068d3102be363c67583c102563e1c051400f87ca003a028c0e3000e32fc0208005075210ac2178d9319d6028408086210c0a186c79a80a30232362c1de841500a23cba007c3cb071e003a031cd91000e32fc020800517ce3d446c58063018a0f040068d8e80c736440028be71ea2362c07184ed00c610ac6c78d931ff6181c31180a1800e32fc002842f01410046000894c801b02740028001014e0e341d283ab1b1a2f9c6c88d950d860f942fb8e7306f20dfc00884eb01c20fec675842d1b2600347838d30814f0cbc0038cbf000a029c031842b085e364c675819d1a0a188470a86050bfa1b0c5f380511c023ccc698843b1a4a2fb2053cd9101962f9c053843b1e65032e07180cb1b1a0f940038cbf0082001483f80791cfa17dc739837900220384675842d1b2603bc68f819921350036253800c81df363406580e3000a001c65f804100f20f942fb8e7306f200440708ceb0352027400080ef07f60362077cd8d07ca00140038cbf0082038c03c85f71ce60dfc2758d9481c3001483f8e151cf62e8c68f845f1b25029e7e88c7101960cbc6c683e500020144042836d077a001c65f80051c02057c6988ceb17da063c053860281970cbc0038cbf071a13b4028866d1c023ccc21d836d18e234c40af83bd17da315c67540638856364c07083f7019636440038cbf000a00041f3842f19d6101420380ef00c5032e1c683f700020ef41ea8c7101de33ac3b080ca81df001c65f80050002067468286210cfe18145f68d3081c310ac19783f7204502868b88cea81170ea40b8808a80ff46ec7688562807f00141c683a717ce3654074806d0d7e17ec03f803f1f49001e0038441014101b61de83d500da102a006c0dd000a1b0c00685fd0fca364a065c42f09d9031636180dd1e9d029e7398e85158e0de2006c0ed000a1b0c2fc85fd0c0a19047fd866f0271001e0068445000d00fe73387be800f001c090400d801a001c883400d801a362c003845b1bfe05ac6988be7007e001c22d816b17ce003411d403f807e039400280790c021b146c880c50e56364a006c00d000e2b52031cf8f18e100360838ceb000e0dc40068d8d00c6116c6ff816b1a621e945f34063800a00045ac844722a63f8c5f384df1b2a1efc1cc883e801b016c0038b591d760cb41b683bd001a347c56a802f01fe042c0838ceb207e0654196800519320e2c78f8d8f07c239ec31086330d6a06041da82df04a241aa006c00700b64342003c4371b22001c21c843b0019001e21d8d91084e362c0038415000a0004432915317ce00fc8dd85f70bf23a14351872906920d346c68011099a06ac215886f085e364c2408e9719d5001e000838f073a36340038be6801b109c6c58113000a0f1c1e583c918e2427c5f3839d10aa0bbc43640059b220514000800d1a62018c0e48005028a3c640068d31034633ac0a28be7029232fc050c4350241018e0068ed31a610016050806319d600146c58be7029232fc2138412814300146c58145000206ba031c00d1a62068c0a28001039101760838e52801f038c3f880a2800b05140008005071a0e740458be6800b31c40068d31028a001400780cf1de9003e0068d3100ba0f2c071840d0d7a181479a4005801e2f9c6c28c7100c60f2c303870701c2094c00240639b0a086c5f3400f98e2018c0278d5d1b2a134400780a107523632007c145001d02861e58045064e)) (q (ReplayFast.packedGroup 6 0x3192079c5ad0fd21a0c8e140f1822e1212077c8cb0016308a073c7432229038623786e281af127413b80d881ab07ec15d813d07e61a02068c587038e18b42d6829303e21a34894827480ef14e403b40cf912a045c44540cb8f2a0eea063c03d09f9019e033851080831634353403b80760102062c10b1b7102fe2bb870a8163015447d40ad817217b2030c061007a42ea054c52f1c51029e18a82a91389028602d84e681371ea40a48cd9073a3342006ccdd19123564687800d18bd025e1c1849080db12347d0848d0bb227dc21e80a8808f0b743a440418082011c5c7405580da177c02a408ba212138a041c227170d01f66378c75044a2e4a03dc543126d01de11f825e80db177c2af84b300da38cc137874680db177c036855f01f641ec22b8bfd00ed01e649b8543127501b622082dd00d901de3f381c90592154a036cfdb08ba138c5fe84fe80ab11cc22c404f83e2027a01ec03d009e16cc02a801d05520f4c2e2847707b21cec02a8057055200f402785b30b5e34cc02ec45f1b7901561548477009e175c81a803d0b661cec2d780551f22061c2f490970aa6017405883dc80bb2d246de40558772117c1578d32809f11dc8db8477009e01542af8e6707b9015623b804f007a08243a383b708be08243d9826b06021474028c41721d1013e027805108ee013c6ea909717fa43a2028c18701320d3a027c051009e005c22f805500ba0aa48cd80c30aad017601e8c2b00b901a62a4898f13ae07dc50e405d88ee0144027801708be01541db803d00d20b7c1de806d0552401c18a817d01b60f7c2af8557094a43a414980f91ed207bc28184b70106128c03b826100fa055c02e407789460b1414e824500f20a4403d803700ee2e5c653861f1919020e19d830701060b1412284af092a113c1bb80b90fd237e447540839c8e34a43df879480fb34a468c8c6b17aa32e40c6814d039501ee68d8d15176a0e84116889080ef040c0bf8e7d0c12028c6338c61170a08b403b4079997634b468e8c6f22da18c45f6406d807a013c036801700d201e407a852080f301440278477002e117c02a8f290b7501b6027849b002d01a623b87de8013084c00440558b6e15e417f4051809e171401e804f049607b40f5801700a2155c2e582fb0b6e15f2028c03d009e0ee400b824b03da32041db855f21d239840f681eb003a11dc24d875101ea402425883de809f36f401e84771dba12a201ec03d08ee40d46de8185015a3dec06c403d8e760c0c23b845f076e013c01e80510b7500f61818579004a287c17f8751015a00f2028c3b70e760274028849b0c99014602783b90e76117c04e84770606014471280350f96448a028c30304fa178405782470069013e39d83b9076e117c04e847706063f4c1588a1f05fe1d4432680ad04fa0f7c028804f0282112c07e816902ba191a027c5df039a013c1b2405188ee1d1c766404f8562006c2d781cd02361eac26f8445045d00f6181827904fa0f7c12387ca8073035c06680d10a4100ae1cb850f1b9a0e6460c402189be10a200fc1e509e10066102841a80271494007c30b157d0026426885903ee210a003c98914922acc4e88a35037a284a000c03d0022001c221858b071a0c24000800f00260024005801f004200ac4a9801918ee2e2c72d81e31cee00d42fb803700b201f421b8003022e2602015c009007a00042219069001624cc277800f000e08b4605826501cd008601e83090022003c004801f040609aa00cc03d000e00240058001099a0e3400c8bf91cb6194437a85228033002400584cd071a17aa004c013007a0004003838d182600640048c7d00563692009c03d0022003c184858b00aa1f0406a8e4f0f55002600c8007182600f48348011001e0004266838d03be3b0c2328c7d1b7e00e4357800919c217dc2fc8db31b8e39dc3518281042a004c1a583bd0759006600c813f007a001c3dc8c1320d2004400783090b160e3413282d1086e11747fc8e671a8a332463e9011029a03143dd81e308c9006601e800f04ca0b52007c03d0002001c1c680990136023404b809d004231f46098da51b8e348c06e828700561ee4007801919ee372c0ca810500f500ae79186ae801f0e34003803d20d2013c00087b9003210bc0074019813a00846e3809b1b4a025c63e80d1003200ac01e9069002207c42a985550e1a08346e482070782008c3a388050f861f5c23485270c59013e04e80211b8e025c63e87550782372201ec007071a00f4274838509aa013c04c809b012e02740108c7d182636946e38dc31a4603748ca83eb0d5a1aac70a8e1d19ee0b3c6dd81971191013e2c5803d098200440ee90770f2e41ca01ed0270023001c2718bfd00221bac2d887be8023139c1b08443049a01241af8981132a0d447f0898912ee11bc29b85a512a60bac2228846800f001c1d584e6800f05748348011000e034481c8552800f001c02787c107561382008c007009e00443e080d50ab603e41504011809e031c2228082801f45d43c8400d9bbe32241e28de4800f05743758308800b033c0d68111006900066c8800f017e00140088be71b2a0e840038cbf007603a403c85f71d0a003c0068d310002341473d819d1a3e364c1fe867e8023003c0068d310002022a007c0111b1a0034698800f1b1e001c65f80051b2200f47028be709da) (ReplayFast.packedGroup 6 0x3aa050c02f1cdd026e0178e88812b00bc7354015805e0052049c00508b5024641481cd0fa61c22047c02f07420e7407480a11b32377c04d8cd1033a0a3c059408d846a0d0c12040878a7a0cd203cc5d50b12038a037c209013d017618382112229013e08b81d680770b7409081cd02120172018c16105b900be3c9803b00de00bc005804f006100ee037802f001600ec0438fcc807700ec388807880771a1c01e803a80df1e4c017800b00de021e37d87130b3901be017876b00de021c3c685a50b02024404a8093011a023c40b88011f6a14dc38885310d0e12dc7e387dd055240240708808811f2ff43d0802f001602540498e751b5e348475b82fc811b00bc03780870f1a023440b808f0e223ed2047c76b0122024c3438fc7007a1f72046c08d0599021e04a809321be1e8a037c06f010b015402f406f928e1e3403c87110df21a1c04a8093102601bc25f8315043e14ca03cc7f9005d01be3e38f410fb901161e680c68077232c7a087e28063308c7ea8fcc805f00c43cd808f01261d6401d877b0ebe01143a981f704ba19a4718802f057501163b580310eb20a5c3a9403b88721e6a018c75f006201143cd87a30eca175418191ab0ed601143d1806d0f061e6c2ea877b056e1cf4223879a80631e6c3af803b00621dec017c117005d00c6022876b0f461d7c01d81131e821a24718868700da1e0c3cd85d508a21cf410e80310e961e2485b875280c311cc2ee4045808a024404a80930eca1e4c030868b0dee3f3486f87890f1a2ff40f88e390ebd018604880930eca3f1c3b54045808a1e4c18180610f363f4c239878280c3018429b877280c31e6c04a809300c214c425b904880c300c43cd8095011e1bfc35c84430ee61dbc20383d0808b0c0c3cd84771fa500ee7de8f40806311b43b9402f888e1cf2014c02f0052002c176402f805e14f425e88bd01122312017c58f0b4614f400584bd00c100a6064800b0a7a20641298469017242ec2c6803d060a35e200dc58d08f635e2002c4750b1a00140f180212112082a002c43b086e00c438f842300461cd4017803b0b1a001413e805700521e62002c0230e6a163403785bb005e09a40f780210cb2015c07a909f007600c421a84390b1a40247f58799028201e400d8045000a10ac7768504808b00ec80484fb0089006e00d838880f313dc27c807880df00c4011802f007610e42c6828920123fac2dd90d7018e455c022873105ba3ccc14f835d105202141698143085a100c0374085859e11743d640458a0a10bc04240418282112c01f82d8805f00c421a8021087200ec011804503160d4c0179009099607a4020807985ba1efc07d404580621c7c010803b0b1a02d48044031808a0084029805b086a10e421283df0061011602280230e6a01e4043803b0b1a40240108e49099613ec01a843905ba00a40ad829f0366125c77640a997fe2fd429481da8143376c6f3839d1865021e022803b2012456c011858d084a167c2dd40798076402402280230b1a10942dd8079010b167c8ad40798076402426380330441011623a842d0b861df2010c43b004210e416e402188ea163401d841708aa05048048023008a10a4010873500d501162c6803b082e11540a09009098a43bc08e8059014100ee03c8045055a0aac154803a80f310ec02282a9104100ee01d843b023a0e4a022c04505560ab43d782a90af60c8a022c2ab0552008c285403b804602bc0c58059225d00c604f81cd02120b741248d44805f427c40a80848007011401d8002805310e421d82ad0b1a011c16e83090186156a00dc48f093e0ff420080cd08fa00c4156801b005204cc060843b088e389c1b880a9082e021c156802f0442298c183810509120a4c03c4105913e002c67288a080f306940828079126504160058ce518da23ca060d07b003600c4042814105ba0da40058106806310dc05d81410a9a00c424f8443087a0e9422283ab08fa0ab416e81cd05a6041c183800b021601760388cac8063050401480bb089615340d680d9006210dc78681410176112c2a6805d086e00c478681410176112c2a682ad07ae03d4151855b0abe17240c3846305b203041694031802200c400d80290b16153a023c141055a00bc02340bb820a02ec172410ba30a196c084c7d9106d041e6e48c1319ee35140968dc2820b00c424382ad0b1609141848417233502ee12282ad005e00a4018801b088a121c2c5841702c502a62c58355079d017e054849d0bae02ec0828985093245744fb805e820b139c81c8947020a02ec13b849d020e0424080864d0f664452084c5d70abe0c5481c80a909ce09dc24e864d22163e4c0c49036820f251c2c5907b020e138420c80630865041e2eb8fd9058a0b0432441058442409c3de40bb928e12742eb8083061a0e2c26184e0815340e406b8947093a175c04180bb070604042ab838b052603d430b821906aa02a46f58a63060e0c5403190f5069e07c40828107021231b445b88cd126e12ac46f410991a222f445384ab11dd041e44f888f0f0a222a082c00b126604d448040a9a07204044a3808301ae03d410c83630152116a080c5d70abd020e221844505ba000203ec07d01062e141168c66810708cc04140fd8d26141a07dc1cd0197032c44840f78dbe3eba071c71d1585037606e80e901c62e0a06ecbc901ba))) (q (q (ReplayFast.packedGroup 6 0x2b045658ac9158a2b64021866b031e101c3ed80a280af0094719911721f6241c004813f00ae162c10482930b12163402d8b2f094202f401f8ebf00d1016e222801f0b16082475e858d23822d445758b17073a1c145a5862102da0dac3028b03077a2fb202bc58b041230ac5a340098b1608242da858905ba1f841948b35017a00240a581bf163a19ac21690e0803f007c21f8056803f007c21c8056803f015c02f82db003e00ac47d82090642016a00fc05700be0b6c4148891017216243a6802b0bb623ec01185bb003e15c409085f10fa611dc5ca8cb506d61e041198cb10aca023202fcfd900ad016e41481cd024217c43e98ca680af240402b805b016216043a687f90e221d6c371405b917e240402f805b11f5017e02a805780c202e4002805f11f6018405c89010ff21c4433d88bf0fd622a43a5811300ae0aea030c90100c216043a687f90e221b8c47f85391151018602f88fb000623fc03080638876024a030c8bf120200fc3fc87110cf6240c4698e5503e22ff4471807b11f9017e48085810e9a1fe4389805f0eb617b202fc05f120100be2c787f90e1e37bc388867b001639548658e35001e00bc0fa847e80bf22fc02dd1cf1121015e0fb8890807f01b402b80b900b6169401f80271195016e03680570ff21c4433d80b90b021b8c29a853b121a232c44e90b7007a237202bc0850ff21c444a3806d0172160448a892b123e231c2d291650dc6422c1d88a8280a31fe438880b900831604371803f8b52169434888ca8073033c40f40378ba210042e7403591ba14e4452402d919614e4451402b8056021487285db21f60ce4028402b8006176c2af829f221e00ac2738023051219943a3402b888600b42ed80010abe09bc83d84c1006a114c01540358bb600b426184c10b2200042d0911d058a10ca016c0230bb6162c21c86c909c2176c045858b08863cbc2d08001216210ca015c02b0982130c2ed84430b2243d2015c4c32276080c01a850b09cd006602a859500be004402a80030b02001400b4011866e000c00288cd11be000c1ba80550172004402f893a802f02e451c87f900921c440f8867b0dc60e1c72a88dd0a6e2352008c8f1001b0c2c01180d08003126c0008417010a000c000913b044210b418d82d88003008c042857b011613840008099005a02740028f9101060db2000c57b09c6022c2708003000209940028355057e3cbc73a90af01c2043c24b80810c990006000857b01161384271800300aa0ab404b806b024a04fc73a800d22820b5a006c15d02ee04cc3c583b28003003416e800100aa024a006c57b0116176c2d0879f057e45ec01c400385520c0c04280030caa1e8450f84ad080241ec001913b0f420884115808500060044006913b0f420882008c055042e069c02a84970c9a073c2ad87a1180100360068175226500362238003010a44ec006842b085a111421d90af002205b411b82a914c60c1c03180170912069414980190056025c024806080570aa401f8a628033002c0608598802f162c15482370afa130c28d820280230c0c3df87b902ee081406290d11b350036001842b215e0214223800308fa0c0c06983070209000e89d80550b16094c00b8237055215f426184c10442004410284df0406058c07f90f5028200640a28447088a05cc0b680c921a6164484e838b0082399c1f0816500062244006800b113d00360548461011e1ea2001c0030056003433c854b00ae11841458559006e03b405040579b5636c46d7807f17fd00ae00580c114d9000e0158057000634ec697822d1781000e02d800319e2129c67740038006063c09886210c0a01947c481230ad5019663d8ecb1711016e076829b18f1015e001803700ae016c07680df01ca2e4202dc18f0262188c032809b0a120a1c0068ecb17ed015e5c0823101be243c052800b0c0633b4686855900cd00de5e580dd006e015c66f8ce7045a2e9a01bc287051634da015c11500560a2c01b8ce31a96037402bc19d012900de01b8ccf18fe3e2467f403781da129c04d8d008057369c69c84a71b510066023859f08861642008d13b0606162c15482370afa130411084c300aa001405c808504a60044273833b01c60a4c14f80b5019a00dc02b836700b6012400c80e91f863ea4219905103a204a47ec82c500560244384807d03420644462863d022e2eac2c286cf0c5e05441168233196d024605a8055019500ae008805501d600ac04840eb903e1e540678cae81d300442c885db222a0c1c03040cd846e162c154857d002e03343e040e389ce1304261827d21a6015c87a87c081c30a7c600827104f103360c38466819305d41e1407b8a86003a01fc30706060d9401f82750526018463690f311dd0186499893b0b2601ec49d87ff11e100e62ed80390b2d006600c87330552021402a80b900c20c1c17c823d12322414461891d122e150c29b840880c3246448e901b122d00663d080c9047a00641ab8aad1232015405c89050a6e1b8c2b080cc8033032411e87a106060064024881b096e021448d8061017224645568255019b1be4371852d0b0e28242a18a0e8033061c15482370031032615482371c32061c00c830304f61f5402b84e6810f07f404340c3944215d41f840c18016144c49940b59bfa1dc4273406f807a01ba059c95d12b200a449e402f805e) (ReplayFast.packedGroup 6 0x11d482780d7001e040414f830500b5003e2eb85cc800f12642eb8009093a157c81c80fd003a02141bb829300da02e44a38fa30632241c00382c3057a003c00c844300f1001e10485a1000e01ec39240198bae157c004849d20723e8c18c8907003a0214149806d00360b148ae400f801202141048fa3060e01b4035800f000e068400c401b841216843df80b3002601ec00d813b004900762eb855f20720a7c24e880302aa1932004c009011e175c2ab85510abe0c5c3264009928e021400485b91e520244034820d0bae0c5401b89f70362036407a8033018e0f7400e80f9055202dc16c843104b2361c1b9844d0061024618a82a9128e0884073408f810a0c0c82d408d880e007a00ccdf90031022e02a800b801624b201dc00b0075004600580108113002c41b408380160422003c00b000d0206005893280f7002c250407180164302037c00b0fe501ae005837480cb002c20e4063801617ba030c00b0a55017e005807080bb002c55740518016288a024c00b0f390116005889e8087002c48740418016249201fc00b116d00e60058a0c806b002c4e4402d801623c2014c00b11bd009e005893a804b002c4a240218016233200dc00b12a500660058962802f002c4c040158016246a009c00b126d003e00580850839002e01280390016233c45d801300421fe438d869d001600b400088cb0e221a1c45e800f1d62150429282930aba25fc7e3400b804a004c0138021007200542ca8019005200940098027004200e400b8015003200042d5800b0ece235c04b8db5055a209420b83808017004c0128015004e008401c801700321fe4388867b1caa07c45fe8e9b0002002c1c081ba80170094009802100721fe4388867b1caa07c400a801909c615ec5fe81f304a61c5c378800b0b2a006c47788ed21e60174279401b8ff21c4433d8e9b0c52060c0078e3522da18dc26940198ff21c4433d8035217e395445a81f117fa229c45c807b1165005e3fc87110cf6160400c8645134e006c00b40398042004c001803d0c9614e429f890c804300940138013001600e4010804903e241147c98051007e42ec035811e807f1fe40208710804300943fc87110b020084371803d147100860138021017100e63fc87110b2a16040018a390dc602e4014c43700c5009e02a80128043004c01084750b2a10ec1fa8fbf0bce010c3be82dd017d004e0098027004a24bc0058029002616f404f803d11b6231c6158fba8053002c0128013005206e40128027005200e400984cf00ce00f41824039801602e400981b88053009c00988b10a7224aa013c025004e004c4974027804e004c4954027804e00e400988db0bbe004c01488ea8073009c017c30300cd009e009891f0016004c0138a83005e00f446d402f95063a8c3878def0e221a1c00988eb001e0c2c865852505ce11f40bc40278026009c46d8013062223aa013c00b00263e7c01e8806804b00fc002803f08ea02140378080802b009404288a1004a00540018026802b009c01e80150946136444488930a7e2af2013c0131132222c01387f90e2219ec446801b9caa07c400d40279116005425180b9111a009c2c782e1157a325c0f880390092227429c888917fa00041c04027807e228200ac015004b004c44c401b804a012200ac055112d004e022801b00161fe438886e7002a07c461180131502002c0b787f90e22004c2c0853b139a023a00dc01500161fe438886e703e2023461180131219005604f8013807a004c0028015004e1fe438886e7005e007c81288d6802b009c3fc871100be16ac00d800b029e1b9c665833b005e007c81281f503fe0cf4343867b077a3a6c089871f007e239c3bb80151d36040c896891c802b02e425184710029017e02f802780361fe4388867b11ba009c72a405f8ff21adc3884045800a004a017c445086e006c3fc87110dce002c009804508f201840328ccb067600bc02f40658cf63aa43a78e9b03f6256a022c4370b2a00fc05c801b00160b742a281cd0242133429a86151d5232b2014c7f90e361a747588e9f001d006e0228029003600fa014c065118a1fe438886e701de232c29a84cd007a00a2032c067008b008c009402f83a609cc7ed4029917a022404140138116128c01488a3011601143fc87110126169c107809501220c1423d8065094600a400588a70eae22e471a802f00260c42049c0910116128c01488a4808b022c25180290122229404584a3005200fc45c808b094600a404887f90e22160401f833f01721b8c29a88a30ff21c4433d808b094600a41528e550daa0114453408b8116024c048830500bd024e3fc87110cf61b9c005809f03e205bc04a853b09ae13742b98347056a024c2b38fdd133d0256005809f03e205bc3fc87110cf61b9c04884cd012a135c2b982b5133a3f742de8566812b14f48bf84c881270d0c224801e81231334037408f8ace1b8a046c53b04d9022e01488ae810726844674081860a019203fc341003d01f600e80af225d002600480a680d300248cd40678012067a032c0091af10186004812680bf00240ea405b8012099a02bc0091f55012e1a2801e808b1c6c34e87110d0e4364758804b2051010e00180451c550096005911b0e95002615185e30b16009487d8ebd041238cc1509117120e036c0048145027e1104222801f00ae)) (q (ReplayFast.packedGroup 5 0x74002800d0b0e239c475801f111e07ec003800b009600c422788ef097614d42df8fc511a21b9437484770d2a015c16380ac803f002c00a801f11d20234472401f91d6001447388ef002e209c00f888e801b00344454009837e108484186c700110036006800b002a00b200cc01d0032157a016c005017200c4465830f0096230a00fc031009600cc66586b3003d004601880108057030c2b6856f209500a6002882c804f01fc54640198eea0062010c019002a15c200cc01d003100067e98000803b176c00040198b42000200bc4470001005621f8000802700ac000401180960352006c0010056231a005c4430001002601b80f68007045c0278072800300140168001004200fc0038027002e00d2000c007002a018c0108019000200a400680268003000c000853f007d0006000804280070044000c001001614d4009400180aa00ec009803922760e0c0118021000e000c00e800100821ccc33d800903e21cd45fe834f09ce08843cf90f51e3a393488a40418072000c0148039000e000c1c18023003a009c016830b00921e7c20b901b010100e600b8021000e009c016803f006b00a40e08044802b000c02e802f000a010400c800b002614d40108015057202242228045003700c41ed40178042006c01a8019000e017400b80130a7200fa00bc587000a1c9c51085650d9a15d40f8801706b2107a01ac01900f600d40328564806b001c02e401b80420064002803f00be011400380270b46006c0058087088a00c200dc2a9004200fc0168045000e009c00d8307222a0ba420b82208037168c2c3801920c614e40094005806a00ac01a8039086a10ec0448005009a014c0e6808300a2011c00d82dd00e200cc5e14051806a00e4002805906bd011e04181cd008d00160028034808f0b746a04039806a00e4002c74b086a10ec21b80050032020c0038047007e010c02080270a7e145c8924047808602340204039806a001489080bb007213047c984e48073448421d8046806b11d421c8021000a447c01f80070032002c29e81fd09b601742f64017807200d40fb8016807b160c079403b888a00ea00fc3a3003d00de1d0801e806701d400f40318a32007a012c39f003d0076102807c803711ec8954011802201ba00cc01b086a006200dc0450032022c009801b03f200fc00c802300cd006e00d80610032019c01e8029004600fc03b802c8037006403680268033006c02880b900261d2c08980190b5600f42e98029015602041d78fb70df638c474d80208037014401e800b017200a40228021086e007c28c85bf002500660038026801f0d0c00f40099caa00a2003c009000e) (ReplayFast.packedGroup 3 0x2c0098017000a000c000836b000a001c4828029112a003c018803300323082003c0050242003400380150022207a003c0050096003408b8cd1006214541f780f080070014000836b001a2454267801721160484484883100fe009c010848519620a9429f861111b600bc4584001802e00140008015123e02e4010801d001a24548458831024218440018cb5004a0022000c015000a001c00680b900022464556853500362252000c00d00222274002804b017200342d28535007a00ac0fe84770002005c01181588023001405c803100220c4c00b8ea6803b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28550 : (runProg 6 (evenMask 217) (s28550,get4 s28550 0) p28550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h87 h90 h91 h96 h104 h107 h108 h109 h116 h117 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28550 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R (R Z5369 u90 90) u117 117),Z887,Z887⟩,⟨(R u71 Z2023 71),(R Z6829 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3359⟩,⟨⟨Z180,Z4893,Z180,Z180⟩,⟨(R u7 Z1135 7),(R Z5713 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2411,(R Z7017 u104 104),Z2411,Z2411⟩,Z3569⟩,⟨⟨(R u1 Z389 1),(R (R Z5000 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u125 125),Z6110,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7269,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3809⟩,⟨⟨(R Z625 u45 45),(R Z5155 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1791 u43 43),Z6714,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7566 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4094 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4734 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5413 u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2162 u44 44),(R Z6861 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3424⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4920 u14 14) u78 78) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5774,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u107 Z2446 107),Z7061,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3632⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5037 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6202,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2691 u56 56),(R Z7341 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3873⟩,⟨⟨(R u71 Z733 71),(R Z5201 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1837,Z6741,Z1837,Z1837⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7630 u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩,(R (R Z4118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4757 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5611 u96 96),Z1038,Z1038⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6889,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3472⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1370 91),Z5954,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2535 121),Z7098,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5061 u84 84),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1723,(R Z6343 u116 116),Z1723,Z1723⟩,⟨Z2825,(R (R Z7448 u28 28) u104 104),Z2825,Z2825⟩,(R Z3978 u84 84)⟩,⟨⟨Z778,(R Z5264 u117 117),Z778,Z778⟩,⟨Z1928,Z6781,Z1928,Z1928⟩,⟨(R Z3232 u64 64),(R (R Z7749 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4822 u117 117),Z88,Z88⟩,⟨(R Z1101 u30 30),Z5666,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6932,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3524⟩,⟨⟨(R u7 Z337 7),(R (R Z4978 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z6030,Z1461,Z1461⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7192 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3762⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1754,(R Z6534 u28 28),Z1754,Z1754⟩,⟨(R u57 Z2935 57),Z7498,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5334 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6805,Z1977,Z1977⟩,⟨Z3317,(R (R Z7825 u104 104) u116 116),Z3317,Z3317⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4567,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5377 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2048,(R Z6840 u28 28),Z2048,Z2048⟩,Z3376⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4904 u14 14) u78 78) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5734 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2427 u43 43) u45 45),(R Z7036 u116 116),(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,Z3593⟩,⟨⟨(R u65 Z418 65),(R (R Z5006 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1556,Z6122,Z1556,Z1556⟩,⟨Z2668,(R Z7278 u104 104),Z2668,Z2668⟩,Z3825⟩,⟨⟨(R Z646 u78 78),(R Z5176 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u107 Z1808 107),Z6719,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4739 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5526,Z976,Z976⟩,⟨(R Z2187 u105 105),(R Z6867 u116 116),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3430⟩,⟨⟨Z285,(R (R Z4925 u14 14) u78 78),Z285,Z285⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5781,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7069,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3644⟩,⟨⟨Z493,(R (R Z5042 u14 14) u78 78),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z6226 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z7401 u28 28),Z2735,Z2735⟩,Z3877⟩,⟨⟨(R u71 Z742 71),(R Z5206 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 Z1853 108),Z6751,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z3181 62),Z7664,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4767 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u87 87),(R Z5636 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u108 Z2279 108),Z6893,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3500⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1378 91),Z5970,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2548 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨Z548,(R (R (R Z5075 u84 84) u90 90) u96 96),Z548,Z548⟩,⟨Z1734,(R Z6363 u28 28),Z1734,Z1734⟩,⟨(R Z2848 u56 56),Z7461,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4026⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5275,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1936,(R Z6788 u104 104),Z1936,Z1936⟩,⟨Z3245,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3245,Z3245⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4844,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5687,Z1105,Z1105⟩,⟨Z2348,Z6948,Z2348,Z2348⟩,Z3530⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4984 u14 14) u78 78) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),Z6042,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2613,Z7204,Z2613,Z2613⟩,Z3778⟩,⟨⟨Z586,(R Z5132 u84 84),Z586,Z586⟩,⟨Z1758,(R (R Z6550 u28 28) u104 104),Z1758,Z1758⟩,⟨(R u57 Z2941 57),(R Z7512 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4070 u14 14) u78 78) u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z5341 u90 90) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z6809,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,(R (R Z7848 u104 104) u116 116),Z3322,Z3322⟩,(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4676,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5397 u90 90),Z917,Z917⟩,⟨(R Z2055 u56 56),(R Z6845 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3384⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5742,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2433 107),Z7041,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3610⟩,⟨⟨(R Z436 u105 105),(R (R Z5011 u14 14) u78 78),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1579 u27 27),(R Z6162 u116 116),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2675,Z7294,Z2675,Z2675⟩,Z3859⟩,⟨⟨(R u7 Z713 7),(R Z5185 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,(R Z6726 u104 104),Z1821,Z1821⟩,⟨(R u57 Z3020 57),(R (R Z7592 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4106 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4745 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z5566,Z983,Z983⟩,⟨(R u107 Z2233 107),(R (R Z6876 u104 104) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3441⟩,⟨⟨(R Z294 u78 78),(R (R Z4931 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1280 121),Z5846,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2487 108),Z7074,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u65 Z1695 65),Z6298,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2744,(R Z7413 u28 28),Z2744,Z2744⟩,Z3881⟩,⟨⟨(R u71 Z749 71),Z5234,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1893 u45 45),(R Z6759 u104 104),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z3202 126),(R (R Z7680 u104 104) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4780 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5648 u96 96) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u108 Z2284 108),Z6898,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3506⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4966 u14 14) u78 78) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5990 u28 28),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2576,(R Z7150 u116 116),Z2576,Z2576⟩,Z3749⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5083 u84 84) u90 90),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1741,(R Z6382 u104 104),Z1741,Z1741⟩,⟨(R u120 Z2859 120),(R Z7469 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4046⟩,⟨⟨(R Z809 u96 96),Z5296,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1948,Z6794,Z1948,Z1948⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7789 u104 104) u116 116),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4853,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5696,Z1114,Z1114⟩,⟨(R (R Z2370 u14 14) u45 45),(R Z6961 u28 28),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3546⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,Z6066,Z1484,Z1484⟩,⟨Z2632,Z7235,Z2632,Z2632⟩,Z3789⟩,⟨⟨(R u108 Z590 108),(R Z5138 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1762,(R Z6610 u104 104),Z1762,Z1762⟩,⟨(R u57 Z2945 57),(R Z7520 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨Z864,(R Z5353 u90 90),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z6813 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333,(R Z4452 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R (R Z5404 u90 90) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2157 u44 44),(R Z6851 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5749 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 (R u107 Z2439 107) 109),Z7050,(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,Z3616⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5017 u14 14) u78 78) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1598 91),Z6182,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2682,(R Z7310 u28 28),Z2682,Z2682⟩,Z3863⟩,⟨⟨(R u7 Z720 7),(R (R Z5195 u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,Z6735,Z1828,Z1828⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7610 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4750 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z992 u28 28),(R Z5583 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6885,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3449⟩,⟨⟨(R u7 Z308 7),(R (R Z4936 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1312 u28 28),Z5855,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7085 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1706 u105 105),Z6318,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u62 Z2781 62),Z7426,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3947⟩,⟨⟨Z764,(R Z5254 u117 117),Z764,Z764⟩,⟨(R u109 Z1902 109),Z6772,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z3209 126),(R (R Z7725 u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4793 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5658,Z1082,Z1082⟩,⟨(R u108 Z2288 108),Z6909,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3517⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4972 u14 14) u78 78),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6010 u104 104),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2584,(R (R Z7165 u104 104) u116 116),Z2584,Z2584⟩,Z3754⟩,⟨⟨Z577,(R Z5109 u84 84),Z577,Z577⟩,⟨Z1749,(R Z6410 u28 28),Z1749,Z1749⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7488 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5308 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6799,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 Z3293 126),(R Z7811 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4384⟩⟩,⟨⟨⟨Z163,Z4858,Z163,Z163⟩,⟨(R Z1126 u118 118),(R Z5704 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u126 Z2388 126),(R Z6977 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563⟩,⟨⟨(R u71 Z366 71),(R (R Z4995 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1495 u125 125),(R Z6082 u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2652,(R Z7256 u28 28),Z2652,Z2652⟩,Z3803⟩,⟨⟨Z599,(R Z5150 u84 84),Z599,Z599⟩,⟨(R Z1787 u43 43),(R Z6654 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2953 121),(R Z7547 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z877,(R Z5363 u90 90),Z877,Z877⟩,⟨(R u71 Z2018 71),(R Z6819 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z5372 u90 90),Z897,Z897⟩,⟨(R Z2024 u104 104),Z6830,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3372⟩,⟨⟨(R Z188 u84 84),Z4897,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1137 7),Z5715,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2423 u43 43) u45 45),(R Z7020 u116 116),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3570⟩,⟨⟨(R u1 Z392 1),(R (R Z5001 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),Z6114,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7270 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3822⟩,⟨⟨(R u109 Z638 109),(R Z5156 u84 84),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1797,Z6716,Z1797,Z1797⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R (R Z5414 u90 90) u117 117),Z971,Z971⟩,⟨(R u108 Z2173 108),Z6863,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3425⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4921 u14 14) u78 78) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,(R Z5775 u117 117),Z1235,Z1235⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,Z3633⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5038 u14 14) u78 78) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6210,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2692 u56 56),(R (R Z7360 u28 28) u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3874⟩,⟨⟨(R u71 Z736 71),(R Z5202 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1844 u44 44),(R Z6743 u104 104),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7632 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4762 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5616 u96 96),Z1044,Z1044⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6890,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3475⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1372 91),Z5958,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2541 121),(R Z7105 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3694⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5066 u84 84),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1724,Z6350,Z1724,Z1724⟩,⟨Z2836,(R Z7450 u28 28),Z2836,Z2836⟩,Z3996⟩,⟨⟨(R Z780 u14 14),Z5266,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1929,(R Z6783 u28 28),Z1929,Z1929⟩,⟨(R Z3233 u64 64),(R (R Z7752 u28 28) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),Z5667,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z6936 u28 28),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3525⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4979 u14 14) u78 78) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1469 u30 30),Z6031,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7194,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3763⟩,⟨⟨Z583,(R (R Z5125 u84 84) u96 96),Z583,Z583⟩,⟨Z1755,(R Z6538 u28 28),Z1755,Z1755⟩,⟨(R u57 Z2938 57),(R Z7499 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4065 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5335 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z6806,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,(R Z7830 u116 116),Z3318,Z3318⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4574 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5378 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2052,(R Z6841 u28 28),Z2052,Z2052⟩,Z3378⟩,⟨⟨(R Z192 u84 84),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1145 7),Z5737,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z7037,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3594⟩,⟨⟨(R u65 Z421 65),(R (R Z5007 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,(R Z6130 u28 28),Z1557,Z1557⟩,⟨Z2669,(R (R Z7285 u104 104) u116 116),Z2669,Z2669⟩,Z3830⟩,⟨⟨Z705,(R Z5177 u84 84),Z705,Z705⟩,⟨Z1814,(R Z6721 u28 28),Z1814,Z1814⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4740 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z977,Z5536,Z977,Z977⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6868,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3433⟩,⟨⟨Z286,(R (R Z4926 u14 14) u78 78),Z286,Z286⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5784 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7070,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3645⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5043 u14 14) u78 78) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1672 1),Z6238,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2740,Z7408,Z2740,Z2740⟩,Z3878⟩,⟨⟨(R u71 Z745 71),(R Z5207 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1859 108),(R Z6754 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z3191 62),(R Z7665 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4768 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5638 u96 96),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u108 Z2281 108),Z6894,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3501⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1379 91),Z5974,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2556 u117 117),Z7145,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3712⟩,⟨⟨Z551,(R (R Z5076 u84 84) u90 90),Z551,Z551⟩,⟨Z1735,Z6370,Z1735,Z1735⟩,⟨(R Z2850 u56 56),Z7465,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4030⟩,⟨⟨(R Z806 u78 78),Z5276,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1937,Z6790,Z1937,Z1937⟩,⟨Z3257,(R (R Z7768 u28 28) u116 116),Z3257,Z3257⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4845 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,Z5688,Z1107,Z1107⟩,⟨(R u62 Z2360 62),(R Z6949 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3531⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4985 u14 14) u78 78) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1475,Z6046,Z1475,Z1475⟩,⟨Z2619,(R Z7217 u28 28),Z2619,Z2619⟩,Z3780⟩,⟨⟨(R u108 Z587 108),(R Z5133 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1759,(R Z6558 u28 28),Z1759,Z1759⟩,⟨(R u57 Z2942 57),Z7513,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4071 u14 14) u78 78) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5345 u90 90) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6810,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326,(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4679 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,(R Z5401 u90 90),Z924,Z924⟩,⟨(R Z2056 u56 56),(R (R Z6846 u28 28) u116 116),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5745,Z1182,Z1182⟩,⟨(R u107 Z2434 107),(R Z7043 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3611⟩,⟨⟨Z440,(R (R Z5014 u14 14) u78 78),Z440,Z440⟩,⟨(R u91 Z1591 91),Z6170,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2676,(R Z7297 u28 28),Z2676,Z2676⟩,Z3860⟩,⟨⟨(R u7 Z714 7),(R Z5186 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z6729 u116 116),Z1822,Z1822⟩,⟨(R u57 Z3029 57),(R Z7594 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4746 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,(R Z5568 u117 117),Z986,Z986⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),(R Z6881 u116 116),(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,Z3443⟩,⟨⟨(R Z295 u78 78),(R (R Z4932 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1296,(R Z5848 u117 117),Z1296,Z1296⟩,⟨(R u108 Z2493 108),Z7075,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3658⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5049 u14 14) u78 78),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u65 Z1698 65),Z6302,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2745,Z7420,Z2745,Z2745⟩,Z3882⟩,⟨⟨(R u71 Z751 71),(R Z5241 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R Z6762 u116 116),Z1894,Z1894⟩,⟨(R u126 Z3203 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5649 u96 96) u117 117),Z1076,Z1076⟩,⟨(R u108 Z2285 108),(R Z6899 u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3509⟩,⟨⟨(R u71 Z327 71),(R (R Z4967 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5994,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2579,(R Z7153 u104 104),Z2579,Z2579⟩,Z3750⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5086 u84 84) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1743,Z6390,Z1743,Z1743⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z7472 u116 116),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5299 u117 117),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1949,Z6795,Z1949,Z1949⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7798 u104 104),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩,Z4376⟩⟩,⟨⟨⟨Z141,Z4854,Z141,Z141⟩,⟨Z1116,Z5700,Z1116,Z1116⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6966 u104 104),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3547⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1485,Z6070,Z1485,Z1485⟩,⟨Z2635,(R Z7248 u28 28),Z2635,Z2635⟩,Z3799⟩,⟨⟨(R u108 Z591 108),(R Z5142 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1763,(R Z6622 u116 116),Z1763,Z1763⟩,⟨(R u57 Z2946 57),(R (R Z7526 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z866,(R Z5356 u90 90),Z866,Z866⟩,⟨(R u7 Z1996 7),Z6815,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337,(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R Z5406 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2159 u44 44),(R Z6854 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u56 56),Z5752,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z7051 u116 116),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3617⟩,⟨⟨Z470,(R (R Z5019 u14 14) u78 78),Z470,Z470⟩,⟨(R (R Z1603 u87 87) u96 96),Z6186,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2686,(R Z7315 u104 104),Z2686,Z2686⟩,Z3864⟩,⟨⟨(R u7 Z722 7),(R Z5196 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R Z6738 u28 28),Z1830,Z1830⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7613 u104 104),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4751 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u28 28),Z5586,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6886,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3469⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5858 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),(R Z7093 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u91 Z525 91),(R (R Z5056 u14 14) u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1712,(R Z6330 u104 104),Z1712,Z1712⟩,⟨(R u62 Z2789 62),(R Z7432 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨Z768,Z5258,Z768,Z768⟩,⟨(R Z1920 u117 117),(R Z6777 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4798 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5659 u117 117),Z1088,Z1088⟩,⟨(R u108 Z2294 108),Z6911,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3519⟩,⟨⟨Z334,(R (R Z4973 u14 14) u78 78),Z334,Z334⟩,⟨(R u91 Z1430 91),Z6018,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2585,(R Z7170 u116 116),Z2585,Z2585⟩,Z3756⟩,⟨⟨(R u108 Z579 108),(R (R Z5111 u84 84) u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1750,(R Z6454 u28 28),Z1750,Z1750⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z7490,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5309 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6801 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7815 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4396⟩⟩,⟨⟨⟨Z164,Z4867,Z164,Z164⟩,⟨(R Z1127 u118 118),Z5707,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u126 Z2391 126),(R Z6980 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨(R u71 Z368 71),(R (R Z4996 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1496 u125 125),Z6090,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2655,Z7265,Z2655,Z2655⟩,Z3805⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5151 u84 84),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1788,(R (R Z6682 u104 104) u116 116),Z1788,Z1788⟩,⟨(R u121 Z2962 121),(R Z7550 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z879,(R Z5366 u90 90),Z879,Z879⟩,⟨(R u71 Z2019 71),Z6820,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353,(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4540 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z5375 u90 90),Z909,Z909⟩,⟨Z2035,(R Z6837 u116 116),Z2035,Z2035⟩,Z3373⟩,⟨⟨Z189,(R Z4899 u117 117),Z189,Z189⟩,⟨(R u7 Z1139 7),Z5716,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2425 u45 45),(R (R Z7029 u104 104) u116 116),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3589⟩,⟨⟨(R u1 Z398 1),(R (R Z5002 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6115,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7273 u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3823⟩,⟨⟨(R u109 Z641 109),(R Z5172 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u107 Z1799 107),Z6717,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4737 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R (R Z5517 u96 96) u117 117),Z973,Z973⟩,⟨(R u108 Z2175 108),(R Z6864 u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3427⟩,⟨⟨Z270,(R (R Z4923 u14 14) u78 78),Z270,Z270⟩,⟨(R u57 Z1242 57),Z5778,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2458,(R Z7063 u104 104),Z2458,Z2458⟩,Z3641⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5040 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1659,(R Z6214 u104 104),Z1659,Z1659⟩,⟨Z2723,(R Z7378 u104 104),Z2723,Z2723⟩,Z3875⟩,⟨⟨(R u71 Z739 71),(R Z5203 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1846 108),(R Z6746 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7650 u28 28) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4763 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5632 u96 96),Z1046,Z1046⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6891 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3489⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1373 91),Z5962,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2542 121),(R Z7128 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨Z546,(R Z5071 u84 84),Z546,Z546⟩,⟨Z1726,Z6354,Z1726,Z1726⟩,⟨Z2839,(R (R Z7451 u28 28) u116 116),Z2839,Z2839⟩,Z4002⟩,⟨⟨(R Z782 u14 14),Z5267,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1931,Z6784,Z1931,Z1931⟩,⟨(R Z3234 u64 64),(R Z7753 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4842,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5668 u117 117),Z1103,Z1103⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6941 u104 104),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3527⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4980 u14 14) u78 78) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1470 u30 30),Z6034,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2611 u118 118),Z7195,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3775⟩,⟨⟨Z584,(R Z5127 u84 84),Z584,Z584⟩,⟨Z1756,(R Z6542 u28 28),Z1756,Z1756⟩,⟨(R u57 Z2939 57),Z7500,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5336 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z6807,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,(R Z7842 u116 116),Z3319,Z3319⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4654,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R Z5380 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2053 u56 56),(R Z6842 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3380⟩,⟨⟨Z194,(R (R (R Z4907 u14 14) u78 78) u84 84),Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5739 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u109 Z2430 109),Z7039,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3596⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,Z6139,Z1563,Z1563⟩,⟨Z2670,(R Z7290 u116 116),Z2670,Z2670⟩,Z3854⟩,⟨⟨(R u7 Z707 7),(R Z5181 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z6722,Z1818,Z1818⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4741 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R Z5538 u117 117),Z980,Z980⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6869 u104 104),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3437⟩,⟨⟨Z289,(R (R Z4927 u14 14) u78 78),Z289,Z289⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5785 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7072 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3647⟩,⟨⟨(R Z515 u43 43),(R (R Z5045 u14 14) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1689 65),(R Z6254 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2741,(R Z7409 u116 116),Z2741,Z2741⟩,Z3879⟩,⟨⟨(R u71 Z746 71),Z5224,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6755,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7668 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5642 u96 96),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u108 Z2282 108),Z6895,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3503⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1381 91),Z5978,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2560,Z7146,Z2560,Z2560⟩,Z3713⟩,⟨⟨Z557,(R (R Z5081 u84 84) u90 90),Z557,Z557⟩,⟨Z1738,Z6374,Z1738,Z1738⟩,⟨(R u120 Z2856 120),(R Z7466 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4034 u117 117)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5292,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1945,(R Z6791 u116 116),Z1945,Z1945⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7777 u104 104),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4847,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5691,Z1108,Z1108⟩,⟨(R u62 Z2362 62),(R Z6954 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3534⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4986 u14 14) u78 78) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1476,Z6050,Z1476,Z1476⟩,⟨Z2620,(R Z7225 u116 116),Z2620,Z2620⟩,Z3782⟩,⟨⟨(R u108 Z588 108),(R Z5136 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1760,(R (R Z6562 u28 28) u116 116),Z1760,Z1760⟩,⟨(R u57 Z2943 57),Z7515,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),(R (R Z5346 u90 90) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3327,(R Z4448 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u27 27),(R Z5402 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2136,(R Z6847 u28 28),Z2136,Z2136⟩,Z3386⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1183,Z5746,Z1183,Z1183⟩,⟨Z2437,Z7044,Z2437,Z2437⟩,Z3613⟩,⟨⟨Z450,(R (R Z5015 u14 14) u78 78),Z450,Z450⟩,⟨(R u91 Z1592 91),Z6174,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2680,Z7307,Z2680,Z2680⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R (R Z5188 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,Z6733,Z1824,Z1824⟩,⟨Z3071,(R (R Z7595 u28 28) u116 116),Z3071,Z3071⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5570,Z989,Z989⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6883 u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3445⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5849 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2504 u104 104),(R Z7080 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3663⟩,⟨⟨Z520,(R (R Z5050 u14 14) u78 78),Z520,Z520⟩,⟨(R u65 Z1701 65),(R Z6310 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2777 62),(R Z7421 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3883⟩,⟨⟨Z754,Z5247,Z754,Z754⟩,⟨(R Z1895 u45 45),Z6765,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z3205 126),(R Z7713 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4787 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5653,Z1077,Z1077⟩,⟨(R u108 Z2286 108),Z6900,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3512⟩,⟨⟨(R u71 Z329 71),(R (R Z4968 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5998,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2581,(R Z7156 u116 116),Z2581,Z2581⟩,Z3752⟩,⟨⟨Z575,(R (R Z5087 u84 84) u90 90),Z575,Z575⟩,⟨Z1744,(R Z6394 u116 116),Z1744,Z1744⟩,⟨(R u120 Z2913 120),(R (R Z7481 u104 104) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨Z1957,(R Z6796 u28 28),Z1957,Z1957⟩,⟨(R u126 Z3291 126),(R Z7801 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩,Z4378⟩⟩,⟨⟨⟨Z161,(R Z4855 u117 117),Z161,Z161⟩,⟨(R Z1124 u118 118),Z5701,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6969 u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3550⟩,⟨⟨(R u71 Z363 71),(R (R Z4991 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z6074,Z1487,Z1487⟩,⟨Z2637,(R Z7254 u28 28),Z2637,Z2637⟩,Z3800⟩,⟨⟨(R u108 Z592 108),(R Z5143 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1764,(R Z6634 u104 104),Z1764,Z1764⟩,⟨(R u57 Z2947 57),(R Z7528 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z873,(R Z5357 u90 90),Z873,Z873⟩,⟨(R u7 Z1997 7),(R Z6816 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3341,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R Z5407 u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2160 u44 44),Z6856,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3415⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5770 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u109 Z2441 109),Z7055,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3619⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5020 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1614,(R Z6194 u28 28),Z1614,Z1614⟩,⟨(R Z2687 u56 56),(R Z7318 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5197 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z6739,Z1831,Z1831⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7616 u116 116),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4752 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5602 u96 96),Z1023,Z1023⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6887,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3470⟩,⟨⟨(R u7 Z312 7),(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u91 Z1368 91),(R Z5864 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2515 57),Z7095,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3690⟩,⟨⟨(R u107 Z526 107),(R Z5059 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1715,Z6338,Z1715,Z1715⟩,⟨(R u62 Z2790 62),(R Z7444 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨Z775,Z5261,Z775,Z775⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,⟨Z3211,(R Z7741 u28 28),Z3211,Z3211⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4815,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),Z5661,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u109 Z2330 109),(R Z6912 u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3521⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z6022 u116 116),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2586,(R Z7172 u116 116),Z2586,Z2586⟩,Z3757⟩,⟨⟨Z580,(R Z5113 u84 84),Z580,Z580⟩,⟨Z1751,Z6482,Z1751,Z1751⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7491 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5328 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6803,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 Z3302 126),Z7816,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4399⟩⟩,⟨⟨⟨Z165,Z4888,Z165,Z165⟩,⟨(R Z1128 u118 118),Z5711,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2401,(R (R Z6999 u28 28) u116 116),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R Z386 u104 104),(R (R Z4997 u14 14) u78 78),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1497 u125 125),(R Z6094 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2658,Z7266,Z2658,Z2658⟩,Z3806⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z5152 u84 84),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R Z1789 u43 43),(R Z6702 u116 116),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R (R Z7559 u104 104) u116 116),(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨Z882,(R Z5367 u90 90),Z882,Z882⟩,⟨(R u71 Z2021 71),Z6822,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4566,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5376 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2041,(R Z6839 u28 28),Z2041,Z2041⟩,Z3375⟩,⟨⟨(R Z190 u84 84),(R Z4900 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z5732,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2426 u43 43),(R Z7034 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3591⟩,⟨⟨(R u65 Z415 65),(R (R Z5005 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨(R Z2665 u123 123),(R Z7276 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3824⟩,⟨⟨(R u109 Z644 109),(R Z5173 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u107 Z1805 107),Z6718,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7586 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4098 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,Z5522,Z974,Z974⟩,⟨(R u108 Z2177 108),Z6866,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3428⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4924 u14 14) u78 78) u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u57 Z1245 57),(R Z5779 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2463,Z7068,Z2463,Z2463⟩,Z3642⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5041 u14 14) u78 78),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z6222,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,Z7398,Z2729,Z2729⟩,Z3876⟩,⟨⟨(R u71 Z740 71),(R (R Z5204 u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1848,Z6749,Z1848,Z1848⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7662 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4766 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R (R Z5634 u96 96) u117 117),Z1054,Z1054⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6892,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3498⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1375 91),Z5966,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2547 121),(R Z7130 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z547,(R Z5072 u84 84),Z547,Z547⟩,⟨Z1729,(R Z6362 u28 28),Z1729,Z1729⟩,⟨Z2843,(R Z7452 u28 28),Z2843,Z2843⟩,Z4006⟩,⟨⟨Z783,(R Z5273 u117 117),Z783,Z783⟩,⟨Z1935,Z6786,Z1935,Z1935⟩,⟨(R Z3235 u64 64),(R (R Z7757 u28 28) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4843,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z5670,Z1104,Z1104⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6946,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3528⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1471 u30 30),Z6038,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7200 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3776⟩,⟨⟨(R u108 Z585 108),(R Z5128 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1757,(R Z6546 u28 28),Z1757,Z1757⟩,⟨(R u57 Z2940 57),Z7501,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5338 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R Z6808 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,(R (R Z7846 u104 104) u116 116),Z3321,Z3321⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5381 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2054 u56 56),(R (R Z6843 u28 28) u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3382⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5741,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2432 107),Z7040,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3608⟩,⟨⟨(R u65 Z430 65),(R (R Z5010 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u27 27),Z6158,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2674,(R Z7292 u116 116),Z2674,Z2674⟩,Z3858⟩,⟨⟨(R u7 Z710 7),(R Z5182 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z6723,Z1819,Z1819⟩,⟨(R u57 Z3019 57),(R Z7591 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4744 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z5545,Z982,Z982⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6872 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3439⟩,⟨⟨Z292,(R (R Z4930 u14 14) u78 78),Z292,Z292⟩,⟨(R u121 Z1279 121),Z5845,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7073,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3649⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z5046 u14 14) u78 78),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2743,Z7411,Z2743,Z2743⟩,Z3880⟩,⟨⟨(R u71 Z748 71),(R Z5231 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,⟨(R u126 Z3200 126),(R Z7676 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4779,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u117 117),(R Z5646 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u108 Z2283 108),(R Z6896 u104 104),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3505⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1384 91),Z5982,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2573,(R Z7147 u104 104),Z2573,Z2573⟩,Z3715⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5082 u84 84) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1739,Z6378,Z1739,Z1739⟩,⟨(R u120 Z2857 120),Z7467,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4042⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5294 u117 117),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1946,Z6793,Z1946,Z1946⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7780 u116 116),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4848,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R Z5694 u117 117),Z1113,Z1113⟩,⟨(R u62 Z2365 62),(R Z6957 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3545⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4987 u14 14) u78 78) u96 96) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1479,(R Z6062 u28 28),Z1479,Z1479⟩,⟨Z2623,(R Z7233 u104 104),Z2623,Z2623⟩,Z3783⟩,⟨⟨Z589,(R Z5137 u84 84),Z589,Z589⟩,⟨Z1761,(R Z6566 u28 28),Z1761,Z1761⟩,⟨(R u57 Z2944 57),Z7516,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4075 u14 14) u78 78)⟩,⟨⟨Z859,(R Z5352 u90 90),Z859,Z859⟩,⟨(R u7 Z1993 7),Z6812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3328,(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z5403 u90 90),Z940,Z940⟩,⟨Z2154,Z6849,Z2154,Z2154⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R Z5748 u117 117),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2438 107) 109),Z7046,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3615⟩,⟨⟨Z456,(R (R Z5016 u14 14) u78 78),Z456,Z456⟩,⟨Z1595,Z6178,Z1595,Z1595⟩,⟨Z2681,Z7309,Z2681,Z2681⟩,Z3862⟩,⟨⟨(R u7 Z719 7),(R (R Z5189 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z6734,Z1825,Z1825⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7596 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4113 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4749 u14 14) u78 78),Z35,Z35⟩,⟨(R Z991 u28 28),(R Z5582 u117 117),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6884,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3446⟩,⟨⟨(R u7 Z306 7),(R (R Z4935 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5852,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2507,Z7082,Z2507,Z2507⟩,Z3672⟩,⟨⟨(R u91 Z522 91),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1704 65),Z6314,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2780 62),Z7422,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩,⟨⟨Z758,Z5252,Z758,Z758⟩,⟨(R u109 Z1899 109),Z6766,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z3206 126),(R Z7716 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4788 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5657,Z1079,Z1079⟩,⟨(R u108 Z2287 108),Z6904,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3515⟩,⟨⟨(R u71 Z331 71),(R (R Z4969 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6002,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2582,(R Z7158 u104 104),Z2582,Z2582⟩,Z3753⟩,⟨⟨(R u108 Z576 108),(R Z5108 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1746,Z6398,Z1746,Z1746⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7486 u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,(R (R Z4053 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),Z5302,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1968,Z6797,Z1968,Z1968⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7810 u104 104) u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,Z4380⟩⟩,⟨⟨⟨Z162,Z4857,Z162,Z162⟩,⟨(R Z1125 u118 118),(R Z5703 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6972 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3551⟩,⟨⟨(R u71 Z365 71),(R (R Z4992 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1490,Z6078,Z1490,Z1490⟩,⟨Z2651,(R (R Z7255 u28 28) u116 116),Z2651,Z2651⟩,Z3801⟩,⟨⟨Z593,(R Z5146 u84 84),Z593,Z593⟩,⟨Z1768,(R Z6646 u116 116),Z1768,Z1768⟩,⟨(R u121 Z2951 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4081 u14 14) u78 78)⟩,⟨⟨Z875,(R (R Z5359 u90 90) u117 117),Z875,Z875⟩,⟨(R u71 Z2016 71),Z6817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3351,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R (R Z5408 u90 90) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2161,(R Z6858 u104 104),Z2161,Z2161⟩,Z3422⟩,⟨⟨Z247,(R (R (R Z4919 u14 14) u78 78) u84 84),Z247,Z247⟩,⟨(R u120 Z1224 120),Z5773,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2444 107),Z7059,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3620⟩,⟨⟨(R Z488 u78 78),(R (R Z5036 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6198,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2689 u56 56),(R Z7322 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5198 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,Z6740,Z1834,Z1834⟩,⟨(R u108 Z3116 108),(R (R Z7625 u104 104) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R Z4117 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4756 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5604 u96 96) u117 117),Z1032,Z1032⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6888,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3471⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1369 91),(R Z5871 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2518 57),(R Z7097 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5060 u84 84) u96 96),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1718,(R Z6342 u116 116),Z1718,Z1718⟩,⟨(R u62 Z2792 62),(R Z7445 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z777,Z5262,Z777,Z777⟩,⟨Z1925,Z6780,Z1925,Z1925⟩,⟨Z3231,(R (R Z7746 u28 28) u116 116),Z3231,Z3231⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z87,Z4820,Z87,Z87⟩,⟨(R Z1098 u30 30),Z5662,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u109 Z2336 109),(R Z6915 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3522⟩,⟨⟨(R u7 Z336 7),(R (R Z4977 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,Z6029,Z1447,Z1447⟩,⟨Z2596,Z7189,Z2596,Z2596⟩,Z3759⟩,⟨⟨(R u108 Z581 108),(R (R Z5121 u84 84) u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1752,(R Z6486 u116 116),Z1752,Z1752⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z7496 u104 104),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5333 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6804 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7817 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,Z4400⟩⟩,⟨⟨⟨Z166,Z4892,Z166,Z166⟩,⟨(R u7 Z1132 7),Z5712,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2409,(R Z7011 u104 104),Z2409,Z2409⟩,Z3568⟩,⟨⟨Z387,(R (R (R Z4998 u14 14) u78 78) u117 117),Z387,Z387⟩,⟨(R Z1498 u125 125),Z6098,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7267 u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3808⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R (R Z5153 u84 84) u117 117),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨(R Z1790 u43 43),Z6713,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2965,(R Z7564 u116 116),Z2965,Z2965⟩,(R (R Z4093 u14 14) u78 78)⟩,⟨⟨Z884,(R Z5368 u90 90),Z884,Z884⟩,⟨(R u71 Z2022 71),(R Z6827 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357,Z4514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28550 ok28550)
