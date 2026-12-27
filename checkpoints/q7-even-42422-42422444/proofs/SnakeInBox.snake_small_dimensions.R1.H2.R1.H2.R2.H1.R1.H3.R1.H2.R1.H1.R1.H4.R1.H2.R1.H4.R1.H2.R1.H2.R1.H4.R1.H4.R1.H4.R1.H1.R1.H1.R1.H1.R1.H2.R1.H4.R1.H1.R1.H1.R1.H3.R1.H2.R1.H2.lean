import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23092 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981370) (lf 90117) (lf 90117)) (node (lf 16040452263) (lf 136347495776314) (lf 16040452263) (lf 16040452263)) (node (lf 15101305045) (lf 101166881873968) (lf 15101305045) (lf 15101305045)) (lf 3408183)) (node (node (lf 11610988677) (lf 954857684640120876) (lf 11610988677) (lf 11610988677)) (node (lf 9445602263833815416992) (lf 1008918473831350348) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 65427854647335) (lf 1130534361642156102) (lf 65427854647335) (lf 65427854647335)) (lf 3211631)) (node (node (lf 972878685320413320) (lf 123151745237044) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 13490495625) (lf 138001058430984) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 999900283486847014) (lf 2056439) (lf 2056439)) (lf 94567329153068)) (node (node (lf 94569074278532) (lf 112158642372662) (lf 94569074278532) (lf 94569074278532)) (node (lf 51133264076821) (lf 134702523744288) (lf 51133264076821) (lf 51133264076821)) (lf 3187075) (lf 123151745499147))) (node (node (node (lf 1597603) (lf 126457259802696) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 8412670166292385923136) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 134701986414640) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 113261375783050) (lf 7822284272944942678060) (lf 113261375783050) (lf 113261375783050)) (node (lf 55530505183301) (lf 1008922873220038740) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621361843598295112) (lf 909828288926007304) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3539321)) (node (node (lf 12684894357) (lf 1026932871938015284) (lf 12684894357) (lf 12684894357)) (node (lf 42336231399437) (lf 1103472078054785036) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 8781541985277836836906) (lf 8121147495) (lf 8121147495)) (lf 109960491499574)) (node (node (lf 58827831877675) (lf 125352782102582) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827033) (lf 134702523777060) (lf 1827033) (lf 1827033)) (lf 3260681) (lf 136347898544139))) (node (node (node (lf 13221568645) (lf 15033172058) (lf 13221568645) (lf 13221568645)) (node (lf 16644571321) (lf 1116998268758081600) (lf 16644571321) (lf 16644571321)) (node (lf 9445746397716005191840) (lf 130854232744046) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277139)) (node (node (lf 1450129) (lf 9150503889449974857772) (lf 1450129) (lf 1450129)) (node (lf 125907840311429) (lf 1026943867457142880) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693613) (lf 7453376395475658784780) (lf 7315693613) (lf 7315693613)) (lf 11543863340)) (node (node (lf 6375858207) (lf 136347495776308) (lf 6375858207) (lf 6375858207)) (node (lf 7449862223) (lf 1103512759985618956) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 972886383511928902) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 9328869434)) (node (node (lf 26941055082509) (lf 1026930672914726970) (lf 26941055082509) (lf 26941055082509)) (node (lf 1549304248486494280) (lf 1130496976098770982) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3162395) (lf 475188))) (node (node (node (lf 109960827576452) (lf 15436071014) (lf 109960827576452) (lf 109960827576452)) (node (lf 12886466734) (lf 1026930674659786824) (lf 12886466734) (lf 12886466734)) (node (lf 107598678076771388835266596) (lf 1103490773510832196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440993)) (node (node (lf 1515669) (lf 9150620983040286703660) (lf 1515669) (lf 1515669)) (node (lf 1035941177416278210) (lf 138002266234954) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 958547) (lf 765702103586127908) (lf 958547) (lf 958547)) (lf 16643981323)) (node (node (lf 11208532131) (lf 105560230330422) (lf 11208532131) (lf 11208532131)) (node (lf 1679505) (lf 1130500273828397082) (lf 1679505) (lf 1679505)) (node (lf 2007261) (lf 8191264204709729747014) (lf 2007261) (lf 2007261)) (lf 105561572507659)) (node (node (lf 4228259887) (lf 116556688949306) (lf 4228259887) (lf 4228259887)) (node (lf 51133398212635) (lf 1103478677137915946) (lf 51133398212635) (lf 51133398212635)) (lf 3260715) (lf 14227767350)))) (node (node (node (node (lf 155655) (lf 116561118134336) (lf 155655) (lf 155655)) (node (lf 35737416622125) (lf 8265042170506912530496) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810645) (lf 1103486374122078256) (lf 1810645) (lf 1810645)) (lf 3391803)) (node (node (lf 253969) (lf 864785690750566444) (lf 253969) (lf 253969)) (node (lf 5570601027) (lf 9150611993433217990732) (lf 5570601027) (lf 5570601027)) (node (lf 131407143297191) (lf 1130534361910591562) (lf 131407143297191) (lf 131407143297191)) (lf 3482023)) (node (node (lf 10404224882845061103626) (lf 918839882200645684) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 50033081294923) (lf 1103490769484300296) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 7969786166841337839658) (lf 1859795) (lf 1859795)) (lf 116557561364532)) (node (node (lf 1026915284114751620) (lf 116555346772022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726246480931749908) (lf 1103489671583268896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260675) (lf 9329000538))) (node (node (node (lf 1409359877) (lf 125358016593996) (lf 1409359877) (lf 1409359877)) (node (lf 1387172460461703204) (lf 1008911876090445888) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332555800609) (lf 134702926594110) (lf 53332555800609) (lf 53332555800609)) (lf 3342661)) (node (node (lf 3288473613) (lf 864785693569187884) (lf 3288473613) (lf 3288473613)) (node (lf 97926090784102505085681668) (lf 1117009263874359380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801067) (lf 7453178237092054122508) (lf 61030076801067) (lf 61030076801067)) (lf 3391869)) (node (node (lf 14832279693) (lf 1008922871206674484) (lf 14832279693) (lf 14832279693)) (node (lf 13758980293) (lf 1103478675124649996) (lf 13758980293) (lf 13758980293)) (node (lf 7986798647) (lf 972878686393663536) (lf 7986798647) (lf 7986798647)) (lf 123154631229494)) (node (node (lf 90068884532267570048622602) (lf 900825483422728250) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827027) (lf 1103489671851704356) (lf 1827027) (lf 1827027)) (lf 3195149) (lf 105564659515436))) (node (node (node (lf 11074183301) (lf 16643981402) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957843482) (lf 9150503904843137646664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181492323) (lf 1103490773108179006) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 3422773267) (lf 9150539918246993887276) (lf 3422773267) (lf 3422773267)) (node (lf 8412634141899923931268) (lf 1035951068054077536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076833871) (lf 828753600833699860) (lf 61030076833871) (lf 61030076833871)) (lf 475147)) (node (node (lf 10625756967207516225552) (lf 116553870164022) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1958095) (lf 1103472078591655956) (lf 1958095) (lf 1958095)) (node (lf 1007723) (lf 999910180299456586) (lf 1007723) (lf 1007723)) (lf 7114014731)) (node (node (lf 97318390292621) (lf 954875276826345530) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777877) (lf 134702523793446) (lf 1777877) (lf 1777877)) (lf 3178785) (lf 14227767348))) (node (node (node (lf 614411) (lf 94561892728876) (lf 614411) (lf 614411)) (node (lf 1581121) (lf 954875277229064268) (lf 1581121) (lf 1581121)) (node (lf 134155788370084) (lf 1130522266879852612) (lf 134155788370084) (lf 134155788370084)) (lf 3391845)) (node (node (lf 1777825) (lf 1116987274044571692) (lf 1777825) (lf 1777825)) (node (lf 40136939708425) (lf 1103463281693196296) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 7453376408669798318116) (lf 974899) (lf 974899)) (lf 94561624227851)) (node (node (lf 11476983971) (lf 1008916274136809526) (lf 11476983971) (lf 11476983971)) (node (lf 1008919579920498832) (lf 1130511268944838682) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 69826438225983) (lf 1071965570348154950) (lf 69826438225983) (lf 69826438225983)) (lf 1117002668079775816)) (node (node (lf 7449468971) (lf 136347495645242) (lf 7449468971) (lf 7449468971)) (node (lf 50033349713947) (lf 101166479269930) (lf 50033349713947) (lf 50033349713947)) (lf 3178801) (lf 868406)))) (node (node (node (node (lf 548883) (lf 126456722931776) (lf 548883) (lf 548883)) (node (lf 11879702701) (lf 7822338327135587500096) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701915) (lf 891809491497566256) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 647215) (lf 1008900880973905964) (lf 647215) (lf 647215)) (node (lf 14161584323) (lf 1117004865827848268) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 1103512765085892696) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162487)) (node (node (lf 1269898) (lf 1116998268757737524) (lf 1269898) (lf 1269898)) (node (lf 99739700883462732043010058) (lf 1130522262853320712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 909828291207708714) (lf 991349) (lf 991349)) (lf 125351036878859)) (node (node (lf 88859811120685952352403462) (lf 7114276918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9003002018649834406084) (lf 1103503965234642976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3350935) (lf 9329164378))) (node (node (node (lf 2483134469) (lf 13691240524) (lf 2483134469) (lf 2483134469)) (node (lf 34638307680295) (lf 105561572720704) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401323098144) (lf 138001998348358) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3260743)) (node (node (lf 9731940489) (lf 9150485875051465343020) (lf 9731940489) (lf 9731940489)) (node (lf 117111747289283) (lf 1117015860944044122) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261609002) (lf 828753600296828940) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557)) (node (node (lf 990895282853200012) (lf 123151745499188) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14832738445) (lf 1103489670241091596) (lf 14832738445) (lf 14832738445)) (node (lf 2023655) (lf 7969885249331675054128) (lf 2023655) (lf 2023655)) (lf 8456159243)) (node (node (lf 94569476931722) (lf 1008911876090232890) (lf 94569476931722) (lf 94569476931722)) (node (lf 2023623) (lf 1103500666968145956) (lf 2023623) (lf 2023623)) (lf 3211535) (lf 11543461932))) (node (node (node (lf 319495) (lf 15033253984) (lf 319495) (lf 319495)) (node (lf 1548461) (lf 954873079279550536) (lf 1548461) (lf 1548461)) (node (lf 15369789603) (lf 1103500668712976446) (lf 15369789603) (lf 15369789603)) (lf 3359067)) (node (node (lf 1243039678052057092) (lf 1116987273641672748) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1630279) (lf 1035953265735155812) (lf 1630279) (lf 1630279)) (node (lf 13503584176538181550126) (lf 891813891624452122) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 13691347020)) (node (node (lf 1843361) (lf 126450682773558) (lf 1843361) (lf 1843361)) (node (lf 14966972615) (lf 138001058529300) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 1071975470918910040) (lf 893021) (lf 893021)) (lf 9329164346)) (node (node (lf 846773498580123812) (lf 1035940071326974010) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1777865) (lf 1103490771497566246) (lf 1777865) (lf 1777865)) (lf 3195173) (lf 15435874356))) (node (node (node (lf 1663115) (lf 94564040212524) (lf 1663115) (lf 1663115)) (node (lf 175926222913568) (lf 9150539935839179931724) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273482279) (lf 138001863475268) (lf 57731273482279) (lf 57731273482279)) (lf 3539301)) (node (node (lf 10805747849) (lf 123151745204276) (lf 10805747849) (lf 10805747849)) (node (lf 57730333745221) (lf 1130493675550572552) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 828755801064947750) (lf 811091) (lf 811091)) (lf 864785690750451723)) (node (node (lf 29140078338083) (lf 109959619084342) (lf 29140078338083) (lf 29140078338083)) (node (lf 1745107) (lf 1130525562596212762) (lf 1745107) (lf 1745107)) (lf 14093884496544365527102) (lf 1008918476045942860)) (node (node (lf 11879702699) (lf 123152416636986) (lf 11879702699) (lf 11879702699)) (node (lf 104576584816600607743361050) (lf 1130514568553513002) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309873) (lf 13422362682)))) (node (node (node (node (lf 1335429) (lf 116561655005256) (lf 1335429) (lf 1335429)) (node (lf 11879686289) (lf 8486421113790339317824) (lf 11879686289) (lf 11879686289)) (node (lf 12913288357932668928030) (lf 972874284790382640) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375425)) (node (node (lf 1695889) (lf 1116987273641410604) (lf 1695889) (lf 1695889)) (node (lf 8338874188302428700867) (lf 116556688998484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 1130534363252768862) (lf 57731273498697) (lf 57731273498697)) (lf 3424633)) (node (node (lf 12684845205) (lf 109959619084340) (lf 12684845205) (lf 12684845205)) (node (lf 113263389532298) (lf 1130534357481406472) (lf 113263389532298) (lf 113263389532298)) (node (lf 2040053) (lf 7969849217236121141290) (lf 2040053) (lf 2040053)) (lf 8456142859)) (node (node (lf 15436464295) (lf 123152416636982) (lf 15436464295) (lf 15436464295)) (node (lf 9003002018649834291348) (lf 1103473179177041956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3383707) (lf 125352782102539))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (node (lf 1396180759832092722) (lf 9150593972437638709312) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15101321377) (lf 118759604838488) (lf 15101321377) (lf 15101321377)) (lf 3195211)) (node (node (lf 11879456905) (lf 8265060173910305767468) (lf 11879456905) (lf 11879456905)) (node (lf 125907840344261) (lf 126452293746778) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742821) (lf 891813890684928012) (lf 7315742821) (lf 7315742821)) (lf 3408255)) (node (node (lf 4228128799) (lf 1026943867054456884) (lf 4228128799) (lf 4228128799)) (node (lf 6375989323) (lf 1130514566540247052) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 909831590682116158) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 112155286781963)) (node (node (lf 26941055131661) (lf 105561572507706) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 134701181108260) (lf 66526963769429) (lf 66526963769429)) (lf 3326223) (lf 11543593004))) (node (node (node (lf 9740205138888510980100) (lf 15301689444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 69823350956087) (lf 109959619231816) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731139264549) (lf 134702925938750) (lf 57731139264549) (lf 57731139264549)) (lf 3162463)) (node (node (lf 14295408773) (lf 9150593961442522431532) (lf 14295408773) (lf 14295408773)) (node (lf 12027736546106405347334) (lf 136347898544234) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2105583) (lf 828753601639006240) (lf 2105583) (lf 2105583)) (lf 15301959780)) (node (node (lf 1335331) (lf 954868679756480566) (lf 1335331) (lf 1335331)) (node (lf 1695945) (lf 1130493676758532122) (lf 1695945) (lf 1695945)) (node (lf 2056381) (lf 909831585313407038) (lf 2056381) (lf 2056381)) (lf 1008911876090232843)) (node (node (lf 846773498580074636) (lf 116554273030202) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52233044189259) (lf 1130525563401519142) (lf 52233044189259) (lf 52233044189259)) (lf 3326247) (lf 475190))) (node (node (node (lf 81000834017446539126980612) (lf 94565113954348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115288670369) (lf 1117004865827717196) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 1130525565549002822) (lf 57731273252903) (lf 57731273252903)) (lf 3391851)) (node (node (lf 14564139157) (lf 105557411708980) (lf 14564139157) (lf 14564139157)) (node (lf 13490512069) (lf 1130496974085505032) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 882806693175001126) (lf 2023669) (lf 2023669)) (lf 1035922481624170540)) (node (node (lf 10773348923200854310916) (lf 1026932871938015286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933972369429) (lf 1130494776672829472) (lf 48933972369429) (lf 48933972369429)) (lf 2105569) (lf 116557561413716)) (node (node (lf 11745452199) (lf 125351439925306) (lf 11745452199) (lf 11745452199)) (node (lf 6241869901) (lf 134701583761450) (lf 6241869901) (lf 6241869901)) (lf 3473717) (lf 15033172026))))) (node (node (node (node (node (lf 155653) (lf 1032250) (lf 155653) (lf 155653)) (node (lf 16040583343) (lf 8456585274) (lf 16040583343) (lf 16040583343)) (node (lf 15101305037) (lf 134702523875376) (lf 15101305037) (lf 15101305037)) (lf 3424567)) (node (node (lf 13758472325) (lf 1008900880973873196) (lf 13758472325) (lf 13758472325)) (node (lf 1597507) (lf 9150593979034708475980) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1130522267282505802) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3285391)) (node (node (lf 1269787) (lf 125351036928052) (lf 1269787) (lf 1269787)) (node (lf 14564270217) (lf 1130507969201946632) (lf 14564270217) (lf 14564270217)) (node (lf 2023651) (lf 101166210678822) (lf 2023651) (lf 2023651)) (lf 9328607284)) (node (node (lf 125355869642914) (lf 116554273030198) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933972254741) (lf 138001058627616) (lf 48933972254741) (lf 48933972254741)) (lf 3219847) (lf 123154631229530))) (node (node (node (lf 106663500660868) (lf 13422641224) (lf 106663500660868) (lf 106663500660868)) (node (lf 3557187619) (lf 954868681233039424) (lf 3557187619) (lf 3557187619)) (node (lf 53332690051161) (lf 138000521297968) (lf 53332690051161) (lf 53332690051161)) (lf 3178821)) (node (node (lf 1187857) (lf 864785692495446060) (lf 1187857) (lf 1187857)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084331) (lf 1071957875511640072) (lf 61030211084331) (lf 61030211084331)) (lf 3187075)) (node (node (lf 12684894349) (lf 112157300195380) (lf 12684894349) (lf 12684894349)) (node (lf 59928551710733) (lf 1130493675819008012) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 7969903260431649685546) (lf 8121147447) (lf 8121147447)) (lf 112159514787894)) (node (node (lf 32438747488291) (lf 126452293746742) (lf 32438747488291) (lf 32438747488291)) (node (lf 16577667271) (lf 101166076616740) (lf 16577667271) (lf 16577667271)) (lf 3293449) (lf 136348771008632))) (node (node (node (lf 10000375941) (lf 15301640282) (lf 10000375941) (lf 10000375941)) (node (lf 34638576050203) (lf 1116998269160849472) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 138004682702958) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 1812111379) (lf 918828890439909420) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182341) (lf 9150612004428334268512) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315497005) (lf 7969885229540465754124) (lf 7315497005) (lf 7315497005)) (lf 425995)) (node (node (lf 1318945) (lf 8456585268) (lf 1318945) (lf 1318945)) (node (lf 1695947) (lf 1130534357749841932) (lf 1695947) (lf 1695947)) (node (lf 1153058410180837560) (lf 999907981276201030) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 123154631229498)) (node (node (lf 59926672416805) (lf 109958276907066) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101272277) (lf 1103478676869480486) (lf 15101272277) (lf 15101272277)) (lf 3195163) (lf 12885426228))) (node (node (node (lf 106507) (lf 16643981418) (lf 106507) (lf 106507)) (node (lf 1573055) (lf 1035937873914544200) (lf 1573055) (lf 1573055)) (node (lf 107598678076773038304034852) (lf 1130512371275055172) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3490145)) (node (node (lf 1777813) (lf 1035922480751755308) (lf 1777813) (lf 1777813)) (node (lf 1646665) (lf 138003608412254) (lf 1646665) (lf 1646665)) (node (lf 1007735) (lf 792723701350400036) (lf 1007735) (lf 1007735)) (lf 16644137080)) (node (node (lf 11476967587) (lf 1116998268757737526) (lf 11476967587) (lf 11476967587)) (node (lf 1843401) (lf 134702523695130) (lf 1843401) (lf 1843401)) (node (lf 2007229) (lf 8781560015069509140550) (lf 2007229) (lf 2007229)) (lf 918844284475113544)) (node (node (lf 7449485359) (lf 123151745499194) (lf 7449485359) (lf 7449485359)) (node (lf 52232909905995) (lf 792727001160351786) (lf 52232909905995) (lf 52232909905995)) (lf 3309867) (lf 737334)))) (node (node (node (node (lf 286731) (lf 12885639232) (lf 286731) (lf 286731)) (node (lf 11215908654132681342992) (lf 900825485704495168) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1810637) (lf 1130507971886301232) (lf 1810637) (lf 1810637)) (lf 3440955)) (node (node (lf 385041) (lf 900814488306401324) (lf 385041) (lf 385041)) (node (lf 5033746499) (lf 1026932873683042380) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 1103503968992739416) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091)) (node (node (lf 10404368998033136959498) (lf 954868679756480564) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 58829979623499) (lf 1130512367248523272) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 792726999885283370) (lf 1859763) (lf 1859763)) (lf 6040223755)) (node (node (lf 125355869642884) (lf 1117009263874179126) (lf 125355869642884) (lf 125355869642884)) (node (lf 102762974726248130400518164) (lf 1130512368859136032) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3285391) (lf 136347495645195))) (node (node (node (lf 2483101701) (lf 126457528238156) (lf 2483101701) (lf 2483101701)) (node (lf 1387172460461703188) (lf 1026926274868363328) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1585320401457348696) (lf 138001461477438) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162439)) (node (node (lf 2214731785) (lf 9150449846254446313516) (lf 2214731785) (lf 2214731785)) (node (lf 97926681079912863791333380) (lf 116556689129556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 8191048000041778364428) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 846764701211852940) (lf 1026937269984591924) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13758980237) (lf 1130500272888872972) (lf 13758980237) (lf 13758980237)) (node (lf 13798732086666477748278) (lf 999900284157935664) (lf 13798732086666477748278) (lf 13798732086666477748278)) (lf 125351036895243)) (node (node (lf 90068884532267569981440010) (lf 918839882200645690) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728711) (lf 1103490771363348516) (lf 1728711) (lf 1728711)) (lf 3244301) (lf 109962706092076))) (node (node (node (lf 13221666949) (lf 1032282) (lf 13221666949) (lf 13221666949)) (node (lf 11585104749883086422042) (lf 918844283602698312) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 106993846205060452603936802) (lf 1130512370872401982) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3539285)) (node (node (lf 1220629) (lf 954857687458938924) (lf 1220629) (lf 1220629)) (node (lf 8412670170696942895236) (lf 1117015860944126048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324303) (lf 7969903248337021779988) (lf 69826438324303) (lf 69826438324303)) (lf 1138746)) (node (node (lf 10625756967207516225552) (lf 6040272950) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13893198023) (lf 1130496974890811412) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 1071967774337515594) (lf 1007707) (lf 1007707)) (lf 136347495383051)) (node (node (lf 95119232770189) (lf 112156226453562) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950553) (lf 138001058676774) (lf 16711950553) (lf 16711950553)) (lf 3211553) (lf 737332))) (node (node (node (lf 1155211) (lf 864785690750517292) (lf 1155211) (lf 1155211)) (node (lf 35738356162593) (lf 8265096220299510841420) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 1103503967650562116) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424613)) (node (node (lf 1515657) (lf 109955995058228) (lf 1515657) (lf 1515657)) (node (lf 57730333745223) (lf 1130488177992351752) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007715) (lf 7969885242734605287460) (lf 1007715) (lf 1007715)) (lf 94567328563244)) (node (node (lf 12013887651) (lf 1026930672914726966) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 1130512368456482842) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 8191327257303536304202) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 954875280517398604)) (node (node (lf 4228243495) (lf 8456454202) (lf 4228243495) (lf 4228243495)) (node (lf 104576584825608357357961290) (lf 1130507971483648042) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211569) (lf 16643981366)))) (node (node (node (node (lf 548899) (lf 12885770304) (lf 548899) (lf 548899)) (node (lf 12953460911) (lf 918839883140268096) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701903) (lf 1130512369932877872) (lf 69825498701903) (lf 69825498701903)) (lf 3162431)) (node (node (lf 81605370723245044590002182) (lf 1026915279751823404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235326147) (lf 112158642618444) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 1130534362850115672) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 10805797013) (lf 954873077803057204) (lf 10805797013) (lf 10805797013)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958565) (lf 972878685991010346) (lf 958565) (lf 958565)) (lf 9329000500)) (node (node (lf 11678310562) (lf 136347495645238) (lf 11678310562) (lf 11678310562)) (node (lf 9003002018649834406036) (lf 1130525562998865952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3449251) (lf 1117015860944044043))) (node (node (node (lf 4630618117) (lf 14227816532) (lf 4630618117) (lf 4630618117)) (node (lf 65425170161703) (lf 8412724209487914467392) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321437) (lf 134703731900490) (lf 15101321437) (lf 15101321437)) (lf 3293511)) (node (node (lf 10805715085) (lf 900814491930394668) (lf 10805715085) (lf 10805715085)) (node (lf 125907840311491) (lf 123153758814298) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133265261412394) (lf 765688909446594572) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539325)) (node (node (lf 990895282450497676) (lf 7114276916) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 990904631520952460) (lf 1103490769752735756) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2039929) (lf 7969903263730184568880) (lf 2039929) (lf 2039929)) (lf 105557411708935)) (node (node (lf 95668988559498) (lf 1035933474257109050) (lf 95668988559498) (lf 95668988559498)) (node (lf 1108007568621060294) (lf 972867687720615972) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3244303) (lf 123156845821996))) (node (node (node (lf 581639) (lf 136354475212896) (lf 581639) (lf 581639)) (node (lf 1564735) (lf 9150539933640156676168) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130522266477199422) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 1243039680132456452) (lf 94566456442924) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 12027628456416746422278) (lf 1117018059967381604) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911055) (lf 972878684917268506) (lf 16040911055) (lf 16040911055)) (lf 14228217940)) (node (node (lf 12953329809) (lf 7114014774) (lf 12953329809) (lf 12953329809)) (node (lf 16040714439) (lf 1103490770289606676) (lf 16040714439) (lf 16040714439)) (node (lf 1711434936395595868) (lf 1071978769453793374) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 900825487919087680)) (node (node (lf 792728653582860428) (lf 112157300195386) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 2040025) (lf 1130512369261789222) (lf 2040025) (lf 2040025)) (lf 3162407) (lf 868404))) (node (node (node (lf 1155085) (lf 1008900880973856812) (lf 1155085) (lf 1155085)) (node (lf 106115691389105) (lf 954875279644983372) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 1130534361507938372) (lf 61029942616135) (lf 61029942616135)) (lf 3457383)) (node (node (lf 12416458901) (lf 125351036895284) (lf 12416458901) (lf 12416458901)) (node (lf 48933166948361) (lf 1103473177297993736) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 828759099599880230) (lf 811059) (lf 811059)) (lf 954857688331354156)) (node (node (lf 55528894275619) (lf 954875276826345526) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295916739) (lf 137999044902938) (lf 14295916739) (lf 14295916739)) (lf 2105593) (lf 112159515033676)) (node (node (lf 11879702695) (lf 1117015860944044090) (lf 11879702695) (lf 11879702695)) (node (lf 1810525) (lf 972870986255499306) (lf 1810525) (lf 1810525)) (lf 3375413) (lf 13690830906)))) (node (node (node (node (lf 1597573) (lf 13422510152) (lf 1597573) (lf 1597573)) (node (lf 12953460881) (lf 918839884214009920) (lf 12953460881) (lf 12953460881)) (node (lf 12913288357382577569822) (lf 1130522265537675312) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408193)) (node (node (lf 1433739) (lf 94566456180780) (lf 1433739) (lf 1433739)) (node (lf 1613893) (lf 8412724220483030745172) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 134706147213416) (lf 66527500755017) (lf 66527500755017)) (lf 3449251)) (node (node (lf 12684845197) (lf 954875276826345524) (lf 12684845197) (lf 12684845197)) (node (lf 112163810721930) (lf 1130488178260787212) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007269) (lf 855777394668585002) (lf 2007269) (lf 2007269)) (lf 3892756491)) (node (node (lf 126455515504802) (lf 1117015860944044086) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564352199) (lf 1130494776941264932) (lf 14564352199) (lf 14564352199)) (lf 3178761) (lf 136347495776267))) (node (node (node (lf 9463472261) (lf 14227947604) (lf 9463472261) (lf 9463472261)) (node (lf 1396180759362289702) (lf 1026926275271098432) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101305049) (lf 134705074077790) (lf 15101305049) (lf 15101305049)) (lf 3440973)) (node (node (lf 1187977) (lf 8412634126500250615852) (lf 1187977) (lf 1187977)) (node (lf 125908377215173) (lf 136347495776346) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742797) (lf 909828289194442764) (lf 7315742797) (lf 7315742797)) (lf 3441023)) (node (node (lf 6375612447) (lf 1117015860944044084) (lf 6375612447) (lf 6375612447)) (node (lf 7449731147) (lf 1103500665357533196) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988130267224) (lf 972881985465417790) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 112159514787898)) (node (node (lf 59926672416811) (lf 918844280247222330) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526426865737) (lf 1103512761596231716) (lf 66526426865737) (lf 66526426865737)) (lf 3195157) (lf 136350985551916))) (node (node (node (lf 9740205138888510980100) (lf 136354743648356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 69823216705591) (lf 9150593976835685220424) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 138001460822078) (lf 57731139018789) (lf 57731139018789)) (lf 3277151)) (node (node (lf 14295408773) (lf 1008900882987483180) (lf 14295408773) (lf 14295408773)) (node (lf 12027736546106338197510) (lf 137999045009434) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958065) (lf 7969759139746015428640) (lf 1958065) (lf 1958065)) (lf 15435874315)) (node (node (lf 2617548835) (lf 105559156588598) (lf 2617548835) (lf 2617548835)) (node (lf 15101173961) (lf 1130494776270176282) (lf 15101173961) (lf 15101173961)) (node (lf 2105589) (lf 8781541999571487998020) (lf 2105589) (lf 2105589)) (lf 1008911878976176192)) (node (node (lf 1433647) (lf 1008922871206674490) (lf 1433647) (lf 1433647)) (node (lf 52233044189211) (lf 1103512761730449446) (lf 52233044189211) (lf 52233044189211)) (lf 3162411) (lf 12885426230))) (node (node (node (lf 9887797121270329483274) (lf 1116987273641361452) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9445602264933595545776) (lf 112158642487372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365607) (lf 134703462809670) (lf 61029808365607) (lf 61029808365607)) (lf 3441003)) (node (node (lf 12416458889) (lf 109955995090996) (lf 12416458889) (lf 12416458889)) (node (lf 14564270279) (lf 1103478674856214536) (lf 14564270279) (lf 14564270279)) (node (lf 2056437) (lf 891813892429758502) (lf 2056437) (lf 2056437)) (lf 94567328989228)) (node (node (lf 10773348927598900822020) (lf 1035940071326974006) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132995625029) (lf 1130496975696117792) (lf 51132995625029) (lf 51132995625029)) (lf 2105537) (lf 1008922874092453972)) (node (node (lf 12819226795) (lf 126450951569466) (lf 12819226795) (lf 12819226795)) (node (lf 6510321749) (lf 138000118644778) (lf 6510321749) (lf 6510321749)) (lf 3506485) (lf 15301640250))))) (node (node (node (node (node (lf 286725) (lf 109964048269376) (lf 286725) (lf 286725)) (node (lf 8781505959783715651750) (lf 136347898544186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843421) (lf 101166881923120) (lf 1843421) (lf 1843421)) (lf 3522871)) (node (node (lf 13758734477) (lf 1026915279751790636) (lf 13758734477) (lf 13758734477)) (node (lf 4765294659) (lf 1008918475173527628) (lf 4765294659) (lf 4765294659)) (node (lf 108202919607636519910162470) (lf 1130525565817438282) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3309935)) (node (node (lf 50031738740763) (lf 136347495383092) (lf 50031738740763) (lf 50031738740763)) (node (lf 972888033719779464) (lf 1103489669972656136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056419) (lf 1071957877524906022) (lf 2056419) (lf 2056419)) (lf 105557411659787)) (node (node (lf 1026915284114751620) (lf 1008922871206674486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726248130400632900) (lf 1103486373048336416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227907) (lf 126453166162010))) (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 9150539929242110165056) (lf 3959873587) (lf 3959873587)) (node (lf 53332690051105) (lf 1071953476592713776) (lf 53332690051105) (lf 53332690051105)) (lf 3195205)) (node (node (lf 1140957193) (lf 8412580083304722071596) (lf 1140957193) (lf 1140957193)) (node (lf 55531042086981) (lf 1026937271729553492) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930565173323) (lf 6272586616372495335436) (lf 59930565173323) (lf 59930565173323)) (lf 3219847)) (node (node (lf 14832377997) (lf 1117004865827602484) (lf 14832377997) (lf 14832377997)) (node (lf 12249124504285601153092) (lf 1130494775330652172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523800679) (lf 855785096081817648) (lf 8523800679) (lf 8523800679)) (lf 116557561364534)) (node (node (lf 90067113590792198824411146) (lf 8456585270) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777863) (lf 1103486373316771876) (lf 1777863) (lf 1777863)) (lf 3326217) (lf 11543150636))) (node (node (node (lf 11074117765) (lf 15435874394) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957909034) (lf 918844281186779208) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913040483) (lf 1103489673596534846) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 3422724115) (lf 8265096202707324796972) (lf 3422724115) (lf 3422724115)) (node (lf 8412670172896167502018) (lf 1026943868799320160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 8781541968785162420236) (lf 1957999) (lf 1957999)) (lf 1138740)) (node (node (lf 1297071879269629968) (lf 136347898544180) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1695943) (lf 1103469879568367636) (lf 1695943) (lf 1695943)) (node (lf 2056315) (lf 1071965575314260038) (lf 2056315) (lf 2056315)) (lf 125351036928011)) (node (node (lf 11068532859376786292772) (lf 1117002666804314170) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564368585) (lf 792724802137096230) (lf 14564368585) (lf 14564368585)) (lf 3244315) (lf 13422362676))) (node (node (node (lf 221195) (lf 1032298) (lf 221195) (lf 221195)) (node (lf 12886466734) (lf 109959619362888) (lf 12886466734) (lf 12886466734)) (node (lf 125909316706469) (lf 1130514570298343492) (lf 125909316706469) (lf 125909316706469)) (lf 3514795)) (node (node (lf 1319049) (lf 1116987273641803820) (lf 1319049) (lf 1319049)) (node (lf 48933166964805) (lf 1103458883646619656) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 891813892295540772) (lf 974947) (lf 974947)) (lf 1138814)) (node (node (lf 12013838499) (lf 954873077803057206) (lf 12013838499) (lf 12013838499)) (node (lf 1646737) (lf 138001058578458) (lf 1646737) (lf 1646737)) (node (lf 1810621) (lf 8781623065464292442182) (lf 1810621) (lf 1810621)) (lf 954873077803057159)) (node (node (lf 3154468903) (lf 126450683035706) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905947) (lf 1130500274902138922) (lf 52232909905947) (lf 52232909905947)) (lf 3391789) (lf 15033172022)))) (node (node (node (node (lf 548875) (lf 123158187999296) (lf 548875) (lf 548875)) (node (lf 1369121227842879504) (lf 9150485886046581620800) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1826911) (lf 1103489672657010736) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 647185) (lf 918828887084318764) (lf 647185) (lf 647185)) (node (lf 13356277955) (lf 1035940071595622476) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 134704670769240) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859)) (node (node (lf 10404369013426501148682) (lf 105559156588596) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 855785095679164458) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9328869428)) (node (node (lf 10846928735012479320070) (lf 116556688949302) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119311307415701) (lf 1130514567882424352) (lf 119311307415701) (lf 119311307415701)) (lf 3293443) (lf 136348770959450))) (node (node (node (lf 4630585349) (lf 13691076684) (lf 4630585349) (lf 4630585349)) (node (lf 11363716796102272647188) (lf 105560230543424) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12986944728738600517664) (lf 134703329247300) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211591)) (node (node (lf 3288473609) (lf 7822320301741961707564) (lf 3288473609) (lf 3288473609)) (node (lf 97926681115941660810297348) (lf 1117009264277127252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 58830516477995) (lf 8781343810401557757964) (lf 58830516477995) (lf 58830516477995)) (lf 3441021)) (node (node (lf 990879889287708812) (lf 1117009263874179124) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 112713566560397) (lf 134702523580428) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 1071957878195994672) (lf 16712130791) (lf 16712130791)) (lf 9329000502)) (node (node (lf 783720904639398026) (lf 954868679756480570) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1827015) (lf 1130512369127571492) (lf 1827015) (lf 1827015)) (lf 3260685) (lf 112161729380396))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (node (lf 12953559213) (lf 8265096218100487585864) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 909831586185822270) (lf 15504023779) (lf 15504023779)) (lf 3178841)) (node (node (lf 46732801122323) (lf 1035922479141044268) (lf 46732801122323) (lf 46732801122323)) (node (lf 8412670172895966150788) (lf 123153758896224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291535) (lf 828753601236353050) (lf 69826438291535) (lf 69826438291535)) (lf 12886040640)) (node (node (lf 1319057) (lf 123151745237046) (lf 1319057) (lf 1319057)) (node (lf 14966972619) (lf 1103478675661520916) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 999917876880851032) (lf 1007675) (lf 1007675)) (lf 136348770959418)) (node (node (lf 97318390243469) (lf 1008918473160097850) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843417) (lf 1130507971215212582) (lf 1843417) (lf 1843417)) (lf 3244321) (lf 15033172020))) (node (node (node (lf 1269899) (lf 918828887084269612) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 8412670172889455689804) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788124324) (lf 1130525565414785092) (lf 134155788124324) (lf 134155788124324)) (lf 3457381)) (node (node (lf 1777801) (lf 116553870131252) (lf 1777801) (lf 1777801)) (node (lf 48933166964745) (lf 1130491476527284232) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007699) (lf 8781541981979301953572) (lf 1007699) (lf 1007699)) (lf 94561892663307)) (node (node (lf 15235113123) (lf 109958276907062) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 1130514567479771162) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529086) (lf 8781623067663315697738) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 112156226453515)) (node (node (lf 7449468967) (lf 1026943867054456890) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961242) (lf 1130511270018580522) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244337) (lf 1032246)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352327729216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751766673) (lf 8265060184905422045248) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451359) (lf 1130514568956166192) (lf 69825364451359) (lf 69825364451359)) (lf 3277119)) (node (node (lf 1187979) (lf 1035922479140782124) (lf 1187979) (lf 1187979)) (node (lf 13624729795) (lf 1117004866230616140) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 134705073422430) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)) (node (node (lf 10805797005) (lf 1008916274136809524) (lf 10805797005) (lf 10805797005)) (node (lf 927853687049044106) (lf 134699302060040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958549) (lf 999900283755282474) (lf 958549) (lf 958549)) (lf 136347495333899)) (node (node (lf 126455515504802) (lf 8456454198) (lf 126455515504802) (lf 126455515504802)) (node (lf 9002984002601856041108) (lf 134700912672800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3514795) (lf 1117015862219309152))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (node (lf 1396149973036711974) (lf 8486511185782886891584) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 15101321433) (lf 138002266783818) (lf 15101321433) (lf 15101321433)) (lf 3342663)) (node (node (lf 11879456909) (lf 7822338316140471222316) (lf 11879456909) (lf 11879456909)) (node (lf 125908377182403) (lf 125352782102618) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288167125515646877738) (lf 792710507210866700) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359103)) (node (node (lf 990895282853150860) (lf 136347495645236) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1695823) (lf 1130512367516958732) (lf 1695823) (lf 1695823)) (node (lf 13872496543863466164312) (lf 8781623053369664536624) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 105557411708939)) (node (node (lf 1417261) (lf 105560230330426) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 1103503965503078436) (lf 1777753) (lf 1777753)) (lf 3260687) (lf 125355869110316))) (node (node (node (lf 1122313) (lf 15033417824) (lf 1122313) (lf 1122313)) (node (lf 35738356244535) (lf 954873080621727816) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1103503967247908926) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 1220741) (lf 8412724198492798189612) (lf 1220741) (lf 1220741)) (node (lf 98531217785703672605851654) (lf 125352782151780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 1071957876719599642) (lf 16040911023) (lf 16040911023)) (lf 1138778)) (node (node (lf 15100813457) (lf 136347495383094) (lf 15100813457) (lf 15100813457)) (node (lf 16040845519) (lf 1103500665894404116) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 130854232637544) (lf 2105595) (lf 2105595)) (lf 954868683447631936)) (node (node (lf 846773498580123788) (lf 1117004865827602490) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101272277) (lf 1130514568285077542) (lf 15101272277) (lf 15101272277)) (lf 3227943) (lf 16643981364))) (node (node (node (lf 9887652990688889487364) (lf 1026915279751774252) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106115691389089) (lf 1008918473160212556) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 1103492972668338246) (lf 61029942616103) (lf 61029942616103)) (lf 3309929)) (node (node (lf 14563942549) (lf 136347495350324) (lf 14563942549) (lf 14563942549)) (node (lf 57729259970569) (lf 1130494775062216712) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 7969786164642314584102) (lf 679987) (lf 679987)) (lf 94567328858156)) (node (node (lf 55528894341157) (lf 112156226453558) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 1130534358689366042) (lf 1728707) (lf 1728707)) (lf 17249018081) (lf 1117004867103031372)) (node (node (lf 12819243183) (lf 123153758814266) (lf 12819243183) (lf 12819243183)) (node (lf 6510321755) (lf 1130522265135022122) (lf 6510321755) (lf 6510321755)) (lf 3391797) (lf 14227767354)))) (node (node (node (node (lf 1335435) (lf 123158724870216) (lf 1335435) (lf 1335435)) (node (lf 864788446912544912) (lf 9150503900445091135552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321423) (lf 1103503966308384816) (lf 15101321423) (lf 15101321423)) (lf 3440961)) (node (node (lf 1695883) (lf 7379562415175108132908) (lf 1695883) (lf 1695883)) (node (lf 46734412128323) (lf 1008922871877861460) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738633) (lf 828753600028393480) (lf 66527500738633) (lf 66527500738633)) (lf 3473785)) (node (node (lf 14832328845) (lf 112156226453556) (lf 14832328845) (lf 14832328845)) (node (lf 113263322349706) (lf 1103469879031496716) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007253) (lf 7453376411968333201450) (lf 2007253) (lf 2007253)) (lf 9328607286)) (node (node (lf 1400875) (lf 123153758814262) (lf 1400875) (lf 1400875)) (node (lf 1777875) (lf 1103475378200330276) (lf 1777875) (lf 1777875)) (lf 3211529) (lf 136348770959466))) (node (node (node (lf 10000343173) (lf 136353669906516) (lf 10000343173) (lf 10000343173)) (node (lf 1396180759832092710) (lf 9150620994035402981440) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 17248821465) (lf 138003608961118) (lf 17248821465) (lf 17248821465)) (lf 3457357)) (node (node (lf 11879587985) (lf 8486421102795223040044) (lf 11879587985) (lf 11879587985)) (node (lf 125907571875973) (lf 8456585306) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742765) (lf 972878683977744396) (lf 7315742765) (lf 7315742765)) (lf 3506559)) (node (node (lf 4228112411) (lf 125352782102580) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 1130525561656688652) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284696) (lf 104465953521726) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 116557561364538)) (node (node (lf 24741897609229) (lf 954873077803057210) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 1071946879522947108) (lf 66526963769417) (lf 66526963769417)) (lf 3227925) (lf 11543756844))) (node (node (node (lf 1188989884648439812) (lf 15301853284) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96114251527134608856825886) (lf 1008916276150272072) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 107598678076773038304280644) (lf 1071961173174108222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3318163)) (node (node (lf 1319061) (lf 1026915280154820652) (lf 1319061) (lf 1319061)) (node (lf 15503794375) (lf 16443179131) (lf 15503794375) (lf 15503794375)) (node (lf 2105521) (lf 7969903254934091546656) (lf 2105521) (lf 2105521)) (lf 15436177510)) (node (node (lf 2885984291) (lf 1026926274868150326) (lf 2885984291) (lf 2885984291)) (node (lf 1679561) (lf 1130496975293464602) (lf 1679561) (lf 1679561)) (node (lf 2105565) (lf 8781623064364780814404) (lf 2105565) (lf 2105565)) (lf 1035933476740448320)) (node (node (lf 3288719403) (lf 116555346772026) (lf 3288719403) (lf 3288719403)) (node (lf 51133398278219) (lf 1071947979034574886) (lf 51133398278219) (lf 51133398278219)) (lf 3195179) (lf 13422362678))) (node (node (node (lf 11611021453) (lf 94566456131628) (lf 11611021453) (lf 11611021453)) (node (lf 9445602264933595545760) (lf 8412724216084984234060) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 65428391780391) (lf 138001997692998) (lf 65428391780391) (lf 65428391780391)) (lf 3457387)) (node (node (lf 14563942537) (lf 112155286782004) (lf 14563942537) (lf 14563942537)) (node (lf 13490512009) (lf 1130500272620437512) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 909828290939273254) (lf 2007267) (lf 2007267)) (lf 1116987274916986924)) (node (node (lf 125905692565667) (lf 112157300195382) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132995624981) (lf 1103478676466827296) (lf 51132995624981) (lf 51132995624981)) (lf 17248821441) (lf 1117009265149542484)) (node (node (lf 16040452267) (lf 1117019159478976570) (lf 16040452267) (lf 16040452267)) (node (lf 6510321741) (lf 1071950178057830442) (lf 6510321741) (lf 6510321741)) (lf 3522869) (lf 15435874362))))) (node (node (node (node (node (lf 548869) (lf 112163071557696) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 7822320312737077985344) (lf 1450033) (lf 1450033)) (node (lf 14832804045) (lf 138001058758704) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 7527046280383705464964) (lf 94565113970732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 5033730115) (lf 1026932872340865100) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118569510) (lf 138002266128458) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342703)) (node (node (lf 50031738707987) (lf 900825483422728244) (lf 50031738707987) (lf 50031738707987)) (node (lf 1663051) (lf 1130511267736879112) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 828759099868315690) (lf 2056403) (lf 2056403)) (lf 112159514787892)) (node (node (lf 125355399856260) (lf 1026937269984591926) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726248130400632852) (lf 1130507970812559392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3252619) (lf 7114276875))) (node (node (node (lf 872488965) (lf 13422805064) (lf 872488965) (lf 872488965)) (node (lf 1466530) (lf 954868682575216704) (lf 1466530) (lf 1466530)) (node (lf 53332690018337) (lf 1130534360165761072) (lf 53332690018337) (lf 53332690018337)) (lf 3227973)) (node (node (lf 2214731789) (lf 8486367059599694495788) (lf 2214731789) (lf 2214731789)) (node (lf 46734412128261) (lf 1035944470984310868) (lf 46734412128261) (lf 46734412128261)) (node (lf 59930564976683) (lf 7010456379322219577356) (lf 59930564976683) (lf 59930564976683)) (lf 3375485)) (node (node (lf 12684796045) (lf 112158642372660) (lf 12684796045) (lf 12684796045)) (node (lf 12249124504285601103884) (lf 1130496974353940492) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523800631) (lf 891813893100847152) (lf 8523800631) (lf 8523800631)) (lf 9328869430)) (node (node (lf 90068884478223274941366282) (lf 136347898544182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2023641) (lf 1130507971080994852) (lf 2023641) (lf 2023641)) (lf 3178765) (lf 11543167020))) (node (node (node (lf 13221601413) (lf 868442) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957909018) (lf 8265060189303468556360) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 5570207763) (lf 954857686116761644) (lf 5570207763) (lf 5570207763)) (node (lf 7822338331541218279556) (lf 9150621011627589025888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324327) (lf 7969903243938975268876) (lf 69826438324327) (lf 69826438324327)) (lf 1138742)) (node (node (lf 1297089471455674384) (lf 109955995090998) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1827023) (lf 1130491477332590612) (lf 1827023) (lf 1827023)) (node (lf 1040507) (lf 972888582535184458) (lf 1040507) (lf 1040507)) (lf 126453166161978)) (node (node (lf 97318390292645) (lf 109959619084346) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711885013) (lf 1130500274633703462) (lf 16711885013) (lf 16711885013)) (lf 3277083) (lf 13690830900))) (node (node (node (lf 352267) (lf 16644030584) (lf 352267) (lf 352267)) (node (lf 1564846) (lf 1117002667207360584) (lf 1564846) (lf 1564846)) (node (lf 134155788370116) (lf 1103500669115629636) (lf 134155788370116) (lf 134155788370116)) (lf 3162467)) (node (node (lf 1515681) (lf 94566456573996) (lf 1515681) (lf 1515681)) (node (lf 57729259987013) (lf 1130480481410842632) (lf 57729259987013) (lf 57729259987013)) (node (lf 974931) (lf 7969849213937586257956) (lf 974931) (lf 974931)) (lf 94567328546860)) (node (node (lf 15235063971) (lf 109957203165238) (lf 15235063971) (lf 15235063971)) (node (lf 1843345) (lf 1130507970409906202) (lf 1843345) (lf 1843345)) (node (lf 1153058959936684220) (lf 8781650087062056714310) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 1008916277022687304)) (node (node (lf 4228243499) (lf 7114276922) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 134702523826218) (lf 52232909840411) (lf 52232909840411)) (lf 3457325) (lf 15301640246)))) (node (node (node (node (lf 286739) (lf 125357211287616) (lf 286739) (lf 286739)) (node (lf 1369129474381430800) (lf 900825487046672448) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53332690034767) (lf 1103490772168654896) (lf 53332690034767) (lf 53332690034767)) (lf 3506491)) (node (node (lf 647199) (lf 94564040261676) (lf 647199) (lf 647199)) (node (lf 13624713411) (lf 1035940072937799756) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 138003205652568) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627)) (node (node (lf 85232590957989897410068490) (lf 1008911876090232884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979607107) (lf 1103500665089097736) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007157) (lf 891813892698193962) (lf 2007157) (lf 2007157)) (lf 123154631229492)) (node (node (lf 10847144907794593103878) (lf 125351037190198) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510330671253) (lf 1103500666699710496) (lf 121510330671253) (lf 121510330671253)) (lf 3318163) (lf 8456454155))) (node (node (node (lf 1409392645) (lf 136353133035596) (lf 1409392645) (lf 1409392645)) (node (lf 1387172460461588500) (lf 1116998268757950528) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457348640) (lf 134703463465030) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227975)) (node (node (lf 3288604689) (lf 8265042159511796252716) (lf 3288604689) (lf 3288604689)) (node (lf 125907571876035) (lf 123152416637018) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133265261609034) (lf 738667311682322444) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789)) (node (node (lf 990895282853200020) (lf 116556688949300) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13758931085) (lf 1130507969470382092) (lf 13758931085) (lf 13758931085)) (node (lf 2040055) (lf 7453376415266868084784) (lf 2040055) (lf 2040055)) (lf 136348770959414)) (node (node (lf 95669055742090) (lf 105559156588602) (lf 95669055742090) (lf 95669055742090)) (node (lf 2023647) (lf 1130514568150859812) (lf 2023647) (lf 2023647)) (lf 3162383) (lf 116559775957036))) (node (node (node (lf 73735) (lf 126458870415456) (lf 73735) (lf 73735)) (node (lf 1581245) (lf 8412670170690432434248) (lf 1581245) (lf 1581245)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (lf 3277145)) (node (node (lf 1243022085866012676) (lf 94565114265644) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8412670172896167501956) (lf 1117015861346893920) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503516619794991923246) (lf 7010528444612839030810) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 13422911560)) (node (node (lf 1581217) (lf 125351036928054) (lf 1581217) (lf 1581217)) (node (lf 16040714443) (lf 134702523645972) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 118759604682840) (lf 1007725) (lf 1007725)) (lf 8456192011)) (node (node (lf 103915460010125) (lf 1026932871938015290) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711885001) (lf 1130511269750145062) (lf 16711885001) (lf 16711885001)) (lf 3277089) (lf 15301640244))) (node (node (node (lf 1400971) (lf 954857684640104492) (lf 1400971) (lf 1400971)) (node (lf 175926223028256) (lf 954875278302806092) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 134703328591940) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 1777849) (lf 6040240180) (lf 1777849) (lf 1777849)) (node (lf 57729259986953) (lf 1103472077786349576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007667) (lf 7969903257133114802212) (lf 1007667) (lf 1007667)) (lf 94567328596012)) (node (node (lf 1351717) (lf 1117002666804314166) (lf 1351717) (lf 1351717)) (node (lf 12470404363979179180050) (lf 1130522264061280282) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 14093884496544902398014) (lf 1071975465952804952) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 112159514902604)) (node (node (lf 7449600047) (lf 1035951066443415610) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357895706) (lf 1130512369530224682) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260721) (lf 12885426234)))) (node (node (node (node (lf 1138821) (lf 12885934144) (lf 1138821) (lf 1138821)) (node (lf 12953460909) (lf 8412634137495366893632) (lf 12953460909) (lf 12953460909)) (node (lf 12913153249393756454942) (lf 1103500667773452336) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935)) (node (node (lf 1433745) (lf 94565114003500) (lf 1433745) (lf 1433745)) (node (lf 15235375299) (lf 1008922871206723668) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 138003608305758) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)) (node (node (lf 10403094669) (lf 1117002666804314164) (lf 10403094669) (lf 10403094669)) (node (lf 927853687049044106) (lf 137997836943368) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958517) (lf 7453340383171314171946) (lf 958517) (lf 958517)) (lf 136348770959412)) (node (node (lf 15436406946) (lf 1026943867054456886) (lf 15436406946) (lf 15436406946)) (node (lf 9003002017000365523092) (lf 1130534359092019232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567) (lf 1117018059967332363))) (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 1008911876761583680) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821471) (lf 134704671424600) (lf 17248821471) (lf 17248821471)) (lf 3162443)) (node (node (lf 1187981) (lf 918828888023990316) (lf 1187981) (lf 1187981)) (node (lf 117111747322053) (lf 126450951569498) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176132714901618730) (lf 855785093665898508) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707)) (node (node (lf 2214846491) (lf 8456454196) (lf 2214846491) (lf 2214846491)) (node (lf 5302214727) (lf 1103492968776024076) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 891817192172601406) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 105562444922938)) (node (node (lf 26941055131685) (lf 1116998268757737530) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332425) (lf 1130525563267301412) (lf 53332287332425) (lf 53332287332425)) (lf 3293455) (lf 126455380754476))) (node (node (node (lf 1188959098322862084) (lf 126459138850916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 69823350956091) (lf 1035937872303833160) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130525565012131902) (lf 1876069) (lf 1876069)) (lf 3539291)) (node (node (lf 1745045) (lf 1008900881645305900) (lf 1745045) (lf 1745045)) (node (lf 12027736542807803314182) (lf 1117019159479009382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407076245678) (lf 7453340374375221149722) (lf 131407076245678) (lf 131407076245678)) (lf 15301640203)) (node (node (lf 15101075617) (lf 900825483422728246) (lf 15101075617) (lf 15101075617)) (node (lf 1695949) (lf 1130491477735243802) (lf 1695949) (lf 1695949)) (node (lf 2056413) (lf 7969903271426765963326) (lf 2056413) (lf 2056413)) (lf 105559156588555)) (node (node (lf 846771849111306380) (lf 112158642372666) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711950553) (lf 1130522264866586662) (lf 16711950553) (lf 16711950553)) (lf 3309863) (lf 1032244))) (node (node (node (lf 9887797105876965343236) (lf 1035922479140732972) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106115691323553) (lf 112157300310092) (lf 106115691323553) (lf 106115691323553)) (node (lf 65427989127207) (lf 1130514570432561222) (lf 65427989127207) (lf 65427989127207)) (lf 3359083)) (node (node (lf 14563844233) (lf 8456159284) (lf 14563844233) (lf 14563844233)) (node (lf 57730333745161) (lf 1103475376321282056) (lf 57730333745161) (lf 57730333745161)) (node (lf 111830139851395718072385586) (lf 855785095410728998) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008900883859898412)) (node (node (lf 10773132750418740527108) (lf 1008918473160097846) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1744981) (lf 1103472079396962336) (lf 1744981) (lf 1744981)) (lf 17249018049) (lf 116554273030155)) (node (node (lf 16040468655) (lf 1035953265466703930) (lf 16040468655) (lf 16040468655)) (node (lf 6241869909) (lf 1130525563669954602) (lf 6241869909) (lf 6241869909)) (lf 3424565) (lf 737338)))) (node (node (node (node (lf 1597579) (lf 125357748158536) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 8265096213702441074752) (lf 3691421747) (lf 3691421747)) (node (lf 15034212558) (lf 1130525564072607792) (lf 15034212558) (lf 15034212558)) (lf 3522881)) (node (node (lf 1695919) (lf 7527136367765052981292) (lf 1695919) (lf 1695919)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059760200) (lf 855785093397463048) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506553)) (node (node (lf 10805747853) (lf 1008918473160097844) (lf 10805747853) (lf 10805747853)) (node (lf 1679437) (lf 1130491476795719692) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 7969885246033140170794) (lf 8523817079) (lf 8523817079)) (lf 105557411676171)) (node (node (lf 32438747504683) (lf 125351439925302) (lf 32438747504683) (lf 32438747504683)) (node (lf 14967054535) (lf 1130496975964553252) (lf 14967054535) (lf 14967054535)) (lf 3227913) (lf 8456585227))) (node (node (node (lf 11074084997) (lf 14228111444) (lf 11074084997) (lf 11074084997)) (node (lf 16711688377) (lf 1035933475868033088) (lf 16711688377) (lf 16711688377)) (node (lf 15101272225) (lf 16443179112) (lf 15101272225) (lf 15101272225)) (lf 3490125)) (node (node (lf 1319057) (lf 918828889097732140) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 136347898544218) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693645) (lf 7453340366678639755276) (lf 7315693645) (lf 7315693645)) (lf 3539327)) (node (node (lf 6375596059) (lf 1117019159478976564) (lf 6375596059) (lf 6375596059)) (node (lf 7449731143) (lf 134699570495500) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 1071961177267748926) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6040272907)) (node (node (lf 59926403964941) (lf 1008916274136809530) (lf 59926403964941) (lf 59926403964941)) (node (lf 1549291054346960968) (lf 1130534359360454692) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3277077) (lf 442420))) (node (node (node (lf 1188989885118226438) (lf 136354877866086) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 96114251522628260181950494) (lf 9150611991234194735176) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 107598678076773038304280612) (lf 1130534361105285182) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408225)) (node (node (lf 1220745) (lf 1035922479409578028) (lf 1220745) (lf 1220745)) (node (lf 15503843527) (lf 134703328747588) (lf 15503843527) (lf 15503843527)) (node (lf 17181819056) (lf 828753601907441700) (lf 17181819056) (lf 17181819056)) (lf 1138794)) (node (node (lf 2886000675) (lf 1035933474257109046) (lf 2886000675) (lf 2886000675)) (node (lf 1843405) (lf 1103478676064174106) (lf 1843405) (lf 1843405)) (node (lf 2105533) (lf 7969903275824812474438) (lf 2105533) (lf 2105533)) (lf 1116998270033264704)) (node (node (lf 3288719399) (lf 1117009263874179130) (lf 3288719399) (lf 3288719399)) (node (lf 51133398278171) (lf 1130534359494672422) (lf 51133398278171) (lf 51133398278171)) (lf 3244331) (lf 13690830902))) (node (node (node (lf 13758505101) (lf 900814488306368556) (lf 13758505101) (lf 13758505101)) (node (lf 9445602264933595480224) (lf 8486511192379956658252) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 1103512763877933126) (lf 61029808136231) (lf 61029808136231)) (lf 3539307)) (node (node (lf 14564139169) (lf 116553870164020) (lf 14564139169) (lf 14564139169)) (node (lf 14564270277) (lf 134702523547656) (lf 14564270277) (lf 14564270277)) (node (lf 2007251) (lf 972878685722574886) (lf 2007251) (lf 2007251)) (lf 94566456066059)) (node (node (lf 125905692565637) (lf 1117004865827602486) (lf 125905692565637) (lf 125905692565637)) (node (lf 51133264076869) (lf 1130500274231050272) (lf 51133264076869) (lf 51133264076869)) (lf 3162371) (lf 116556688949259)) (node (node (lf 12819226791) (lf 126452293746746) (lf 12819226791) (lf 12819226791)) (node (lf 6241820749) (lf 1130534359763107882) (lf 6241820749) (lf 6241820749)) (lf 3359031) (lf 868410))))))
set_option maxRecDepth 524288 in
private def p23092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144474a4e2b89a638aa755c25704d93aa60f881b29d4f1ae4304c6ab0c11178634185e09d4b02d40e6821c9d471a6430e41f982d207e40d94ea185d22da274fc1f303253a7629b8e9b8aa61a5c35586a89d33053c13e45958b2a19226f5c1f31bd53a5e24689fa9d2b147c29b4e719ce22f1a329c6ab0ca53a4e1038e91898a137a34cc69b0d311fa63ff88651d22096c3f44e918ffe21942a287e9044a149c11c86010d5618241234e8f9bb22d92321c6ab0c853a361e684409d17145c110822a9d1337645b345eb8356177c2ee86930d4a17542f58e879bf609641074e85844208a2741cc4f0676317a740c2f5005a016a73fc22504b6091a35ac6b70d6a375273ecb5d09562db26cccd9915d51056082841516e139ee1a480a09cf307740ef8bc09cef05840c04e6f8a2e39ba73ac20304cd39be1108e6e9caf12541a58e569ccb1a8c2ed4b47968e39945934e63867e0cec19a8e6d1c4e2ce417e8ddf8076377a6ffcbf106962fba2c0c05103c6024c2d785810bd2098c134820e973f12ac4234b4b863239b418f802700ed2d1e0e081b9173d13266ff826304ce09a40fd84c901d639aa264cdd91c4a13245bd80eb01c22be45a581451cc6167e2e684cd8d26167a264c0eb01c213242c0859b0b9205145768e63168d132602881e30b5e174c0498e3d099213344324e6380a2398a738c58b03c6388c7398e711cea37646ff8b5b04c62de4134813701d62bd40278e089ceb01946ec8b5a9ce302bc7388b789ce70cec19f8bd506962f4a738c0ad01f62bd2737c2291b86091a303c6b70c0d39b6038834b06320cac59a4e6b815e02b45764e698a2e08a46e685369ccf155426f4e65836e2c8a731c02900ad39865ea847f18ed397e35285a89bef37dc1064e5d9c0a2c926c2cb5b16da11fc1a58b6a8b3313dc2a98d850d1515be2cc856e8b0f14442cc8dd48b070eb45fb83e7027e01a40288dd90b06024c0568e4f15f1160e03480510b6216cc2c185870b8617540c7800f0215396e35285dc9cb3055c1404e5797aa2c3471e80ad1b59395609b809300ee394e2d786a30b4d394605481c10419393e2ac855701ca393606f812e9c0b0d0c7024e2786760cfc63b45918c6a024c2c885b88b1f174c2eb85810b1e166c3198e269c97161c724c5b30125391e04985af0b6616042c3859b0c5e389e713805a9c8b1a4c3174e4380a2014c5e94e4182b206ca71fcb931bfe30f271ec15f031d38ee23f8e3a9c0b01ac7024e3b85160b6a71cc33b067e38de60a834b182538d61a58c789c672dac1a58b6c9c6316a435285ea9c5f01c4716c343014138ae2828501068a122a714c58f0be1389e00382d49c4b01940338b5c9c4707fc1334877898e21da710c0571beb024c6fa859a9c3f068440184c70ff90b2617c82c89c3b11bc16d4e1b9c1a172270cc27304c5385e0fd82669c2b07d41334e079c0e174a709c6a30ba5384635285c29c1f15640ea81d900de07ec0b181b29c1b1a8c3154c4383ea09de13b82648b17162c6214e0b8b92051a704c145012637d42e4458b84ce076c0fa8c2704c609a413a858b172d37f66ec812e8b1702bc6fe81450b9e162c2f7820e9c0f1a8c2cd45bb8d4a16ea702c32b0631380e35c8e018d5619e20c5c5d70126163c2db4183830600640c54dff84ea098a6fec1371bb22dd26fdc15f031937e61058df7812617a46fac6a30b5d37ce20f8df1884205226f7c33d067232041a58c889bdb07fc6f5c161032537a60b081949bcf147c2b68de59afa14d26f1c021030137860208d949bbf02c40304ddd8a4a376e2b685998d6a1664353c6a70aa5376603681109aff147c6bf4605840609922cbc5970c09370e6e1860680ff093c205807e8b2b165434f4dd78a42126c29a4dd58a3e371a6decdbd0c0d373634b85f58d5617d22c9c6990b261874136442f8aa610bc6e686a88cbf197c215453d8a3215cc29e4dd382ce008a6e8c5270add186613782390c3217fe35b85fe9b9f10ac3218dcd8d56197a6e5c14d01ae04ba6e4c51d06e20f2420480d70725371e2a3856e8bef17dc13785930c39371635a8dc38d6e17ca6e0c4090acd368e2a98da30bed14e628885388d1f1a3c27b46458d3619126dfc6550cca183a328c6b70ca136f635b86949b77146429e4db98b26180c11c4db78d3617da0a9c21b0426028203fc15300fe04c26c3c50509fa361a6dac1f90359198621586990d3619826d9c51b08cd36c62938259046d36be0fd81ac862b0a5418a434b80e20d2c14a831c9b5b08342e986a30bd136ae29785408c271a8c3094da98a620b826d3c09d004536962a9866b1b471a6c356416782ca059c2864da18a5e14f26cfc355014136766c98d988cb31a8c32c45438a32150a6cdc0b900c10c56038834b062910de21b84330acd366658683e716253636038828f1b19365e1a282f9051a0b826cac0bb060201826c9c4391b230d1c20f4d8f868a0bf41704d8d86520d0c18a4d8b8aa609b435486ab0c35362620582510acd361e127840b0acd0fae1fc854b061612ec1f585530ca2361635b86a69b07144429b845f1b031a5c334c6ab0cd1179e0e285530bce1a2435744038806159a6bfc5370ada35f634a8d7b8d6e1ad26bcc201032535de28885230a7135d61b980229ae7144429c84e9045135c62a6822504aa091229ac5110a69) (ReplayFast.packedGroup 6 0x2b404d81f917aa32240fd8c4f0ad2177c23a8c868bbf024c2db865d0d0a13420ddc10707ce32241ed83e51bde04fc032804f03762fc40f485df1672313c63e80930b6216d435286830bba185471185ea98fb02ac0568f3d17192ce65f882430ad21d4405080c11e71177e08383e7191206ec5f881e91bde04fc032804f0bbe024c05580ad171a30546218c4f048615a41a28c771c56321c23989fe8bbf041c1f381bb17e2318c2db865d0d0a32240f48def0ad20d1463b8c8909a211cc64341bb820e0f9c6448def027e019459c81bb0bbd2ce605680a5182a3b1459c4c7197aa160460a45eb8bd6318e1338c4e8bd72f540af81e915c204fc0328545048615a40d281ab04be12f425482328bbf013c03781f903662f54010815902c607b45d78093005616bc0c586a308de3bcc73041bb813a041c1f38c891bde04fc032804f03f206cc5ea816303da2ebc049802b0b5e1a8c2cd8056820f01940278107037617ac038834b069e395418e8c7917ee0a3c636802d05d2381459e80a5179e076c0fb8201183e2f640dc815f034a016c26685de979f0d3c2d445eb8376041c032804f190a2f3c0ed81f70402080c0fe8c1f17b2315c5fb80ad02be04f46318c7918e20c342f58a0298e3013c049818b0b5e11bc3518d970b3631b47408c9698c70cdc0c58479192d2f3e1a481bb190a041c03284db183e161464b8bf7179e04dc5c980bf0d9602825e7c1dd015a135c237804f165631e476d8bd902be38f40c585d5061a1a4c2ef81aa965702b419b8f148bdb09cc61e41bb80ca04fc2f681db03ee080410181bb1e46302c5e68f4118b506ee2f6809f01360f6c1f283e7027e041c03281bb06960c64194835f06ba3cfc5958c6305ea31f2595c2ef05d231c223bc04f067a392c23b45db815a02945954477809e18bc2ea82d505d238f45e7447187ce04fc032804f164e37fc5f680a5004e0cf479841bb83fa08040fb81db009e15145708bf1182a2f54056815f09aa321c7a08c771b2e319401682f500b6166c35185d30bb638f40c681a508ee11c411881ba9e8302b419e84791e293cc61748f2b9e62024a2f8c2e91c8d17b61f3813f00ca013c795834909ae136c23785850b52313c5f88c1504ca02b40ee8269041e17b42f886930cba17542db8e3d01262f5419e8edb18ed3cfe4e38411137d3cf66218c149e570f9c083834909ae136c23785851e5616a479dc34909b6161479c80a1182a156479d4f2b87ce04fc0328dff164e3cac5fd833d014a078478a4f3b80d62ce40ea81b90ddd3ce660a8bf104a615642aa80bf016e2e3413f8f0996720754729c1b91e1116a60388f3d063116162ac806f035e06cc05081631e71068e00882d2820f041c0d18e7518ad068e2ac824317ee01bc0fe81af0366058c1a48f3a820f394c0838e751e45041e72983e7020e0414032804f05a20cf479f83491cea3c2c62780a5004e01c418c831d063e0a0c03b85ab0b521a4c35285850b6200540d180929e7f0d2479a8bf117d601c418c82031e7b0d840504e5387ce15641218e531e4201bc0fe81af0366058c72a8c77068a3cee05084db1e7302dc0ec4e5580de07f40d98021069e0c72729c24307ce0414032804f05a20cf472a80bf06923cd45f88b2700e20c64052802701420c7c03b81db1ca5395619e82d107ce019402783491e6a2fc45bd8b2700e20c640558027063e395479bc1e11e553cd61a485050a0201bc0fc81fd1e67124426b4f318b66133402d4f2f9db6136c6094f2d9c0a2cf2785cc57165e0f9c7854b2797ee2c9c1f38e0517e13cae26d8be49e53090c0874ed98ad23b622dcc5b901253c9e75e8bef1db63c966ff833b17fd3c7e76b8f1e9e47312c62b834b07ce313a790cdff07ce2fda78fcbeb03d2317a78ec56908353c6e18f83189e331fa473e8b74862712ac1894ed783ce3b5a767c5b30d2618bc1418021009e0ba476782d49e2f15642ab8130861f079c12180110026043c18781aa9e2b0bbc723c04f1c8d3c4e16982e918e53a86141828f1d420b4a788c34b19093c3e0d5800f021106ee0dd85989c4f389c640833719113c362d780929e1738146274f0984d6090c4444f079dba07845f54e3386720cf47194f0586720cf46278f038696312a780cf0103da07bc5e64f0197be07ac62f4eff9c0a2d0a71ace3519093bf61358a309de7166c7794efb88fe38f2768c47f1da13bde2558ef6846708cc11885989df312ac4f3418b8316063a77bc3130022042a77ac4ab17d53bce17082e300b51a36355868d09ed3bc612b87d8932b265412a825913d53bbe4ad8a3104b626ba776c04f1dd700ac02b4ee9899a17b2773c1b51dc53b96027805e9dc7009c03a4ee188de135a5dfcbff1d762efa76fc07516493b760f381dd18153b6e24484d69db312ac6424ed783de2ffa76acebd0aaa137c2448bef18262e2c62581e7015a3b4e135820e9da30ba416a4ecf88de0652766c08503ad37be1a08dee932b265412b894a8bc719742f14ebb82c63aea313c6930c4d3b2e0c181871d93058c0ea4ec783e22f0231ac6170c693b1603581c9035d394e72980929d87058c0c04ec18b62024a75fcbe50486302a75ec06f03f13aee03781c703613ae62cf81449d6f085c0ea4eb5809e029403a80591d6713342d54eb184860692757c1f504c93ab603381a49d2b)) (q (ReplayFast.packedGroup 6 0x7bc0278093075a01bc2d786a30bd2166c6098b27036a06c40b18eed17592c9e0f7820c95c307bc032813d009e024c2d986930baa18bc1688ae117aa39840c7801305b52b86032804f012616cc349862f051611c4570809f083e0b4c1768b23886a2f5a570c06f0b5e1a8c2cd804f0366058c7758b9a88e30a2c02780930b661a4c317847093ff01bc032804f012601ec0f88ebb07ca06bc0d981b502b227fc5708ae386a207fa570c5af0d46169c0328bad166a00ac03a49ff80ca013c04985af0d46169c4ff802b1dbe1606027858093ff16bc35185a700ca3b8c591461583de019409e804f012616cc349862f17e22f0430a89fb875a2fba30ac04f1c7507e603d81bb191207e42efc3ad1c4d07e65ff806f03f2094c780813d00ca013c04985b30d2618bc2ef85f1875a32022efc28b0bbe0bb464985ed868e10d420f45df809e0b4a23ec5af0d46166c7768bbe837704f4032804f06aa11f475e82011db62fbc2ef81bb0c5e1a4c2d98f37012511f626d85a908fa17ae1d685df820e3cd45f7410785a20cdc08345a983c207ac5e3447d86aa04f4032804f012616cc349862f0baa06ec1d68bef08fa07f477044a983fa161223ec04f17a62fbc03781fd036605640c741bb86aa107c02781bb05160b6c169846f05da135c0fe83e9886a2fd20ddc2d1020f3cd45f8407b820e01ec0dd834b18f211f4254847b18ae0fa409b8e3e87d332641f481e9067e0194027815f0b0311fc0c5447b8952019409e847a89530294796447b993207a41a58c79067e01c402780930b5e1a8c2d3847b183e38141a18477167911ee1a5847b193231e419f81e9009e024c2d986930c5e16dc64c8c79067e013c5ec847f05b111f6083807b193206ec1a58c79067e01c40328bf703f22f640f6847f0952385c62b813d08f912a603d8bf7037602b425481f1183d11f623d834b1c8e31e223dc34b18f20ba46c68c6c8377041c03d8c990a0a140464281bb014602ac05680a51726307c59e8c4300d6315c1f28bf70956090c23d81f301420d1463c848b192e11cc4fd447b99322f6423d8475192d11ee28285011d2d105623f89fa87cb07c476241bb820e01ec64c8c85067606ec62b8e1717ee12ac1f283e99c462f621f2c10700f63264032810307ca307c4328581082a1ffa1f2c1f50bda09920ddc10700f6326419d8065009e04f40f780930b621a942e185dd03763af45fb84ab04863c3a0ddc10700f6326419d8065027a013c0f780930b621a942ee8bd903762fdc255824302be06aa0ddc07b17b2041c64c833b00ca04f402781ef01260f841f481bb07ca307a238c47f05b50f9603781ef012616cc34985d515c615146fb81b5036205640b1818b031a2edc23e847b0462070c2cc41bb80de16bc35185a700f601940f88ec5035e3b9c59e407b820e06ec03d847107ca16a40528e231e1516a603d8107037611c41f282ab03d201c46f7813f00ca013c04985af0d46169c2ef8e23181616a47854477837211da2efc1bb08e216de0f9825c87cb04fc03283e503e6177c03883e5013e0c7401081f303ce37bc02780930bd616dc2b4865d0d0a134423781968bd737bc0f3804f012616bc35185a7184e01c477f85a983720d0c23bcf1b046511c603d81bb020e11c42f88477014a3c2c0fa85de88ef041c0dd807b08e217c41558071013e0c74147828303b60d2c6f7813f00ca013c04985b30d2618bc30a81f50b5211dc23f85ea8c2b041c155804f1e462f347688c468be301c404f831d051e0a0c0ed85010696141424a8def027e019402782430be2024c0528e6d1dfe15a44ff847f1cb917c62f88569100517c62d986930c5e37bc0278f13190117ae7388bca8b530aac6258bd30b02304a12ec07104b911c60dd83e5868616a212ec34303ff0304050407b80f607fc75e8e2317d507fe083807b055606ec0388def027e01940ff825d013e076c0fd81f1063a3c8c5e68c0b051e11fc05685f1188d09760ff81bb00e20972155c58b18bd07fe03d8beb04ce041c5ff8bc103da06ec038809f063a0a3c238407b837601c40838def027e0194027855907ca027c0ed8319063a0c7c010801b05060a3c03d8ebd03e63c845f68be5005a0ba40568b27012601cc2d781d50d46169c311807905562d1c22b818480f706ec03883e5013e0c7401081db03fe07c40d8807b0bbf38142ed407b836a041c0dd834b00e20c741478def027e019402780930b5e1a8c2cd85eb0ad23814032804f012616bc35185a700e20c6418f807b16962c9423f85de8bd7013c6408c73005a0ba402d41ff83fe029459343e5837601c40838def027e019402784a907ca3af47908ed7012636341a18bed1d9e0c72254c071014638b21f2c1bb00e207fc12ec1b300420d0c18e4233804e01e20ffc1071bde019409f82531e02013c04985af0d46169c0dd8071164e0d0c0138f1b00ed06ee1f381071bde04fc0328c89037608cc62781ff03ea31f4638423387ce17ac5f881bb03b6041c6448def027e019402782430ad208cc0f98c15015a024c2da86830c2a097413583e48467041c1f38c890bd62fc40dd81db1bde04fc032804f0466024c05583e5971a0f6e0738c3484670f9c5ea85690486280c25484a315c20f6c1f2813f0a8a16d434186150466097a2f5c1071bde019409f81bb03b6013c1f381f1182a) (q (ReplayFast.packedGroup 6 0x2adc4f280a103e22fac10881a1119906960c88bcd00ca013c1a183450692313c6258f0105560a2c23f80930b661a4c31782d505de316a0c8c07b0322069426d8b25875a27fe08185590aae27fc71341a5866a136c6f78c99067e0cec7888c68832306441a3813d00ca013c26d8f01012616cc349862f034a2c8c2d786a30b92107c2108d93075a051c5c541a5883e013c2f88435167206920c8c07b0322136c5928bd917be15a406089eb0f2202841218ec6964b04f4032804f0322136c78080930b6a1a0c32d807b16fe0d2c5928c8f0486279c76c89ea991f2f4c09e807b1e392dfe03d85050a0212546348b7f08fe279455c82430ad22f4e5f68bf683230d247808191068a19e20c8c13d00ca013c04985b50d06196c03d85050a020b4424a8bd3027a019402780930b661a4c2ea809f013a01ec592847f13ca2ae4121825b0ad22fdc7208190964b04f4032804f012616c435285c300f62c92641c06f03e2028218cc0710631068e0d1810e98d331e4640856913d6090c5f78bed83e22fb2631c04f012616bc351859b00b600140c54c31843202825e9cbd91e3a2f7a5bfc5b10d4a170c09e807b00ca2c9623e8b1f8486043233cc07b18f232042eec56910950b665e083e51649069616882d305b20a0c1458c5f1cc23222082cb2f07ca2faa03dc07b034a041405180ab015a02945fa8b4b163e07d403584c9868e0282082c1051c461772082c10500f62dfc2ee86791b260eb45e98b8b182604dc2648c308cf3177403d8679020615642ab8d9303ea03045e7c0a100d604c25bfc1a50bba39d415545dd820a01ec0d281f9875a312a082c07b0cf2107c0d28065009e07e408285dd0556388c19f8c0b18d22fd40f182ed026e001a2eec07b034a019410084d70bba11bc6c98bcf176e39d46058edd18b62cac627410583f20b4433c81a500f6019402785050a022dfc1558495067e2c8c5eb862f0d2616cc0498137020a364c5bc847f0ff92dfe33c82d118da318c19b807b034a040c2ac855716fe080c638c9ff189d2dfe1688b7e98db141428081db1e65318e168807b0cf2107c0d285050a02318c1768c6904063cca634c43518a5318e168867900ca013c6318007812616bc2d986a30d26166c31782d3000e016a631c1a500f604dc5bf820317eb364c5c34b7f8a0a140479941f985a201ec33c81a500ca013c0fc85b703e6364c26d82ab1c4e17740f48bb701262dfc6314bb7826e099c5c34b7f851607cc02785b30d2618bc16d846f032a00740608bb68bbb3af41338bea83f30b4433c81a500f6019402785dd05560cfc5fa8b230c5e1a4c2d98093026e07e46c98b8d170e07d412e41f9834a0b4433c85dd05560cfc0328bf5009e01ec591862f0d2616cc0498105026e040c2ac8557060e2dfc0fc8b4296470cfc168841f009e2c8c141828b18be398435c82d898bf01c418e4bf583b607a40f68bc117db01bc0ff4b23867e107c02782d305b60bb423f8b2297af078c0f68bc6977f131c4e841a580f606940558bbf1b260eb45c54bbf80f6069405580a5163e01ac0568b4b1686090c0518679176e38145bf4bb783e6028258fcd93163d2dfe16885050a02177424a8d93171a2e5c5bc84ab08292d2e6c98b7e9687364c5bd83e5163d177e5ff83e5168517762828501169512062e185dd090107e603985de834b07e40d24bad84022f3a5cdc071069a107c1af831886130bb41748c6883f301c403d834d0632040c2ac85570656177a0d2c1f900f606940a5830917590d461008eda861301ec0fc81a5066a107c1218309061a0d7c4e9430f84d626d20a5c335083e1084121813d009e0b4419b8e270d72364c79d8b8d03ee3054135805f0b3e052a0d2c1f903ce04f403d8065009e024c2d886a50b8617740d2830f09022eb2187c1a503f2079c032813d009e024c2d786a30bd2094c03d830f0be22e6c1a88bad875a31da5cdc20109ae2e6c6c98ed4973707cc1038f2e86a301ec187841f03f2079c032813d009e024c2d986930baa16c435285dd0486094c2ac8555166a057c0d5830b06a2364c1af827f13ae26ac12c8dfa968f013c237818a86a3136c2f8430f86a20d5464041a583f2079c032813d009e024c2d986930c5e16c435285dd0b86090c03d81a5090219e420f86b9061e0b4a35cc2ed086a320a187c5c3061d19e61a3807a861f019418744818486079c09e806509563c3a187c011021106960fc8243034a0c3c64482011e750c3e0fc81e700ca04f402780930b661a4c31785b10d4a17742e1807b061e2e6c04f8201168e107a0d2c1f903ce019409e804f012616cc34985d50b621a942ee824300f610342a28bad17aa057c0d581a51c7a12f422484af090219e435586b90ad6200a5d6c1f903ce019409e804f012616cc349862f0b621a942ee85c300f60c3c1a3841f05a60bbc1768435191d2e6e0fc81e700ca04f402780930b661a4c31785b10d4a17742e1807b061e2c9a5a5c1f71e652d1e169843516730bb46494b27809e0d1c20f82d305b60bb423784d7086a324a0fcc07b03f22b8608185590aae27fe70285df9b2604c20fcc07b0376177c0fc81ef027a01ec032804f012616cc349862f13fe3af45f889fb07d33af41458347009e107c16982ed07d127fe0fc81ef027a01ec30a89ff15c201ec09e8065164d2cd61d68bd2964f) (ReplayFast.packedGroup 6 0x1ec2828501040a27945e0884b108e131c422849505a2160c6ff42058006043e04f8266821b39d4001c1a3032201ec032804f0b6e000c75e8f07012616c435285c30c720434102820f021e0aac625834b1dee313a087c5b7021d083e102810d0b6e019402781a30322000c75e8f07012616c435286390b5e1a8c2d3807b16fe0aac59c8c4f00e238141a18477165d081608685b700ca013c0d1819100063af478380930b6a1a0c32d8beb040a2ffc03d89fb1e3a2e2a102c0031d7a2fac0868bff0b6e019402781a303223c1c04985b50d06196c2d886a50c7201ec2ac8555132a3bbc13f8d931e3a11ea086c5b700ca013c0d1819100063af478380930b621a942e18201021a08141a484d706a211bc6258f1518b5081603d810f80ca2c7a086c2011d7a0d2426b835108de2fbc78a8bfa800716dc03d8065009e132c78080930b5e16c42d986a30d4a1a4c2cd85c30c72175408682050006312c5e682ab0696313c71e831308de0a1c6cb8c46800716dc032807b0486043c001820b809e015a102c10d0b6e019402784cb1e02024c2da86830cb616c435286390b5e1a8c2cd81a3032201ec1028c4b156e2f345f5834b0b0a313c04b820b1b2e311c016828700b60c4417182f3063e314c1b4839f0842105c62b420b80de11bc5db4205821a16dc032804f09963c0404985b50d06196c03d820517be2cd45a34205821a16dc032804f09963c0404985af0d4617a40d1807b040a082c237847d1096131c4f38257041d11f6032804f012616bc351859b190227fc6cb805b18e60bcc5934205821a132c0d1819100f615642aa820517fe37fc23e83070c2a2e2c2b48791014202fc13f8efd16f5082e03780930b5e1a8c2f4818b02b226540d881b5041504362db8065009e132c78080930b661a4c2ea85b10d4a170c3c2810d04862f3477d82aa821b01ec032810c8f0b132c78085b7034601940278785179a2fac155806f08fe2ede0c58159036206d46fb4b479e3a2f623c2c07b099616dc032804f1e02024c2d786a30bd21e140d144cb8b6e0644032804f09962edc76e80930b5e1a8c2cd8bf518962f340af8b471b2e311c7408c5a97eb019402780930b621a942e1807b163d2f5e02780930b661a4c2ea85af0d4617a47434bb7869206445bf84a917d52dfe2db81a300f6019402781e1012616bc35185e90f0b265410745b7827a04dc5fa87848997132c0c88edd034601ec032804f012616c435285c30b6e2c7c5e645b78b661a4c2ea85af0d4617a40278e3d08f2083c4ca8c5a89970b440d183491e6a31b45f5813d0b6e0bbc5fd41a3832201ec0d184cb184e17b46098e3716470d144f28b9f17c927960fd85848bdb388c5e38c270a0a1404168847f092a2112265ce7503470644032804f181604f45bf8c2703de024c2da86830cb6068c6098c0b184e04f403d83ad1e3a307a0d1c191181604f4032804f16fe309c0f780930b661a4c31785b10d4a18e403d89e51d7a2f940d184cb05da11ec2f68c1a93cb309c4f2834716452dfe0c88c0b027a0d245bf8ebd04023cbc5f281a305de308a5bfc1910692302c09e807b00ca013c2d480930b621a942e184a91d7e0432593c3a5192527fe032804f012616c435285c300f6000c08549e585a21404282849518162f1c6138c1f0f1315a423f8ab88347019402781911dba024c2d986930c5e16c435285c3033a01ec75f81a28b6f019402780930b661a4c2ea85b10d4a170c2d786a30bd2166c03d8bc117d6016c0018005021e063412a820e8997302c35c8c2687d33c045eb858a83ff016c2cd86a30c560b4a0c8c07b040e064475e81f303fe0cd41f48f271e5e16dc15580c101421e4426587888b6f37bc03d8b8b048627fc3a08ae287d307cc168825d09b6389a0ffc19103e607fc09e8bb71886364c3c241ff832207cc13383e9032207cc75e820700f611f479789e518d207fc2db49e58556030412e89e5014116de5ff8beb0ad203043c880a088fb0d1c1a4847d0b6e2adc35c8b8a956f0d1462546b9848615a44f545b786920d14640447d868a2fba1f4c19103e6099c0c881f31d7a01ec032804f156e136c78f80930b6216cc35286930c7218bc647847d16fe11ec20f85b707d21ae41458b39164d11f6032804f03223af40f98ab709b63c7c049807b08fa07fe121874103fd2ade0c88ebd00ca013c55b83491e3e024c70a834718ad38562d886a50c720d240c88ebd068e11ea55bc19103e63af403d8065009e0d2478f80930b621a9431c8ab7191f2fac155825d1672313a4f2c9e5189d31a60f98ebd00f62e2c2f885b713f6090c4f3874109562b8c63b4b8b98f22fdc64c834b04863be46424b7f8b661a4c31785b10d4a18e42e181911d7a01ec032804f08f616dc16983e900223ca223dc07b00ca32645fb847b190a2ce6145831287d316cc349862f1d7a0fa45f84ab780ca013c04985b10d4a170c03d8b1f08fb16d4341865b00f63c7423e4785827a04fc62b41e583ea09941398c431705064670a8190834b07946fd419180f6064406081a5066a136c74187851e0506960c880c100f6069462b834709b61e140fc41a58322030403d8065009e04fc0d284db1e020aac04985b10d4a170c31c878518960d2c62789e5014207c477b8bea93cb01bc77a87888f0b0aac5e685050a020b4423f84950f0a)))) (q (q (ReplayFast.packedGroup 6 0x2c473d42d985fa01820ffc55903aa000c57c81ff15f9052602d800302922c3416c80fb18690b665f8824300062c3460a85590aaa09fc5c6826b029602c401d820506aa0b4620f836300c108164d789b90aae155464284111d1a26c20a5cbf1182a1564784414980b605240a580e5040908c607d8c3c840b364c0018d990409052e6c98bf707ce07e400180fb15f105261a4805b0b5204f403285590aaa09fc0a58bc1178e2de4121826b015e1ccc4da89af061a0f9c0498bd90b5e107c35184210b9205220a5c5550ab2016c13f834900a2052c20f8f170462090c1688e4f086a000c5768b1104d626d44d7830b13560cbc1ad8b0713520eb41728b0a85a3016c12ec00315fa03ac60342318692107c21085a917ca2dec13580af027a01940a485cf0d0616d42f5809283ff000c5768e5315cd052e2aa855900b609fc0a581ff07ce03ac61e420f87ce07fe07581f88297000c57c8afd15da3664121814a83f315642aa827b0625062e0618108820f000c2ac85571632366458986b915f20f94098405b820e000c581805b07ca15642ab818a820f016c03781f1020e079606083450141041e02d806f03e20444083418b81be04ca088c0c10991041e26d81070a02141424a800315ea2c645858d990f122c4a083c5010a0e03b41d9408f8006393c581405b80b6136c78c808f01ca002c047c0030a0a140457a8b03161a2c6412184ab13ce36641d68495082a2c2a02dc05b00bf000c0728af880b7000c57c800b8ab2155c72640038016388c6ec800b0006016c70b8b5c80b7016c001805f06960c1c00587e90a0a1404047858b092a361470f87b71c0a383a047ce750015017e6ec805e80f71a0c2df405f8016385c0058e7503c9016e005800303ea09941398e8e8017000c0058e88804b0cd419b83511895002e0888003004a002c75e8191175a016c09c807b069a107c6ec843916ad016e1a5800303f2000c0278dd916c238945ba80ad067e024c2d986930c5e0d0c7508c5e801700941a58003009e002c044808f00f60d3462f8283051e37641d08b6916d60c2401681fe801700941a5800303f204440128dd90b52016c1838003009e2dd45b08b5b1b0a0cfc056834318be0a3c5b482e918c6163c005818e80b70d2c001804f069e395462f828f1bb22da45b08b6b16b62d7401682e9015a016c2cd86a30ba6041c71e402580be083c0c5805f02223c046ec800316ea07945b08b6d16d601a419d8025075a01ea012c0ad009e024c2d786a30b3602b40378003009e3bb402b8b59004a00b40b18023051a2da20c5c05f0316083e75e8dd903c906ee13581448317017c0888f011bb20b44713800316ea2db45ad81bb00d2000c5b080ad08e1017e001834900be062c1a881f99bb22daa0c5c05f069204446ec85a900062db45b58b5b075a000c2548b5d02be1fa425384ad00d22d840568adb009e151403d8b711c66062c0498bd70b661a4c2ea8df71bf60684294823113d60f8c1ec859880bf37641a4811100062d845b681e100d2017c10084d708de2dcc59581bb827201ec6c98b5680bf0a2c19b811100062d8405681bb083e017c21a8b6e80bf013c17682d30c561a8c2cd805e8377000c5ad806903c201ec5b88f4116e5064676e8f0717c904460018e8909b6044475e81f31bb206ea088c003032207e4038834b02222daa0c8c4db1e020644001804f041e0c1c038831d00420a0c6ec8b7516b6361419f82db0c6619742eb8ea90006013c71e8b5c841f136c7808dd905a2389c001804f16ea2d6c5b681e508fe0a2c75d82db16b218cc0ad865d0bae063a0fcc4db032237645f681e580063c620c8c191013e136c75e81bb013a04420ddc0030fd22dd412e8e7c8323000c1a3809d032204441a28b6a8323027c12e800300f6136c7808dd9066a027c04e80030fd22dd45ad8b6d1cfa01a41f281b3163605640528580820f11e45b941059c1a166a03dc1411bb22dc2001c07b0006028c0568105020e176c0358e0518fa04342c585ed1646304a086c2031cf5041e082800301560792082c10500f6000c0528107021a2cbc1558e05173e313a086c07b040a041603d8003015a041c05581051696302c61385dd183d041603d8003014a041c05585df168604140868ebd0bba2fda086c003014a0b640558b43020e177c03d810d0bba2f4a086c07b020e14142808345092a19e423f8ab9021a15a41778c96821b0d6452b4107800602b403d834909b604341028c0a800701ec0c88003066a024408381f90b16388c0dd833f13ca083c79241f99cea041a0a5c26b135d041e001814b020e3c140fc8c56840b090c3fb4107820e090c03d87f6829708140838003020615642ab8337067a052c6388c568297000c19e8337032201ec12183e91736052a1f4c19d0ab2321470281d5167a06e444742058322000c1028c131c6e0ce41d68c1e8627265477742058006064419b833d182a2e6c60f41078006064403d81071bde06ec102833f06762c9471a42058ab215541558c991b2609fc5cb826b101506ee71c8c26820f000c0c881a317d6041c6ff8307067206ec5fb4107867a041c5708bf683470cd4254410d89522f92001c19100f6068c001810d0b16388c1f48205041f013c02a85050a021fdc4258847098e06842558e57108908160c88003021a388c1f4858b0346) (q (ReplayFast.packedGroup 6 0x15ba2e1c1df1e81163e029858e8b83019c75845bf83c23b4a2c3c5470b0d16f60318eb48b6f151c6bf45b58a3236822d9c5191b5508ce03182328b63153473745af8a9a39fa2d4c5471bcd16362a38dd080bb013c02e4059809e016225bc549096d12ce2a484b2896b152425a44b18a9212c2257c549095d0fbe2a583ee88c3144c230410980ca04220c6c051031901e60318078834f019c0d3410b80ca042a16bc05305ad0b5602982d480eb018c03a42d380a60b4a0c7c051031d0c46034831080ef018c03b422d8a2e08b2115c517045508be28b822e871714541c543898a2a0e221c3c515070d08a628b82288357019c0d545378a2214da2b5c5470ad509162a6824487e3152c1f843ed8a960fb2125c54d049509262a68248848f1534123453b8a2214ea1c2c515070915b62a3856c8ae3151c2b841a980ce06a2231c51308c51176289845c88bf144c22f40fb8a3203ea2c5c69b0d1d162634d86028b0b1a6c33544158d5610522c1c6ab0bc9160634985bc87c71a8c1f143cf8d460f3a2bfc6a31e190e5e35183968aa71a8c31b45458c42187a2a0c6210c2114fe31085fc8a57199433144fb8cca195227bc6650c91132e332863e895b1a2433e44a98d1219ca253c6890c791206344866c87b71adc1ed447d8d6e19da23dc6170d0d11de30b862888e31974342446f8cba19d21b7c68306dd11b6341865a88d71a0c32744698d06173a233c6a50c49112e35285d088731acc2a944178d62154a20ac6a90aa50fa6357855287cb1ab42a943e38d2214aa1edc68b09ed0f3e333844a86df19041b740158b1a00521ccc58900290e5e2bf801480af02ac0278056872b07ec0d941a580a206921c9c4091b950e4609b812a86a3145c742431d80de36d218dc06f1b5d021e0358086862f146c234431380e20c5a187c071063506ce03781b2835b01bc0d641af80de06ba0d8c06f03610c3628e83928613146c23642db8a3611aa16cc51d07310b4628e8394855714741c8425d8a3a0e5a118c5190a81083e28c853e840b14b429e403f807e366a0ffc003162507e60018b108377000c58641a380062c1a0c8c00315f9062e0018af48297000c578414980062bb2096c00315d5015e75c8056825701940c54107825a159409540fb879e368205cc0af037502ce2f085c68127016c70c800a811f1a8c2e0405f80c602a40e0803100e9016e0018b008017376402d8ebd00162db478c80b316d60cdc145805f01f63af47128b6716ae04e40598b6b00a62d740f38b61015e024c2d986930c5e09ac2aa855904fe080404781611c3a0652047cb611d7a2d742ac8b5903a206dc3d4405f8016016c75e84db1e31002e02f8c2b00be068c005405f8016039402f824300161fdc0018d9c80bf002c02d8ebd00bd009601082cc8017016c75e8e25011e002c6278e6718162e1c057813700062c0c75e8191040202cc0128c4b00a60a2c04985b30d2618bc1a484d708de316c16a82e71bc2311a005c5550ab2023c13f805b1d7a000c0058b0d182a2e345f8814b04d6090c10284df00760d54083400b80b6023c2aa855904fe002c05c410781760b4205ccebd00062be457e8aed03fe090c0a4826b016626d44d78b0b061626ac58b835d065e26a41738b06811f016c75e800309f6141428081f3011e136c0838b03189e2fac15584ab0172312c2458c5b032a11cc00c81611b2a2e9c2348c4708b62b42083c4db011e016c0f98ebd000613ec2828501020e2c345f88c89048602e463b848b190e0654239801902c236545d7846918ca116c4fb410789b6023c02d81f30a0a140408380b90916065400e8110817302e417e8061002e2b8a083cebd1e3e07cc00184fb0a0a2c6457c833b0956090c24086a50d02041c58584cf162e11bc0ca8d9702c22c1c2338af108b627e2083c33b0006133c2398b16811f023c02d84db020e15642ab8131017207cc28285010076018417e848b033102ce1a9835080b7016c05980fb96ca000c07d8aea80b702cc5b6805b16ce16a45b08b57041e2d9c5ad81f9066e0eb45b541f980d202bc09c805103f1083e02d80b316ce2d6c2d48b6116ae02bc5b68069027201445b88e3303f3024c2d786a30bd23b4a0d1c00301f62c0a059c0b31856000c0758b02816702cc6c980b307b602cc02d8003034608c458941a387ce039c0fc40b380b602cc2d4813d00ca000c0d18b0d17aa30546448b8d00a209ac057820f190a3c5c0398347083e37c42e786830b6a398c049420f971a04f40328def1c1105162e481448347016c059825d0346083c5c1800301d62bb2107c5a9027a019413580af041e2f7c7398347083e37c42e786830b6a024c1d68e42841f02bc135813d00ca0144107833b012616bc35185c9068e37ca107c051015e09ac09e8065068e107c6f885cf0d0616d404983370be1068e2aa855900b609fc0598f1703460b6c16c820f17b10b6e1078b9285b302c401d82db027a019405780510b520cec04985b30d2618bc10782d90676014471d8c7885b7083c64c41a380062c645768d99162609ac2b48a308293000c58c8af915da12ac121830e8167156402d814900de07f40d781b302c607640d180b31cf5068e02d81490ab201bc0fe81af0366058c0ec81b5034616a409e806506120b6c0018af515da39ac028826b1bf10c260018afd05b7) (ReplayFast.packedGroup 6 0x9343774753843e08aa2fdc5fb0d951d46035806d08121d0e06b81328e0f093c035806d0e0d1cf60658132880310044fd45fb847e17ec371473b8a22096c2db470f9b460d42386c6970bea0d42384c44708bd099e04d807104ce002a383c40502ae04c230cc4bd0ee517ee127809d013601ac036814f0c02041c098807f0196035c1f986b31d1617ec29f84f70e0e18643b587370edd1c1e2a685110e751ace2a685110e1e1c1c384870d09861aca39dc4c308711cde1b683868e4f0e1c1b687268e5b0e1c11587238a7e192a390c027041519ce33981d68e3b075c389c017003a061a377c06b00de3ada373c54d16150e2629183888bcb36e435d4323864608e22edc53f162d0e2611c85390647165c35042a7897a1cb2130c02700b23acc11941bf837e01ac0368b190bca0a9c13083230aba157c1c44261854e14446e481bf013a026c035806d04a60984127814f00fe1804083813101960fcc2ed87250e521c8c393836d07720e1c27b86e70e59176e28885db0e121c1c387870d06da0ee41c384f70e261b9e2a684bb082d176e29182250456176c11c46198ee20ee43b543238646093c74c438982620374099432380e2002c2888dc90a9a01ac0378619071209440ea81d70c02081c0b786ef0dce32dc69c8c290ace09b41f9840b0c36362c2fa832306a21c1a381c72507721ca2373c75507721d6a300c06b00da10140a88130871318646e4870307121d541dc83bb0eb60d8c3a943898a460894035806f00da09541c48d0d196e08e40a186010b12041c2fa861d019609b411581b90dcd1c0e6e4872507720eec39483630e411bbe37783b90eaa095439246ef8eb60954394461980de01b46698d13048634ea1c4c523044a095430c42a78bca2c640df809b054e157c128824f04c20e222f2c06b00da039c0708106871301bc2a1872f0ebe1bf412a8d0d03421e72153cb191b9206fc2a6809b00e201ac03682a70286053c06e80e704c204cc2ae83f30816150c3ba872f0efa1d7c28a8255196e34e413783230bc90a9e58c8dc900d601b408381310196038406f855d07e6102c2a187750f1a1df438b836d00e201ac0378e8b0bf613dc1c4829f054e1e741858cbb194234440d085bc837f01ac0368b19037e038406e86ef0e9a150c2ae855f02611bbe0df80dd0196372439e871d00d601b429186ef02620fcc20287410e860db41dc87848ddf06fc381871d0a46087c065824f04561cdc2f985ff047209643a841bf9632372439e85150e3a01ac037806d020e039c0a8874307f61cec2af82510dde150c3a683b91aee32f46898c390d2e06fc20a473b80d601b4099855d08161cec3a0854b1636150c3a64b1b87f61454038806b077235dc65e8d470d2e0c8c20a4b1980d601b407180e9020d27fe126821705011ace1dc836d0d660f922bbc9ff0709083e29783d30aee083a58bc6a10a6d2c4e0f98de89623011c0434b0d8a8e12f42638ddc961712f40d086a70c0e0912583c16b02da143213cc251157102f605e827904392c0e03483390afd2c060f581411c9102d605a81c9010d2bf6292856c95f302f405046b58d6a1a52333cd810a6d12262238460847b199c1694235846a13a411e431187ce0c420cdc48903352bd60fa821c8bdb00dc2f64af180de07ec0504123824a048a2e7c5cf0b392bb60ee815d036e069a16ac33f08e60b52575c0b5010d2b9e205808502692b8e088828095c30f5c202844095b710041554ad18a322b42167c08503b10b16162801b059d2b462b98566957302dc043432d808e0cb455bc28f058d295e10f853f045127fe27b8416885b10441fa842c8d0f12e434344f18c8619a422e84f1070927ee1b883c3061927de12b8248896712f4353847d09650b461b882d093cb087c12c823893730fa425684b48523142418b8db3009a0a44163499586e20c323c8c2bf05b51e262bc85668f0b1adc1c3427d82ae09f2399c2bb1b651ae6228802287df10441f746b789ee1a7c29c46b38c8a0e1a125c4f504951ac628f85388d5f07ec13246ad8d2e14e2355c57b0acd1aa622886a5889e008a218c3b9070e032c09a814308611a8e1088c308d030fdc340469b9d4609ba0aac15501411a4e07c812e8d2310e427185388d1f3a6c29a468b8442092a344c1fd02c606b2343c06900ce1a0a342ce9b0a711a0e22384b48d030db41f8467d80d20cec2bf407f881601fc1278bce8cf301240c346778cce0b5233ac0bf099119ce28d81868cdb00b405682f500b119ae20281348ccf041402c462b80ea18ac0a3466584d604e402b466387420402091c1230acd1976092812309b9196e1a282e08cab0dc4155415b82b63bb4703818c8c9f0164324ceb300ed19060f48e488c7f087431ec09f06d118e62038566827b090c09e810889bb13742b3411183ea044231bc28505a518be12881d68c57397c2e54629894e0c92312c3ff087118861018d9e8c3f16042d546179ada0d046b5461584420912308c021030d180e1a28368839f073c2b345fd8b62033a2f8c1df08ea36b40c745ed870603422f5c57f1c1501ee03d839882cf059c0c445e58a8a10e22f0c2b91b0e36ca2efc0b7065e021a2eec28d05950a4e14982910a19176e2ff85f28baf14ac21545d5817e0da22e9c4cb082d17461b6829f0709173e72f80748b8f009c03a456f8a8e))) (q (ReplayFast.packedGroup 6 0x2b141fe8a8a91bb145c46e4d6b898e31b47018afc9a7312ec25c8a6c9a230d0c18c4cd38a2e10522c9c5930a6d055626a81548ccf12e4333874290fb081c43e4cbd89821052355c6ab0cdd32ee0ba87a8994336943a14c9988e218ca64bc4bf054a15da649c04d0595323e2908c529913131c292856a990f0db42bb46ad843e1a343564c85854a13c253ac3f707fe0fec53a4c8187ee0fec55948a5897a229233dc48f08aa3a7a2c5c3ff07d10df62a48515095e19ec2568db70b160fa41be822a98fb087c29483da90eb12e425e887498f30c2418b82c10d7108be2fc822e98ef151c28f8c528b6b0f4c2da45778a2a15da58ccb191aed21f60a182708eab12743aa487790ee21f262bc52118ad31ce0ba8c71843e08a245dc4b911750a5e010801b052d31b622484c7095d2dce25e84bb10d92a1e0f98a578182087246eca57087122fe46e84c1097e22fa46ec8dd09862a1a45dc4bd097622ea14bc297051e2dca634c20703a131961dc83868e5b12ec25c8a16870f1cb41c34c63897612e453e4c5b897612e45444c57892e14da629c5170d091f463e887d70fa6131c57e4b19843e2c62627c49b10ad312e0388d750556311e147802298870d5c62f469b84b21a6a39ecdd90e7930f605d8060986b0ee4218853a845b087c1164c31876614245cb468389721a0a615c52704b215b2613c5230a6d308e14b8c5e8863102c34b869f0c8614ac2184bed8a921124290868d17d9307e6e18614896f15242248525096d306e12b8e95182b36f430a4c139b7e1a02605ce8b1b9a3a52603c297051e36ca5ffc16d02c60c5a5efc02118bd1aee5ef86ba97f7142428183b297ef37142b64bf585721c9a1c3c5390d2e17d4321838697e30a6c16d4bef963214ea5eac54717a92fb634b8536801b147c006867a965f10541f286971b6e2cbc29b4bd9809a061a10ac21503b11a2e3458dc306a112de5ec84b697d71ad429c44b78892131c25b45958b2a0e125f2c53f04551a6e34d8d7697bf1a6474a4bd98b1619ea5ebc5110a2a24b25eac41517a71a5c74a49b98a9226e25e7c547082a1a5c3944bad876e0ee452f49f58d2e14d21c5c38b0e4608ba4f7c9ef098e27d21c3c38709ea08aa5bac5470a3e1a125b6ce9b0a752dae1db83b9122d2da62a3854912852d760a18b6888f7077423d462b814e18aa580c05116012d6e055814680f301ac5d64031806201e23aac4b90ea92b860a88ae095f307d457c43ef87ea0fba2e0c1e70b8116fe05785be8b7b009c2de45b78a2216da4ffc57b13fd122625c8488833708040cd449584b21632119c0a5046511fe032806916da0d2c5b5806716ba3af45ad8e5516ea14142808494854f15d4153420f847e083a002c47f00092f361e28654978f0194033868a97830d540fe80a0892b11fc24a86da976f151c2a5878e847b145c2a683e8801b1a6429b40078a9212ca000c0070002003411e4baf845213d41c2458f8052199216bc28505ad0016002858e8b9f009c2e74bad816218825d3c50d05262e7e22a8022863b147c6f2856a82d305a418e45cf814a173c1054b9b880a09443c44b978a62122a5c9c4bf08b92e3610f85989717102c09a4b87881209725c1c3f706da0e125bfc69716df0fdc1b68b6e96f715ac6be853896f3032c2004b7383020b6a5b8c40b06652dbe321838496d3032c0834b678276051a5b2c2f518c12d861bb80d096b3095c59c443d887610f25abc02f014e01da009c02f014e004a5a5c50904b92d1e2988490887b10f42b34079838201e25a1c69d0a752cf60d08d7096731ad474a4adb86e22b6a59ac4070ca92cbe274822a96571a5c321838a879714bc1e585751b7516562ca8534964f111c25c845e8927113418b448f8926140c2474b25804e3882591cd0f0372349a58fc51b0acd2c6e28f856a96331a5c33bc5f50451187e0ba84c108c5004e03b861f01a1001600980050ced2c5e2cd8e0d05a52b9e2fc8228956f3ba4106453d8a5e14f235fc5450d7d175e35e83fd0bad27ee1288ae68f0b373c1c246738ac619ca2c7c58f031d1dce14282e505a50b866d382e08bb3026404b84d688f711fc255815f031e176423d84ce8eb7130c192472f897e1cba3aac2a30e87111c22e472d89ce13a4396472f8542127422e47298a3e14d2393c44d1b65132e265866e8e4b0c5c6d9804d156d1c0e128808503a90abe15782bd00451bae28b870e8d67327467c82e919f517ee6788cfd095634122a1c44d05ba124220bc6ef00fd099e6db822880ff1b2c383807f0bf6099c038806f0dd61bf42a1878d082e1dd4359879c882f101c20b46f78a5211242cc454380fe1bac3ca85430efa1bf43ce87a30deb0fec28a86f3844a096c37346eb8bf6083a30cc01d0325150e03f85fb041e1cba153c3cb0a8501fe13386eb054e1c1c394861900fd1ace0d0830b1a211aae27b8384854f1bac13382a70c33102420bc24f0d550a9e153842100ff0894288854d013a026c035806d049e053c098810700fe0fcc06586b3045614fc21c84c30c310a9e21085110a9a01ac03682a70de61c0c39283fb082e13dc0a7810701961c9a379c06b00da102412787428bf708fc37185fb0dde1baa355c51d0d551bae3758523049e1c1c3a886f70de60fec1dc85390d2e190c0a7806b00da041c06587370de917e624085f88ddf) (q (ReplayFast.packedGroup 6 0x2dea471c5111b5e1a122efc0470bbd238645888d9076e23222ebc5d716b2236e44a84c7112d226e1d3839d0a1915ae44d856b0bae10ac47284c711c1175e6ff88a88ad70c74460856b0bae236244dc89b11b623a447188c30a9a353c6c147ef8a222fb2302c8d908222342113c227065a0d0c54945f186920da22e1c34706d1089e4b0817d044e0ad4023857180d6008a23dc25904b61fba113c51b04a225840e6847b039605f403e8085044d11ee2bc878909be181400542938a3e35f2113c047058e0a346ef8369013e0cd41a48347032a09940058dd90482089c14983a70ae2252423d85c30ad234f46928cf7193e34340af80ad0be1170e6968d4b19aa35546828d45194601a409f85c288f734046a48d151aa634ac23d8d428ae3344c6a38d291a8233fc23d8d508ad715ac2b8852513fa095c51e4b7b8a3e2dea5dfc4e7070928d6228831693df26dc12d8962936b28dc2638a348493095c6e38ea7049125866e48960936712ec50a442b9d2a0c7459c869f04ae14ac5df89ef07fa10aa4b0c047010a257e163844f062d254e18e8b3912be096c4a9495f92c2131c4af4953936a131c4d949519d2a2ce434a825704b235ec4a98c8912a127be4f789f0977f2efc4e94d4f87f60ff45394bff8976379a5f7cbff03652dfe1208d4e941b15b4506856a96570eec1dc89be921b197c4868a38947f219c6e6864b1706212a325c64b09ee14fc34f8d730fad256e29c8b2b1b9925264ad89491b85282650489de941b30ac12b894d0822252a504c9d5053e2712503c53b1c162dfc5f7498b9b7e262a4c9c993141a28941db8a389327281c1dd83b91411256e5338aad076e2b3a4a4c3bb077229722d4c729129216a2486c99312191cee6e287290d2e190c5c1895b0e7626ba518ca43147e283c5138a3116fe375a70ec25704890006029800092b326b412d89589c33096412b89549b8b256439d89ac96d3277c4f489d513e6373c4e24993945e104451c497f932625fc4c5896f1b9e266a4a4cb690d2e095c32189491706252a0a6c14d00c1307e0a680a0963704c407a813286eb3764083429986ea0a6257ec35104ae307a4d5c9a9135e26ac6e789ac8e1b1c3474a490f9b8a30aa486ca1d145e28946e78a0c9217095c57e4907921e241c4868909121610446e74789880a1e2235dc6bb16352fbe5f7892e9c172fbc49b4b6984b216a2499c53109191cbe223872e92472da44998e0b124519de0ba8676896b067418384b49c2b111c2574e0f87ee0ffc4ba4e0b87f21a12704c5470a922aaa6c0c25904d929261528a488e471c8c5c146bf8d7e15b2524c2a3149132062bd827e973f0fe45404ae795ce117a229c453173d2fae28f8bea96872d0c22f483387f620ca384c4b90e112d0e2408b42909f125c42746ad8a461ab2384c5351b021c225c5cc811541020e0418b8a9c0f05d43de4e0387f60fd454c452f820604ba1e3c52f078e36ea6e2cdc518e137fe26388a68963111c2584ca18a9232826fdc0e101ce04ba45fc3f5190d22ee45d88be9bf336cc6fbc04d030135f629c8d7d0ad937ce2888b7481f715cc07d43d987b200326f8c5bb0c59191e1db86469b9f0a7c1db8dcf1705378e0268de3058d1a4e07f86929bdf102c5684de987fa0fec48d4d798a8e152456c434d869a0c4a53ac5490829120e34e84a9090529a66bc8b96928722dc5ba465f94ea29a2323c36d053e191c5c1830b0c86250c32f4de786da0c2c6f2c3b70c8f0a7c1c28325094e191a35bc5230d6d36b608181068d6f1adc5c14b73853e2e0a330c6610a71231e5b984c30976231a5b9ca6f097a22d243ccb731b5a21e2459c8b30936238a6eec01900420b1a6e8c54b0a922aba6cfc29f14c529a66cf83fd07ea29a26cfca6b07f22a5a5b7cb6f116d366e2a48d9a8d231a4429f822909de13a434248b79b3e12ec25e88b691af235c25d84bd1171235e54084c311ad373641c849b1031165627a84e90b29372e02481329b872a841de8a549b7f266c1db896e846f087c29182369b730fec1fb8ab0940f281c50f4b6b95620db454f4915922a245c49d83b71259245648a8b6b077a244a48ac915077624a2503c3bd140d36d64c283bb12d136be28f89a38a4614844d149439286104449943938812035c1c98b1102652db62888b6c9b5b130c491491d87fa0fd448e4dab80da01ac0994da78a9615244c846918d421a42621cc43066536961fc88b895270afc147831291cf174c3ad48c391ce12ec25e88c291cf239c2618a929b47145c1fe8b749b43368425d84bd1181368647284c31521367e46784c314ed0f6624d8e9517aa1a546bd83d9191136760b78e689b37151c2a58abc9b33148c6294c878a96321a6cac17508c1361628f85231349360e290868e8cef3a54279cd830d2e13cc33b4ae789d22b9a6bfc3fd07ea29da4cac3b50196265253cca7907f20fd45414a7995620ff453c4d75932628bc12c8abe91bb05d446e4ab382ea1eea498c91f07f224c253dcab307ea0ff453d4d6d8a221a12559ca8507f22aca514cd6d142a0fe45144d6d87ea0ff45094ba7893a2012347c5110d1d2a3e6c08534801b126c0068c6c914b032c3a944898a3e1484547422f845e1222214c531174d109625c88a4884709642128429084609bc35f858c884b09646bb869b0d2a10946bd858c958b) (ReplayFast.packedGroup 6 0x14ec34b86a10bea190c32985450386138451c40998a3602643938493089a10ac160850b030200740b08927126613141498253001614c421483ab0921026628f81cf06ae107c2b580810132249c28f81cf06660a6c1ca86b104e21a546bd8593098a2dec506880c8b27137c2af86b10d2e190c6e68b830c12098c2ca81030fee16bc3f14271872a15ac04089270a3e073c199829b04e2098c2c942718d621a5c32185d7100a1f6c45141cf81320e542b58081063a197c2af81cf04e20c246d984511bb2372c0c0427185361cf44ad41c38ad602040e18333053609c435c41c3872a15ac0408307052e310c14d81c304e2040c49748058a761a546bd86970c86175c3ed888f119a297448547db97061044462473b84ae091a35dc6bb112100364098811001a20122cac131026603d40798a24838728c43ed859506a23a2c06581070286070c35cc8cb1706234a2cac9eb1706278210ec88906a221aa04cc8b3126a1cec270873b072a22cc2b580810132030410e809b06660b04159829b0d7205bc1388b59140e1654465473b8e76081c35886a10a8a09b46c08ef08d731ae418b4099872a026448b49358e4e124c22682c10302058426d893291b7146c26e473b8e7622ce1ca863e89c322cc270849b10c11cee1ca8099126a15ac04089170666030426d821d190607cc39d844d12651cee14d8a310a3e1cea04cc09f0131191e0d082448bb314444a4896111b6191a2b5c55d081210142058943063a10ae3938de309250536020814c863b17c42ec84de839f28e42b58a05039e095c4ba842b0ad20c724bacda113be282464389e892c337341dc83bb1039250e1ca8405081618fa49ac96115e918fe060863e925f232c34088d28133026410e439581020e54468c40911a1249e1a18917852e317a1cac081072a23460a7863c9163058c0d8463d849e22da18ec31d0c8d0e560a783948a17142c0b28df8872b22c42bd824f0102234410b817d072a075204bc0970c79234620588b111a203540c0802108a20b1c6d948d181020dd2464c51f0d621a546bd8e910ad922c612780811162053c45bcdd9026122c60a788c88c8f235c5ea431d863a104445b8bd48c0b14445e741cf940a181446b8bcf159627cc46c81cf127518166cd8a0511a23684302832d1162191a0e7cb6b15062b1c55881a10442073a46dc3b9118e2f5213acaad04ea2b3a323c92d124a24d4323891691a32ce420889429193020420583170612113c163804b06e922c64f48abd157515be10b81d8896f25d425d899084eb2b645338a9517fe2afa0e7c30b096d0206040857b0a36093c0e784090ace377c02d82750af6146c12784090ace3814005432d9b4218142088b690ade13a42928b0b15ad073e04081cf065a102c184804712bd0e561ca827e8c0b230446888c90c0a22c235dc8db111e104435d457191ae2dd2196c57b049e377c28d85670a0a016c16d832d001609d613a8dd901c204ba0e7c081049e146c49384050f12073c2b841a78956069a0e7c57b039e177a493c0810af6093c6ef851b124e04a408b856700b6093c6fd4927810215ec5eb840b161a01f410b85f08ba317d432185d106a21f6c4978919053e249a2e8c9e113d6271c2e889d68e472a7c541893b14b62ac44f9829f0e460d425ebc24f1bb2053c0974b0d808a2ae255ec22116152aa649a88d113d2258c55d499b9b6a0ef44ac497f921a197c6ba8259133610444bf48b19b9e22c22fbc5f70451297646784c71199281628b8bd6844f080c26b408194ba01140408227030211446d949ef93de23224f2c52713c9269e5028255134d28e64a48a388ad7264c6cd865f121a147c406856b0d1e298e261880694732d646cd88c316da219a4b7c25704dd003625e800c8ae314146d94081947225bc22880810ae1297611383089473089c6d94a259a7635342b48d5092df089c2278db292b325944b483b912dd1ede3db87aa8be317c426f43238a3e0c8c358480d901a10444054227808e01ac113849312b210142bc85df02fa073c15a8022839f0cb4035851b00fa07340e784df021a002a4f7ca2513be2aa4496896383422bf2325c64b070925662ef8963057e089c249807d02fa25641b4809f068a064c247495980fa25624dace1913dd258e2ef82270a621134023808500fa0b1c146848b12b3134c1b44227844e06d42ef495384ae251a39dc53912b21a5c4da86430e76254c6e6473b8e7615a42088d591a3612ac51649598a3e14e434b86950c8635ec2b6895912a72e0c40549518052016249bc515117d164e12085931a79138652a8a6514c6297448c83fb0a9212f46478a6684e325245ac827109c2139c49b8aad06da2afa49bcd9b0a761a1434b84bd0c862aac5c18abc8fb724bc5c189368b5311ec77887da8b27164c70c8b0d12c628e44db86f51481164e2c9873b0ad216a239dc95112a5164e4c98593122916a62d4873a8b27147c74a86970bea2cac12b8c1b06a206dc2c94b2b965620d41de89bc971715dc25e8862961b289412b89de84e3366c5ac8b0d15b209c45564b0d8a2214ec586869696b3380c5c54b0d8c860e1420a84bd15552a4e4248b831079258604b8264917f095c5864271897a15da0e1c271107e215442581c3117d089e11385de8f6f1eec24d87b6916722cc47448ad915e0ee445645d78bae))))) (q (q (q (ReplayFast.packedGroup 6 0x34249817d04a20e54040814d061a025c0ea803f0387090402d88da829b024c2268727001a124c0bf82c7051a05f41288081080a0b6c6f58b46812702040068093029a05f412881c303aa06cc04f827516e2308c6d94275801a020412881c303aa024c0a6817d0715070e0498081072a003414b814c81270204006825103860c3404981d903aa058c04b41c3812610142ae831c81270a4c0068251036a0e54040809303860c2401f830d06d609d20e1c293001a06d41ca808107e610140e1803f04e90cb6036810683870c24049c293001a094428d8371007e05f40bf81c301261e241b58395036a020413ac2750482098c4bf832c86fb269c521414d84a20532149c00d04a202041b8817f02fa0df40ea806f05260e4e3528db285270a4c1b8800d02fa0204128837d03aa0e2e037817f0566008a1bec395001a0a4c1b882978a3600fc20582510482016c26e4293852e0034128808105260c360a888b6852702041ca800d04a205340be817f02de06d41c58db3089e0e4c0ea803f0482098c196865f061a0df4149439380de008a1c5c081001a0a5c128814d02fa146c2328725012e075401f809309b90a5e14b8395080a0fcc0068251036a02041b8816f02fa0c3414982db007e098c196837d84b23bc21b8c00d04a202040a6ca3502990cb665b85cf193d0c364a485d10d2e14e429d84890a4228fc6cf8dcc85b7075404bc09703650a5e1ca82408527264c48386b10d2e17d41a889b1135e10444d5429183ae076416d821108a206ca0a6c1d703b208440d9409981ae05441ba400d81321c9c1488493009a00342b580810a360604285801d065a0ed40a68292852302643938493089a00341ca804d02de378c0c0816106be252414889ef104a0edc4294291922a264c4a489330a3e2cac262815584ae2fdc1a8409981320d7c6e48155001a0ed40408db305220c24281844f08a20604024865b0766364c1ba41559bc60264040815106ea012c4af4099801a0ed42b5809902aa0a5c4a44155813200341da856b052e0e54040856b001a02640aa882510a60edc41e4155876a055414bc2bf0ca9026600680991b9225220aac993122a258474a86970d4218242a28297165502661ca800d076a15ac0aa8655013105560aa8395085505561ca800d013237641c9414d8a0e22dc186814d01e6016a04cc9930cbe17641c587ba801b02641af800d09261c9c026844d0a3602642b580811bc60604285801d02c20554196c55905270dc421441558f12140471588b702aa1232006c09906be003419688c310ce20c43eb829307f2212a149cc8f10c100361ca800d1b421eec149880104ae20bc42f886310920c2c6b542938a8e29044888a3d136e287451781a10a2e131c18583f9096500361ca80990af202041be86b10d421514149800d100e202c185881286fb1ac435085450d2e182428f85110f6e13841be8511112e223c446889507b2222a270c511113a229c45188a9113e0f6625d83d8852715c412b82931d2609b21bec25712de0a4c0a1837d10f221dc491437d981608840658dad0e750b06110873a852f302c110896f05821cea11ec1b704d9087640483ff100d026604c823d0e4e0874249816f057e219c461851114f61a443eb423d843a15ac040837d052e08f4433437d843a026443382bf047b230c11e432d8a9a1524501423d8a22366c53d89a30d09087604c839506fa1c9c249829b057e05bc2a3821d102a2aa453c823d065a164c270423d9b4221ec47288c1113208f41858628843b151c28886b10a3e1a5c2fa821d0b2a16c41a888790f9a1f2c1fa86848b6314442e986850b62278c1fc89cc8ba7130c25e89d28b630fd41fe89ca8b2b1ac434a8d7b0d2e17d42ca825706a23754439841110e1165644b888d10d2224425d8da2843b1ac434b85110a8e28a410e8a6308290df604c856b01020df415f829786660a5c621437d872a0df43dd8815071729e41c588008b270e2c1fe882e87171f5428b82210b250cb650089f313aa27a4185832c86fb0e5435886a10a8a1a546bd86970c1217d41be838b0ae2095c13687d106a206dc30a45718a221ffc3fe87f10fee12f41ec442b8abe18fc18e438b8a221edc2eb86bb04ae0a4c52e84111b4a15c21bec51114521ea45318b74865b24144ea851709860ff4473421d8d2e17d410e4307833a185204cc09910ce02646bc839501020c1c3938493053605bc4f7842b11322364455887b04ae08842d883fb07160b042fb4307865a02646bc83950ad602043dd859506120ccc0b7830706f916566bc8a050536214c40a883d07f62e2c27a859286fb28144f7837d09c20fec2ca8905127e22fc4a0459590c612f435383e508fa36dc636835113f9164e400886304ae1b9a270c9f31276258c565437d9482244451e89b7097a08842928449098e0df2215c9ef1b722e2c1b68aa9145d0cb604c8867013235e41ca842b09c20c240b7836b140a24344ba8aa90e46095c19644e181320a6c6bc8da1140a0dac1f2864515250dae1b58a9f07fa29c21b5c3fb07fe2a0a160c10316b909c61fd8de5064a13b42e941cf9a9e2a841ff8a84838701c462340998ad6020428d809903861c9c249842b05360b040b7850b1bc2073c270836b04e113860c0801d085109c65ac864b107d073e2ac81f91bb22c6a0e1c09909c2) (q (ReplayFast.packedGroup 6 0x18400b81e4865b130c20a42e191e2220c0ba8996846302dc19885c28313116c527418184b2254a098c7c31976203a020c04100c1027616580210311026e098809b0e8e0b841db81b5002e0074118409b83020b840da83b70262005c00e809b04621d7204dc18105c2027436a809b00e201bc03686df097a0684372826504ae345c66783e107ce161a170c09d076e04c40c086d50a9614cc36f86dd0d821b34249816f0dca1b1428f86cb04ae2bf41a885f31af6003412886010ada0d7419684a305c1060637783b70262005c00e818109261b72098c09d0dbe1b5424d86cf06ba1b4418584bb0262152c28886a708fa31b437243b78bae1b0436a809d0db2127409885d70bee152c36288dd0d8d04c6035806d07ee0fd41db813106ba035c1968151020d04c61f581308bef12e426086fa8baf005c00e818704dd14b622c859888f735dc6de8d7087d70d7c3bd43b787f20fd43b1835f0ecd0cb6196877107ea1dba196c3f907fa1e0a170c5110e1e1b2a137c06b00de18ba118c1810925074e299817d86c60032098c17d0ef20fe43b540fb80d60cb2079c2bb179902766e480f303a602743ce87950f461df428a878d08220db407d83eb0ee903ee3be836d0822102c14980fb05f20edc3b440fb87f60a4c14d878481e7027400f8017003a03cc07d82e081e714b41e98dbb046215742af8dab00d601b4079813083a70f2c0e986fd0e0e0d7c3ba879d0e9a06843c6830b0e9a1d7c04d807100de1e8c13282571a2d074e1af87750f3a1bbc3d1875f09761e341fc874d04ae074a0c9c1930919074e38b854d0a2e01ac03786770e1e081c0b781d2813b105c13780cb0d8e1b3404e80950136175c362821f045617cc6bd85ff0dca30ac6d884c508ea123c36e426f8d8e1b3404e80950136175c035806d020e050c362821f0dca149c23d86cb04de17dc30e84c50b12123c6d884750db91aee72284b28d73136c68246b7964632e226bc09b013a135a338c407057e2d2c3c844e98716199c33884e917c91ad6547838a8c53127431446119afe2e7c55745f784ae1afc4b74463854a0e2a119ceb3046501fe00e806f002e01ac339807e8403118c0738201187d176e29185db18e1132e02686110595118e0658dd90bed0c9e25f83270996118a326ce0d0c991ab608284b28c9f1304327469182ae110231dce5f16ad161617c8c6e8a1f12e4650450789f213fc28380a08923146428e89150a3623840ba8aa3175a2b0a230c5610a36147400b801f00d6025404e82cb18860da21aac0410bb90b7e28d851d0bb908061da820107061a42100c3b50d220d541dd83b90196080440e815105bd080606585610ac636ac28d820106c610be427884c85bf15842b18dab0a36207c24b82df10410d561da86910702032c2b0851b0ac6146428787d510b60d5442f8499088a20941b1885306b21184039835d026a20bc25f842f05f20bf456f8b0507d2173c2408d94885f050c27c850f09fe0ecc073840d15ba10ba230c5190a36216c37187d50ac6156c342835d105e12fc193863b0b0a11840b781750f761a8c26f81fd03a10d5628c83b50d221b8c0658201104a0edc429815105bd0806065856109fa13e42b184ff05ba0ecc245820109210b7e2b085630a3204d46ef81010482156c05b835505be1a960a980a109aa137a1aac4fd09f213fc1d9848b09220d1c26a85d684030d5410086a5016e307c09a46a5819615842b18dab01411a4628d84fd09f2146428e84ff106e1b4c41e849d092e206441c82dd09160ecc1aa84d50d0b0d94050419d84aa35c4136819d18d119de2a68d8a8cab14741288dc08c9f05d427944f189e227d2325c51f098219da322c02f014e01d42618b568acb15940ea40b1807602c231fc3b90d6d18a63aa83bb151d091612d82250489186619580431571185603781fd05b517de2b18561025d17be69b847919ed001619f8004836707f40d945e5803601822ecc85b15661f522ebc6190141174e23485ee8ba32c1c0d645b183d615fa2cac02700b1091e11282468b2738a42df458d80ce019465244cf9932133a2bac051047513ce27984e515cd13ce27985368ae302b455b805888bf145c3564189809a062215ec2dd0a6211343938493057a39dc2484393888e1204256839308bd15ae12682171901156629385e50b19142e62d8ad3097e2a42283c675068a0eca280c04f1e551386037806b03a61b02085c029018602ac085814d00b1134e19e877289670cdc14582d28963030c09b810a89130bcc190864e88a3109c09d8b5a886b0c0c05d84350b8510ae1fd8c6488530ff420a4393872605bc0ce81d087e715ec10b84de87b302145b84395897238521c9c4b909610e2e25c8742806302a401843718aea2b821b5c51717190cce2a486f6863b144c65e430d87f20f92163c04b058d0b6e05f8e7a856b1ad439442978822163210ac07d04290a4e035807106650a4616f84d3172d02c6058808684eb247449841c3889e0ad46d9417d87ee0ffc3b7414d9c221672049c69716de231a040c99b13150036006808104a20534148817d01261d440bf8392829b003412880930ea20ad404b82c30045025e228817d062d024e00682510102024c249844d02fa025c0ea814d1d7a24ca0a6c4d50365025e0498097081600341ca8493007e09440e140978126) (ReplayFast.packedGroup 6 0x26ea2bec57d02ae0b3213ec1570e0e09f421943ed87da2ce2236c96507ee259a0c0c18112ae060423689a883031b4412a818112e11cf658381b08e770a6c16842cf82de0b3a39bcc710ea605bc06582cf93f621f416743d584a23b3204cc4090132035c1ea815105a2011c1978dd9020d1ca61fb83ff1489139e2bb84e71ad91c9e18e888a8d570ffc152848309ca139c3558b928be717cc4fa472596562712391c4b913850ac624b88208557294c5248a5e843315342a489c284230ac41554133810a0b3c1088219081604cc1ab87168e430a14154471d8afa093c72c43ed881a10ca11ec3fb08220fb2097c255047a35c2083c12f04f2041a278c4bb09350c362a5830c890712fc2784445888a120a193c2a1064d1266412885b0932217a01ec03d00c11c5e03680a08e1f018c0348ca889630e0c01b82ac869f0544202834e830f01140c3414d8962053410546fd80de2f0237bc0ad156e19b231cc51d0c711b9e1dd83b9115d1b9670387d6841700a4055820a8dbf1f943f583b90fc105fe0bf8097055d1b760428c428db312fc3d6450f8a26143a018c0311c62394236ac511165d1b460c089c68887110c5f846cf8776209a0bfc17f1b651b365d3880e82ff1aa40bf83088d97029439046c784aa091a360c9c90772273235fc1eb03ce33c2319c1370c6517ce25f85f28d2302fc086410b826e042a22ec02d08b919ce0568ee4842b093c10a45d585f619ca219c57d0ba908c621982308b2b02942ca458d80c61632138c51504e119de2048c4a8adf09342b74675893a313a339c3450b21196e17c86028c9b01246e94633814e051a2e3c1b90b8d032617380c885930a3416444f187fa0a941dc84f08c5f14cc0064601842e3b2c2b7452f84a22b42167c251059d09f62be824f15c609f21f6c36d0e6e0fb4065852e8bef14c416e8c308be70ffc64245e58a222f522eac4050d2117061dd8b7284f709342bd827a813b013404e45b580c6013c0528b248b3f12e426088a8856b04ec09c82b48557101c1554591887e1752286c5730b6913ae678824319ed1346291849b8a223a721dbc053076d12260a9857b059911f615c830888e300846ee8c7905950efe19e842705a619341df446d84aa096c507445d85e611442cf81d686230ce4188441987ca13ac22e4403897e12ec56a43eb87721a3a1dbc0c9067e16421d1c57908050e6e28b8d8a86fb0a945c9434f84a204ba13bc277196a32bc0db8cb284fb15f4127827c84f7085c13d42458342091216fc203014109960578264859b093c13f427784ee342c0de8ce284ef07040dc8ce084d70cac55c801b061d05860b08b13030637dc39341938176064a132c1e31c91098617782d4845704ec58141ed818207dc73d41d7815601620d3c1e9034d07261948314838f134c20c846d0c61064e17e85e51b1d05e609c81e10afd05de03381e71c9105761358cda827b0e8c1cd850c821326d41be40c9850a0b52059c49b186d00160598217000a0b7a059c0df01d62d3c07680eb040230da047cbb104022d22002c2170a3209040c9808f023e07240028211042e06d45f3815d169e04545b180c304ca30a42e080b30279023e5c080ab000a064c0e48be702ba00ac10381b50416166c2ce8e65011e112c0bc817703ae071c065811716c6170409b805704da186c2fa8e8b0456032408441c780aa04040f681c7185907b628d851d05fe0b120ebc1c7065e30b20e3c45b187d064e0c981b5038e16f40708b2c838f064c2b1800502de075c2b081b5038e04d40378219042203fc28341c78b7a2cb2046c04d059900961a78312800b001401281c7076e146c28e808d07d601341ae82cc811b064c0028025011a136c27e8b3f0a361c4c27c821103ca122c58981ed08f902360da80a504c2001401281c7076e146c3898211063e023459884db005a2cfc5a0830f166e0a1c02c859b1c1a0b540f28b32811b06d42de4025800a06d459081930b79001604681cd03922e7403580250422136c0028193177607a42388bab067e09da238c06b03c902360e6806b004a0844045808d032612240f282779752136c5dd8bb917560a1416a84730c6611c433a84d1176a15a413b8ba4891301ac28d851d065e0b141ac8c1e804b084410b8025015602945bb8ea51639009626d84fd09f2009424583450bed06560168488804b064c26d8211004a2c4c0ca8bb9177600840f6865b175611cc4104025800a064c26d8211042e009475281c7076e07b432d83e108fb11f441041ed86b217da012c51b0a3a2ee45dd8b99175211d442b882110720d74152882a800b064c26d851b09fa13e428e82110be60b1417c848b004a06545ec8bbb17562e640f68004804b146c28e8019004917de28d856304321a8c641806b0e3917ce0c981b5063e0d7419783eb038e098459045d7903215b61dc881c893708045a7447d88fa11d423c8c7e88fb2f6c2398bd086632c3c1008ae885bf14641208afe8327064c10b833105bd0fae28d85630a3a075c1db8c9285bf146412083e1185e30b41778de115fd064e19882e309fa13e428c8211042e136c1208c2d05be365c00c819286630cc417982f5191a03bc19882f5187d0cc61f58b15066231ec17280ed19190fae28c821705ce0904617833115fd0f8628c8241187d0ede010801b0ce50cc610882e30432))) (q (ReplayFast.packedGroup 6 0x87c1ca444386da18fc221845e825f31c43dc812f0ffd0f7e1f584ed0a050f762c383d986ba003206dc0db0d510dbe20b8a9a802b148c29a86970cd22c9c1c58e0109721a542ff86090bea15246298c7306de0052170c3fb05c10e664fc85f313a50e5611288f886df12e46bb86950a92148c10f837b18a50b0e30482c280730f64436401580721a1c22385490a46087c3a9817308be15d414480c7002a0e642f1836f07ba0f7c1ca86830d8e07a475645078972141a298c8ed130e193c44045078e12111c35a83d582de0a6c1ea44b787fa1342224c449096d0656052819489330ee4355413384a204ca158c2b10931007605285c68033007400c42b3889e0aca282c0650e1d140e1fd8c3488630fec21844198a261062238c04f1c410fae1fd83ea84e30a7c1384019803211c20bcc0af02f1071e19e81c6896f145c63e44b5817e141a24ec54d0dd5116622c88e08917061c4cf864f110d0f6659e88fc87ab0f5425a83d888b322b437383bd118911560c38d9b0cbe2db2217c18709350f6e15182a113910dee28884470cce0dec1ed442b930e0fec4cb4361955627845138b3d11950b760e68aea8587167c51342bd8f9a0ee43e442af91e20ee447641c385ba025c2268a690a85061e6e485f70586070c04d817f05860d8c0c3842f1b5e156433084110bae210a0c3c2c3030e14c416e848a830f0b0c1b283590136070c0c3825d89aa02820c3c25105ba2e5c24784551d7a061a11bc459130d073e51983fb1441070e1618363058614140e182370bee230c0e78d9b057a140c47141c38136102439981c30d5108de16183630bee0d8411b8505055e0b0a11bc5f7057a36bc32f85391be612dc34a825d093a35ec2ff823686c317dc28282c30cbe10ac157c36102de0aba1b0c55d0a22197c6cd869b07ca36dc63883608abb14cc36f442b829e0d9425b8df3118e21e4215838702de032c1848b1106e912de6f988d7052e12da282cdc905860d8c15e860106ba157428246758a9238241dc8acc846f096461584c708ea08dc3e944e7954e0ee4564449d89ce1272300c6010cea10ba15ecdc905791a963ef83fd0fc91a7e6f4892907fe247a342c98107fe263215ec2c306c60af22c3c58712ee0ffc4c2467b93320fec4c4458787fa0fec4b942bd8bee197c15e8363058514ae4ce83b913190af629585f70586366c15e869b0b0e140a15ec5f705860af4282cd9b11761412245c4db0cf6122a295c52b0585140e28188548a570d641b2852a8bef0d74161436186c21f222cfc59f114116a62d488850972221a2d4c4bd0982267a2cfc9ad048a288a2c3c5a90d0a37cc2c384c5076a10342fb44258b3e109451d45a98b52205c40182550fd91a16288851f0b52376a2a1c5310a8514166f98d6d0a461fb2281c3b9107d139e26184bb11bd1276546897b117a286416d89d085870b0c31782b0830314cc0c042c39b920b0a246c5390d2e190c2fa844d1b66124c14d816f175d0e161c284e68867260c1fc8972870b13b41c242c38c5e0b0a215cb1910f10d863e987a50fae1f0437a87cc85b7068423d42c388660b0c299842a85870b0c128848d05b61b343f386b10d2a17fc4f287ce85b7026c1f98361042e15ec26a827305b609fa246c533093a060222cc3f7131d114e229848c858710cc29982c3085710ac0c042c38a66060424e845905861f3c42c87b504b6068460a86b085871f7424e87e680930114024813482bb34640ae8d0884bb298c3d684bb115103ce20480f283870b0c34281c30a36026c6d985090a0a140c12e42af81360c2451a82ae8d37235c1dc88c68d2312ec3e942738af6094c13988c88d0b026c184831705861aa2159c2b31b650d864ff809b04f70fcc348827a86af0d841ab80a08cc31574342884f0c021982342c84d0cc219d61dc88368baf175c300c497109e0ee441c455d8aba105c42641858042006c0c245598ab221722ebc497109e156414b88448adb20a426187b48abb125c42783fd1055156624b88608a5b00840d642b18cea0ac433a881e88b311643f8452b8af6026c3524489849a1802236c3590d09061e0e8818703a9116624e87fa8867209c24e885c885b21d43e9442b893a0eec41b42978a3e0fd414b441d8aba137a12ec64d04b9105e1fe83fb14d90f0e61c8c528727151c2a48ad486d70604412432387862b6a0c0cdc903010a5e208866083030c8c2eb83230302209c35886951af61fc412d881d052e206a1b3c4b9072506061918181043225c44b5896512b225a435883fb0d2e0d9c129831d10fe15ac0a189590d621a7c2958969085a259a1b3c97112b225a45f5841112cd0c8e0c084170fba209c3f881570af60c8c1da8433083a0d9c24481530c42137a191c25b044a0c8a0c0cdc908da0604215836b103215b422c436b88560604236836b080a15e4112815108b20ed4220840d0ab11166112838888570604236836b138226f44d484590e4a26fc6bb83fb0d2e14b447d869b18ee10ac0a184bf01961b42296c2190e4d116639184050af211641da8151088210341af87290b0d116629182191ada0ffc1af89ba86d7271c5308a5512320dac25c8a6486d7086452c852306da0fdc26886eb08b20daa236c97112d6251c6e488eb0e0e08844b2851f0a2208644b3846d06da179429686ea8e0f12e44b646d193f6) (q (ReplayFast.packedGroup 6 0xd403d8e0f086504be2bc844080f7100419180cb053601ea01ac187002a0204097835f006a152428885e509360fa42728481131a26041be89a0825f00540c3808106be00d42a4851114ea1a5c74a88f701af2de436a4081825e005429980d71b920d7404040d782e60054097819d01ae14cc1ee40d7830e005429d86970bea035c338816f04320fd44788351129908664778351129506760b98551002a061c0ce82191b9210ac157853105c213ca10cc19d02e6154400a81871b9210ac298844705c22d0a0cec173025e00540c38533033a372436f419d9b9214ec34b8e010cd21544215844716860f541c5417382e6073c09741739b92005429986df1b9204bc00a8549030e144429d86970d4217d420a8545097216a44ae899711e6261c144838709ea032c1678228825f005435280151b9205cc0ce84bb002a061c0974173830e14e400a86a502e506764b983b912ed05ce00a80350a92061c6e48b6d025f17942954035897212ec4bc4015802a00d43e98523030e14dc34b85f50d421514304812f102500d600a8523030e089429b86970d4217d42a280350e6e1f4a01ac015044a148c0c385370d2e17d40b98609006a0d3c08186c713a6089429181870a6e1a5c3048035002a17d40b9834f02061b1c299819d02fa12fc4fc419d844a148c0c385370d2e182401a80150bea05cc1a781030d8e37244ee83ff1b36134201ac015030e37241b0819d150229bc1dc83fb0fa6176c16d816f0a9e00d453b419d802a089429181870a6e1a5c35085450c1209443e982190bb605bc0ce89f0843308642a78361002a089429181870a6e1a5c35085450c1209443e985db02de0674186803513cd0c366e489dc843300546e48219153a0ffc0c38dd109a108666e480150a460ff418683b90a46061c29b86970c86005429987d31b320e1414f821907a209041e1430d830e0c321b0c015044a0d843e98523030e14dc35085450d2e182412885db02de06744e943619b92005429181870a6e1a5c334869906c22b0454e84bf054a0ffc20c4361844a00541b087d3097e148c0c385370d42151434b860904a2176c0b7819d13f10d861fe8dc9002a148c0c3836107720c36186849a86c30ff400a8523030e0d84241839318a61f4a1b0cdc90fa63664186c54d13b90b6e6cc854d13a5089600a8523030e14cc6e48a23044a0d7c0be8363143628ec50583bb0be5089600a8dc9144609442918187146e0ee429a822514360214218836d1459089629180150a66061c6e48a23146e0ee42f98503147500d61dc8442802b00d40e780148073377c64e401580720c3429181870a6e1a542ff8015097212f42168893043e13b200ac03500720c341af8dc90a46061c29b86970c121524268836107d600544f68b3d11a90056291818705b600541124361806a0d7c6e48039061a148c0c385370d2e18241c0842306c10c3601a8039030e094429185370d42151434b85f5010a37241af8737061a148c29b86951af624ac49c8903127a0ee41ef847b094630aa186c4b90a6e1a5c700866904390b0e1e48b34843b111c33383d5164d00e601a8039039f14cc1ec40398072109401a85490a46061c6e4835f0a6e0e5424d86970d2a073c1bd82c2807314cc01c83d9006900e601a81870a4637241af85370d2e00e45198a2b14420db414440399c0214cc283835d132500d610e8039030e00d46e485790a4614dc34a8d7b0d2e19a434c83cd02a210141b18441081a125418684e915161d54525430d8a222a6469c830d14e500e601c821d8a6600341b18034807337240c3872d0a9208742684035806a00e429181871b920dbc29b86970c120dfc1c084e906f222e21c0c8c5167a276a1bfc5230a6e1a5c30483b906fe22d41bccb3d0d8100d66e480390a92148c0c385370d2e1a542fa803507020e241dd84e9148e247c0e1875314fe0de422443898a46061c29b86990a2229ac25d830d152d0e060c380391b920dbc29185370d42151434b860904a20ee41bf891b0bb605bc0ce86c086ff152425d84b6806b148c29b86970bea15241bf8c6309a21a7c01a875307022a6a1bfc549077234e4268869f006a105a1b7c0391b92148c0c385490a6e13c434b83b91366156201ccdc906de12346bb86970c12061c1bf8039043e115425e888d04aa0e221bfc549097613a4268869f07fa0dfc4ed436f830e0dbc29cc5330a0714e4006436f9b9209442468d770d42151434b8609030e0dbc274855d097224842ed816f033a140a2aec4e90a92148c26883eb0d3e005453e44e98a9213a21b7c5491a72134434f801506dd1566288841507d60ffc50a4543830e14cc29cc3d116fd13c62a48a1f142212ec1fe849a891b148c0c38dc909e21524514868f097628444848a1306da1232278c1871b9215242918539039e13c450b45398a4612e42a48a290d1d0b6e2a484b905b6199a281c4b90976273a274c4bb07fe13421bfc5230a6e087c34a85ff09d90b6e1bf849a844b148c0c385370d2e380434a85490d3e141c274822505b60dec43744e991fe0fec480428984a20a22246c523043e12343f78a18851302142814173914a1f4a03dc66709d2147c47b40358a4614dc34b85f50ea6176c34a85ff043e15d401a85370d2e38042a48511088e1a1c33381730d1a031c144807b0bd913b612a8238872b) (ReplayFast.packedGroup 6 0xa1c10886030b860f246808cfb06ee33fc17283bf04f3037466c4277896633ea108c12102e633f41718cf9050e0ddc5e68129196200cc19082a90c4611dc70685a509661654102ccfb05fa32720b9c0d900be0d0c1b48173078a33fa0b9c0d906860ed41898021003619da090cd8d02420c0464e82e301b2017c32d8cfb071a33fc1c7804b19fa2f245e584b3061a18d465885a504f219cc26e8cf28243036402f865b071a0da41a48d030b66123c0b9818710bd036602f80d919fe048467d8b35056e012c6cb820500c20b8464e412181b22cd406c8cff065e0ca46588cfd01be0c3464e40d981b20c7c1bb8bcb071a08440908638842333e407b8c9d05ba336206cc31f01b203d416f8cd881b30b0c1088cff01b2101c19782b706520afc67e80df04ed0c761758d0284ef32c45e48bcb193a09dc67d830d85da0c2e1458337162e165213bc55f068a365c6d484dd09b23b2c13b845285c3340c17b818710490b7e1bb80f7071a327467c82dd817e02ac01680590b3a119c39080c085b7136c67942b38372070467888b119bd089604d8d02835b07f40d640c1874a33ea05dc1d70b4211a45ad405f816e02ec6588c9d00be1b2a05fc2f51a05028e1778d02812b0bdc681405f8b3a397c04a8d050176327405b8cb1004e030467980a300ea017c00e8cdf036a1a246784095818233cc0f180bb193a013c05b8cb1004e018c05f8cd901462f245e5822519f60cfc1598cff05da075c2cd859d1c1a15fc72f813b1a020b6c05d80bf0cc602541d783a905a60a0c32642db80be337a159c0bf19b20acc167c13b059b0e8468042b3844a33ec19f80c119e6078c05d8c9d016e32c40138063014611c2112c3a5075a02ec64e80bf19b233fc0608cf303c6013c05b8cb100c6028c6808427068204ec2f541d397ea0032096c12d0291002e15983d9059a0214205825103a608946c6800b15a10b3616682170e050b365f781fd07e50a966ef82a481b7036c006404982ae1014127856f0092122215dc521088a315a15cc0670c810abe0b780d68543061c2f2429380a601a419b8e4884f70ae400642458a2a162a11ec263001507560c3853683a71abc75781d4830320f440a88671002217c3dd893710c5036e15d80db1b65020e041883507ee2102041c3f51065007e127814f0105005e00b801f05960a4a03ec01500e7061c6e4814f00e601f410b856b1c2e1c0a03ec14f00f903562bd8d8680fb093c039818108160d7403e8457059a2f4c32986430c12366c22b82cd048a0a841fb823d063a1eca041c0d5010506061af807280fb14cc0e9894880e715ec22b807301ae0aac3898217012601f408782df07e501ce06b816f00e60b3c74a86970cd22c9c157407385ba085c2bd809304a6035c0b78457049e10140ab804909120d8c039818104f60b6c34b8c2713021a1419342db8cd217d459389a518e21f4a13dc51f1d2a0fb434b83b50cd217d413d83510fa60b6c314891a85bb115c155427b8a3e115c13d83db0ccd0aae0c180d6853f144c26081750bcd08461b9821084df0b9c1db407d80fa23420bec21f04421f6206bc187053e00d40be80d704de0aac41884031b36215443283fd0daa2db428780cb076a1cea155c40915160e4c5628403055509be06b817d059e0b7206bc09901ae05f4418883f10ca118c33784f706c61b3c13740d782fa0a7c01a8a8b0726100c16e80d707f22ad216ec17d006a2a2c2018393154a0ffc26889a0859f20c441f849910a905f60be857b042e053c167856a853f0a7c3eb42af90a220b424c883a853f061c0be829f1d2a1a74126857b042e0abc3e942db8e5e118c48942cf84a63a442db42af9d220d9a152c30b03750a7e01a87ce84df0ffc1528bbf0be505f60c3817d006a144413788bb059a151c74a8697055e151c3d987ad096e1e9a137c26f059905f601a8099053e20fc3de885d10621fb43eb82a502fa17e430f429f9176151c74a86970cd20a7c167864b0f921f1c23187d2859f1eb43d287af07fe334a14fc829106e0ffc14f42af8c960abc3e642cd8f7a217432787d684df213441483fd053d074e29989150c9611620bec7bd10ba31cc3eb4093829e0b3201ac4930c5e00d4137817e806b18bc079830903a60a6c0c3865f006a14ec0498454806b00d434d817d0935036e28480db170d0abe21487c685571b544ca8b6c846708cc36542a3838232e2122c7e3108e212c3d882450fed0a863f0883f0f5e1fd4122883a853f147c2a38e9509361a5c2b6831d0db109de037809b00d609dc2704289808a0b7213dc1870732277211bc0c106d1089620586dc833b0674155421987fe325a0cec19d15460a7c1518a88833b0a841518a7082fb151c33a412d826e37640964081810227fa0b9c17308ea11e46a2417399f611cc682413380960b2a040c6ef04f501ee66f8cb1037a33c201ac5210a3e139a00ac01506be01ea00ac035002a25f404083f91321020601a801500f614cc040817d133d020601a801512fa12fc01a80151b0a369c217407b802a00d44cc85331b9219ec040897d00f6003400a80351b9226240c387d30916319414480cb1b0a13d46ce81328103005401a89991b9226240c385330932267c006807b9b92005401a899913120ee42a140358102074c01a801500f6372411b407b81020d7c0c380150102)))) (q (q (ReplayFast.packedGroup 6 0x116c18f828919bd00ee0138cfd00d204e40f7804d193a0a1c00c8cc9070600dc7248ec10cfa16043138e5b0b920aa418f8321196200ec05881b5017217b4679800f016a069c678404d809e0bcc0558df50039010e1668cff1a02009c67e80191992017c1a38af119e2010c67c803707060a1c0268c9d009e0bcc055801d0b3a133423382a9064232c403586211a0a0ae409b8076809b006466482cd19fe010c67c83831a02009c67e805f009a341403c8621196201b4190801300eb030c666404d8032010c680805f068e2bc41668143009a03ec088404d99e207a40138cfd0956131400c8cc919fe33e41c18d0305e2013467d82fd083a0b64528404d819211cc267404380460b3467f80950156006466480291a02017c1a38af103ae167472f8043196201d403d804d1a05010e2ce85bb0b36399426680ab00323324014804f00be0d1c5788cf104a6009c67e806b0bbe18842648111036a34142fd81db19e6069c15c81a915da003c09b85fc808316fc0bc85e88073029c05580391961009e04480a91962023466c80191992010467c80370086009c18f80ed193a1acc06c40a98656023466c8043062a009a046c0191992010467c803700862f245e5808d19620d0c19585d50b2233ec17183031a0603c468280a9019103c626c81228153327431a85a500b9023602180fd193a0064664804119f200dc04486b301b20c7c6884089874a010a020c0410087010c7028cb08087010c03bcdd91999010e0448cd900ee160402140778b9a01da044c0e5193a33fc1a58cfb05da16542d0846b0b3a119c2cd8e0d003233246c68cf907060a143b982d7078212c419f84970575021e0728cd880c31ab402c404d80460064664802f01b216542de831f0b36167470685bb00c233cc02680191992136c6828087059233ec130828300222d8404640879a0a11946c68cfd010e33ec4998d96810f0a2c1304061836a01340dc8ec319e1010617f81c906860ca4013859119b100f608a8cb0804f33ec1a1805f17922f2c01e8061193a0c0c21a83691a020104658803b004d018667d80ab010e166c2d08e0d08d2017c0448cf91a06032468282cf00c238ba044c34300be0a3c17f834d06d234042108b66810f02ac00c8cc9005233ec0518058807b33ec0a18019199200f464e80290156021c2e684cd00b236343594087828633ec01e8c9d015600646648029199a04dc1a1805f028e10841b482e300b2133403b403d999a0d0c00c805f060610d41b48d01087600f4658803b020d010e00c8cc9018633fc2f6804280ef017c7178343003233242e2839100ee33cc64181f509d501de09b805f1c5e01846828077069633ea03bc13700ca014c19f826480c307dc1018cf3017233da020c343084201c400c8cc900be00bc0208cd9087e1c5c0ed80770112050467b81fb15f233c467981b900ea33fc03085aa80ef33fc031834300e201dc0548cf303da2be46828cf70ad2071c0214077867a014c72480619c8a134c021cd8d19f10106031833d00a6017c09d80a70bd6076c717403d803233240178063067a014c210813f007a33fc21f8cd9014e18cc31585eb0b9606d40ed8e110722067c187852d19e100f600c8cc90186363467c803389a637c42f6401d805a075a00ccbcb1792006400e8cb100be010c013801d196200640938bc917960e8a013cb9b010d008e6f08c9c803b00f466681190066336406f8c9d004633e4025801917922f2c00e843d19fd007603680a50842017c013804119f60bb42ca859d0b42397c234814708a204e46808cf7068e2bc40888cf1003a33ca020c2f9054e00341644027804e02945e48bcb063e01dc21b85ad1a0211a4228403d8066336406f8c9d0032108431985cd099a1654071809519fd00ce0a880188047018401180f1199a006421082f30b2a1684234863304f1008e00c8bc91796044c08c8cd901be327422e84371a01006600c82e3004633e401e8041063e0cac658803301b203c606f8c9c81b316540528648808300f401180190082336407a80f1062a0c12020cd0301b232c40118cf900320b8c0208cfb050a045c67f80f7193a16542de859b036a383416a8d0509b60acc6794117804633e400c8041076a037c182404185f60bf467f80411939036601e802319f200645e48bcb0252186408f8127022e06d466c856709ba333409b8d0309b233cc0328d05015e078c37b826f040900f601e806181c633fa01ec0df00460ed400c8305007a32c464e8cf9023e3364020c45d075a340201ec0df0046327467c819519f9008e6c6801905f233ec1808c9d05c633f40118117061632c2011c05f0032340c04d80dd19b2333409b82f919f633f419b8301193a02ac17f8cff05c6008c68083470142076c00040238046114200cc0e3003233e467f803d193a0bcc02085b306d501062d9800c8033036402080f700320b141e9800c8033006467d8c9d065e32c41948cfd01460c2a020c01919f633fc0208c9d00c20cbc1948cb1061a33f2030c01919f60bb406c805f058e0a3c67e830d096632c4318811f08d2336422885c31a010106025805f00c1008e70d84b28033089406c804b0bba0a3401186a9003233fc02f8d030082327417b8819103a0ee42d98824803303645e48bcb0032059409e403d80be00f206cc05f01b2048467c817319fa) (q (ReplayFast.packedGroup 6 0xcc04a87f8810f1f4c5e3874880f70054031c6e1010e0224045807b00ca01a4031823d04c6027c05187f90e9e1c6c12c8cd7197e313408d811d00d2019c2b98b1f1bde1d1445d87390e92111c1fe89b88147022c04f8263047a0194034806301461cc412a824719ae32fc306811b023a12b42b98b1f0f321a1c3cf40a38116027c131823d00ca01a4031825719ae32fc08d811d15a1027e03280690e6a1d843ac871f0b5e183c27d83ef0ead02561f7873e8117376403d808b035e06c404f8bde812707c452b408d86562ae2045c07b04d6163203dc08b00f63764282407b80f6022c6ec858c80f739543578dd91b22022c032806900c632ac6568ca70ad201ec049408b811611fc2b9865500ca01a404680938e9e1e3c3bf86810cae15045e38718811b2edc045847f0ae6195404180850126023404a876d0eee145435384bb0f0d0256032806907de195c2a080950e6a2f1c382409580ca01a41f784fb0d7a195c2a0841100ce27dc24a871a8127019403480670eb21e043fc8835182627da046c06500ce181c04687570f1e27dc39f408d8c0e1944032806900ce0fbc1f8824b0e9d022e08e808a81131014044808b8a5e376423f4089810e1b0c1b8840d00ca019c04486f10dda1bfc37485270491022603280670d921a2c0ba80330dad021e04380530f361c5404587970d0e022433f408b8066021e10787a1010e083c38a878b00ca01a41f78657011315045e3874a810f083c3c9407b80f615541e340819d92076203dc25108122b4203cc44f053101de5a78b510acd011e165804703b101d602885b080db30046c5406182760d04132405f8a461a640ea405d8a2e0e6c24e8439040e05bc2a0830703a10076179801c80b3073445b4053847e0f5c13e404d8a1a209400a87c5104a013406b816f0fe2061c3868826809b20940c38827009a003440f404d904a1f1474a86971c0219a428f864f0f56208c25c821c80870214024403f898e055201ec03f042e15ec01e403f87e613543778081047e11b4006403d81260fcc1a48226807731ec1748c6e807300e419c83411ac500e66b0833b1acd00de25e82a080670d8c1e5800c8053130c1f240278f7e1e9c0ba87e680471b9442e401987a20c242498363062e365c6c88bfa8027217c08485ef1a790026019801300120be467c400980660b8c00c8cc90046327401480090b3a0172004c019199200dc67f8383004632740138cfd050e00cc01482e30012336423385bb05520c84658811500ea17b201bc03305f6004a019c023193a00cc67c80bf00260e94009800919b2017c01b831f02a2180a01bc0190066332467c8cff0706008c0138cfd006e34041438c9d0052002466c82a90c4611dc2a985a50622165401e8ccc806f0eb400940338026365c1a28d03013600646648023193a00a40138cfd00d2017c1d683a50076028468085b303b60ce40198cf7028200dc0f68cf3015a11c201bccf71a0234144998569089a299c03e8a608067004c1a28d030136009c02f810d15e217ec41140238012021a009c00919b2039467d8c9d01460064664802719fa33ec0048cd917922f2c18584b3196218d42d28951015a19746794009801204ec0138cfd003233240118cf9006e00cc009803905c60c0c17d8c9d19f602ac02c84cd052500e60098023007e33ec01c80ed0d6500fe1d28012807300cc004813b004e33f401c86bb0525004e0118cf90032332467f8383007e0b44009800919fe109c2068143149a1014097403f804e33f4034802319f2002419c813b0066013464e801919920e0c14382e305fa0efc67d403381160064664802319f200dc0138cfd0066327401f83a519f61acc030403f8286006408040338032332401980c300ed00ce01f8cf3006633c40f486b8806700fc67981db004633e40048019199201bc0f28cfb006603b467f403f80be07840ee81e319ee33c4682806f0219008e0118de1193a340c01dc2f705de030467f4023804633fc01f8ccd00da00ec0138cfd00120064664805f009e00a405580590b36383411581db01420d1413b403f804633fc004802719fa006466483e7021600ee0768c9c8047002409d80191992109c011802901750026680802719fa002419b807880270bc46814009801234140218cf71a02017c01d803f00261bf435f403f9a02014c03c403b815e0b6a009c0091a0a010c67b8139004e33f4034857f0b9202e416d4009808633dc09c802719fa01a400c8cc903de002467c8013196200bc053803b0046013c01f4079875a33ea01dc2cd19fe34041d6831d19f5004e0048cf91a02017c5e48bcb00760b8c1a385df065e004a01dc04319ee07bc09c802719fa01a400c8cc9007632740278029015600fe6fa81d68077002467c8d0100be2f245e583470bbe0cbc180801384a210dc1b44009808633dc0f78139059a33fc0138cfd00d20064664829b0706013464e803b0012014c67d8013196200fc16882fd0ec9004e19080128077009c67e8069059a33fc0218cf7027207bc0268c9d0032332401d803f1962029c190863b1d8100fe1718dde8077009c67e8069059a33fc0218cf7027207bc0268c9d003233241c1829b1a0200ec05380af196233cc68180790c4638340648cfb05fa00fc1188cdf06120b640c44079804e33f4143801919920e0c01b84b10552) (ReplayFast.packedGroup 6 0x17645cc8bb908ea2eea022c0050a3214740228363010600540c040458a36146415883e08083012c2ee403f83e60662014c3bb005100e60e680d68027324c0234009807a025c01f82630482065c004801510be1b8c1288109002634f423a8d3f03660d4c35181d102de00e201fc1c3001900e63f587d5102a243c433402f8a4a00fa014c3bd1069009603180408043018c280401b80c62c02008c0630b71003e0318e488007009426d800f067a0ce400183a501de06d469380110d1209ac1518ce48023349c0da8d0f0d6e06dc0088ce480070e94697801b00060e946978c75036a0e741d380211a3a06e40db8cc119d201ac0228dd280430e9c1ce8003074a31d4014401b8042000c1d281b5073a0e9c00d81ad1a39006e00d8c75036a06e40db8cc119d2177c03c8166801f0ce40078d471a6600bc663806b016e03840868ccb1aae163c0738cdc805f06d40e081b919de1a24691400f867a0ce41a5800e804b0d0419e840d067200946c6802f052a0e946ae803905ea35ba017c02f036a10341a0833d067200941358cc51a4206f41a0833d19da36346ad8d6905ea00e4603818480730cd4189835d009900be1a0833d000600bc0da80391aca019c0d84039836a000c1d583b10e7900960128616805f32441d28c7e805307f42e84025874a00e2008c0450119003e0da8d5f1a62003c66181c1037233ac3448d1e801f06d41354007801e001c171802500c204ec053820b0b4211a40a384210b3a397c5ab831f08a2173c017805704d206d42da81db041202246968237068a35541778d44801f01b4105859d1cbe191409d80a70b4211a40a38b5707fa173c0178057000e00940308421063e11442dd859b009e0cd419c827101a601d4007804f0b9e04ec01780570416166c2ce85bb1cbe2d5c32280a70b4211a40a383fd00da001c19c827101a601d419a82e3004a0184210831f046e34b2007c2e3046e01ea003c06300da018409d80a70416168423481470b3a397c5ab83fd08a219142d1846f089616ec2cd8e130b9e00bc02b84cd0052033c0698011001e031c062851500ca09142bb82190b2e12a4256832102f601a404381b90412001c238833d082601c411c82350a52063a038ce13031a01c2034c13b00ae384c3098e65009e19942f38177067a104c034825503420694038c071011635b425084868117139429084a1090901c624f83cf16da0f8c2cc406983ce06ac12f8333095e063c272823a805304ec053820b0b4211a40a38069004a01b4030859d1cbe2d5c1fe84510c8a16ec233859b0c26173c017805704d21334027851700520fa46db84a700ea021c0458071037a079c0bb849d18e2104c12f40718a2e0a7c2f3817100e1022e1fe81b50eb608ac0ed808994ae01ee0778d3480e301c400880cd055901c6031807101a101d6031851707d2129c0148db7014e00bc0e0820900ea08a411580cd04460c94038c29d072d0096036813b014e082c2d08469028e167472f8b5707fa114432285bb0b36173c0178057009e050c0128207038206e42c78209045601d41388069036a03bc026807119ce1a240ae4071840601ec691807108d901ee101806f08d901d606880d3018a145c1338028804b01a4017813b00ae082c2ce85bb1cbe2d5c32280a70b4211a40a383fd00da021c26d813b014e082c2d084690b3a397c5ab831f08a200bc02b84cd0286009403a833d067203bc69883151a6501d6129804f02ee03bc0ae402580c6082c2ce8e5f16ae0c7c2d0846908a204ec053859b009e01ec0f5807504560cf40778d31004a34ca03dc20b0b4211a422885cf036a03bc0b48cf480db018409d80a70416168423484510b363994017805704d213342e781b5009e01b433280890116136c60c809102d201ea048c06300ea0cf41d28c108117136c2a4854d17c6079c0bb81ab067a05640af8c11033601ea044c5490a9a39940da8c2501262ff40de81e7177a06ac0b0815f17b901b6030820b0b4211a422885cf036a01b40e081b90112022c048868902c60c6c62e409181de2fca045c0ef176502266208ba30d122fa2036c0610276029c10585a108d2051c2ce8e5f16ae0ff4322802f00ae022403684db1881022609d80a70416168423485cf005e015c136861d0b12186c2c180610b3a397c22886450b3619647098269011213bc271854b0a8e08e40d281c502b6024420d408980f602240778c18811306d4543407b978a136c5ee406180c604ec053820b0b4211a40a3859d1cbe2d5c1fe86450b76166c32c802f00ae1334027834100c216d40f780870a8e152c20d40698276029c10585a108d2051c2e7802f00ae01ec034408784da15141cd806501a501b6602806c80f706d4105859d1cbe19145ab83fd041201ec6028c011b1607ac0f3800902d2341a03dc1db04d206d452b406980c604ec053820b0b4211a40a3859d1cbe2d5c18f84510b3600bc027847104560d0419e840f029a01a46a08d471aa2009614a802480d30e946ec8cd080cf05b40b5889a80cb1454312406380ca018c03d80730e56148c03481d480cb01a40318065030e124c043406582de019403386c30d161b22043c5370a421b6a034c0690d2e380430480890d0e021a044c711178e1d12034c6970ca60194034808900661a5c3048bc70f9a194c03280690e320fbc38540898e9e))) (q (ReplayFast.packedGroup 6 0x3c6e4883710ba0ee4002400f839e14cc006803502de001c210800f0106005400e83b90fea127446386d302fd007601a816f001e366c0038421010600540c3853b0d2e17d41a887f31006147c24d84bb0ffd003e079800e802b14cc00a801d0d8a036a00ec07d0f9d005603e87cf002a1f5c0038421057a1ac434c8d9b010614441f286910f8d00563eb80070842020c00587a5006e1f4a003c015003a001c3e687b30fca1fe442a817d04b6017c305864710a1001e0198006803b005403e801d007a213200ec0330039001e003835b055500761b180068037093c2aa801b042e07440a78e1704fd006e2ab824f029e01642aa814f0aae0004127826904fe043c6f6863d083e02140e58319003605240968191031607fc0dd8e6b1cf2014458181448037053c127855501d60a02000c05301320d8c01e80430002005e003819c800300f41b1809900860b1400080491bbe068a000c0011735004e0008d88802300042b3400f8c5e001e00a8dc900020044205801f049e003c0038073009a060c2bd85670726061c61e814b0006016c41b802700460db41fb83bb1d2a117c30281f90d2e1a4c329810307e212943f440118556003e039885d009a003c6e48029009a003c35886970c860044039800514fa20d42e080028023021400f8488801f061c007804302ae093400880cb0cd600e438e857d04a60fb41da82728023061c0078e950d2e17d4021800700e6302c4a782af0459003e039800115aa10140ab8b9b0ad6000c31e810f06be0c641528a8a800f01cc3e74005852e000e00183d30a7a000e00180151091000e424807310862124425818700060014386816f01ae11f400640059092212c0c38e950d2e00f42a38511006600342bd85e1000a233c308832d14ed001601e8849001a15ec2f08033109621c413a8036800721244258187108600f428f854700661d044f387f9111e036c25e83eb13b1000600180eb0001000e00080030606000406f80b2800730fc0268001000630bc1758004800701340008003185a0bc4002c0ed186d000e000851b0a3a0d52000c00306c63644000400380060004026800505da08041d68b5301c230ba002c00304022ba40708afe8007000c5878007009a00ac002851b0a3a0cbc16240058a3a146c162831f0006132c572800515f6158c57781d90062077c0ee8af302d22bda001c001075a000a003c39f0001000e001804d0a361474162803a8007013401d831f000a146c28e8003181e0cbc5998233036a070404e8baa800701341778c8d0742000627c84ff001e0ecc007800100c2000c1af804d0a361474162800680070184000804d001e000c003c045007d000e008800f0006000403080050ac2146c2b1851d058a0cbc146831f002e04cc6498013011e015459d8b550062001c0ed84b5171d00460078001009a01840028c1705ee3082007c001003a158428d85630a3a03fc00782c5065e03e409a400f800201841d2803b0099000e00e800301de322a001c001009a018417b8c9480030184002855b06ca008417f84df000230746358c950cda168c7148005183a009462a85bf01d22e42000c0050ab6137c17f82fb076a0d941718025000230346078c09050a0cf40a082d30c5a391470880030156012c5be8615023e04545f08b4d16be090c09540038282013c002817700363af45f04001809e02b4001833d000231bc62c8637028207840084001867a00046228637020a19b2000c33d015a05040f08000800702b40278c6118f63124336814103c2133437b8003001d008627c84ff076600142ad84df05f20d9400e8061004a008460e8c6b192a315433685a31c5216fc0738b90804b06fc086402180c200741b280050ab6137c012802101ce2e12010c061003a0d94002855b09be00941718141008200b40238c17015a07842b880030041011e00e820100ad010617c80e71711009617c82e3000a02ac0128585181a026c0868ee5188a164c2d14025800a117460b8c8d013619b408685a30b26314200ec061000a156c6018c3b00c62e040208365004a30dc02382f9185a137c61f801d0136168c0868e290b7e30a2023c4f909fe0eca012c365000a300c027855b05f6137c61f8c2f01360cf40868025185101060318b811876018428d851d009a0104023835f058a30b417483a5185d011e026813b000a300c056804f0ac2146c2b1855b0a3a038c1d2846100ee30bc1748c2d058a0ca418f804706ae30cc5ab81db1606169a020c04d00c6018428d851d186e0bcc1768c2d185e0104080406381d20374059402b80562c52030caff01de0384198401b800a050400d800f03c22f0a02bc0e101ce2d1202ac04d0a3a00a4248404b800a02b40528b28808f30b41978b2c80770154015803a808b0bdc1798c6e807f319c17a8c8c805700ac5b28b0880570b9c1778b04802318d40084005800a086c03f821309fa00ac14880a0800b001428c82410a36060c5d08131004e3abc0118259185100ae28d8005005601bc035809b0e262ee45fc8b3f037a135c37d87010df2131c64d402b8056037c076802b09f2146427f819307660d1c0a98241016500ae002851b0a32147402282690426060c01f804d05622c545dc802b0bb2008c0398c3f106e02f41dd8b95056a015a01fc045007e146c00281830a32136c1ae82ab10be) (q (ReplayFast.packedGroup 4 0x62001c031000600dc0058001003e281400380230de600d2005c01d00160084007808300121274006c16f001a0112007c021001200540058083007e0944021805c8017003c00e8a050012002c29f80210a9a004a005c02d002a00845028009006600142a6842106a205d40058013800610e2005c2210a8a15044b78eab05823874057813703ba08342e981468013002c01d800b00120102005c00b000a12e4003400b801609ec06a8db28017006c0158027005e002c00980288057002c009802a804f002c0098026805f09ec0e980070612011c0b7802e803308bc00e400d80320032012c157080a032c1278dfc80131434004401b800e12f425d84b9003e00e40058004802712f4003400387ee000a008c221043e0092000c0010022093410b803d0af6006c009814f0be202dc10a80810cf20dd2008c3f30092085c2bd8359044e15ac126801b0022049430a856480931bbc1f9836506b20972002c00510b5011e002885e808b00142ec4043800a0422020c0050a1500fe0028d78807700146d04039800a249201bc005120900d600288f480630014496402d800a219a015c005115500a600288e8804f001444c4025800a2552011c005128900860028800803f001443d401d800a1f5200ac0051029003e002883c800f218c002c00700fa) (ReplayFast.packedGroup 1 0x50d1b92000c002800b002200fc0418a05000200241f28db7001a08a2002c35f000e0d8c019800b000201140028025002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23092 : (runProg 6 (evenMask 217) (s23092,get4 s23092 0) p23092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h75 h76 h78 h84 h90 h93 h104 h107 h109 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s23092 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1174 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2386 126),(R Z6493 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3574⟩,⟨⟨(R u78 Z290 78),(R Z5212 u91 91),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1658,(R Z5734 u117 117),Z1658,Z1658⟩,⟨Z2633,Z6652,Z2633,Z2633⟩,Z3820⟩,⟨⟨(R u76 Z598 76),(R (R Z5333 u90 90) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u104 Z1857 104),(R Z5992 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2954 121),(R Z7594 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4252 u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5463 u91 91) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2149,(R Z6310 u28 28),Z2149,Z2149⟩,Z3318,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5133 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),Z5611,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,(R Z6526 u116 116),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z5237,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1724,(R Z5773 u127 127),Z1724,Z1724⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6842 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3864⟩,⟨⟨(R u78 Z690 78),(R Z5367 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7672,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4324 u91 91)⟩,⟨⟨Z1032,(R (R Z5498 u91 91) u127 127),Z1032,Z1032⟩,⟨(R u107 (R u75 Z2222 75) 107),(R Z6362 u28 28),(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,Z3355,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5648 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2503,(R Z6567 u28 28),Z2503,Z2503⟩,Z3703⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5266,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1757,(R Z5839 u117 117),Z1757,Z1757⟩,⟨(R u62 Z2790 62),Z7016,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5413 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1997 7),Z6098,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u116 116),(R Z7750 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z1088,(R Z5526 u93 93),Z1088,Z1088⟩,⟨(R (R Z2266 u12 12) u43 43),Z6404,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3441,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R Z5697 u127 127),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨Z2585,Z6602,Z2585,Z2585⟩,Z3760⟩,⟨⟨(R u76 (R u75 Z575 75) 76),Z5305,(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨(R Z1814 u67 67),Z5930,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 Z2936 57),(R Z7510 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5439 u91 91) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6252,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u126 Z3205 126),Z7820,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2304,Z6450,Z2304,Z2304⟩,Z3522,(R (R (R Z5092 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5117 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1184,Z5591,Z1184,Z1184⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6498,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3591⟩,⟨⟨(R u7 Z304 7),(R Z5222 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1668 1),Z5741,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2658,Z6672,Z2658,Z2658⟩,Z3830⟩,⟨⟨(R Z620 u14 14),(R Z5341 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1873,Z6002,Z1873,Z1873⟩,⟨(R u121 Z2961 121),Z7639,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4276 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z5469 u91 91) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2161,Z6318,Z2161,Z2161⟩,Z3323,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5142 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5625 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2467,(R Z6534 u28 28),Z2467,Z2467⟩,Z3641⟩,⟨⟨(R u7 Z337 7),(R Z5243 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1734,(R Z5784 u117 117),Z1734,Z1734⟩,⟨Z2732,Z6926,Z2732,Z2732⟩,Z3874⟩,⟨⟨(R u78 Z696 78),(R Z5375 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u104 Z1951 104),Z6058,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3033 57),(R Z7693 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4344 u91 91)⟩,⟨⟨Z1047,(R Z5509 u93 93),Z1047,Z1047⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6370,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3373,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1471 u30 30),Z5661,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2518 57),Z6574,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨(R u1 Z404 1),Z5275,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1761,(R Z5846 u127 127),Z1761,Z1761⟩,⟨Z2837,(R Z7097 u28 28),Z2837,Z2837⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z782 u14 14),(R (R Z5421 u91 91) u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6114,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7756 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z1105,(R Z5532 u93 93),Z1105,Z1105⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6410 u28 28),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3469,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5194 u90 90) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1606,(R Z5709 u109 109),Z1606,Z1606⟩,⟨(R (R Z2608 u116 116) u118 118),Z6616,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3776⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z5312 u127 127),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u57 Z2941 57),Z7546,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4195 u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5447 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2078 104),Z6264,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3231,(R Z7832 u116 116),Z3231,Z3231⟩,Z4508⟩,⟨⟨(R u7 Z1145 7),(R (R Z5564 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2313,(R Z6455 u28 28),Z2313,Z2313⟩,Z3545,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5122 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 Z1212 120),Z5598,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2404,Z6507,Z2404,Z2404⟩,Z3596⟩,⟨⟨(R u7 Z316 7),(R Z5228 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u65 Z1694 65),(R Z5748 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z6698,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3850⟩,⟨⟨(R (R (R (R Z651 u73 73) u79 79) u93 93) u109 109),(R Z5350 u90 90),(R (R (R (R Z651 u73 73) u79 79) u93 93) u109 109),(R (R (R (R Z651 u73 73) u79 79) u93 93) u109 109)⟩,⟨Z1893,Z6016,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4291 u90 90)⟩,⟨⟨Z943,(R (R (R Z5484 u91 91) u109 109) u117 117),Z943,Z943⟩,⟨Z2183,Z6338,Z2183,Z2183⟩,Z3328,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1352,(R (R Z5631 u109 109) u127 127),Z1352,Z1352⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6544 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3647⟩,⟨⟨(R u71 Z361 71),Z5256,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1743,(R Z5821 u109 109),Z1743,Z1743⟩,⟨Z2741,(R Z6961 u28 28),Z2741,Z2741⟩,Z3878⟩,⟨⟨(R u78 Z702 78),(R (R Z5390 u90 90) u109 109),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u104 Z1965 104),Z6070,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7714,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5514 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6386,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3384,(R (R (R Z5065 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5668 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2542 121),Z6586,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5290 u109 109),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1765,(R Z5853 u117 117),Z1765,Z1765⟩,⟨(R Z2850 u56 56),(R Z7355 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R (R Z5426 u91 91) u93 93),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u71 Z2021 71),(R Z6132 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R Z7765 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R Z1124 u118 118),(R Z5537 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6422,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3489,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5200 u90 90) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5715,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2617,(R Z6624 u116 116),Z2617,Z2617⟩,Z3783⟩,⟨⟨(R u76 Z583 76),(R (R Z5320 u90 90) u91 91),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1832,Z5976,Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R Z7568 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4203⟩,⟨⟨Z869,(R (R Z5453 u91 91) u127 127),Z869,Z869⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6284,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R Z3235 u64 64),Z4528⟩,⟨⟨(R u71 Z1158 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2320,Z6472,Z2320,Z2320⟩,Z3550,(R (R (R Z5103 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5128 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1224 120),Z5603,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2426 u43 43),Z6519,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3614⟩,⟨⟨(R u71 Z322 71),(R Z5233 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1706,(R (R Z5767 u109 109) u127 127),Z1706,Z1706⟩,⟨Z2669,Z6708,Z2669,Z2669⟩,Z3860⟩,⟨⟨(R u78 Z684 78),(R (R Z5362 u90 90) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6028,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7656,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5490 u91 91) u117 117),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z2188,Z6350,Z2188,Z2188⟩,Z3341,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5152 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5636,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u104 Z2489 104),(R Z6555 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3663⟩,⟨⟨(R u71 Z366 71),Z5261,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1750,(R (R Z5831 u109 109) u127 127),Z1750,Z1750⟩,⟨(R u62 Z2777 62),(R Z6994 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩,⟨⟨(R u7 Z713 7),(R Z5397 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1992 7),Z6080,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7735 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4379 u93 93)⟩,⟨⟨Z1079,(R (R Z5520 u93 93) u127 127),Z1079,Z1079⟩,⟨Z2254,(R Z6394 u116 116),Z2254,Z2254⟩,Z3390,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1560,(R (R Z5686 u109 109) u127 127),Z1560,Z1560⟩,⟨Z2564,(R Z6594 u116 116),Z2564,Z2564⟩,Z3750⟩,⟨⟨(R u76 Z481 76),Z5296,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1790 u43 43),(R (R Z5871 u117 117) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7413 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z811,(R Z5433 u91 91),Z811,Z811⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6240,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3199 126),(R Z7785 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4443⟩,⟨⟨(R Z1128 u118 118),(R (R Z5543 u93 93) u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2297,Z6440,Z2297,Z2297⟩,Z3506,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93)⟩⟩,⟨⟨⟨Z270,(R (R Z5204 u90 90) u117 117),Z270,Z270⟩,⟨Z1649,(R Z5730 u109 109),Z1649,Z1649⟩,⟨Z2623,Z6644,Z2623,Z2623⟩,Z3803⟩,⟨⟨(R u76 Z588 76),(R (R Z5327 u90 90) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u104 Z1845 104),Z5984,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2949 121),(R Z7589 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4236⟩,⟨⟨(R Z887 u20 20),(R Z5458 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2140,Z6300,Z2140,Z2140⟩,(R u126 (R u120 Z3304 120) 126),(R Z4560 u109 109)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5573 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2356 62),(R Z6486 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3568,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2388 126),(R Z6494 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3575⟩,⟨⟨(R u78 Z291 78),(R Z5215 u91 91),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨Z2635,Z6660,Z2635,Z2635⟩,Z3823⟩,⟨⟨Z599,(R (R Z5334 u90 90) u93 93),Z599,Z599⟩,⟨(R u104 Z1862 104),Z5996,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2955 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5465 u91 91) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2151,(R Z6312 u28 28),Z2151,Z2151⟩,Z3320,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u57 Z1244 57),(R Z5613 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2455,(R Z6528 u116 116),Z2455,Z2455⟩,Z3632⟩,⟨⟨Z334,(R Z5239 u109 109),Z334,Z334⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨Z2723,(R Z6847 u28 28),Z2723,Z2723⟩,Z3866⟩,⟨⟨(R u78 Z692 78),(R (R Z5369 u90 90) u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1934,Z6048,Z1934,Z1934⟩,⟨(R u57 Z3022 57),Z7674,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4328 u91 91)⟩,⟨⟨Z1034,(R (R Z5502 u91 91) u127 127),Z1034,Z1034⟩,⟨(R u107 Z2223 107),(R Z6363 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3357,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1461,(R Z5652 u127 127),Z1461,Z1461⟩,⟨Z2507,(R Z6568 u28 28),Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u1 Z392 1),(R Z5267 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1758,Z5841,Z1758,Z1758⟩,⟨(R u62 Z2792 62),Z7018,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z758,(R (R (R Z5414 u90 90) u117 117) u127 127),Z758,Z758⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6100,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z3123 u116 116),(R Z7751 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4396 u93 93)⟩,⟨⟨Z1089,(R (R Z5528 u93 93) u117 117),Z1089,Z1089⟩,⟨(R u107 Z2269 107),Z6406,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3443,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R Z5701 u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2586,Z6604,Z2586,Z2586⟩,Z3762⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z5306 u127 127),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨Z1818,Z5942,Z1818,Z1818⟩,⟨(R u57 Z2938 57),(R Z7520 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5441 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6254 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3206 126),Z7822,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4472⟩,⟨⟨(R u7 Z1139 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2306,Z6451,Z2306,Z2306⟩,Z3524,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1203 u20 20),(R Z5594 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6500,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3593⟩,⟨⟨(R u7 Z305 7),(R Z5223 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u1 Z1672 1),(R Z5742 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z6690,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩,⟨⟨(R Z621 u14 14),(R Z5342 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1879,Z6004,Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z7641 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5471 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2162,Z6324,Z2162,Z2162⟩,Z3324,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5143 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5626 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6536 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3642⟩,⟨⟨(R u7 Z339 7),Z5245,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1735,(R (R Z5785 u117 117) u127 127),Z1735,Z1735⟩,⟨Z2735,Z6929,Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u78 Z699 78),(R Z5376 u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u104 Z1954 104),Z6060,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3043 u43 43),(R Z7694 u28 28),(R Z3043 u43 43),(R Z3043 u43 43)⟩,(R Z4347 u91 91)⟩,⟨⟨Z1049,(R Z5510 u93 93),Z1049,Z1049⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6374,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3375,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1472 u30 30),(R Z5662 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2530,Z6576,Z2530,Z2530⟩,Z3715⟩,⟨⟨Z440,(R Z5276 u127 127),Z440,Z440⟩,⟨Z1762,(R Z5848 u117 117),Z1762,Z1762⟩,⟨Z2839,Z7159,Z2839,Z2839⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5423 u91 91) u93 93) u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2016 71),Z6124,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7758 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4415 u93 93)⟩,⟨⟨Z1108,(R (R Z5534 u93 93) u109 109),Z1108,Z1108⟩,⟨(R u107 Z2274 107),(R Z6412 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3470,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1614,Z5710,Z1614,Z1614⟩,⟨(R Z2611 u118 118),Z6618,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3778⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R (R Z5315 u90 90) u91 91),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1826,Z5968,Z1826,Z1826⟩,⟨(R u57 Z2942 57),Z7548,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5448 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,Z6268,Z2083,Z2083⟩,⟨(R Z3232 u64 64),Z7837,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4516⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2316,Z6460,Z2316,Z2316⟩,Z3546,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 Z1217 120),(R Z5600 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2409,Z6508,Z2409,Z2409⟩,Z3606⟩,⟨⟨(R u7 Z317 7),(R Z5229 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1695 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z6700,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩,⟨⟨(R u78 Z679 78),(R Z5353 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7648 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5486 u91 91) u109 109),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z2185,Z6340,Z2185,Z2185⟩,Z3333,Z4667⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,Z5632,Z1359,Z1359⟩,⟨(R u104 Z2482 104),(R Z6546 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3649⟩,⟨⟨(R u71 Z362 71),(R Z5257 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1744,(R (R Z5822 u109 109) u127 127),Z1744,Z1744⟩,⟨Z2743,(R Z6980 u116 116),Z2743,Z2743⟩,Z3879⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1975 u118 118),Z6074,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3071,Z7719,Z3071,Z3071⟩,(R Z4369 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5516 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2236 107),Z6387,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3385,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5176 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6588,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R (R Z5291 u109 109) u127 127),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R Z1787 u43 43),(R Z5858 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 Z2857 120),(R Z7358 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u71 Z2022 71),Z6142,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7767 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4424⟩,⟨⟨(R Z1125 u118 118),(R (R Z5538 u93 93) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6424,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3498,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5201 u90 90),Z247,Z247⟩,⟨Z1637,(R Z5716 u127 127),Z1637,Z1637⟩,⟨Z2619,Z6628,Z2619,Z2619⟩,Z3789⟩,⟨⟨(R u76 Z584 76),(R (R Z5321 u90 90) u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z7578 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4216⟩,⟨⟨Z873,(R Z5454 u91 91),Z873,Z873⟩,⟨(R u121 Z2117 121),(R Z6288 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u120 Z3301 120) 126),(R Z4540 u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z5570 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2348,Z6479,Z2348,Z2348⟩,Z3563,(R (R (R Z5104 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1228 120),(R Z5604 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2427 u43 43),Z6520,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3615⟩,⟨⟨(R u71 Z325 71),(R (R Z5234 u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1712,Z5768,Z1712,Z1712⟩,⟨Z2674,(R Z6710 u116 116),Z2674,Z2674⟩,Z3861⟩,⟨⟨(R u78 Z686 78),(R Z5363 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6040,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7658 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4315 u91 91) u93 93)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z5492 u91 91),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u107 Z2217 107),Z6352,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3351,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5639 u117 117),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u104 Z2491 104),(R Z6558 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3674⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5262,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1752,(R (R Z5833 u109 109) u117 117),Z1752,Z1752⟩,⟨(R u62 Z2780 62),(R Z6995 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩,⟨⟨(R u7 Z714 7),(R Z5401 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1993 7),Z6086,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7737 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4380 u93 93)⟩,⟨⟨Z1080,(R Z5521 u93 93),Z1080,Z1080⟩,⟨Z2256,Z6398,Z2256,Z2256⟩,Z3413,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5181 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1566,Z5691,Z1566,Z1566⟩,⟨Z2576,(R Z6596 u116 116),Z2576,Z2576⟩,Z3754⟩,⟨⟨(R u78 Z484 78),(R Z5297 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1791 u43 43),Z5890,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7430,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5435 u91 91) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z2067 104),Z6244,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3200 126),Z7802,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4444⟩,⟨⟨Z1129,(R Z5544 u93 93),Z1129,Z1129⟩,⟨Z2299,Z6446,Z2299,Z2299⟩,Z3517,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z5206 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1654,(R (R Z5731 u109 109) u127 127),Z1654,Z1654⟩,⟨Z2626,(R Z6646 u116 116),Z2626,Z2626⟩,Z3805⟩,⟨⟨(R u76 Z589 76),(R (R Z5328 u90 90) u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u104 Z1849 104),Z5986,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2950 121),(R Z7590 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z888 u20 20),(R Z5459 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2141,Z6304,Z2141,Z2141⟩,(R u126 (R u120 Z3305 120) 126),Z4564⟩,⟨⟨(R u71 Z1169 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2360 62),(R Z6488 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3569,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5115 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1177,(R (R Z5586 u93 93) u127 127),Z1177,Z1177⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6495 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3579⟩,⟨⟨(R u78 Z293 78),(R Z5216 u91 91),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u1 Z1663 1),(R Z5737 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2636,Z6664,Z2636,Z2636⟩,Z3824⟩,⟨⟨Z615,(R (R Z5338 u90 90) u93 93),Z615,Z615⟩,⟨(R Z1868 u116 116),Z5998,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2958 121),(R Z7596 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5466 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2157,Z6314,Z2157,Z2157⟩,Z3321,(R Z4632 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z5136 u20 20) u84 84),Z35,Z35⟩,⟨(R u57 Z1248 57),Z5615,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2458,Z6531,Z2458,Z2458⟩,Z3633⟩,⟨⟨(R u7 Z335 7),Z5241,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1729,(R Z5778 u127 127),Z1729,Z1729⟩,⟨Z2725,Z6920,Z2725,Z2725⟩,Z3868⟩,⟨⟨(R u78 Z693 78),(R Z5371 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1945 u40 40),Z6052,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3029 57),(R Z7688 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4332 u91 91)⟩,⟨⟨Z1044,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1044,Z1044⟩,⟨(R u107 (R u75 Z2224 75) 107),Z6366,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,Z3359,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1469 u30 30),(R Z5655 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2509 57),Z6570,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R u1 Z395 1),Z5270,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1759,(R Z5842 u127 127),Z1759,Z1759⟩,⟨Z2825,Z7021,Z2825,Z2825⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5417 u90 90) u127 127),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6110,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3124,(R Z7753 u28 28),Z3124,Z3124⟩,(R Z4399 u93 93)⟩,⟨⟨(R Z1098 u30 30),(R Z5530 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2270 107),Z6407,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3445,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5704 u117 117) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2596,Z6608,Z2596,Z2596⟩,Z3763⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z5308 u117 117),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1820,Z5954,Z1820,Z1820⟩,⟨(R u57 Z2939 57),(R Z7524 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5444 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6256 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3209 126),Z7829,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4473⟩,⟨⟨(R u7 Z1141 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2308,Z6452,Z2308,Z2308⟩,Z3528,(R (R (R Z5095 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5120 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5596,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,Z3594⟩,⟨⟨(R u7 Z306 7),(R Z5224 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1689 65),(R Z5743 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z6694 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩,⟨⟨(R Z623 u14 14),(R (R Z5344 u90 90) u109 109),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R u121 Z2964 121),(R Z7643 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R Z938 u20 20),(R (R Z5472 u91 91) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,Z3325,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1312 u28 28),(R (R Z5628 u109 109) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2477 u64 64),(R Z6538 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3644⟩,⟨⟨(R u7 Z340 7),Z5248,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1736,(R Z5788 u127 127),Z1736,Z1736⟩,⟨Z2738,Z6931,Z2738,Z2738⟩,Z3876⟩,⟨⟨(R u78 Z700 78),(R Z5380 u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1957,(R Z6062 u28 28),Z1957,Z1957⟩,⟨(R u121 Z3046 121),(R Z7696 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5511 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6376,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3376,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5172 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1541 126),Z5665,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),Z6577,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩,⟨⟨Z450,(R Z5287 u109 109),Z450,Z450⟩,⟨Z1763,(R (R Z5849 u117 117) u127 127),Z1763,Z1763⟩,⟨Z2842,(R Z7322 u28 28),Z2842,Z2842⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R (R Z5424 u91 91) u93 93),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u71 Z2018 71),Z6126,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7763 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4416 u93 93)⟩,⟨⟨Z1114,(R Z5535 u93 93),Z1114,Z1114⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6416,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3471,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5197 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5711,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6620,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3780⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R (R Z5317 u90 90) u91 91),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1827,Z5972,Z1827,Z1827⟩,⟨(R u57 Z2943 57),Z7551,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z856 65),(R (R Z5450 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z6272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3233 u64 64),Z7839,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4523 u109 109)⟩,⟨⟨(R u7 Z1148 7),(R Z5566 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2318,Z6464,Z2318,Z2318⟩,Z3547,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5125 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1222,Z5601,Z1222,Z1222⟩,⟨Z2417,Z6512,Z2417,Z2417⟩,Z3610⟩,⟨⟨(R u71 Z318 71),(R Z5230 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1698 65),(R Z5752 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6702 u116 116),Z2665,Z2665⟩,Z3858⟩,⟨⟨(R u78 Z680 78),(R Z5356 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1919 u109 109),(R Z6022 u116 116),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7649 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5487 u91 91) u109 109) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2186,(R Z6342 u116 116),Z2186,Z2186⟩,Z3337,Z4668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5150 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5633,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u104 Z2485 104),(R Z6548 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3651⟩,⟨⟨(R u71 Z363 71),Z5258,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1746,(R (R Z5827 u109 109) u127 127),Z1746,Z1746⟩,⟨Z2744,(R Z6990 u116 116),Z2744,Z2744⟩,Z3880⟩,⟨⟨(R u78 Z704 78),(R (R Z5395 u90 90) u109 109),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1977,Z6076,Z1977,Z1977⟩,⟨(R Z3092 u64 64),Z7729,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4371 u93 93)⟩,⟨⟨Z1076,(R (R Z5517 u93 93) u117 117),Z1076,Z1076⟩,⟨Z2242,Z6390,Z2242,Z2242⟩,Z3386,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5177 u20 20) u84 84) u127 127),Z141,Z141⟩,⟨Z1554,(R Z5671 u127 127),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6590,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z5292,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1788,(R (R Z5859 u117 117) u127 127),Z1788,Z1788⟩,⟨(R u120 Z2858 120),(R Z7361 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨(R u78 Z799 78),(R (R Z5429 u91 91) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u71 Z2023 71),Z6154,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4432⟩,⟨⟨(R Z1126 u118 118),(R Z5540 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u76 Z2281 76),Z6428,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3501,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5202 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1638,(R Z5725 u109 109),Z1638,Z1638⟩,⟨Z2620,Z6630,Z2620,Z2620⟩,Z3799⟩,⟨⟨(R u76 Z585 76),(R (R Z5325 u90 90) u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R u57 Z2947 57),Z7584,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4224 u109 109)⟩,⟨⟨Z882,(R (R Z5456 u91 91) u109 109),Z882,Z882⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6292,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3302 126),Z4548⟩,⟨⟨(R u71 Z1163 71),(R (R Z5571 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2351 62),Z6480,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3564,(R (R (R Z5105 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5131 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1229 u84 84),Z5606,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2432 107),Z6522,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3616⟩,⟨⟨(R u71 Z326 71),Z5235,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1717,(R Z5770 u117 117),Z1717,Z1717⟩,⟨Z2680,(R Z6808 u28 28),Z2680,Z2680⟩,Z3862⟩,⟨⟨(R u78 Z687 78),(R (R Z5365 u90 90) u109 109),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6042,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7667,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4316 u91 91) u93 93)⟩,⟨⟨Z1023,(R (R Z5493 u91 91) u127 127),Z1023,Z1023⟩,⟨(R u107 (R u75 Z2219 75) 107),Z6354,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,Z3352,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5155 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5645,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u104 Z2497 104),(R Z6560 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3675⟩,⟨⟨(R u71 Z368 71),Z5263,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1754,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1754,Z1754⟩,⟨(R u62 Z2781 62),(R Z6997 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3885⟩,⟨⟨(R u7 Z719 7),(R (R Z5407 u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),Z6092,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3118 u116 116),(R (R Z7739 u28 28) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4384 u93 93)⟩,⟨⟨Z1082,(R Z5522 u93 93),Z1082,Z1082⟩,⟨Z2259,Z6399,Z2259,Z2259⟩,Z3415,(R (R (R Z5072 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1577,(R Z5692 u127 127),Z1577,Z1577⟩,⟨Z2581,Z6599,Z2581,Z2581⟩,Z3756⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z5299 u117 117),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u107 Z1799 107),(R Z5915 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7475,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5437 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6248,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 Z3202 126),Z7814,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4452⟩,⟨⟨(R u7 Z1132 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2300,Z6447,Z2300,Z2300⟩,Z3519,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z5207 u90 90) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1655,Z5732,Z1655,Z1655⟩,⟨Z2631,(R Z6648 u116 116),Z2631,Z2631⟩,Z3806⟩,⟨⟨(R u76 Z590 76),(R (R Z5329 u90 90) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u104 Z1851 104),Z5988,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2951 121),(R Z7591 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4248⟩,⟨⟨Z897,(R (R Z5460 u91 91) u117 117),Z897,Z897⟩,⟨Z2143,Z6306,Z2143,Z2143⟩,(R u126 Z3306 126),Z4584⟩,⟨⟨(R u71 Z1171 71),(R Z5579 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2362 62),Z6491,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3570,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5116 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,Z5588,Z1182,Z1182⟩,⟨(R u126 Z2391 126),(R Z6496 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3589⟩,⟨⟨Z296,(R (R Z5218 u91 91) u117 117),Z296,Z296⟩,⟨(R u1 Z1666 1),(R Z5739 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2638,(R Z6668 u116 116),Z2638,Z2638⟩,Z3825⟩,⟨⟨Z618,(R Z5340 u90 90),Z618,Z618⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z7633 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4272 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5467 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2159,Z6316,Z2159,Z2159⟩,Z3322,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1282 u73 73) u90 90) u91 91) u93 93),(R Z5616 u127 127),(R (R (R (R Z1282 u73 73) u90 90) u91 91) u93 93),(R (R (R (R Z1282 u73 73) u90 90) u91 91) u93 93)⟩,⟨Z2461,Z6532,Z2461,Z2461⟩,Z3635⟩,⟨⟨(R u7 Z336 7),Z5242,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1730,(R Z5782 u127 127),Z1730,Z1730⟩,⟨Z2729,Z6923,Z2729,Z2729⟩,Z3873⟩,⟨⟨(R u78 Z695 78),(R (R Z5372 u90 90) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1950 u40 40),Z6056,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z3031 57),(R Z7690 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4340 u91 91) u109 109)⟩,⟨⟨Z1046,(R (R Z5508 u91 91) u127 127),Z1046,Z1046⟩,⟨(R u107 (R u75 Z2225 75) 107),Z6368,(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,Z3372,(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1470 u30 30),Z5656,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨(R u1 Z396 1),(R Z5273 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1760,Z5845,Z1760,Z1760⟩,⟨Z2836,Z7023,Z2836,Z2836⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R Z5419 u91 91) u93 93),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6112,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7755 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4404 u93 93)⟩,⟨⟨Z1103,(R (R Z5531 u93 93) u127 127),Z1103,Z1103⟩,⟨(R u107 Z2271 107),Z6408,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3446,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R Z5707 u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6614,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3765⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R (R Z5309 u117 117) u127 127),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨Z1821,Z5956,Z1821,Z1821⟩,⟨(R u57 Z2940 57),Z7535,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5446 u91 91) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6260,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7831,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4488⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z6454 u28 28),Z2310,Z2310⟩,Z3531,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5121 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5597 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2403,Z6506,Z2403,Z2403⟩,Z3595⟩,⟨⟨(R u7 Z315 7),(R (R Z5227 u93 93) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1692 65),(R Z5746 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),(R Z6696 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3837⟩,⟨⟨Z625,(R Z5345 u90 90),Z625,Z625⟩,⟨Z1888,Z6014,Z1888,Z1888⟩,⟨Z2965,(R Z7645 u28 28),Z2965,Z2965⟩,(R Z4288 u90 90)⟩,⟨⟨(R Z940 u20 20),(R (R Z5482 u91 91) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2180,Z6334,Z2180,Z2180⟩,Z3326,(R (R Z4647 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5146 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5630 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6542 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3645⟩,⟨⟨(R u7 Z342 7),Z5251,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1741,(R (R Z5819 u109 109) u117 117),Z1741,Z1741⟩,⟨Z2740,(R Z6957 u116 116),Z2740,Z2740⟩,Z3877⟩,⟨⟨(R u78 Z701 78),(R (R Z5381 u90 90) u127 127),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u104 Z1963 104),Z6068,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7712,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4364 u91 91)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5513 u93 93) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6380,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3382,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5173 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5666,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3729⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z5288 u109 109) u117 117),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1764,(R Z5852 u127 127),Z1764,Z1764⟩,⟨(R Z2848 u56 56),Z7334,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R (R Z5425 u91 91) u93 93),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R u71 Z2019 71),(R Z6130 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),(R (R Z7764 u28 28) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z1119,(R Z5536 u93 93),Z1119,Z1119⟩,⟨(R u107 Z2276 107),Z6420,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3472,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5198 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5713 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6622 u116 116),Z2613,Z2613⟩,Z3782⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R (R (R Z5319 u90 90) u91 91) u109 109),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨Z1828,Z5974,Z1828,Z1828⟩,⟨(R u57 Z2944 57),Z7553,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4200 u93 93)⟩,⟨⟨Z864,(R Z5452 u91 91),Z864,Z864⟩,⟨(R Z2105 u43 43),Z6280,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3234 u64 64),(R Z7851 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4524 u109 109)⟩,⟨⟨(R u7 Z1149 7),(R Z5567 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2319,Z6468,Z2319,Z2319⟩,Z3548,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1223 120),Z5602,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2423 u43 43),Z6518,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3613⟩,⟨⟨(R u71 Z321 71),(R (R Z5231 u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1704 65),(R Z5761 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z6704 u116 116),Z2668,Z2668⟩,Z3859⟩,⟨⟨(R u78 Z683 78),(R Z5361 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1920 u117 117),(R Z6024 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7654,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4308 u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5488 u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2187,Z6348,Z2187,Z2187⟩,Z3339,Z4687⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5151 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),(R Z5634 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2488 104),(R Z6554 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3661⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5260 u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1749,(R (R Z5828 u109 109) u117 117),Z1749,Z1749⟩,⟨Z2745,(R Z6992 u28 28),Z2745,Z2745⟩,Z3881⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1990 7),Z6078,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7734 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4372 u93 93)⟩,⟨⟨Z1077,(R Z5519 u93 93),Z1077,Z1077⟩,⟨Z2253,Z6392,Z2253,Z2253⟩,Z3388,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5178 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1557,(R Z5682 u109 109),Z1557,Z1557⟩,⟨Z2560,Z6592,Z2560,Z2560⟩,Z3741⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5294 u117 117),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R Z1789 u43 43),(R Z5864 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7364,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u78 Z800 78),(R Z5431 u91 91),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6236,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 Z3198 126),Z7783,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4439 u109 109)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5541 u93 93) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u76 Z2287 76),Z6436,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3505,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5203 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1640,(R (R Z5728 u109 109) u117 117),Z1640,Z1640⟩,⟨Z2622,Z6632,Z2622,Z2622⟩,Z3801⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1838,Z5982,Z1838,Z1838⟩,⟨(R u57 Z2948 57),(R Z7588 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4228⟩,⟨⟨(R Z885 u20 20),(R Z5457 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2136,Z6294,Z2136,Z2136⟩,(R u126 Z3303 126),(R Z4559 u109 109)⟩,⟨⟨(R u71 Z1165 71),(R Z5572 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2354 62),Z6484,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3566,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5132 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1239 57),Z5610,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6524,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3619⟩,⟨⟨(R u71 Z332 71),Z5236,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6839 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3863⟩,⟨⟨(R u78 Z689 78),(R Z5366 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨(R u57 Z3019 57),Z7669,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4319 u91 91)⟩,⟨⟨Z1025,(R (R Z5495 u91 91) u117 117),Z1025,Z1025⟩,⟨(R u107 Z2220 107),Z6356,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3353,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1439 76),(R Z5646 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2498 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3677⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5264 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1755,(R (R Z5837 u109 109) u127 127),Z1755,Z1755⟩,⟨(R u62 Z2789 62),Z7003,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩,⟨⟨(R u7 Z720 7),(R Z5410 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1996 7),(R Z6094 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,(R Z7740 u28 28),Z3120,Z3120⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z1086,(R Z5525 u93 93),Z1086,Z1086⟩,⟨(R (R Z2264 u12 12) u43 43),Z6400,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3417,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5185 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1579,Z5696,Z1579,Z1579⟩,⟨Z2582,Z6600,Z2582,Z2582⟩,Z3759⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z5303 u117 117),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R u107 Z1808 107),Z5923,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7491 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5438 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6250,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 Z3203 126),Z7819,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4464⟩,⟨⟨(R u7 Z1135 7),(R Z5549 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2302,Z6448,Z2302,Z2302⟩,Z3521,(R (R (R Z5091 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z5210 u91 91),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1656,Z5733,Z1656,Z1656⟩,⟨Z2632,Z6650,Z2632,Z2632⟩,Z3809⟩,⟨⟨(R u76 Z591 76),(R (R Z5330 u90 90) u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u104 Z1855 104),(R Z5990 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2952 121),(R Z7593 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4251 u127 127)⟩,⟨⟨Z909,(R Z5462 u91 91),Z909,Z909⟩,⟨Z2147,Z6308,Z2147,Z2147⟩,Z3317,(R Z4587 u127 127)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5580 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2365 62),Z6492,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3572,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23092 ok23092)
