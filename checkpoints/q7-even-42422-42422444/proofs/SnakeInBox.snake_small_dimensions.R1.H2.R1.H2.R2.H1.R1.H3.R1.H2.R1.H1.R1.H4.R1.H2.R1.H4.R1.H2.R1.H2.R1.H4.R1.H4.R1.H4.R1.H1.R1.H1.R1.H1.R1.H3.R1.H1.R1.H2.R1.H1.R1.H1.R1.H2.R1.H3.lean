import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060045848) (lf 6493992588950267789338) (lf 90117)) (node (lf 125905692565667) (lf 7822194192156302082076) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098123534344) (lf 116553870278714) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906676941) (lf 747680004065902600) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143965709) (lf 9060565044) (lf 1071946878650482724) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 8265105201110486532124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 8855464081656258527296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781975) (lf 972874282441244680) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371656237060) (lf 1117015861950873696) (lf 130854232637544) (lf 83418980840616371656237060)) (node (lf 101717107957927) (lf 8486466138791496826924) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048137830297449857048) (lf 9150621013826612281444) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277083) (lf 828750301761896460) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 100064014286872) (lf 1302559) (lf 1302559)) (node (lf 106115624206496) (lf 1035944469373550644) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 134701181108260) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 6494019607249497178132) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335431) (lf 126453166161944) (lf 8781397864592202580000) (lf 1335431)) (node (lf 819750800901554310) (lf 1035913683047710748) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980293) (lf 116555346772026) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235950) (lf 101165404733448) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046286980775231620) (lf 100064014286859) (lf 7305766428382346068006) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 94561892728876) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1035945568885194824) (lf 48934106488855) (lf 48934106488855)) (node (lf 16376496348) (lf 891820483057057800) (lf 16376496348) (lf 16376496348))) (node (node (lf 84023517546408279781031942) (lf 136348771008632) (lf 999907975907491910) (lf 84023517546408279781031942)) (node (lf 12886417590) (lf 1008906378532012084) (lf 12886417590) (lf 12886417590)) (node (lf 120960373571738) (lf 134700240912392) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326251) (lf 7305793435686459179020) (lf 3326251) (lf 3326251))) (node (node (lf 12819095707) (lf 105560230330392) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 123153758814260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 16443179112) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 891794097059708948) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 1035913685531148316) (lf 6494001601647080685604) (lf 4630618117)) (node (lf 1333122666856742920) (lf 1008892084880883740) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6375989319) (lf 125351439925306) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 792723697592205320) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 136347495383051) (lf 7969786166841337839658) (lf 1140957193)) (node (lf 7583834161) (lf 8412535047308448284716) (lf 7583834161) (lf 7583834161)) (node (lf 122609976533143) (lf 8456585288) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 1071975465952673800) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 85770362912792) (lf 48929945329673) (lf 48929945329673)) (node (lf 434221) (lf 8456192052) (lf 434221) (lf 434221)) (node (lf 69825364418639) (lf 134699570495500) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506497) (lf 5903651739295679725588) (lf 3506497) (lf 3506497))) (node (node (lf 87046201075363972785569808) (lf 1117004865827602456) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1026937276964839618) (lf 864791188308705334) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720617126) (lf 675616911396012040) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 7969732112650693017622) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899020805) (lf 3892740107) (lf 792723701350400036) (lf 4899020805)) (node (lf 26941055131685) (lf 864776898818342940) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 105561572573248) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 972868784883023880) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1080976068271767563) (lf 999895881279586352) (lf 10134659219)) (node (lf 1466419) (lf 954857684640268332) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 9150593983432754987092) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178773) (lf 8191020978444014092300) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 112155286732824) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 125351037042740) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025179297) (lf 1103489671180615706) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 7305631310497920057364) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 1035951066443415576) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 8855464076158700388406) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121032805) (lf 693635708220506120) (lf 8121032805) (lf 8121032805)) (node (lf 3473785) (lf 101165136936982) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 9328607256) (lf 972862188887408666) (lf 155659)) (node (lf 125355399856260) (lf 8486276978811053899804) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829040083011) (lf 126450682888250) (lf 58829040083011) (lf 58829040083011)) (node (lf 1957999) (lf 855766396733407240) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 131950724382772) (lf 7305703377987562766374) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 112157300195400) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264484952) (lf 107764488110088) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 954848892909928580) (lf 125352782102539) (lf 972881980096708670) (lf 954848892909928580)) (node (lf 135802505339063) (lf 8855464070661142249516) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 9150666049822886068324) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 6125057699778824273932) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 116553870163992) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 116556688949300) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727093284) (lf 134701315325990) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277145) (lf 855785094202769428) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 891813892027105312) (lf 1597579)) (node (lf 8486322024707295297670) (lf 85770363109404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 1008923970718318650) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 738678302235164680) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 9328721978) (lf 8191237165519779430438) (lf 647199)) (node (lf 12819226795) (lf 954857684640104492) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907479) (lf 1035951066443415624) (lf 65427317907479) (lf 65427317907479)) (node (lf 1720444884563640382) (lf 107759119400968) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963857191810515078) (lf 85765799510040) (lf 999917871512141912) (lf 963857191810515078)) (node (lf 16644571321) (lf 100064014286900) (lf 16644571321) (lf 16644571321)) (node (lf 1810637) (lf 16443179016) (lf 1810637) (lf 1810637)) (node (lf 3391797) (lf 1071933684510949388) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 112155286896664) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1117018059967332404) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1103492972534120516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506533) (lf 8191048005539336503318) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 94567328546860) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 58827831894059) (lf 1080949679992553500) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101173905) (lf 1117019159478976570) (lf 15101173905) (lf 15101173905)) (node (lf 2023669) (lf 891802890870751240) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 1026926277485690944) (lf 891806191687614506) (lf 3288473609)) (node (lf 132503030849709) (lf 918828887084318764) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076770979996205891734) (lf 9150539935839179931724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 5682263784414951669772) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638421438472) (lf 954857684640038936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1564735) (lf 963875879145439284) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1103486372243030036) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 828747003763834900) (lf 3162439) (lf 3162439))) (node (node (lf 123705863938193) (lf 1035944469373550616) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 1116992771199549494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 747674506507681800) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408241) (lf 7305658333195195957270) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 105562444922932) (lf 909828290805055524) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 1035913683047874588) (lf 3288703013) (lf 3288703013)) (node (lf 1761491) (lf 8855355995265201438784) (lf 1761491) (lf 1761491)) (node (lf 8121147495) (lf 792726996127137800) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 972881985465417790) (lf 10403111059)) (node (lf 12282388627) (lf 94565114118188) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 1035944470984310868) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 6272568601973985820684) (lf 3211543) (lf 3211543))) (node (node (lf 1946329101) (lf 125351036878872) (lf 1946329101) (lf 1946329101)) (node (lf 105015575691422) (lf 136347495497780) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101272225) (lf 1103489671583268896) (lf 15101272225) (lf 15101272225)) (node (lf 3342667) (lf 6272631656766815633428) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 1117018059967332376) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 105557948629050) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 792714901499052040) (lf 7584161865) (lf 7584161865)) (node (lf 3219847) (lf 891795196571336726) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352408) (lf 7969732118148251156512) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 85765799706652) (lf 3691307043) (lf 3691307043)) (node (lf 13758980291) (lf 8456306746) (lf 13758980291) (lf 13758980291)) (node (lf 69826572574823) (lf 972859988789870600) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552868493) (lf 9329164340) (lf 855785095410728998) (lf 112711552868493)) (node (lf 7449485359) (lf 1008892086894460956) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 1026937269984591944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 12348882952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 116558702747780) (lf 1117019160485757030) (lf 891820485338775620) (lf 116558702747780)) (node (lf 105015642841239) (lf 1035922480751755308) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007638) (lf 126452293779558) (lf 136354476007638) (lf 136354476007638)) (node (lf 3309863) (lf 738667311682322444) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 7114014744) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 117654858416180) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1103490772168654896) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 101165002719252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 85765799510027) (lf 855771897110446112) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 8264961085922410414108) (lf 3288653833) (lf 3288653833)) (node (lf 13758931085) (lf 117656200593466) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 855771894291628040) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302673) (lf 123154631229498) (lf 8191246172719034187814) (lf 1302673)) (node (lf 16040583343) (lf 1035922479140732972) (lf 16040583343) (lf 16040583343)) (node (lf 119311441748119) (lf 1080989262411497544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 999907975236206600) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 954848888546885656) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834533905444192282) (lf 116553870164020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101304989) (lf 16442523656) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 6124994653782087483412) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777241) (lf 125351037042712) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926090784102505085681668) (lf 1117019159478976564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 1103500669249847366) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 7231844335302459260950) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 7969759141945038684196) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 7527136358968959959068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15034056848) (lf 131949851967546) (lf 15034056848) (lf 15034056848)) (node (lf 2023651) (lf 90166933094408) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 123154362794056) (lf 101166881767472) (lf 1187981)) (node (lf 132503030833297) (lf 1026915279751823404) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 9150611993433217990732) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 6272559594774731063308) (lf 3260685) (lf 3260685))) (node (node (lf 10404224882845128286218) (lf 94565113888792) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 69823350956079) (lf 105560230330420) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 134700107366420) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 8191048004439824875540) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837821505680) (lf 116556688949272) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630151028807) (lf 1080963973643829302) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584161895) (lf 855760899175186440) (lf 7584161895) (lf 7584161895)) (node (lf 3506545) (lf 6494019608349008805910) (lf 3506545) (lf 3506545)))) (node (node (node (lf 352267) (lf 116557292929076) (lf 7969876235535350530084) (lf 352267)) (node (lf 97318390292621) (lf 7822338307344378200092) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 954868682575216704) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 891806189405683720) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 1026938371845161046) (lf 891820490707484740) (lf 1220629)) (node (lf 1499191) (lf 8412634126500250615852) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 9150593984532266614870) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 6272586616372495335436) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 136347495333912) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047604256) (lf 1026932871938015284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 1103512761327796256) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 7969732111551181389844) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 1117024657037197336) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1008911876090232890) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 891794094777597960) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408255) (lf 6051252716781923729434) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 123154362794008) (lf 7305658338692754096160) (lf 1335429)) (node (lf 56628540203047) (lf 954848888547082268) (lf 56628540203047) (lf 56628540203047)) (node (lf 182524098199620) (lf 1080976068271767610) (lf 182524098199620) (lf 182524098199620)) (node (lf 110620845065368920025317422) (lf 738675003700232200) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 100064887128118) (lf 972878685722574886) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 85770363551772) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 1117009263874179144) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 972881979022753800) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 47832447000599) (lf 136348770959466) (lf 1071964470836527172) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 100060390408244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966939803) (lf 136347898544234) (lf 14966939803) (lf 14966939803)) (node (lf 3195179) (lf 7969759128750899150860) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 105557948629016) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1035951066443415604) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 134703329247300) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440993) (lf 7969876226739257507860) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 85771235688476) (lf 891800694129475616) (lf 2483101701)) (node (lf 7046832165) (lf 85766739279900) (lf 7046832165) (lf 7046832165)) (node (lf 8707854107422429315212) (lf 1080987063388209210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 999887084514967560) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302663) (lf 7114014731) (lf 972868785957175334) (lf 1302663)) (node (lf 62125695688749) (lf 94566456131628) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 1080990361923141704) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 999910174259494920) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233367) (lf 1035913683047514136) (lf 48930482233367) (lf 48930482233367)) (node (lf 483357) (lf 126450682773556) (lf 483357) (lf 483357)) (node (lf 1826911) (lf 134702523580428) (lf 1826911) (lf 1826911)) (node (lf 3309885) (lf 7305586274501646270484) (lf 3309885) (lf 3309885))) (node (node (lf 87046200935750735069642768) (lf 136347495497752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 8456585268) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 1103512765085892696) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 6272631657866327261206) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 1116987274916986924) (lf 7231916400593078714404) (lf 581639)) (node (lf 95669055742090) (lf 8412580074508629049372) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 1026926274868215872) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 855775192826560520) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 136348770959432) (lf 882802290967740464) (lf 1204243)) (node (lf 1080961229026328720) (lf 1116987273641410604) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348809) (lf 8265105231896812109908) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 100059182432280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 112155286896692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315872) (lf 1103489670912180246) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424585) (lf 6493974571253223391252) (lf 3424585) (lf 3424585))) (node (node (lf 1008911880453062800) (lf 117654858416152) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768226848774) (lf 954863185017077814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 972854491231649800) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375481) (lf 882806692101259286) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1400971) (lf 125351036878859) (lf 8191327236412815376420) (lf 1400971)) (node (lf 130304007577765) (lf 954848890023739420) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522516036) (lf 9150593972437638709312) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 101166881308680) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1117010364661170262) (lf 1071965575314260038) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 8412670155297269645356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103971162662587912732344344) (lf 9150666042126304673878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3522841) (lf 7305604284502109274124) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084564) (lf 100060390408216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115288670369) (lf 112158642372660) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 1103489671851704356) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 828753600833699860) (lf 3473749) (lf 3473749))) (node (node (lf 3557138469) (lf 774704901707366428) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745161) (lf 1080969471201902650) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 81370839941128) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9059893259) (lf 7010483408616565243930) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 155653) (lf 3489857543) (lf 7969732114849716273178) (lf 155653)) (node (lf 125905692565637) (lf 7895981168451274506268) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123517960) (lf 117653516124218) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676909) (lf 765694402843820040) (lf 15906676909) (lf 15906676909))) (node (node (lf 42333143932933) (lf 7113965579) (lf 828755801064947750) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 8486466129995403804700) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 1026926276613275712) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 999895880608120840) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 1117015862219309152) (lf 7305793463174249873470) (lf 117108525670547)) (node (lf 101717107957911) (lf 9150548925446248644652) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 1035953267077333092) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293467) (lf 7010483400919983849484) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 105557411708952) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 116555346772020) (lf 106115221553312) (lf 106115221553312)) (node (lf 1603338648727339076) (lf 1103512761596231716) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490135) (lf 7969759133148945661972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 131950455947288) (lf 792721502327144480) (lf 1597575)) (node (lf 1035923583015338118) (lf 85769020932124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738507) (lf 1080980466318344250) (lf 14832738507) (lf 14832738507)) (node (lf 16108085422) (lf 855768595756695560) (lf 16108085422) (lf 16108085422))) (node (node (lf 253969) (lf 105557411708939) (lf 855775195645329446) (lf 253969)) (node (lf 12819243183) (lf 864785690750517292) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 1117010363385823304) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826975096895) (lf 909834881834975240) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 118209782145171) (lf 774704900767711256) (lf 8781650087062056714310) (lf 118209782145171)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 122059885199514) (lf 134700912082952) (lf 122059885199514) (lf 122059885199514)) (node (lf 3391789) (lf 882782499758440460) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 1080969471201902616) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1035953265466703924) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1103489673596534846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 972858890352525332) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 1080949681804935196) (lf 828753601907441700) (lf 4630683653)) (node (lf 1333122667527831560) (lf 1026906483658801180) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 7449731143) (lf 1080989262411497530) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 101166075904008) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 136348770959418) (lf 792726999885283370) (lf 2214731789)) (node (lf 7583703057) (lf 819749698637578284) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571270) (lf 1117024657037197384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 122052770775048) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 94561490010136) (lf 48930482233353) (lf 48930482233353)) (node (lf 434205) (lf 105557948629044) (lf 434205) (lf 434205)) (node (lf 12913153249393488019486) (lf 1103464382010146836) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522881) (lf 6051225691885624573972) (lf 3522881) (lf 3522881))) (node (node (lf 106113677910173) (lf 963886874261880856) (lf 106113677910173) (lf 106113677910173)) (node (lf 954875284410613892) (lf 100060390441014) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 693631310173929480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 738672809240461334) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1677860873) (lf 9328607284) (lf 855785095276511268) (lf 1677860873)) (node (lf 3288703019) (lf 954848888547246108) (lf 3288703019) (lf 3288703019)) (node (lf 1745107) (lf 8265060184905422045248) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 999890383049900040) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 882809992917844030) (lf 10403094675)) (node (lf 3691421747) (lf 963864884029227052) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 9150611997831264501844) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 666609717644263436) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 116553870114840) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550622) (lf 126450682888244) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321377) (lf 1103472079396962336) (lf 15101321377) (lf 15101321377)) (node (lf 3244363) (lf 7969714097152671875092) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 1117015860944044056) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121478) (lf 8855473083357955145782) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047258185) (lf 720657306387382280) (lf 7047258185) (lf 7047258185)) (node (lf 3506553) (lf 7969849206241004863510) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 9060286488) (lf 6125057710773940551712) (lf 548875)) (node (lf 1026915284114751620) (lf 8855211860285916020764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175202411205714526218) (lf 7114129466) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856929895) (lf 882787994900283400) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 136347495333899) (lf 7969786164642314584102) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1008892085552283676) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 1117004865827602504) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161192) (lf 108863999754248) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 116558702747794) (lf 125353654730852) (lf 999903577860980798) (lf 116558702747794)) (node (lf 101717107859607) (lf 9150611975841031946284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570708) (lf 1080989263351119972) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 6493992581253686394892) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 117653516009496) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1008923970718318644) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681093) (lf 1103512761730449446) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162463) (lf 891813891221798932) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335443) (lf 85770967089180) (lf 972878685319921696) (lf 1335443)) (node (lf 3288653861) (lf 819740897981153308) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871693) (lf 1035945568885194810) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713640) (lf 747685501624123400) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 81605370723245044590002182) (lf 112155286781963) (lf 882796793409601574) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 963864884029063212) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 1117015860944044104) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563509310) (lf 1071964470836232200) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 963870385950048390) (lf 864776894657298456) (lf 1071975465952804952) (lf 963870385950048390)) (node (lf 4228341803) (lf 105557411708980) (lf 4228341803) (lf 4228341803)) (node (lf 1810589) (lf 134703328296968) (lf 1810589) (lf 1810589)) (node (lf 3473717) (lf 5682272796012252938260) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 116553870278680) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 125352782102580) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1103500669115629636) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539301) (lf 6051252714582900473878) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 94561892663307) (lf 747687705076613156) (lf 11074183301)) (node (lf 58827831861283) (lf 1116978477548388380) (lf 58827831861283) (lf 58827831861283)) (node (lf 16174915729) (lf 136347495776314) (lf 16174915729) (lf 16174915729)) (node (lf 2007267) (lf 909817289648668680) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 1035933476740448320) (lf 972870984980430890) (lf 3288604689)) (node (lf 132504104607919) (lf 954857684640153644) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061472918) (lf 8412679180088710447180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 5903624713299868942348) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 963864884028997656) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1008911876090232884) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162911) (lf 1103489670777962516) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211591) (lf 7010456383720266088468) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454621) (lf 116555346771992) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276964839556) (lf 864791188845625398) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274597) (lf 765688905285599240) (lf 7047274597) (lf 7047274597)) (node (lf 3441009) (lf 7969741119849947774998) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 9060286516) (lf 101166076461092) (lf 1138699)) (node (lf 26941055082509) (lf 85769021095964) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 918839885556187200) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 101166478606344) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 999903583229689918) (lf 12013723795)) (node (lf 100067571941522) (lf 1080958476085690412) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 1080980466318524500) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 6493929530858903093260) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 126450682724376) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8456306740) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 1103492970118201376) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375437) (lf 6493992585651732906004) (lf 3375437) (lf 3375437))) (node (node (lf 12013854883) (lf 1117019159478976536) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 918839882200645690) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 101165002031112) (lf 8121032777) (lf 8121032777)) (node (lf 3416479) (lf 972859989864153110) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 116557292929048) (lf 738678306798600224) (lf 1106053)) (node (lf 3691372583) (lf 864776894657495068) (lf 3691372583) (lf 3691372583)) (node (lf 112163810721930) (lf 954875276826345530) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826572574799) (lf 999881586956746760) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95118293049477) (lf 100064886734902) (lf 882806693175001126) (lf 95118293049477)) (node (lf 3154468903) (lf 8855473069064303984668) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 1035944469373550664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 882809985133166600) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 8191327254005001420868) (lf 1237015)) (node (lf 100617327796375) (lf 1080958477025542188) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007636) (lf 9150666050922397696102) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408169) (lf 6494001588452941152268) (lf 3408169) (lf 3408169))) (node (node (lf 6375596055) (lf 131948912001048) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1080981565829988404) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1103500667773452336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342687) (lf 7969849205141493235732) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1089541) (lf 85771235573788) (lf 8781505950983259668512) (lf 1089541)) (node (lf 7046832167) (lf 819740901202378780) (lf 7046832167) (lf 7046832167)) (node (lf 14832738445) (lf 1026943867054456890) (lf 14832738445) (lf 14832738445)) (node (lf 132507192107185) (lf 882793492458504200) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433745) (lf 125351036928011) (lf 891803992664358950) (lf 1433745)) (node (lf 8781505959783715651750) (lf 94565113954348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 1117018059967332424) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 108858631045128) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 963856087935844376) (lf 13745439023113) (lf 13745439023113)) (node (lf 532539) (lf 117653516009524) (lf 532539) (lf 532539)) (node (lf 14832804045) (lf 1103463281961631756) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 6493929535256949604372) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293661) (lf 126450682888216) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 126452293746740) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 134703462809670) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178857) (lf 7969714098252183502870) (lf 3178857) (lf 3178857)))) (node (node (node (lf 73735) (lf 1026915279751708683) (lf 765702103586127908) (lf 73735)) (node (lf 90068884532267569981440010) (lf 7822284264148849655836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16107798672) (lf 136347898544186) (lf 16107798672) (lf 16107798672)) (node (lf 2023635) (lf 765703198936973320) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 123154631229512) (lf 855780693203468336) (lf 11879587985)) (node (lf 132504104607889) (lf 1035922479140782124) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106603593) (lf 8855473095452583051340) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 6493920523659648335884) (lf 3293453) (lf 3293453))) (node (node (lf 10404224882845061103626) (lf 1080958476085461016) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823216705591) (lf 1080969471201902644) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 1103512760522489876) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 6051252713483388846100) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079196) (lf 1008923970718318616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630687899719) (lf 100064014434358) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 882782497342062600) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359091) (lf 7969759134248457289750) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 116557561364532) (lf 882795693897973796) (lf 614411)) (node (lf 95119232770189) (lf 8855355975473992138780) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 963875881829974080) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 909820588183601160) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004497941) (lf 1035945571099918422) (lf 107764488405060) (lf 29139004497941)) (node (lf 30239992635415) (lf 8855355984270085161004) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 8855464093750886432854) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408153) (lf 828747003226963980) (lf 3408153) (lf 3408153))) (node (node (lf 121506840682645) (lf 8456142872) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389105) (lf 112157300195380) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 738671709728833556) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 136347898544152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 1026926274868150330) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630363545429098570) (lf 909808493555515400) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441023) (lf 6125039693076896153626) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 123154631229464) (lf 7969741125347505913888) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 963856087936040988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182524098199564) (lf 1117004865827602490) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361578709332299202606) (lf 747682203089190920) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7526974222789667537028) (lf 1080963975456096310) (lf 999900283486847014) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 9150666010240467468316) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 116556688949320) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 999903577189629960) (lf 2007277) (lf 2007277))) (node (node (lf 84022336846697872777953286) (lf 9329164394) (lf 8781560015069509140550) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 918834384642424884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060556353738) (lf 1117024657439916144) (lf 122060556353738) (lf 122060556353738)) (node (lf 3244331) (lf 765688909446594572) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 963875879145439256) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 123152416636980) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 134703463465030) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 882786897804951572) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 999887085186564128) (lf 4630585349)) (node (lf 7046733833) (lf 918820090991296540) (lf 7046733833) (lf 7046733833)) (node (lf 5302214727) (lf 1117015860944044090) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 87967909806088) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 9329000506) (lf 8781623047872106397734) (lf 1433735)) (node (lf 4362477613) (lf 819749694074175532) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415255) (lf 1117019159478976584) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 111057654333448) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 85769020735512) (lf 48929945346057) (lf 48929945346057)) (node (lf 532533) (lf 7114014772) (lf 532533) (lf 532533)) (node (lf 69825498701911) (lf 1103489670241091596) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211583) (lf 7969669061156398088212) (lf 3211583) (lf 3211583))) (node (node (lf 87046201075363972919820312) (lf 8456306712) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 117111747289221) (lf 1117024657037197364) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 134705073422430) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 6493992586751244533782) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 94566456066059) (lf 7305703376888051138596) (lf 1237127)) (node (lf 94569476931722) (lf 8486367050803601473564) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839167571) (lf 1035933474257174592) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 882796790993436680) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 963882479503720524) (lf 7969885249331675054128) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 94566456180780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769431) (lf 8486466160781729382484) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 7305577262904345001996) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 3892740120) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 116553870278708) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 193520556769312) (lf 1103490770423824406) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457353) (lf 828750302298767380) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 1117010363385823256) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 963870384271835190) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 999876089398525960) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408249) (lf 909828289865531414) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1663115) (lf 125353654517812) (lf 972867686445547556) (lf 1663115)) (node (lf 130304007577741) (lf 8855392004271011168284) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 1008911878103760960) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 855780690384781320) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 1026943869403299936) (lf 972888582535184458) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 8855392013067104190508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297584173080) (lf 8486529217773582450784) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3162395) (lf 6051252709085342334988) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489084556) (lf 918834384642424856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 869299194036617376) (lf 963886874261880884) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 1103490771363348516) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 7010510426915794632724) (lf 3490133) (lf 3490133))) (node (node (lf 6778363941) (lf 7084324429206577840156) (lf 6778363941) (lf 6778363941)) (node (lf 12101532535098123534404) (lf 1116998268757737530) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175177957) (lf 693636807732150280) (lf 16175177957) (lf 16175177957)) (node (lf 9328607239) (lf 7231844337501482516506) (lf 9328607239) (lf 9328607239)))))) (node (node (node (node (node (lf 286725) (lf 9060122648) (lf 828753601236353050) (lf 286725)) (node (lf 94569074278532) (lf 8264916049926136627228) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 123151745351738) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 792716001010696200) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 9329000500) (lf 828759099599880230) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 9150548916650155622428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 105561572851776) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 96764002959368) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 123154363039840) (lf 882809987549134910) (lf 117108525670533)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 1080989262411546724) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178785) (lf 7231844329804901122060) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 4832313368) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1080980466318344244) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 134702523793446) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178841) (lf 7969786154746709934100) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204363) (lf 136348502523928) (lf 855785095008075808) (lf 1204363)) (node (lf 1035927981061849222) (lf 1080949679992504348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480331) (lf 1117009263874179130) (lf 15906480331) (lf 15906480331)) (node (lf 131957436235950) (lf 909811792090447880) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385041) (lf 105562444922938) (lf 7305793449980110340134) (lf 385041)) (node (lf 16040468655) (lf 94562832252972) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470487) (lf 117656200593480) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826438225983) (lf 972885277557686280) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782210711) (lf 85765396856856) (lf 1071965570348154950) (lf 118209782210711)) (node (lf 16644513974) (lf 100062672109620) (lf 16644513974) (lf 16644513974)) (node (lf 1843421) (lf 134701180551176) (lf 1843421) (lf 1843421)) (node (lf 3522861) (lf 891789699013197836) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 1116998268757737496) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 125351439925300) (lf 55530236715075) (lf 55530236715075)) (node (lf 65427854647335) (lf 1103500668712976446) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424613) (lf 999880488116797460) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 7010510435711887654948) (lf 10000375941)) (node (lf 1400875) (lf 1035913683047759900) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1117018059967332410) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 855774093314916360) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 8456192011) (lf 855785095679164458) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 864785690750566444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8191327264458147414166) (lf 131949851967560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 130849266532360) (lf 3227913) (lf 3227913))) (node (node (lf 10330573011789929414664) (lf 94561892663320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 368669) (lf 918839882200645684) (lf 368669) (lf 368669)) (node (lf 12913288357382309134366) (lf 1103472078591655956) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3547567) (lf 6125012668180596998164) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 1008922871206674456) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 963870381587251254) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 720652908340805640) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342703) (lf 6494001593950499291158) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4899086345) (lf 105557411659783) (lf 882806693040783396) (lf 4899086345)) (node (lf 26941055131661) (lf 963856087936204828) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 8412634137495366893632) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 91266444738568) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 963886877550231636) (lf 891817192172601406) (lf 12013707411)) (node (lf 3959873587) (lf 1008900880974020652) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 1035944469642133588) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 8781316788803793485836) (lf 3227925) (lf 3227925))) (node (node (lf 2214830101) (lf 117653515960344) (lf 2214830101) (lf 2214830101)) (node (lf 105565935485086) (lf 7114129460) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305049) (lf 1103475377931894816) (lf 15101305049) (lf 15101305049)) (node (lf 3260747) (lf 720657311219318804) (lf 3260747) (lf 3260747))) (node (node (lf 12013838499) (lf 123153758814232) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 100064014712886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 738671705165299720) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539321) (lf 8191210135125922136086) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 4832034827) (lf 6493992592248802672672) (lf 286739)) (node (lf 125355869642884) (lf 774704906270769180) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 131948912115770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 891795194289242120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95117487743109) (lf 136348770959412) (lf 8191147093527231856678) (lf 95117487743109)) (node (lf 3288719399) (lf 8855446047466539712540) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 963886874261880904) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 118759604551688) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558232961156) (lf 126453166194790) (lf 7969885260326791331908) (lf 116558232961156)) (node (lf 135802102669479) (lf 1026915281496997932) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687700) (lf 1080990361923174502) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293473) (lf 828752500785184780) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 123151745237016) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1026938369496236084) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 134701583761450) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211615) (lf 972878684514615316) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 85765396856843) (lf 999900283084193824) (lf 1597587)) (node (lf 2617548809) (lf 7822239228152575868956) (lf 2617548809) (lf 2617548809)) (node (lf 14832738501) (lf 117654858416186) (lf 14832738501) (lf 14832738501)) (node (lf 1657386792662138928) (lf 792721498568917000) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187979) (lf 112159514787898) (lf 7453376409769309945894) (lf 1187979)) (node (lf 12819226791) (lf 1008900880973856812) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 1035953265466703944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 909835981346619400) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419851398) (lf 85766739034136) (lf 1071978764487688286) (lf 963870386419851398)) (node (lf 34638576115755) (lf 4832313396) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 134703462531080) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 5903633724897170210836) (lf 3506485) (lf 3506485))) (node (node (lf 53328528793625) (lf 117653516124184) (lf 53328528793625) (lf 53328528793625)) (node (lf 55530236715013) (lf 126450951569460) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143526567) (lf 134703328591940) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359079) (lf 6493974572352735019030) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 94567328596012) (lf 6494019616045590200356) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 85770363158556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079569) (lf 8456585274) (lf 16175079569) (lf 16175079569)) (node (lf 2007251) (lf 972867685371379720) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1116998270033264704) (lf 855785096081817648) (lf 10805715085)) (node (lf 106114751766673) (lf 963864884029112364) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 8486466156383682871372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 1026915279751708696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 1026926274868150324) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967038111) (lf 1103490770289606676) (lf 14967038111) (lf 14967038111)) (node (lf 3227975) (lf 7231817312605183361044) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454609) (lf 1080980466318344216) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 7896071254737473241142) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 792710503452475400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457393) (lf 747680008495218710) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 4832264203) (lf 7969849213937586257956) (lf 106507)) (node (lf 11068262641749675245580) (lf 1080949679992668188) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134419) (lf 8265096213702441074752) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 855777391849848840) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 104465953521726) (lf 14161207443)) (node (lf 3557072917) (lf 94566456295468) (lf 3557072917) (lf 3557072917)) (node (lf 48933972287513) (lf 116556689129556) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 6051225687487578062860) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 7113965592) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 954875276826345524) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 1103500666699710496) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 7231862348601457147924) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 126452293746712) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 954868679756480570) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820872) (lf 855765297221763080) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359103) (lf 999881587628425238) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 116557561364504) (lf 6494001599448057430048) (lf 1138821)) (node (lf 6912663591) (lf 85766739230748) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 1008918473160097850) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 82470351585288) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835717) (lf 1026920777309929483) (lf 891813892429758502) (lf 112711552835717)) (node (lf 4228243499) (lf 1035913684658733084) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 116555346772040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437688) (lf 891817184522125320) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 30238247673875) (lf 126453166358630) (lf 972885278631592004) (lf 30238247673875)) (node (lf 135802505322647) (lf 100059450884148) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005387) (lf 1117019159881777254) (lf 14967005387) (lf 14967005387)) (node (lf 3457321) (lf 828753600296828940) (lf 3457321) (lf 3457321))) (node (node (lf 6375858207) (lf 136347495383064) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 117656200593460) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 134701986414640) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375457) (lf 855765300040679444) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 864776894657298443) (lf 7305793446681575456800) (lf 872488965)) (node (lf 7046750217) (lf 8855256896282189807644) (lf 7046750217) (lf 7046750217)) (node (lf 15906480269) (lf 1035951066443415610) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 891800691847462920) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302667) (lf 125353654517818) (lf 8781541983078813581350) (lf 1302667)) (node (lf 1450033) (lf 1080958476085526572) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 125352782102600) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 1071965570347876360) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 1008892084880637976) (lf 48929945346069) (lf 48929945346069)) (node (lf 483381) (lf 123151745237044) (lf 483381) (lf 483381)) (node (lf 14832803997) (lf 1103464381473275916) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 828744804740546580) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293657) (lf 7114129432) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 131948912394292) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1103512763877933126) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 720658410730946582) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 94565113888779) (lf 828759099465662500) (lf 188423)) (node (lf 783720904639398026) (lf 7896071240443822080028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 131956429389968) (lf 954868679756546112) (lf 131956429389968) (lf 131956429389968)) (node (lf 2023603) (lf 792724797103849480) (lf 2023603) (lf 2023603))) (node (node (lf 1319057) (lf 126453166161992) (lf 7305793455477668479024) (lf 1319057)) (node (lf 864788446912544912) (lf 94565114003500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1035940072937799756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 10671595675) (lf 1116987273641295896) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672815) (lf 1116998268757737524) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556818520) (lf 1103472078725873686) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375433) (lf 6125039689778361270292) (lf 3375433) (lf 3375433))) (node (node (lf 8265006124671624773776) (lf 1026938369496236056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 8412634131997808754742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032807) (lf 891789696731021320) (lf 8121032807) (lf 8121032807)) (node (lf 3391859) (lf 7969786155846221561878) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 117656804573236) (lf 7969885242734605287460) (lf 1155211)) (node (lf 130303739125925) (lf 8412670146501176623132) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972369429) (lf 8412724209487914467392) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 972870983906312200) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 1080981567373705302) (lf 972886383511928902) (lf 46731190542357)) (node (lf 34638307581975) (lf 918828890439909420) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 9150611998930776129622) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424537) (lf 7010456379322219577356) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682637) (lf 100059450884120) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 1080976068271767604) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 1103475378200330276) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 6272640663966070390804) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 774704901304713244) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1035933474257109050) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 972858889278226440) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473791) (lf 6272613645666841002010) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 125353386082328) (lf 8191102054232423186464) (lf 1138823)) (node (lf 127005875298467) (lf 1008892084880834588) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495237412451287052) (lf 112158642372666) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 765696601867108360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046280383705464964) (lf 1116992772206690358) (lf 101166210678822) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 1080949680932519964) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1008923970718318664) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 104460584468488) (lf 2007261) (lf 2007261))) (node (node (lf 84023517438318590189256710) (lf 1117024658312331376) (lf 8191327255104513048646) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 954863182198259764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060556353690) (lf 134699569741832) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260715) (lf 7969786150348663422988) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 1026926274868150296) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1080987063388209204) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 134703731900490) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 7969885233938512265236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 1071944679627227168) (lf 1409392645)) (node (lf 7046832137) (lf 954848888547131420) (lf 7046832137) (lf 7046832137)) (node (lf 6375989323) (lf 123153758814266) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 747687700647411720) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 131948912001035) (lf 999890383721447462) (lf 1433759)) (node (lf 3288702993) (lf 7822239236948668891180) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631495) (lf 126452293746760) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 999917870841004040) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 1080949679992307736) (lf 18143619751945) (lf 18143619751945)) (node (lf 532525) (lf 131948912001076) (lf 532525) (lf 532525)) (node (lf 69825498701903) (lf 1103490769752735756) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277119) (lf 8191029990041315360788) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972919820304) (lf 954875276826345496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 131949851967540) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 134706147213416) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506539) (lf 828752501456273430) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 100059182432267) (lf 7453277329477995986980) (lf 1368199)) (node (lf 95668988559498) (lf 864776897476165660) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933443) (lf 1080969471201968192) (lf 5704933443) (lf 5704933443)) (node (lf 1108019663920054450) (lf 891803990382395400) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 1026932871938015243) (lf 891809490222497840) (lf 1812111379)) (node (lf 1080969475564880016) (lf 8412580083304722071596) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287348761) (lf 9150548947436481200212) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 105557411659800) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 117653516124212) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321437) (lf 1103500666028621846) (lf 15101321437) (lf 15101321437)) (node (lf 3490121) (lf 7010483405318030360596) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 117656200593432) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 1008906380545622070) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161893) (lf 76972793364488) (lf 7584161893) (lf 7584161893)) (node (lf 3424633) (lf 972878684648833046) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1155085) (lf 126452897726516) (lf 8781623046772594769956) (lf 1155085)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544182333624451366932) (lf 8486529200181396406336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 882802288551657480) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 1035951068658057312) (lf 111063023288394) (lf 83417800140907063963435012)) (node (lf 11437512780695877238806) (lf 9150539918246993887276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048106303450790821912) (lf 1035953265735155812) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195163) (lf 6125039685380314759180) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 954863182198259736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272048) (lf 1008922871206674484) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 1103492970386636836) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 7969741118750436147220) (lf 3539285) (lf 3539285))) (node (node (lf 6778429477) (lf 774704902646890524) (lf 6778429477) (lf 6778429477)) (node (lf 12101460469257547055112) (lf 105561572507706) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175177933) (lf 720658405899026440) (lf 16175177933) (lf 16175177933)) (node (lf 85770966892568) (lf 7305631313796454940698) (lf 85770966892568) (lf 85770966892568)))))) (node (node (node (node (node (lf 548869) (lf 9328558104) (lf 8191210137324945391642) (lf 548869)) (node (lf 125355869642914) (lf 8412490002516081475612) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829174317131) (lf 125351037042746) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080994217999302828) (lf 101165136265224) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 80999653353768227677749252) (lf 131948911951883) (lf 7010555472807673069606) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 8412724189696705167388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 1116998269160849472) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 104465953177608) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 1117018061242564708) (lf 891817186803892286) (lf 85771907383428)) (node (lf 105015777091735) (lf 8486529189186280128556) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 125352782151780) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211553) (lf 7305631306099873546252) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 112155286781976) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1117009263874179124) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 1103490771497566246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227993) (lf 792714905257377812) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 9060728856) (lf 882806692772347936) (lf 1335435)) (node (lf 1035927981531652230) (lf 1116978477548339228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758980237) (lf 116556688949306) (lf 13758980237) (lf 13758980237)) (node (lf 16040902830) (lf 999883785980035080) (lf 16040902830) (lf 16040902830))) (node (node (lf 647185) (lf 9060286522) (lf 7969876236634862157862) (lf 647185)) (node (lf 11745452199) (lf 918828887084269612) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1026943867054456904) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640414) (lf 999906875724562440) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 819742003734659206) (lf 819740897712504856) (lf 972888577166475338) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1080963973643681844) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810645) (lf 134701985955848) (lf 1810645) (lf 1810645)) (node (lf 3309873) (lf 972854492306014220) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 105561572507672) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 1080989262411497524) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 1103490773510832196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457381) (lf 7010456384819777716246) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 94561490010123) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 58827831877675) (lf 85769020981276) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079629) (lf 125352782102586) (lf 16175079629) (lf 16175079629)) (node (lf 1666396739890462770) (lf 882795691481792520) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 9329164346) (lf 101166479114282) (lf 2214731785)) (node (lf 106114751783085) (lf 94562832302124) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061571222) (lf 136347898544200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454856) (lf 94562832187416) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11658630516849915559964) (lf 954868679756480564) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101321431) (lf 134702523645972) (lf 15101321431) (lf 15101321431)) (node (lf 3195205) (lf 6272586620770541846548) (lf 3195205) (lf 3195205))) (node (node (lf 106113677893777) (lf 1026937269984591896) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276495052932) (lf 1026920777309962294) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 738667307118723080) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375473) (lf 828753600967917590) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899151881) (lf 105557411659787) (lf 891813892295540772) (lf 4899151881)) (node (lf 24741897609229) (lf 1008892084880998428) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 918839884214009920) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 1071947978161569800) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 1008922873824018516) (lf 909831590682116158) (lf 14161191059)) (node (lf 12282388643) (lf 1026915279751938092) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 8855473099850629562452) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 6051207673089068548108) (lf 3162391) (lf 3162391))) (node (node (lf 2214830093) (lf 123151745187864) (lf 2214830093) (lf 2214830093)) (node (lf 864796144030826654) (lf 131948912115764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101304993) (lf 134702523744288) (lf 15101304993) (lf 15101304993)) (node (lf 3293515) (lf 6125057704176870785044) (lf 3293515) (lf 3293515))) (node (node (lf 15235063971) (lf 1035953265466703896) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1116992771602710582) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121098345) (lf 747678904554258440) (lf 8121098345) (lf 8121098345)) (node (lf 3187075) (lf 882787997316579350) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 9328721944) (lf 7231862355198526914592) (lf 548883)) (node (lf 3154436131) (lf 819740897712701468) (lf 3154436131) (lf 3154436131)) (node (lf 12175328513094792527882) (lf 136347495497786) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929871) (lf 909809593067159560) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 8456142859) (lf 792724800862027814) (lf 95118293082253)) (node (lf 4228259887) (lf 9150593952646429409308) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 1008922871206674504) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307046488) (lf 122058139484168) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 954848892909928580) (lf 1080990363735162982) (lf 8191246189211708604484) (lf 954848892909928580)) (node (lf 105015642841255) (lf 8855473077860397006892) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354006221012) (lf 1117019159479009382) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227943) (lf 7969732107153134878732) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 125351036928024) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 1035945568885194804) (lf 6644359235) (lf 6644359235)) (node (lf 130307497435301) (lf 1103489672657010736) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 999900282278887444) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 85771235524636) (lf 101165808025632) (lf 1597603)) (node (lf 7046750245) (lf 7896026204447548293148) (lf 7046750245) (lf 7046750245)) (node (lf 15906480325) (lf 1117010363385823290) (lf 15906480325) (lf 15906480325)) (node (lf 202317723664432) (lf 101165807435784) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1187975) (lf 117657073008698) (lf 7969885243834116915238) (lf 1187975)) (node (lf 16040452263) (lf 1026915279751774252) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 125351439925320) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 972886377069330440) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 918820090991050776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 112155286782004) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 134704670638088) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 6051207677487115059220) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 123151745351704) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 1080990361923141684) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 1103512763743715396) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 828750302432985110) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 864785695783780396) (lf 7010528450110397169700) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 864776895194464284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107962572) (lf 1117024657037197370) (lf 16107962572) (lf 16107962572)) (node (lf 2007219) (lf 999889283538255880) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 117656804573256) (lf 882806693846089776) (lf 11879456909)) (node (lf 132504104607917) (lf 1008900880973905964) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 9150548943038434689100) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301))) (node (node (lf 10404098780955983101962) (lf 1035922479140667416) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956087) (lf 1035933474257109044) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269340830) (lf 1103503964429336596) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260743) (lf 7305604288900155785236) (lf 3260743) (lf 3260743))) (node (node (lf 864779649745649808) (lf 1117009263874179096) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 47834058006599) (lf 9150449851752004452406) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 101164465094664) (lf 62129454243913) (lf 62129454243913)) (node (lf 3482023) (lf 8781397859094644441110) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 112155286732811) (lf 855774096133701668) (lf 221195)) (node (lf 97318390292645) (lf 1116978477548503068) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 882798990016725000) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 1071961177267748926) (lf 14161240211)) (node (lf 1387137825643986964) (lf 7822338316140471222316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865689) (lf 1080980467258097748) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 6125012663782550487052) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 131948911951896) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 1008918473160097844) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 134700912672800) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 7305649324896429572116) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 136347495776280) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 963875879145439290) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801067) (lf 882786895388639240) (lf 61030076801067) (lf 61030076801067)) (node (lf 3383707) (lf 1071939182069088278) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 117656804573208) (lf 828753601639006240) (lf 1204357)) (node (lf 30239724199971) (lf 918820090991247388) (lf 30239724199971) (lf 30239724199971)) (node (lf 42336231399437) (lf 112157300195386) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 720660604922314760) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552966797) (lf 1035927979182309430) (lf 909828290939273254) (lf 112711552966797)) (node (lf 7449468971) (lf 1080949679992946716) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1080980466318344264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 909831583300042760) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30238650343447) (lf 131950724382826) (lf 999906876395864132) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 864791188308672564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005339) (lf 1117024657037197418) (lf 14967005339) (lf 14967005339)) (node (lf 3162411) (lf 747674510937079820) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 8456192024) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 1026943867054456884) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 134702926594110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408225) (lf 7305793440084505690132) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 864776899690758172) (lf 882793494874718240) (lf 1409359877)) (node (lf 3288637449) (lf 864776894657544220) (lf 3288637449) (lf 3288637449)) (node (lf 130305886822541) (lf 123152416636986) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177905) (lf 972865486348091400) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433739) (lf 126453166161978) (lf 8781559997477323096102) (lf 1433739)) (node (lf 3288719405) (lf 1116987273641361452) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415303) (lf 126450951569480) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 972888576092618760) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 1026906483658555416) (lf 18143619768329) (lf 18143619768329)) (node (lf 483373) (lf 125351036928052) (lf 483373) (lf 483373)) (node (lf 14832738461) (lf 1103469879031496716) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 7010438369321756573716) (lf 3391803) (lf 3391803))) (node (node (lf 87045020344130017658339344) (lf 131948912115736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 136347495776308) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 134704670769240) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 6125057705276382412822) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 1080958476085461003) (lf 7010555471708161441828) (lf 319495)) (node (lf 783720904639398026) (lf 8265006121918684200988) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16107962512) (lf 1008911876090298432) (lf 16107962512) (lf 16107962512)) (node (lf 1859795) (lf 101166210138120) (lf 1859795) (lf 1859795))) (node (node (lf 1450129) (lf 131950724382792) (lf 7969876242132420296752) (lf 1450129)) (node (lf 1080969475564880044) (lf 1080958476085575724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106603545) (lf 1080976069211586636) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 10537361555) (lf 94566456066072) (lf 10537361555) (lf 10537361555)) (node (lf 69823216672799) (lf 105561572507700) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315872) (lf 134702523662358) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 6272613642368306118676) (lf 3408201) (lf 3408201))) (node (node (lf 1008911880453079184) (lf 1035945568885194776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 8855392018564662329398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 909804095508938760) (lf 7047274569) (lf 7047274569)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1269899) (lf 123154631229492) (lf 891802893152731172) (lf 1269899)) (node (lf 97318390243469) (lf 8486457122796149047324) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 8486511185782886891584) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 999892582073188360) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 1117010364392734806) (lf 108864000032838) (lf 46732801155093)) (node (lf 65424633159703) (lf 7896161321232462676012) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426767385) (lf 1026938371241181270) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 7231817308207136849932) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 864791188308672536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 1117004865827602484) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 134702523777060) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 6494001592850987663380) (lf 3424597) (lf 3424597))) (node (node (lf 3557072931) (lf 6715389547731715719196) (lf 3557072931) (lf 3557072931)) (node (lf 57729259970569) (lf 105560230330426) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545428901930) (lf 999880487445102600) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506559) (lf 828750302701420570) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 126452897726488) (lf 747685506053357600) (lf 1204359)) (node (lf 127005875364007) (lf 1026906483658752028) (lf 127005875364007) (lf 127005875364007)) (node (lf 182524098150412) (lf 1008922871206674490) (lf 182524098150412) (lf 182524098150412)) (node (lf 16108085478) (lf 792718200033984520) (lf 16108085478) (lf 16108085478))) (node (node (lf 7527046286980976582794) (lf 1116992772475125814) (lf 1071957877524906022) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 819749693805723692) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1026938369496236104) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 1071961172301299720) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546408279848181766) (lf 131950724497520) (lf 972886378143219782) (lf 84023517546408279848181766)) (node (lf 136902151184567) (lf 963870381587218484) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060556288154) (lf 134700106678280) (lf 122060556288154) (lf 122060556288154)) (node (lf 3309867) (lf 792710507210866700) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 1035933474257109016) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1117015860944044084) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 134704671424600) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539297) (lf 8191246162823429537812) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 1026906486007955484) (lf 6272640672762163413028) (lf 2483134469)) (node (lf 1333122667527847972) (lf 963856087936090140) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7449731147) (lf 1035953265466703930) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 765702099425329160) (lf 974899) (lf 974899))) (node (node (lf 783713206245867654) (lf 131950724382778) (lf 8781650069469870669862) (lf 783713206245867654)) (node (lf 7583703085) (lf 7896026213243641315372) (lf 7583703085) (lf 7583703085)) (node (lf 118211661586583) (lf 131948912394312) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 118754235842568) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 1116978477548142616) (lf 48930482233365) (lf 48930482233365)) (node (lf 532509) (lf 136347495383092) (lf 532509) (lf 532509)) (node (lf 69825498701855) (lf 1103500665357533196) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 675621314945531924) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919787536) (lf 1026932871938015256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182341) (lf 136347898544180) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 666609712007053320) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539307) (lf 7231862349700968775702) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 100064886702132) (lf 7969786163542802956324) (lf 1630343)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1116998268757803072) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 909818389160312840) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 112157300195339) (lf 972874283515314224) (lf 1812127763)) (node (lf 1080969475564863632) (lf 918828887084433452) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882121) (lf 8412724220483030745172) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7969660049559096819724) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 4832264216) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 123151745351732) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321433) (lf 134700241584150) (lf 15101321433) (lf 15101321433)) (node (lf 3162443) (lf 7231844334202947633172) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 1026943867054456856) (lf 3422904355) (lf 3422904355)) (node (lf 117661100425350) (lf 8486529194683838267446) (lf 117661100425350) (lf 117661100425350)) (node (lf 66527500738633) (lf 675621309442588680) (lf 66527500738633) (lf 66527500738633)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 126453166161972) (lf 999889284209819684) (lf 24740957921293)) (node (lf 792728653582860428) (lf 954848891365916700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531270608053633044) (lf 1026926275271098432) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130743) (lf 891809487940616200) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 1080987064931844192) (lf 118759604682840) (lf 83418980732527781374738436)) (node (lf 105015777091763) (lf 8412679162496524402732) (lf 105015777091763) (lf 105015777091763)) (node (lf 103972048137830297584074776) (lf 8855473108646722584676) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244315) (lf 6272613637970259607564) (lf 3244315) (lf 3244315))) (node (node (lf 990879889489035404) (lf 1116992771199516696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624272032) (lf 1026937269984591924) (lf 106115624272032) (lf 106115624272032)) (node (lf 1035953273856082082) (lf 1103500666968145956) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359063) (lf 747678908983590932) (lf 3359063) (lf 3359063))) (node (node (lf 55528894341157) (lf 7527046286976412385308) (lf 55528894341157) (lf 55528894341157)) (node (lf 99135754527523827993837576) (lf 112155286896698) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175177901) (lf 738672804676943880) (lf 16175177901) (lf 16175177901)) (node (lf 85771235328024) (lf 6272631660065350516762) (lf 85771235328024) (lf 85771235328024)))))))
set_option maxRecDepth 524288 in
private def p32189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88602e8220882701ec209422980ba08a2112c05d0449088e02e8222844f0174113425d80f2097212bc07904ad096603c825884b701e412d44938cc6124a093c05b024d04b602d812c825f016c097409b80ea026a04cc0750131027e03a809e8257016c095412980b604a22c8c6610b21166633085988b2b19842ca45978cc2165a24cc6630931125633184948923198c24844978cc6125a34ac65f0d291a5e32f869682b301dc0ac43e380be0f8a901c079240549a633d8692a4cf0e648aa512f80ba44ba932c2b1017d498e0a181b89be737cc0b08dd6a4c306648d9c05b2365497e30086a0a4bb016c0cc812684a701c40c6832f04a6053292dc56903a51c062b4845687cb017c1f242538e02094a351c6a30d1949662a791fb88d21482380d1fb0e013f6e84b82f51fb51da639f87688df71f9c37d525780da0314135803f010d495606d81310235494e0fe9144a4a300bc1e4523383c208228a3c079228d1bae15586268db7173c8b540ab8db602aa045d1d101151b6602980ab00a61b643eb86eb2466046a927c36f036d49363a486c0a4971bf43a552498e961d863f48760a48f01e414f80bea38b0b4405f474d8d4a151236ac0ab238a0472003c0ab0daa1b643f387d70d821d34034800707a9491606b9208a487140c1e1520980ba4822920c2a5247f035c05f523d806a022a91dc55108a11b7e36f80aaa4731234289523780a604dc08e52358be2103a919c2f1044148c636a80aa8fab1fac3ea8646a45f078c143522d8096041a915c05300760fdc034473d8f821cf2914d1c70dfd46e600880ab23721ab238fc7910e3d46f603c91bca43b078c90e522780b6069c25a8128a44b078c141522381c246923a9c73f0ea5488619a8a38a3a34744055521f83c6081236bc6d7015546ee19780ab237605324e5c0791395487603c826f04b5486e1828380a4330cd462152178d0e0c9290ac0e100b60694093521380a60304043806924231b14367424d865e0932907cb6b066a30428cdc05d23354836038824ca4170cec1998b3aa4130a8405f4c4d866a3132900d2011675481e19b8b3aa40b0cd456a5203853e0972900c33316a147fe19a833b17ed32161998c848e6f1fac39b51fda38e1c228fdc7c10e3947e64c88333134147de16782048da71c7c3c886d2a3eb033c13b82d4948f0cd452351d780ea033c13b91d6939707a4153825c927724ec4b68b8301ea288a49dc93b01e603dc53c493b939603e449d51f38542088238ac7cf0e2947c631a8622a3370a848cd51ef8cce1a2a8f6c55722ca1a323eec7df0fb91b7636e80aa8f071e0c3ce87f68eeb1fac3ba51eb83960e028f4c6710a761aaa8d0c1a106d1171e2e39144a31b03348d047ed8fde1fb48c646e38dc61fa436151e7866a27e28d2c05b034a46928f2cad5066a2aca38bc7e70e2d478e19a8ab8a3c307742d1821a8e1f1f5c38751df8e121b163eb86c4a3bb015405591c50241476e06a856903ad1b363f486cca3b344dc3d051a98c8e46a43d051d7808e026238cc7e90e3147560e58382a3a7060c0af80ab0112474636a87e70d952a563068a94961f2c443068b0e8d6b1d4c05586b50dbd473e36c80aa8ea31f5c3a647118e221e443a851cd8716129c1ed51cb81aa02fa8e4c07b017d1c9e39380aaa38f1f5c37551c58dd61f5c36c47278db61bb408d46b38d661c9a8d0c07502e24682373c7e70dcd468e05591a30d81470e3e08700a383062c08d46fd8fd21bf28dfc283050e01e415491bd83c609723a4c7e70e9146ee37e91b98fd21b5a8dbc705037146d605882d4a367038409351b18dce1f9c36051af8e0e46b63f486e2a3570c141b451a98fde1f4a106c0790419469e35987108f6f1fac3db51a5860e049a106c2a904b1081e10380190419468e3f386d4a343011404c519f816202cc1b4519d80ba0ab48cdc1e104414666246810c8f9b017415681e104451ae635c87cca32f199c35491390d11465600d913d805e08121b1c66722790d861b180bd06c145a615886268e6b13c42f291688d7b1af439a51938cc6141434b41eb83d607b432e46bb8ef61a3435d87e2a323460435fc6bf0fd9463e33485d30d11463633386aaa3171f6c394c7eb0e511afe35f87d90d19462633f865f063e1a5a8c3cad1066a2aba349c65f0d254616333868ca307079c01851818ce61aaa398c7ef0e6145fe2aa917d8eea1fac3cb517b8a521a828bcc11905f51dde3ef87768def1aec37b517780ce138470846b78d6e1ccc17d477f8ee61fbc3bf5175870245ce16982cb017d45c6015802d0afd45be325914884ab0aa412a516d854e095a8b5c6a70c561fb43f787c6a2d31a248b3c55522cb1f743ef8798a2c7134c8b0c45b08f1457e00b802d078545760728106a2b7038408343e1820e00ac10443df80be0f8434083dea2b31d3c376c7c10dd9079e0f281e70cb9131634084c522af017c1f0515580be0f7a3c5c19903a107663f3878a83a7076405881d2a2a7181435046998cbe1a62265c4cb0ca613128a8c5670d41453e2ae86a0a29b131c26286812297017c1c883e0a29314dc3505147855609628a2c68b0b0a450e3ed87a38fd61e8a8a0c52f0d4144fe07380ef02f144f6345913b8d5244e63ec91378fde1fb289ac5eb09e21a3a899c66d0d1944c62328467006144be0f482a70451) (ReplayFast.packedGroup 6 0x3bd29c6c15d02be3b5a9c5c2a703d2088a9c4d22b2362046a9c3c2a127054e160f781f10cb94e0e0f08222881f10ec1c583db2492103a9c0c5610a9d4dfe06b8454a6fb034c1bc82d4a6f7104c9bcc52926414dde039843d0ebd4dd611e909ca6e719bc354537181a64dbe0cd80bea6db147424485650a251fb63f687d8a6d717642c49369a2861a2a9b0c05b26c14d9e31693658d721f8286bd0d707a94d8e76f813b1d8d4d8602f84ca8da70994369535f80960432369c0870da648329aec18b01be05329adc2a305a9213e427833b109149c60219270a6b301e415480bea6af0ab411046e387ea11dc3718068a6ab036c06f8ec88dc71b8c07f46d580aa1b529a9c04f00614d460ed826724194d3e2bd934d8d0619729a5c28b03b609841275349888616741eb5347833e03a4097534589660f8a13dc27b05bf033c04e42d785be02cc16b534385020a0c0ba926ea3230d4c8c853418a6e025c0bf533fa67e179c2ee8ba8a67f2eec2f08ba6a67b0a8c1b4533ba47e0e0a3b9d32f0a761dcc99cd1370d4d4cde5a0834115b54cd61a08acea66728f419f8beca66315bc2c2532f88b6134423d532d8f221e823bbc45b0eed4cae29d91e90aae4ca63cd87f68eef13448f4847b0eee1fca993c52d0d414c962968490a64719fc34a532188d21472088c0e302b1042e088801702154c7e30686a8a63b195c2c8531b88c6124298cc50926154c5e0688454a62b0e648ab476b8f3a1ee21e5c76b08390f061e0801b07954c4e35c862ea623034404e530f87260f0a986c6930ca2164a985c52708c6124a984c7750f46160c3208478a60f116c3ba8478a60b1984350530388c6125a980c3b9092d4bfe34284cc86331a1418c52fd88c212521cac6570b261644027839507854bee2308492a5f30ee42cb45f78c1a17da3c9c1cb06fd1dae3c9876a8f2f1e5c2aa52f78162056297ac57900614bce3ed868ca5e306d42ad52ef8af215dc01852ed88c6146a8e2c2c923894bae1678380a5d301cc036841aa5cf01cc03892dea5cb1f743dc52e38fba1a32970c44d017d4b7e2b885f8a5bb0b941a98330a5b70aa48d052d9802e0812943c39122a9401e0db9287010d3f96024809a86b70cbc1ad4fa9809608227d3cfa703163f927d3cfa91f4e064c8034fa9832206340ca8fa89fcb063c0c68fe4a5af1b343a552d580aa129c3e7915902414b4e0b18086a5a3198410452cf8a6205fa966c03b07d60f5c86bd24d00d1435686b90db07ea435286bc3eb07de435a965c6350c414b260cf80e902b14b1e3028438a58b02cc31152c3810e4a1c0dc52c1833e049a95fc19105ea046a95ec4690a4a151c28d52bb82d6056295cc3910982455295bc6050b63159435045ab8b5616c432e528989724a2295ac57f0cb94ace29992b18cc61a82957c5350d414ab60cd81cea3770e741cd865ca1cf01c414a91ba9fb73f6c87352aba39a0f0a954c4610921495613d9254a54f0e4425c9154a54b016c0d280bea5474844044515b8096456a950c1a7024d46de37391b6a53f0a9416a529d8c6e1a8294dc0d308a2114c31b9150a53317f43505297865e06340a6529585aa4a4e16e92918bfe0a1291fc2a3035248fa932c1a924c94a3e1c383d4a51b013c1e1528b834a016c9325289825200b48aa52878d9a1c1a18ac31506221972942c6e50d9d484e36286e5238e484c03452838a66124a940c341010d49fe0f3820880231bb4008527d87220f0a93dc20b24f300bc1e252778cbe1a8293ac553093e06e48fe811ca4e7129c090527188ee03fa937c27d0d4149b629986a0a4ab10d404e523d88661a8291bc391078948d60688431013948c61c883c6a42703fc269811ca3c303540e851d382ea1a820eac52f03a947361cb83950cb9094e0b082528fdf1e6c2aa47eb821a14d40bd47e981aa11423f3c33501f91c76342831684a7037412947118e220f5a1acc71d0e7a0d6236cc05d0db1022e036808a8fbf030c8e944c5898a131a129c29504a50936038824c8faf01cc91a474d888a1d323e9c05923c11f3e21e91cc8f8b01b490943e180960f823e1c18524a91f0602f923e8f77061491b47b580da48f23d7c04b040901a60298068829b01bc0a6424f80e2093a0a7c06f029d054e037815287af01641eb408780da021a206c07308190f5602c83d487b701641ed43d980b20f620a8c06f02a1086e02b821a82430154090411d80aa047208fc055023d046e02a811a881701cc205408980da0222207c073081d094603882508f4b1f7c3d747598fbe1d62399c7df0e651bd63ef86f48f3b1f7c3d2476d8fd61db2391c7eb0e451abe3eb86ae8f0f1f5c3c346e58fae1b923afc7e724611d163f3875e8e871d143a1472f8e8a1cba392c7450e491be63a286f88f371e743cd477b8f3a1dea3b8c79d0ee11d763ce875c8f631f3c3dd47ad8f9e1ec23b7c7cf0edd1d6e3e7875a8f4f1f3c3d346478fde191a3c9c7ef0f691e463f787ac8e7f1cfc3e2478f8e7e1e4a1a3c791068d1e263c887c28e8f1f043c747398f821e22385c7c10e151ab63f486ac8d631fa43a346478fa6191a1a3c739068d004635880108d5f1abc00846ad8d5a0042935c2a904b9470606f8055238147ce02e91f2a32719f48c9516d80f245b212ac07904a94576025915c814301d4050409d80ea02722c9c6610b25)) (q (ReplayFast.packedGroup 6 0x5006115822d1d014fde05c805f00b64fdc2a753ff9f82393409b9010a03708c40a08f6a91a3381409a8de8919f3f2c09b901a9017202c46888ef09e6233a468c4dd09c22342405c8191016136440b53fd80be016c23084c8a7f7017c02d8ebd1c26128475853f98276205a9fbc46909914fd674681391c0d4fc69f793f11bd6016c9f9c1311c0d4fc602d8e2f27df4fbc09b813d1e694fbe7ad81331f5d4fb600f801302194fae32f80af08a242fc8bd53e9a17e1a829f3d0bf225b122c3505123815e114485f926ca05b04dc81650bf815e115c2fe845090eb239407b8874a17b448c85e90b10b3a42fa891d12d2242167c891512d8b42168c8964795a6721e523f7c7ef0d554f9635387ef8fde1fda9f1c22b1d094f8600980210c02181410553dfa7960f1a9eec5a11bcd4f6e21686a0a7b3207c9ebd3cb10394f5671582331c59407611a823d202920ae80e8e39046a40ea402c82b100915663cd85589f0f3e1c6f482351eed4f4e0338e2ea7a3207c40583d3102d4f3e118822d20a94f363018598a797017c02e93c98aea16fa3cbc9170f2d4f1e302917aa08b0e1c1f383d4a047043408387898a6a1242381d0230462407a369c0dd02c2053a30cc1eb0441001620686190f121d9a001c32f04ca00140a68003001a1b4a002c70323861c7c368824d000a021a369c28b0da53dbe0c580df0241086e149821a8e4301341e246d782de044215ec0730be2077415e824f0e421c6439f86d70586186215ec2bf057a411430c4a7586762cf2224c449017d21c61cf8412907720ec438893701ee29d2438c0f301f2271a41dc969143e03d45bf48058ffa204c07c8804905721c441580f7107521c607a80f310e13cbe7b78f7109423cba9e2c6690d114eb623093ab8d0a19729d0c67f0d254e561d584810ef21df43d3872f0b0e4c3e32182eea3170eac877c5710b054316234851b262a1332834c3a90bbe160a7edc5d91fb61e9c2c2863b0c861a2c8c582ee9fb71cac3f082ef0c7e1a2a7dec19b26b13c360fe82ef0e561cb43d3877b0b0a190423d491f8cce1a2248bc4e50bb6243e1d5930891ab1a7c0bd8179008a027245fc7710f5122be2c98591009e4c3a456c6850985227e30585730be5226e302809705051fee02480a08c43395c84983eb2129102684190970be2427a11fc23f016e009c110884d1e8e20cc310889b0812243a310c23f109a3d1c41980b700f601e43fd90c721fa188448685f122011fee11f80b7109a3d1c4198621016e009c11084090ff64402404c79d0f951fee30588988813085484e423f847e21347a38409121e175c46b4409847e17a42e888d4847f08fc4268f4710664e4c05b80b5081219ec1b487fb0bce227c49083531232188c30690ee8ff702dc013822100f601e444d891f1fb60d4c86289170c4617c48774409847e21347a393ab0bce20cc34a9395047f21347a38833117e08fc2e885e7116e4efc461423f881207d44048893109a20cc9c980b700ea009400a8079004e088496882eb10c60824171860305060ad411f8215116e15d43fd8e0700ce22a23fdc809023222bc34084690cb908fe7e3823f1cae04cc389872905dd102640487fb112621344199393016e01ec03a806b00f2009c14286050c06088445688bb116a10240fe8862881341a48218f0d1f7a390c20484070426084408b8115018200d48dc484da75a4e8442653c383f616229e0c07b00ee14ac28f53bf8cf61a529dec0b72777009c11053b9816a01ec03b86530a9e148a9dbc507271d4eb619b93aca76b44dc35453b38ef611e29d8c075004a005403b810d02f94ebe2fd86a09e933d6c7a4815f1da920ce4198324a75b0cd442453ab866a22229d4c07500f20a0c13f86031e053d1e03a8079059e3d1a9d3c69f0505217e03a807710bd4e861a08862a73f14b428192faa09f186c822c7890db93ffe7a9815f1d993d5e0fd8eff8ae21612778c0791de23bfc0af81611ead3bfe778807500f23b440ae8efe9e97179c345485f8a62072c0bd4833a72602dc00a80270cbe088441987eb06f20dd40e5885f1e96218c822820510923ffc0fd887b209e4d0e29586a0a09f02b430085fb08a93ffe03c8ffea08b0de403c904526853d2e3f583790cbe3d2c29a86a10682411419a884ca08b0054013939f207f180c1044fff9ffe40fc19790451c8a08c482b503fa09e3ee417a903ea2f317742c24f4b80ea009400a807900ee04340be869f05060cd41a0884c90bf217c449483d80f601dc29393a0902b20f47a5880701f220527a5c0f501e621ca41ec7ff105e03dc41e48339e964e644194f4b86723d2a33cc67922f14e9622d84d708f54e8e9ca88c28eff19e408c84d701ea12b43bf847a8fd701d4012801500ee1fac0bb4fff80ea01e403b8eed1ffe099480053a188c614829cfc07500f201dc13f828506f24e7634f817aa71b005401382049ff301d403b8ff31e8a058c7774ff5a5a20a127a3c5ff05053bc603a807900ee3bc47fa81631e8d3d761428f03802a009c1044ef59dea4e347ae81611e051ade35b87f29deb3bd47fc539b84f20b623f2c2fb0d7b1af43f25399866a20ba9cbc07b00ee47ea908c03500d248443da485f866a217a466c33311994e5619a888ca727009405a8126a723229419d8862a71f19f434b4f4b8686218a77acf4b02c6) (ReplayFast.packedGroup 6 0xfe48594d9185ee352c02f941721aa3644a1554178462352a9fcd4110b81352e6a5805d1cc20bdc74082331d7d352e6a594111a9644366a686a09a97017ca0b88fd87da0fcc75048fba6ca47ba17bc05f05ee23ec6f88d1f1bea0f9ca158dee91f70bdc47d83eb07de352ca158f9891f70bcc29c936100be016c79c88fb1f390bde179853926c202bc02f805b05ee23f47458e071d1a34a41f3929d1d12115ca089151113a38ba47ec05f21e123ee24f93f885ef0bdc17945c18b8244341fc91108b830fd447d42f7920a0bda247c3eb07e20fbc88a42f78a721a8417b856b217d0bde35080bb015e0de494d929d0c0a0b6a179c2f305ee170447e942107d60fbca19848f0aba444aa19c8fd284217041f583ef286650d66a68daaa8670fbc1f883eb0d42504488a542185ee170447e942100be1574a198db1223e0fdca15910ca86723f41fc83f505ee1704a10855d00be44446d9942b8d425046057842f2822114aa11c42f0d41508602f911d07f24482a0ec7ed23dd123e0118013091e4fee29783c2a333168c40f48fd85ee170447e80af00be466422993fb28420fb41f98d2d283a3a82a10d3fb282e35340578453283b50448a7541780be4ff675983e71d514fee05784530aba34bc02f8eaf0d423afca0883e91d494f860099311267317fc350519985ee170447e91992672017c6978d2d07ce34aa99cc05f267249b69368eaea6734ce422393e1229e017c724805d1cba02ec057860505b24f9e1158e7ea7c30f9c1f68ea8a673004c01093e125a2453a8ccc2f70b8223f42178d4d229d443e132826b1c7d353601180130cc619841e348fd80be3ac475e83ed1d85170617b82f300be17042af8eb11d860fa447e8ea6920b007c00986630219170617b85c107ee0fac02f855f2241170617b82f30abe1702480c02300260f1c30083c291fb12349f645c180be007c00985c12332443a2e0c3f127da123488b42f785ee0bcc9f59422871f3a441f48e8885ef0bdc2e0838f0b4b0fc41f785a527ce23f22d2c05d0b4a42e21c7cd4d0b824fac480890511fa174c1c78ebe920b02e49fb88ef0a9e4fea2d2d3eb120216942d186890fb24ce448252398a6611426a6c2f70b824fac48088e709d648e46a6926d9d4a0fa475f4d4d8b824fac48088e709d648e475e82f70046004c1e1841508423adc02e8e611d7e35342d088fca47317049f5890111ce13ac17b8023002648e41e383c30cc218049ed523987e20fac88a42f78b824fac480805f24720bdc47384eb28263abc88688fb87ee447a17bc2f724da17049f589010a2223ec02f8eb291f7174c2ef88fd283a23ea936d239015e1144299931aa47317049f5890124da239c275851327d6240402f911f2472174c47e526d8b820bcc9f589012492017c24683b911f6177c88f838f8b824fac1c75249815e114217bc5c105ed0bce17985c100be37c47cf80b91f420fe47ce855f27d624042e985df11fa23eca0e854e85e702bc17983eb07e20fbc6a58fa31f363e942af924885ef019c40c42f385e60bdc9f589118cfa141c34942f79bee0bdc1f68df8871f206427b890085ef37d42af926c85e737dc17993eb101614446fa42f380b6377c2b18de3113a157c6fa429b8b460a6c8e7875107b6003c1c7838d23ba0bdc17986890c8e1f6244ec1390942205a2e0c5510b824fac44e891124db37d40578451217e347c9364911913a15449f585c100be50ac69690bf28423aba44ec55127d6170402f805d099e13c427284d9282e23ac47b891127fa1a14985889d2856085472e47158e561c5412054318c12017c02e859d0b7a17ac48854238a26122ca11542f9d8a0fa475553d78ea20f6a8c7c8250d1a463c3478665103e177c9eb542b8b8250aaa16c5750b2550ae85f80af08a24faca1585130cc644b2a15d4290d4234c41f68d2ea853007c00985330a6e043aa13c6570ca213229f1d3e31cc950963ae87e2a84742fc95847df80de1f7aa0bc4f109ca136447b88eb27ef1a049fe53e7815e0fac1f791152252114420a84211a9a449a91cc0b900be44742a7868127ed17062e080af00be507ca0b83f907ee48e46d89249221948e69f5805f2472369c9f38512a82f4faca0b805f217e36cc9f5911f284344b4289541fa7d602bc1f583f107de507c88a8dad08a242fc936d26d0a25507e1f793eb0b8248e41f880af08a210b485f8db70d41170605785c107d60fc46a58f9b2493114485f93da9a9b0e2c21d80b90b36153c24d924907b51706057805f1a9a3e8422890bf07ee4f6c7cb45bd8b8219442de5285a2ce1a3a6a5c0230026198c33083c71a9543c687883f907de43da878d0f507e243fa867d0cf07ee0fac87b50cfa1e20fc48794ffda12608c48674f0782c64a1277ccef91ffa05847834ef982c6057477c530188c214cc980541d8d024f2aa0dc6670d4d50662b68582a82f13c42798824a82b1ad41ed5413a7d6144aa08c023002617f42fd83c4a4934924205540f8046502aa06c38b0815385e29386a09bc337146f18dbf02be37826e2d40d1b8a058470b540d82c605746e1528581124a1407f540b8bfa104aa04c5fb0b214fc62b78582a3730b3c1c148a780b64fc208bc335114d045608b811523714b5e96b8088a80f19fc18f8694a80b03dc2404fb789423eda966c3872599500e82382372111))) (q (q (ReplayFast.packedGroup 6 0x17c878802180420a3402f88e50d4623ac86d83f921b923ae351828d00be017447583f91a9708c48594d3d8046004c210930b07851a8e35189059a9a23cc01046a380420a3402f86a311e61702402c1cb100923ce05c80af283e15a40e8914908a123ae02f805d046242ba472c8eb0d462392475d41f00be4fe2472d29b06f21a840eac0b9015e14dc0ea46a380be3534351483f87ee369a010c28d0042017c02e9019046a40e2405c47301fd00860108185051a016c02f805d1f9208d47f44021851a007c09e80c7006e02bc0108451217e1054405883f22f5236e8e380db0f860844357483f81e2017c02d86610d3a35346ad8da71a7a05fc06d81631e0e0eac41f480b815e42fc228805f086210cc35086a39b4e0fdc6d942bd845a416a010c28d003e236c384880b0d4604f4063803700be017402d80211f92361c06d9213057a42ba010c6a3027a03c40578231045a008415e87fd11ca14c49f048e5817602bc02f9341088e10c416c90d4857b159415e402180be004c01092d11af5202e146801f027a03c4967880b0ff9236e2a8828d003e04f406381b91017017c00f828d0d4614940b1880b28223c841fb8f249017017c69e86a08d47056c02f80af0026026c29784310d46369c15e46a3815e004c04d84270a5e017c1fa86a30c9a36c42af851a8d4702bc009809b0a5e0af2146c05f003e016c6968e0d01b60a343518eaf101638d40988185023a471c38488e50aca23ac06188da91d715942a8805f00b638340c281311a5a06e40b188da91cb017c02d8e0d003e0a344058e35030a036c098811d0dd2017c71a80af08a22394475803d008637542188ea091d71054366805f00b6383406d805d1cba01444118dd508623a8421388eb1d5a39c41c488e691d702bc009809900ba017c72e88eb04e24f9c724482382c6208a475c0af002609cc04c48e5882a1b3402f805b1c1a38d406d805d1cba03c405d80510042056c9a088e51baa10c42138ea11d5a010c1c488e704ae39c2473c07103ba1ab2472c03d1047030c044480b80be1a8c7578d2d015e202c4118451217e4522411c05f0d4615a4757480b817202bc2b481d08d471a8c272805f00b6383409a84cf102e20643aac54709951a8e07884cf00be016c98588e50996151c9f588e709e223aa2e9c03d02c203fa23ec023002614b49fd42f78a5e4a62146c28d00be016c706801f01e20bdc71a813108fa157c75884a900be157c75884cf1d663a2c2e988250d22142435184471046173c2ed93d88d47204c02f8023002620441e183a71d41174e02f8eb300ba505c2e983a3103e0ff42de87550eb6182441391370fc21a8c354447d80be016c7068eaf093e137c2698eb1104a204c2ae86930ca6124a17bc05f00b638342b185691d62127c75742f38b22195c24b428d8936017c4058eaf0a1a34b4891401f80be0bcc17b8d4b08fa0a3485f801f11e64e6c6f848f3815e115c02f805d00b624146f78e5b1c163aa425385a1046639f431a93ed0b7a50bc47985052861241600f90bf07d24e6c6fc48f78a26144447ac53308c2125a14dc05f05350a3623e8d4b05ee017c14688f50ad238d247ac8f50ad238ca47ac56907d238ea14dc38f1d150a36482847d1a960bdc179805f003e159414d8ea11d66017c14688db9baa0af6a1586a0851b062406180410d4202ec02f80510042236c31b85ff0c62503c73f82571d6a3ab41468e71088a167c15e48db817602bc02f80510042114c20a8605084a095c7568e71087a0a4c045826505b239fa14dc2f71a9611f42b282f3120a154402f805d11b650a42848503053641dc2d084a711e623dc2de85e50c6223d214dc2f708fa007c2b282f311b650ac0c4805b1c2a3774061829aa85702bc21a93e1a7c2114aa14cd4b08fa4fb46f783e91bf1508602f805d0d0216fa46dc47d0d42007e00f80130cc6043468f429b80da0bdc6a5847d05e6129c46d8441120a154426780511a6237e4a1086a127da140c47b829b1d8a18c447a868f11e34d9431548db803e004c32f85070a1237e475488e502120eac1d3853111e2497c46d507780b63e7670583e91c29241623e8d4b00be017472e8e5b07d2399223ec05f00ba11f47ce83f7216641dc7ce83f708fa0bdc02f8fa1120a4e6aa10c01f0026122c08485310a254e6e00f8013225a043283bcf9d07ee11f405d80af00be08c411690dd20ee18dc9cd541f8ad242fa7cec05f1a9611f402e90a5046a3e72a0bc5d30bca177c40f8823103a46662fd91118aea16427cecd4b08fa017c88848ff8fc21a3a23ec3f107d6352c47f82f707d6352c1f8941f0ad211f409b90369f3304dc7f3447d9a960fac1f8847d00be0174855823121b218d42de9199223111f617982f71a960fac1f888ff094e11040578457102e064c26785510a0e140c41288130d1e1f6c3ba847d08be04746c8c5430f1e1bc247fc05b1fcd23d647f850311e9352e17b8d910aca352a7cbd42507f536460578451085a352ea08910c85ef0bdc011801f0026352c29785310a5a0f0c7cb810f1b213e5e00f8013021e017c7cc8df107ea3e5a7ccc3ef07ce37ba6a5c2f705e614e49b080af08a210b46a5880b1b23017c6fa8f9d07d63e626a5c2f7015e50a422842f785ee352c6c883f107de505c11890dea82f017485c4d919a96017c02e8d91215e) (ReplayFast.packedGroup 6 0x14942d2c4630a3904460d18110895715f401843d197520cd462242bd83d245b214dd40304620af2107c20f13ea07f4503420f83f207ec50f41d585aa17fc16e411b81a6073c0eb82d505ba02be298933880b70384181812680a3184435487f30e661e9417c86430b51008626b84dd09c63382009c05b0042004c02880af07de0fc47f540af80b638441f68e1480a301440098021015e0fac1f8811b24924fa402d842d1fcd02be02880af08a2004c02d8051004242fc0ea842d1f39075602d8d210d410146009802100a20fac1f8811b0aca016c35094111fcd046e02d8d4d1ab1014602d8013004234842d8941120ed004e028801311e6017e2b480238cc6007e32f85128027007c009805101e202bc011820f00bd02ee29984968047007c011813300420fc41f5801300a2036c02e85510abe159481b8185018e075485482310176046a0eac551003e008c099802101b611042538d910519008e0098051003e0084011813103aa15a4691829a879f193432484cc83ab0f3c0ea8510879f197c479829b85360fa4719420fa7d6144c2309239092d008e0098051003e008c02f81d5a82603c42308527092d017e9f585108047004c02880210046209428388170abe129c75383e91d85008e0098051099e008400f80f100be017434394170046205c9e8850f094e12ac29684970d12194c32b87d90b8644dc30483d0804701442678013282e1a3c3f0875b003e03c49cf881308060e9c1d58811103a198430085b0802701440ea8021003e0f3c10794110266004c244910c802735340118013078e16942ba93cb28421a4428745a580ba0a6c2d285a111e638aa2d2c8e901ee21f214dc8f31c75083e028820f053614249f5429b83aa014410786910042008c00983c727964f4428393ea84271164266420f842601446a685131202083a109c825079e014426782131032463c14d87e2879f0e8c02884cf003e03c409883cf0aa216942888513104a463c24487db0f461a8c980881d0bbe4f0c40086bf8c0a4ac2351c3cf0aa249222d2c3cf0aa24faa1e7c01f026201440ea80210046004c40c83cf0d22141c28493df27a10f3e00f81311032061402880db0042008c009882504260f1c287849b023a1bc43c785a5079e11042a145a58cca19a49e5881e879f014400f8131104a084c287849b0ff206141d184cf01b6008402f805d0d1a1f843ec875b226e209c35586a70c12110c14e85bd0daa207c063859d0805084e1e78051099e008400f80f100be01749cf821307724f4425384ab103a16f42ef86090d121f6489b83d18d4e209a1e7c051099e008400f80f100be017401180130786490c284821327a2209425384ab0b7a1824413838f8d7e1a9a10bc18501961b52108c0c3200d046e0c280db0422471c38481b902c63c8a05dc551030a031c05d80af0026046c10891c70e1206e40df822d02b60dac04d8099088e0b746c7926f20b108461469116823735341084051842e00841f883eb07de44540108051003e085c099811b071e0fbc1f594352822453a1c7c02107de0faca1a91132822083a08dc539094e4d8440b405180a2085c00f813327d62092028c02100a2046c2d28216823714e4253936111dd01460578451082a008410b83ef07d650d400f813307e203c402e80510d1e1f8c3cd848f217234f410891271e4e10ec1c5811b0ab50a6e3cd855a842f007c10b8021026a128402f805b102e132c2a3881927d613c44124217803e036c01080f1042e0a6c71b8185071e0f441e7843b103e205c08e8eb727ee1ba469e88130d9a3a941d380431022208c2138dd8871f085c00f80f1053638dc697805d1cc2008405780511d7e0fa47528d3d04223adc6ec838b0236058c20a87fd259e114214dc2171a5e00841c7829a88fb1e6c3a0438f8ac64d843518ebc842f34bc010801f01e202e405781311c6e085c1c781d70ace158c24c93611d7a129c43a438f81e20a6c2b3849910090a6e05c80af08a242fc8a481d0842f007c0988e371a5e50448a89411015e085a0eac01f03aa0a6c1c78133026a3a321c7c29b0042016c70383ef1fb90a6e00f80f103aa229c010805b0536381c6ab83eb071e3f6214dc01f03aa04cc14d81d5003e04cc69480f1114e0e3e057941f0ad2085e9ed845084274e7c40b41d583aa00841c781d500ba395c69480af0e4e10b41098457253a3a441198e78823700f403680db030a208c06186cf0d96471c357875f042e046a109c727082a007c0ea8d290422373c01e805b1c0e036c23e8e2f04260614411849b0d9e471c08e447d83aa00842b485631d1a4d8423e472783aa008400f80f1015e008c009845107864e7c10985690ac63a3423ece8f093a205a109c05b03aa381c0108e2f113a205c74684a70abe3a3a108d411015e10c4228820f88fa1a820eac06500be433c6a6802107e202bc02f805d0046004c878909d046243440ea90fd0842114422992430c6a16f49e841d580420fc400f805d213a08c4868822d20d6016c7f080db00be43c401b805100e610ec1c5820f0dd24afc87681d5205e1f0c0c288db0426473a0eac0af0ad20ddc228845703aa4a72107c05b1fc2017484e80bb015e014435688e70422083c863872704de06140c882d5205e0ddc87646a3894e205a146c193094e0472010c05f051a00848678905051a)) (q (ReplayFast.packedGroup 6 0x13c44d65483a906138c27b8c9ca90726bc26f89d2a75f19849d754818726104aa3fc60d283523c6478891ea8fb071c1c0547b8bf649daa3cd36723dd51de23085050921173630885cd0c5551d68aa85bea8e7079c10254718c024442a37c60122914d86230936097cb199c3368be4a8db011404c546b8bfa49daa34c6090c714d862829360a8cf1a0c2be865ca897512c558546580ce0522a31c6570ca608742e15461a2861a22a2fc6810cb95176293846328b7013c0258496a6d34da48775437a76643baa15c3ab23164ece9d987a893f727eca15943693f70cec1a189fa940f0d0c5035459809e0f1a979c6170cde1a9a3eac2e30faa4bcaa2bc3af261151560fd9144a8a703d44b9545195520d1450c544f868a283aa26c53b0d4d512e1a28a20a8930d1450f54478f221f622e3c56f0cd2171a97ac5990b260ef497a54458d060c6aa21c50d0d25510633e8692a87f03dc496543d8676287aa1dc34115b9507ea0f8b56a873177c8c549fb868227eaa1bc9f5067a284aa1ac5730c2e17caa19c0d705a950ae19f942aa8630d045004a078682281aa17c345156550ae1a28aa2a8530f0c2cb5421808e026aa0fc617169d401e9849006873f0e7c2bf5417942e0cfc5a2533183fa4cc2a09c6810b714b4e9698bb8a81f0e642095403a8060d0c19a8830a80720b419c8860a44306cc0d789de91b7236c1a19220a7f30ce450a52758bb2177c5b35263a4ea498a7e4cfc914b1237e9fc88dea5c7199c97153fb81c6041a9fcc33b066a2fa29fbc33518154fb619a8bf8a7d70ccc59c53e9966a0ccc5a553e1866a30929efc33517f54f6619a8bfca7a3052c0bd53cb8bd218aa9e2c2e305dd4ee62358030a75b0ca46bb53a58ce60d3c354539b805a006c08653718a5e49da9b0c67d09854cce3bd87a8a6030e7c1c9859083e307c40f185928fbb1f743f952e58b9a4f1296ac6570ca2130a969c34f16494b0e39a8b64a583191423d52bf81aa115a93ac3430676297a931ca27067e2d5292ac34314f5494e3ed868aa4931f6c34752438aea3c8a91cc7b7232f1f2431551918cde1844353441d8ae21072672cce519d53c8e33d85b8920b24147914ce58c2233928c7c60d0c2e32e28bcc11922ed339e306861719cd45b61a18a7ea24703e407b89409bb313a46ec51138c1a185c5d7510d88da197287ec46d02464bfa878c0f901ee24aa873c34314b1436e2b890d78bc2494a86ac01b04111aee35d8480a19f0ccc59b4c4b866a312a863c2cd050d2fb6863833506762fb2863cb3106662d1a85fc0bd03ad42a61998b4099d3182c67447ed8fda1a3283bc51d0c9a1a8265bc3ab22c5239e65b88e6997f1dec3f1891e8eef1ddc65f4d538c1a465a6a7c2030b2d1f763ee91ee9a93353c6a486a51aa541663089372a03b065c05f493581ee03e449a50078fb6247a435c01310d529e61a18a788ed71dac2c24ff589ca139c6594fe98cce45127f3d1bd050d3f663ed868891d72ca44754fc9836226727ced2e50bed3c8e511833f16a13c860da89249e0f2cf419c8a249cfb139427384d11945376627284d11359373e19a89289b233644520c343066a29026c8cb351b1f0ce450e4d5b866a0d0c51e4d4d94320ce45984d3d86920e0265bc343148d2ca619d8343066a28da482c33b06862972480c2ab0c4523ce333866d165123be59b8339143d23ae47088e9867e0ccc50848e79676239619c8a2291c3284c19c8b2a91bf2d0c1998b2c91bb139c274897091b7285419c8b2c800b10fc0024003851e000a453c6732321227606192c2910f062493a4883831a439a43ec69b1fe91c0e80e870290eb031c93147738ce21dca437c19325a90d6e14a835a8ba703742e945c180ae239a247c48f0b8121b60c7815290af198c9d6485385464dc23bfc45b0efd214601e92d2849b0a5412647d7887e1f5a3a6c1950e991f4e14b87d28f9f01643e747c5806a1f12411c03d1045211e33e93b8904f066409445c58b8a4cc2412c34f2301207e07492c09033034492a47b581821ed23dfc2ab017d1ef6259928688370f2c20d833511711e7615a838088370cd41a0841b0c06212a20dc3350f3a01cc03680710f7e17e43de877108351efe2b888b28f730784110479d8f3a180c30087be8f3b1e7446e86050682214a3cec79d0f7220642fe834110ad20663dc87bf868221423dcc5ff0c0a23823cec3410f7218143ce88de8f7321543ced2e70ae21ee43ce841c8e4b03dc9d2441d83fa45e21e5c41d110e1c943df886d00e601b4301860510f2220c43783a907964b9a3dfc2bf108d1076039806d0bfa17ec441886f10f24b9c3de8771103e1072392c06d00e2206444385ff0bf6211c441887925ce1efc39281fb04d9207632986929033220c447860d10322074423481f875221b240ec07300da01c440e87bf0f7a1c943b8826d03f621e4300841b10dd207603980710bee223a40cc6030bfe21e4443888325ce17743db87c90c59205e2e581fb2661204e150822680171e8c38940078056005c1044001800e000400590d69023078411248058c5e4d94347480181a2027a10dc1dd04351ff619a833312b91fe6025810e8f874ccc199833914a51e9629684928f1f1ddc65e860b19811dde308860d196d1d0634185750b711cce2f385d119751c9e07c87768d9f17a42f38cb28d47) (q (ReplayFast.packedGroup 6 0x99c82f4f19ab1a09841358f18ab1b3c3c1329050a0f31a9483c558baa824eaaac4c33517dd561e05680b705a91c6e329871aa75711a49d55493aa26524a28fd2590a3d22b628988acab0b550c31c5583aa861142ac0c34906c555fe0cf8128aafb013c2c842438576090a8dac0bd236955eeaa6935aaaf3550c94f55778bf6557aa56c65903ca52b2abac0b308a155ce0588450a5b300ac96c5555872600c260fd555180a13ac60f555589ce5552aa2c3412a89478e19b91e2a85300640179428aae3035c2284f639f663d8c6fa81371e750026004875eaadf036c08e556d859e0a1a7d9ce371c2204f47d94e37826204cc71b556b864a46e2a9ec8dd068254f2ab4c5f1049d559e8ab84c8aacb011c988556386d20e029ecc31b062e069409450a9a7b20cec854556188c21442aafc66126852f9e629834b17cd5576295847102ae556e20985209f27055428e47e58cce1f948c24dd99bb23e4a5e7c6832a8219725e4cbc9179d55661a68bc2aaaf30ec29d8c2eaa6f00dc03454858baa32f29e7d5371c864f3c8215483a90a520aaaac4f11801554e5be8335183d554618d954f81da1972aa6c0b301620d92aa5c685221955061739540a46b012491a554986061972aa3c4bb09621972aa2c335159d550e0598626aa5311a4a94553daa2e3382a9bd53d2a6d55061748030a1a7434c74e82312145423673f84a71c093a0e70a84a71d65398e741908d047a398a741c233046a3a0aa9fc2af044552f6a5e89ab09ea323aa5ec4ef09ce26ba89dc66722752fee8659109065e40221c7c667071d2f3e5fd8353179d525e1e185770b253386a4b9491297a3382a0fd41f16a154f611b822b1cad442e33f8320a1a33a44868823121394386342846d05d2197281dd0e122160dbc81d553b8a6a44c40188103092554ce607833516d1315662a833b11b94f869f08b869fc754cc6134c6f915a1a1432d8316978b0d341a78bc498ab315462f8c6f09ca31e262acc5509d6139c62b4dd99bb23f8aa9cc34b132d37660998e98993b376464e5537a10a4f3c73c553585d64732000c05900014f7e026810c96ab2d5419d8333167d2d569ef8b5497930d3c1a68bc8aa670cd45c453d9a7b22d5aa98c53124ed54be07280e70cb954b60ce854ea837506c84282351cf14b1e29b92c6aa570ca418b55298a56146aa93c0e302f5549619a8c18aa47023c0bd54958d1647bca4a5521866a313aa8fcb3d06662d4aa0dc233047a395a3eec7dd2835547629886a0aa37023c1668282aa2318348b54cdd99ba544427684d7194554664b184f716b5545ea8b84eb09de251aa8bcae109ee2522a8ac4eb09ee270a571d51515c613dc4a5551589be138c4a34425884a1a82a89c6810b75337666e89cf09c23262a88c9b909a6276a950c4c92542130aa87cb4320d315c4834550d848a10142fc54f1a9e22eeaa85c5710be5542608c8fdc86cf0a8c1b355078d0616eaa82c60d26ce247aa81c60d0c59322e1d78c8aa9ef03c4a7b550186421a52a7fc0671c994e5607b9394a32f1e8c8cb54fd8ce21e0c3534c8b8756322aa7dc3a90bc64f0aa7cc535092553de03e817ea9eb0d044a354f389ea257aa78c5db16d153be32b846528e953b6340865d095715ec25554e78766125a3c1c783095951fe2ec87dd28fd51560fd94e6a5c715c4a2a47ed8cce1fb247fc8ff0b091fce8f492e30fe551562f09454a9d711ac2bd945e84c7183413154e98e8a1b2a47fc7a711fd450e8a1868ea9cf1784a7247d58cda1f52a72c6892287450c77f53b5a76a1f1a786c5dd1e191e5e3cb896ca9c71d743d44797976a13a43cb8b6484c707ec2ee8eff1012098aa70c50525f5537e5868341175553760fd81fd15711dae29b946a84d314d4a3b42638ae218b413182690ed6535aa6dc1331fa91e56338860d0f2a155aa6ccc8306762eaaa6bc5710be95356889860b1765534e19d8c808df31be43cf4917922e465aa68c5730cee182ca67c2150b51533623f933321dd532e2829268a87750ec5a6543788b650daa64c3ab16b1531e9848757080553160bc94c382f65306022810ca97f0abc30c54ad8b22013c1024c9da95a323426e89aa93a7274c64e84d7135d44ee89d868ca97b13cc64c54bb89da2d7aa5cc5e705822012a5bc0ed0255529ea538554a96b0afc31654b388d61972a58c5e7057e2012a57c60d28f1274e26984ed13a552b626c84f3138552ae34a86990cfa1432a54c01900560432a53c79b0fa144f6027913d07854b961d391628e3711a4a3a46af8b9a4d9497241db83b61abc38d920ca94b15d42ca54a385c60beaa50c5fb2859459e8b3868ca93f03dc4dc409d82f205f4066809ca93b1834315549b803200bc1e1534d8cc215d49a652f38a724bca649c5d51925525ea4b9490a933139c27584ef135d324e2f58c92a92f13a42768caaa29b0afca3c40518ce60142636d2612299315662a8c6ca92b19a45d948dd91ba2da45cf84e5170d2376a4a88dd09e22d6aa4acb5f09d62df262ac4f118a952464f189b909ca273a73ec5e7136d0086a488e7d290a273c0108cdca923525ca4a9490a92f336467084df191d525626a84eb1939524e8aa85bca92332ac2698cf0a91f523c4af84dd16b9523e27984d912c9523614f80cf05b1522e2f385eb16cd52265da94878bca2d92a42c4f509b6) (ReplayFast.packedGroup 6 0xe2c21d881b07ae0a242cd89b9231225e410c82271cc10ae6061836b0aa2059c0e087090d8a57ec25487870e0a0954080848d00da11cc35185011c22015440d852d0cc626c449689b9077254c4a3d96010c0626dc74082b9128d1a8e296848d0aa2198c23989b10d4217ec73e86a2903738447578eb7030a10ec3af46a39c2a3afcafe8eb2895314b40d58101091a15ac0b3807d0a3205ec254454383ce3ea215bc52d256109562968101091a06ac2b581a701c2151c0944101835614b415b8101027e09542b5960b1ec509562af8483056e04040618167007a11cc2a8836b235e150c0d5939f00da14b433192870d46384c70693ef0312016422081bd0e0e1c1437e86cd0ebe021caed8dfb04be580c40d828f04ca382470192db06120952351d39f09060adc0618167007a11cc2a8836b235e150c35189e526d904060618167056e00f4239855106d60402351c1ab273e0dac296855108e614248c4856b2c0a57bc6fd8e110306037409f8a888a8711cc2a8836b01860adc01e8167027a04060e087090e0e1b943669281020112a6494833512490ade03e95a1273e059c25486a3006a3cac15b8183031258244f28f50856f030c0b3807d2b4212a4351852d006a3cac9cf928706d62994029806d0aa2198c0de87070e0a1b3404385431e7a3ce422096030ebe0adc7994f2b86d629940d5855f2c16581479d8f2b022f050c0c1811694cb061409b81168d471a8c2af960b1bea377c09c892c8d474e7c6fb928714ca37c42538ddf0a87279435144a98356030c03e95a1273e059c1b585512c1e2794b0284cf0a12157c2549609037a3e7c3828ddf1bee076422084a70a853e7e25483f113ca3e7c4998f3f826e3cfa7cfc3f113ca4a1c7d28f3e8953279494383a31be23ce47cf8137126624fc2f584a91f2d583e351855f2615583606f814eac174e7c296855f034e124c2338128ac1306240c28f3c9f4b3e942538fa0ac0b14b4b025607809a0f14303802f1f5209fa12ad38504a958162b585170925580e350842f2c034a74affc0d708a557f625084f8abf700d403455f98162114aabfc0172afd57de19a8ad6abdf069c09655d9abb2206c6f455df809e00c41db95eea35f036c8d7557f805a0f12a9ac02f005a54d28d7c1850262058c01e8a89a35e06fa52dc6030b210a9e5448939036a296a0f4c1e9054e088263dd5df044e03b405e81269523089c05e812c94c306640bc49e581d255fa4cdc23b1bcd184e30981b5036624ca309c99b0362295217ec2fd18f6269c0d88a6085fb0bf454881af13c90bf60da81b31281015e02a805705f90be62ff828080230bf417c8055002114f6309853d0d4d57d6070812aabe70abc11355f1834a04b2928c2b50c5d082e0279251041557be027820aabdb19f4af5c5050d2557a62ba94a12332465402794752bcf087410247f389b61fcaaf2c0f5090157362bd95c987ba16fa65fc45b09aa32fc23d48718cae21c429042f985f20bf40c8811cab0314ac93b478d8a86053c37e878ca8f318348cb8efe90130ea431588090b0548361b1947923b30d24ae450c9a20e4374792825504ca432282cd131092115062a080aa9f2f3e5c34445c588da13221acd05923b21712196d1ef0fc21ae42e641df865a077c1ac920c8f6315c43d387b12b9a161291cc60d2b020e0415a94788be748e42f95317884e4c5a983c4d5260d578e3d187750b120bb423f517da2fa11e2af0c19700ee472a8bdd17b0c9a1a7428e517b8c660aac12e802f22f6104aaefc1eb0449568e01b80dd02ba031c0a795a300d141162209044abbb10ec1c583d4abb703740c1814e90eb154c0c488748dc700dc3715273832649caaecc13d026e3cca2d2c5270b49575e3ba8756abab04dc7e046b78ce21adc8f4502d9fbe40b474755d385ca0be2435c609071d045e06381b723be01a2009c86b0026045a8f6c4e723d94d969b2868aaba304cc0988e3aab9f1964328831aab9b535c0fa82450501572e2ff82cf0c714c1e8c293070fb5572615a837ca29b179c8a655c783520da2ae2c2ab2b874e1412e55c18b6a54fa1adc18d06b556f609895bca58f025c96352f98c024be2474c33b11d121460618850a7e714949f9559b8c06566a98dc527263556fe0708826822b015408a5213826a484a80dc22d203556f60c2956eab770b3416380beab7301348af8108ab6f0f4c0338eaeab6b457c9ef55b38f461622ad8cd9f0d4156be02683c2ab5b0a1c14282c704b9431e04790c6ab5701d403d8438a4db123c93655678246559a894c12306354476894911d07e23af2ad4c43d2819569eaa0954aab4b0c2432e54978aee0edc2c84003818a000a469d4970b31206e09e81311c09203e40d84f109ea203a40dc81b09ee234aad1c6fd0d8516ce2d9865cab43072c967559f869a25d283ec6830b7d41e6836907920f956763f4817eab3715e4100859283e307c412e55998c3a0972acbc0b3217d321e0bf817b01c64d7a5f3cbe7190d50a62bc9428874311ac1d05595ab1e2372a59c6852965564e83d8ebf045a42e2ac8c285050e0b2412e4c55888e3152ac7c335183d5636330951caaab0ccc5504ca18baa32829f9c54726414fbe9f78e2f27e637aa8d7d1af01fd307619a8c1ca21b1a04886554d833655340eb54298bf650a2860c07b2aa93c7678c90c11e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e403b834d119238644344891802a009c104807900ee242c46388911c3307f470c51ab802a009c104807900ea391405b80ad04724a5473d4e3f911a241c00a8079004e01dc461820903fa391470cce19065e38fa756c07900ee38747018e770f9e492c4364dcb9b9638fc1358e689ce34a4c73889189d4302dc05a91aa9ce301e4738807b1d5a17c475a8907016e5814311844711c6581c46c83a91d414a4e03a80b7015a005403c80272be6501c1048e492c124a4c13f5609ab0e08e473f55f3816e009c1108e5d002a57cab03c029002a20f41e456059242241c05a807b0052005403b89032c0a4964294883d11c60f2447683af1d41581603b807b1d6214ec47c84690a45580e75a859f1cb957ce11782091c91577e03c8e7100f63ab475a85f11232490c48652f58c024bd238ac71505dd576e306914cabab00bc01682eaaba718042c854618bfe49da917d46121dd3c062ef8f0082af025c302815702aa00c4add922f1135569e30193049a9f180c1df8d4e819f0a14067809a9013176c4045531875e43baa48c95912fa03e4493536d9e8e2132691c0db032604725d4c1e12b812c165cb81fb155929f60fe81f9160922fe20f88bf0b111dc63a4878488eb11d453e84ef09ee13d40a0813f0cbe198c694832917521dc46474ba988ea29f427784f70cc62ea40798b5a9753198c5314a7d828204fc32f866314fa2ea46704a7da6da29f25d4c65f0ee227061948d288ee3072c6914475975211d432f89710cc6273c07c893f08ee03c4a48865f12e219844f481fd0cbe19844f489710b120cec1a087a9134a25543b881cb2b424d0403e841f138153d60278209299f00bc1e344758cc611d4a4fc963282313ac4af44758cc611d419a898888eb13ac23a8477293e2ea4a0889baa93f198433189c709d626c2a08c6672bc6494a926d24d2bb94fd621380d108a54f8e19d89a4a777072c2b551a9a352160a9b6c65f09de03dc07a8a26a6cb154422a52e188623f927fac1912add329e6538ff519214abe3308663246129f632f8663170e273c0798a7ca4f729f407b8a26975349ec5d485e10bc6197ca4f8b68a39718748e552818c3a18e25d4d27b0cc2197c5d484ed09d627a25d4d27b0cc2197c9408ba901ee27a2940d27b09de19844d8527b8cc2197c331927b19c617ac648527b8cbe198c2f085e31931270e4b2893301f2270a93cc683063919de33b94cea4af57cc4098638a35f182c315511b811e0a1a887c2b50f61432633192aea16f12cc9334619855a1862856d3091fb1423e00c9278a0b3180c8ca504b8c060a1a803c6030b253fee4b3833513193fde29983b909213d46ad380308d7b0d4c33685d51ea21af48f74fa5874e177c8034f9f8a52146a7a8c2152ba53d3e7a793e31ca13d3e7a78231045a41827a7d04b046e423a79ecab11672091c5d64e1780a6032414580aa8f07198c70b46ab8ce21e0c3554f3388b619c48f4853b09a21e0a795c53520b13c1633393689e0350e427594609d5f4e7c29685030e0b013424842799d5e09e43824ef78c021662779c0e301ce1472777c535092d3ade03c82ab23953abe0b187049cfb058c0ae8eee86b30d644f94e0d85560972684c53309312a261d4858292f303542b5494f8a121a4a4a3c947215a167485b49478b42167c88d492d925a05840ae8f04925b3bdc0b18ffa9037206c76d470d8e1a3b3a40dcf6102be3d3a386cf4502be3d52382cf0102ba3bca13cc1611fed09d613c82748d6707e40fd8ba88d474d9431744a989522c8c0fc8ac0895307f40fd8a9e84f317542f085e719fd09d613a8d090ba2340213ac5cb0bba344a12ac5e31a1106f69dd80be820308c478b4039807201a201fc36b0a5a154433180c302ce04042468255007e181c3508275058a09e41b984a924ae1b4411b82390e1606f40c28e1484f314b40d586632c060e0213ac1ab0b1e09d41c08279040d09d62c78607009a0dcc13a858f085e49ea13ac42f00fa17fc13a96068c0f4fd40a181371fb913ee96c8106895312a40a181371fa912a62548e04858b0b140a195d4895304e474042c59c9a04e46ff42b9844e088c18681ea822300ac083403f807e12a40d581010a5a12342b584870222148210cc035010d00fe296810100fa198cb0186a1085e013401f85ff0c06114c1e280b3005e086412e827e843300bc81f403f8a5a040433186a1282210bc42f8103009a00fc2c792792bbd00fe29681ab020212342b5807d02f6198c0d196030d4247ac1c1885f090e0ae410c836b0aa2059c06181c10e1a1acc38386cd0e121e1c12a804d06925044217807d06d615443318473041a181c059828906ba0ab415884530c5217ec1e285bd005e0c94343803f1e3a1a8c27d403f810e0b144a6894f007e172c83046a380fa1a8c86484a107de3852303c42f25c20da4303830905fe162c32e46a387da0fe48878e7e857306ac2968101091a0ae42b5450181be047210cc1ab0a5a0404246856b04320ae62a392868433086415c80c306d615440b381c10e121c1c3668787035614b4080848d0ad60e8c3318473125a257c350960323d6140427c866b0d4626dc2ff94f48d474dac1a0803f010d14061a485390fda26ea10cc0c306d615440b381c10e121b14afd84a90f0e1d4438282550202123403684730a0238447578eb700aa) (ReplayFast.packedGroup 6 0x21c0ad85eb24c52126330865f0cc634ec69f8847878221162238512908701249574841801e0f5241cc83920d642741168e90907320e411a822f1c8520e6821823b1cad20de2b387e8906724e453b80f71441040608088331b9a08cc6e44833846a08f478941019e3e04046ee482fa8364342414d59f12ed1c0e38193d51c75208689194531451206ea5682068fbf1f7c80582351c511f7e11d822f1c550f5e28f80be84733e1c11c8df904623dfa11cc3d70466379a03fcf4f047201fc3ef8f4f047201fc72047ff869e55623f5cc3117b60d2c63942399e9e08e411d822f1ca91f7e1198e3c8f9f0cfc1998a388ed3316c1998c088ecf22bc1e047658032533a056c46128bd00763118740802b007400a80ad0ec91ad630087de815b02b43f580ad002a20bc35a88691e8e0d1442446b5907a21cc4038863035e0dac35a8ef10d6a02dc05a807500ee03d47a0832f06ca3bd200ac3430ece02b403a8077002a05dc3e74015815a009400a87688f9f0cec1a088371e8e20a23b3c01d0ece17943e7834310711f7e29983b92b551f3e05687ea8ed31fac0834767815a0d0c3f58842815b007405687670bd6235a3b3c5e700391d962f388888e8f01d403c9290815b02b49b6801d0bc221ec19d88c8815b4db405a80ad2aee073a35ac83d004a0054086401d803a4e8a28fc0b500f601dc28f401d803a00a48ab8029003a455403d807724d212bc259852287af08d411e8f7685ab379411c8de88493099c1328f6a847f18148a441d5844216ea08dc6550cb216e208ac1331f11007600e80b7016a02b403a8025002a01e401380772746197c08a823f0cfe08d412493a903aa0a1434a820902361fac08382d527220f5c41e88151eea1c347aa832f0ffe3dec09b83071e610f5e03b8ff31ff23d1409e87fe85ab02b405b82dd004e06f41114249847e045405680b705aa08ec11e805300f601d4035801500f2009c03b82050492415482e900120b63c2c826822306160c1421d838b07e203042cd8fbb20ae0f5c0c582950d6915167ff8f4288ab3bec7f881611ea508fe11f81150641092605b80ad002a009c16a820500fd08fe1248694822b501c41993bf047d01fe11a823d0476410200ec01d00fe4e8c05a8025002a501c33f869323b60452125c5a11d6904569c887eb020e092c420887f119620840798114849700540128107004e02dc111939900ea01dc6e293dd0e4d03160b08efc80ff007403f80b7015a031412582dd280e4e8a125c07f003a03140dec6350e81031603a8079018a17eca5082832719031603c8455018a246448e88c310b20afc1238e68818b00540139407040a1514427401d80fe031405b80b5003a02b40de93c90b7a19ec1258622822b06bc6f140c580fe02dc0628627022a577a393cef91035151603a80790453372c1148dc704c23732114c26504ce390208ac0b70c4e009c11496030b42045222ac07500f2180c141424b91864db4466424980f601dc329884703231494290407f832201fc05b80b50492244c48a88b7280e0d94465834d016e00540138223041239641178e448493064403f8e710b42172c05b80b5004e241c48588b5280e0d94464834d044639620c8c07f018a39c208ac0b7004e08a405a807900ee394c70d81150c4a0da472c936d065e2294449834f118d045605b8027045201ec72f80790322399c2ce890c818b02dc0138229016a0da40628899121a246c45d85a106a63962062d393016e009c11480790c4e031408a81910b42225c48a8353116d064672985f11ccd045673685f11d3d031605b8027045201ec74b8e0f1cbe251c17a889680ff01fc1a4807b00ee20f408a80c50a464f04329865708d216fc7508695124223e448188ed108a1c9c44640c580fe0454062883d016a02b403d807724b214a422a80b7016a01e41b48365280e3d1c48388ed11c624644618859075e091c737411580f601dc29285210ca6195c2df8ea10d2a241c2f188d8818b20f40148015078d020e0af81b8810312341e3407f9ce2016403d807500d600a400a807900ee38fc4489393022a020c7d380811bf637047018e131c1e11041c5807f0816105420b83c51c1501fe14a832f0ece1d943b4871f23861b7c436815100fe003412640818cf622449c981150b3601d4012807900ee02046ed8e271cee0cbc14a80c50e961c6437e935126ba393c0ad8161245a37da062c07b1d720e2c21d80771c4e01d46ed8059016a02b4014801507b60f5c25083e9223a3a9c1e283c7082a253c24684571bee4db401e81d70fbe38e2040c59b00f600a400a807900ee110425380811c4a39cc1978295018a0f6c1c38ea3107a0f1a062c07700f6389403c8e7300ea375c3a587190dfa4d449ae8e4b02b60f846f940818b3601d403b87cf0e961bf406280811b860cbc06f886c818b1f3c3a787470dda129c220819100f201dc70e80df1ede3ab41a985448103166c3e787510882064402c80b700d601dc14a8081239e031470f93bd23e216f208ac59b00f601d4035807900ee374474b8e231cda020c70480811d35020e33d80830abe1a4a041c07b016a02b403b92590a521142040c18b01be0e2c21d84a710de1f3c207874b0e9e1bf43b086ed10da053c205811d0492092c040808302292246a0391ab1122386445a85e31151386600a80270412)) (q (ReplayFast.packedGroup 6 0x2605e825c800336fc0008ec7017a3b5405c830b0f71000605e80ef05e236fc0008009026e019c7728ecb0172065c0ce81e127064d5477095c10b363b6c93984a708821bc43a983d881df02f411081e1017236fa000cee31b7e060405e823b047a3b3476a8ed30f720c2c18282f11d8e3b5c0008ecb032e4df4764935504de470476886e9065e1bf40a940b991923b3205ac52d092d00260048ee280ab166c1f1400980aa3b2c0cc936300123b5202ac1431daa3b7c004c609017a08d476780091d8e0c2c1108227119607b425c9412801304dc765811326c60154031819b1dae0a740ce8ee10d4a11140cb8ec900de060405e80ab0dbe1cf439f80090c36166c113938b05e20d6c7684009816218a438040019b7e031c76b8181017a02e405a8d3300123b94077823b1d9a3b540f087b9270e2334186830105e216b476d865d00023b840d1935527123b6423888b481df03bc6df40099b7e0024077c23d1da500266df80c70db23b240d18ee1088a235c76b8181017a02e405a80531a6608ec7668ed503c21ee4000938705e20c341808edb0b5e197407788b51db248ac9c480090d81233605e85b5270500060638181016202f41f884a70882000414e828f052a3b947698ed10c6a09bc16c46d991ae36fc46c8edb0886233436c48d99b7e2364466c1e11199236606f88d71b7e1b6421f8edd119a0e640c080bd017200546df8d330f720bc49c48ed9009e452c86095410b5e552c8aa46d981be01bc0c080bd0db1235e6df829705223b44769921d119b08ec76648cb844200ac095440d87121032464c23b1dc5231e075954e9187056c0ac48bb80e20a548e748b7a376455245ad1cd26a522be0d3812885570aac209802f04b922a62109480914b09dc91a48999ede48a49ae4897811e05fa449cce1112352f4446d49909ee13c44e2487f89de13d466f487d86320cdc19e8b2a84f309e47a444b7896e12bc32e487b905254e44d3482990522602439d02b1c5e04ec7d7486f97922f9a436c13b0282050c7964869866a2b22431c86304ce098477548639dce09947dd485990422742427c1250d0a131a422c845109e280407b89f4909f03cc07a8aa8908b252449180f912851c462958f9286330cec1a0833515890b263fe89830676256a08fc6612465001643e887f0009022e02783c8800b047c388826f0bfe0c64045811f0e22198478180050d3a193416882c9108a18d46a0884f0c9619243e092090b722162427c197033a1472422c2cf10c60014388884f04be03044229210909f197c331832926be21a40a081331b3e21ec6ab4845823e0b3c422865f065234e2422c415023e1c44137886d0cbe0b3c2098845082e0ca46cc48458cbe0ca46ce4843808a043a002c2c9059e001406380c11ac647d469b47d3809a043a388c2cf00b9047e167827700bb197c9d6400585920b3c31a808b108600146b18d691ae247d41378d3710da359408f8d6d0cbe198c422805c823f18d46b88d371ad2022c32f8663059e315402ec4131ad6105c2f88c88800b210c04586350c96192416482cf0bfe18a4388859b0b7616e402e888d0cc2047c8aa802f003608246bc825d0009047e0c0825f09361f4c8fa81e123364b4417881250066012c42780690d821b0c37386cd10e6047c4378d5890e735044288d50909f050c427486fa4561b0436186e70d9a047c6a188511a691f4e24d81811b0235e400281e905e204946aa8137023e46c491540059b06198433182851aea0a5c4398d7d071217c46578c95075e0012388c08b0c6a198432f82c90e224e1c1118d811b0600bc8ab8d7b0b3a224a388c843011618d416482cf112247d4137886d22ae21646d6886f1b7a36246c68db305e20e1c22187d30b461c4242cc6610cbe2164449ccbb0bc232b2448cd81046a35ca421c6610cc6210c1e0488d8cc20b442ff91c5248e01d47ae4843859e17fc218831904de210c6c0487f859e197c194823b1b4121ee0cc91da90d3197c1948d4690c721f433080070cbe0b3c1948da1047635da42cc8590b3e16846da48599b1616746c3484986762d82421c65f04764eb20eac3f11a55022e04582cf0cbe0ca40ea43198cc2198c142886d28b107566cd8da107e234a2045c87f0c96192432f82c9059e18d404583231b324abc8a5801903a9022e446887f011609dc4218d79047634aa045c2cf10f60b2444680150f820bc443f8849250e499c8aa8d3b1b520c64045886c909322341fc818105e221fc167849b024a213c4318849023d0c6644683f9059200543e0887f05a20b3c95281a1109e218c424886923823582045c26f111a0fe4164863510fe198432f8663059e097c0458daf108e36e2045c0350182014c00a87c103021984331843f0632022c20a83c110b10c66327865f053a368c6d2928709720ca418c488d90fe0b242ff8dad255e210c00c804f04ba0a1243fc65f059e0ca443e83f71b4121f6167887b8cbe2702439c427281d21be32f83231b4121b6017801b10f921a60c08391255e4554027804d093655bc11d8d4490c7198432f86631aba211c6ac484f8cbe218c1948d569093097c37486cd1092213a431c65f0cc604dc1948d671b3e15a4289484f8cc2198c6d683c1108610543da8d4090930b3c12f83f9109e212413b884310b308ec6bc484f8dd21b3432f80c1006a) (q (ReplayFast.packedGroup 6 0x199433a865d175a15d45b28ba50bb60eac6ce8cb6895b239c3e581a7095a1e0409688e5176e1f2c0d38dc117062e449a6896d02522eb426b802d07ca56dc5b247818a621f2c2b08d57244e03840bc44ad972223945db87cb034e37045c1845b0226197c29c83fd176a2e946e584cf1a7612b433f8b650f0219742ed83ab0f4650626e5c7cb034e04b447293a1176d3706284812901c203b43d24db5a6761e4a472c8e51771351e9b3868a91cb0ff45da94870f9614e44408885283a0d2459d834d16a223940e58381066e2acc2a495ba8f97372c5d283fd176a2ee46e08db5099e1f2c5db891f0fc21ae431782b50eb6376c5a8896d29622acc6f98b730a5e18148a086631a8e072c6e84df3899e2d946d7c3a91a93019c2014d4794461f2c5db896d1b962e941fe8bb5177237046da84cf123e1f8435c862b0c121f6c6ed8b51110222143318b830216515c07a8b731a8e35246d783249b9737cc6e58a229be737cc6fbc6032b1937ce1fe8bb50f962edc6da84cf29622aca6e0c3fd176a1f2c6e04ddb87fa2ed43e58bb71b6a133ca5c4dd1812e321c14347cb9b6a2d942838b910a122e0c267896d1ba20ff45da85e900ce1f243ba92e516e61f2c3ac840308020e8c1d583d3174a51c45d64dd187fa2ed46da8b650bd2141c5c885091706133c4b68bb91ba218bc3ab877525ca2dcc29782bf1566375e30292769ba318ac3048611175a019c201840107560f349218ba49b6b36d45a88dbf11cd373648e83c49b9719841a28ab31b8b180c6e1c5250d413706a438bb69b7f14c49dd4db587fa0dac6da9489176e36e634c910b0d2536d61fe8bb5177236d45db86670d161f8435c862f07fa0b045da4db5a4d22ee41fe8bb5175a19bc3088db5176e32349d092d29b6b0ff41968bb49b5f0d7c1ae84489b53288c1a286a10c0a2aca6d2c1cb240131b6271950887fb0ff44b6455d98da4c921fecb3b06662d441fe855c9a2f24445c8455d8a4a288c68b8bb70cbe4ce4a1743fd9a2e2edc2238b7316ca157429881cb0ad6133c283850900ce2e445c183a725ca1de43ad876f07fa100c20f83d30bc601f45d68ba5190e528268bcd170a62239a68bc8e7177215740e5856b099e345c5b29577174a111c5b98fa5056e2e0a68bcb650bf617f42ff8ba516e62acc1d485df1a2e1f6c3d193c29b3b4ccc2c14d179772199c2ef8d9d0d1115762238b731a2e2e0c5b283a70aba2edc2a38bb9260e2e426d1d5771445345e3318d17264d367627b896c8abb345c2ae92769a37175c10a90b29a3313ac7d24d178bfe344e9038ab292f325e42294d0f9a1e344c30b8d169a1f18343088d0e9a2b345468d860b1a31336634084c88b5315cc30b85a8993b07e40fd8ba6991f18348cb90ee991b4ed431549d393a6137ca8a49d393a6138c2778c8c93a726ac26a89ac938b32744e98c8f138a138466c4d9b8a66124269ac5690fd10206026808090c734d44318ee898db31b42b54d998aea517a6c5c0d303ad361e26480e12541360e5528335158d35f62e894d09af70134246915f021935d62fd85929ae7405c7e381371cad35c628486989adb15bc1dd405b88c24bec248804d078a00b41cb8391098613240d3812700b6215a56cc33b12851c4e19a8ad884831c4c1204d6b8e5e0bba6b2c0f715f1358629a817e9abb081c10485ff2449355e25a89e49a8754845dd4c51977a0cd46284d41981a0cd45b34af386822bca0c2c185037118ce31986a09a7f04f4ad14d3b896a57ba69cc1590346146a69bc04d27360f1a69ac07d10c63ee41358fd09a6700ac017949b25ea0f1a670cb6117032d644e4c3af16b520ce41989c901ea03e44b549c9939203cc5c047878c1a535a053c4f90f0a1e1c3a4870907aa02a405381b899bf11042a9849d07aa1dc427c4caf8e961b0c1ea80a700d131ce1a5835318c1316e1fa887523be07b2371c0dd0dc5315621e840a97cf05ec022817897b7012c023817c979b039c9dc4bc98bfe1e0a066c0cd1657011404d4ac5a3760f9253dc5e119690bf617e81d3205529de5e28bcc8ee71dcc53b8e2d045a405253bc237045638aa3b9d00d1c5208c480545598ce25134a7e87730fee04c42ac4a01a5de16524e0c7a30e524c3c2c243bb875e160a05dc3bb017515ee2bd83dd0b71269e31e847a928f019c74849218c0a0a1a48ec02d0036041a48dc91b01ea03dc512491b94f603cc5c248c991923c7c78882611e35246654d80f31775245619a898692270b3c1be490d9d7a3b043528e98921717fc302845290e7035c22b46078c0e21ca483c4611fed240e301859691f30e8c20292c68fcb0d4c172811909c61f92476c6490d41238e19b8b3491b3177c2c448d78352153a466c6590ca20c5a465c2b126dd22d608593ee90f7032c45a4829905221ec1a783531305232646490c304ce4182464c26b04ca414a30dc427262216de00d8412800336fc2db80d70c363b4c0008ee28e7b114c39e91528db310842294001802a36fc00082350db122d614891ce8e7f04a409384b10976552239ec4530a5e115a380c3f126911b7e0c493768db3482476745b78b6e3b4a30dcdbf0b6f08f477145b38b5e16dc32e412182424564aee43d98b5a16ca186c2e728c6519a0f6c0c7028601a20a9c2972ad103be24d9154800336fc7718001046a3b3a05cc421281d) (ReplayFast.packedGroup 6 0x196432a865b0b7e52fc08d4ae7866e2b9a179c601077214cc1794ecda4ae0854732460f8c1e18aa765c53509312c162bc81e10b2529f64e5827e8a8b29f4582445588aa1512764c0772039330e6708b7f074e2dc222ac45502c605747764cb18cc600846db46cf866a2b2a12ac2550bc21b3c2f58cb084ab3b2412a8cc29d9317743674ec7878e0f0c300942c9d7b0cd45ae4121894e048275cc52d09313abe89884968e7752cc7a8435b831a0d6c197873b0dfa0542238c65d08df11c42374d478a6205e2237c46f0061269e81e90390b46407a2fac775134d098634587db0f6e351c13085f49d5b011c1044e37a82e0cec71b4ea386720cd45134ea1891a042a127c1dd0526093a08ac1151d0d1efe03c87be9d3f127c2804e9ba26644e49d24e9986860d048f34e97923624f407c896e94070d0c50142498492000273bd5412b4939ce0d2819906fe46d268ac52b02fd32ae24d9483195613744dc4d0f9a1e3452651d48313b6328c2798cf09ce3195432c85ba89a7134c8b195d707f52a262e4856f151139be45b85c29cdb3fdc32b92f89cd339b473494bb16f939b64af896709ca258a734c4f309d22d6a48bc5db122d397e27994649cab1ffc6084ded97360a1a53fcded02763cda42cc1391bbd2086410885914fe03cc5c44e53805a006c0874c598bc217ac62c4e4fa2ae509a725c709238e1402713ce4b1c4e256a725c0f301ea2cc25c3c4612649273e4e7927b01ea03cc5c349cf939e24fc07c8970923324644f84e45a4ea53c2720c6110c5538fe7b28de3047a3d6271ecf652ba23ed271cc27f271601fa71bc34314a1389e7138a3d01ee24a2713c0f901e6262214cc299052a420a712c323105d388e640833b174d387e25a92c92641387632a864f0cb6570a70dcf07066a0d0c5244e198cb2195432d9385139638342dd4d399a72148270bc35323d1384e2f28f968107060c04148cb81aa232a2d4c66f0b5134fe0c18d3e98b700ec62d4e0f8ce25132056c6630159380e0388e168e37195c38d4003831a000a6fdc23126e937ce21d940c910b192c4424ddb84e252322bdc6810af521f612f887c9b4b035c94f4d138a66539a66ec0c12bf50be616782f897731a04ae64bb7893a41125dac5ff2ad92eb629392ec819b05c40664ba588c23aba5cdc0d125c12e4606d921296e70ba4aa84b658bfe564238dc46f0e352cee09a8e36964b274c66e4ac585ce519a559c3910736125a511c04b2305020e061808292db041c085804d263514060c585008433099410c490183424d62443c139110d23960ca86a5209d2216328865915892206082810309551fde15682268eb30ebc27390ac82af055c90046ab8a0a016c8c946758a761fba256c5ff21910ff61a5867482af0ff45cd815717221d645b28b73176a2ee42568bb707fa2e6c0ab8b910a7619c439a44ad87fa2dcc227896d095a501c59244ad8a52055c5c88bb90ce20ff45cd853b095a2dcc5da82f102321aac22c851d268e2d942f48fec8d57055c5c8811907fa2e6c5dc853b16761aaa388c3490cf1055e0ab8da516c9055e5b988e5176e52245598d1311ca2edc3fb8ddb14462dcc6f98bb9123e1f6c23487112a52104429b851d0f4622044428605012e56ec0ab889b050e24044e581f50406544c5d2856d0b090d1e1a386dc956723945db8b73176a2eb46ed8a231be614dc5dc861f0c22453455986051b7a1a82472cddb144637cc32f853711c937ce1fe8b73089d376e0ad88e69ba3088c9c385790b25372e08c86b69707078c7064b739a262d945b98bc9170536a62ff82cf1aba55b25b9c3fd173636945b98bb712da019c6d487990dea372c51181b101ea05226e5cd131b8317fcac04da987fa344c2ff8b9b0ab606c4ac08a229b47178c1d594c696e736945b98ba50bbe243c9244b739b4a2dcc3ed8bb90bd6247a5b9cda51b4636a45b94da38eea1db41d3841f090205a46d14da98cc255dc2948da89b4b0ff45cd84f312d9355e3088c8c9a2f19ec92193c9285a2d4615787b891cb454c68948258cd6139c8b347f78a722ee433384ac8f2f02c42a7475989ba25b2256c4ad12da1e5c5da875924011f2e294946a8eb30ff45cd84dd0eb22ee23cec5fd0f051e5e25683fd0c52126c2a787818162115a35bc35305ca1ada256c4ad12d91d6668995cb0c124f92256c4ad07fa2e6c5dc92011a2617fcae586090d4e1e0c3fb8b830f3613a42aa44ad972212b45d28759176e2ed41fe92c317351d665da8bb90eb22eb48c886110fea1ae49e58b648eb319f43ac84b30d251d662ba93c91e460abc31144ad976a17745c88bb5095a2e0c5b283fd1736118439a8bb70a0a25b427980670aaa1e643ac840307460ea46cd8b728ac308740f944ad87fa1e5c5cd43fd96ca0ff43c08b25120a23945db896d07fa1f2c18f9189276e158428484ad11691e064728bb71a2e126c25683fd144623945db87cb0a7225b43bf8119170614248bb43fd9b4a1f2c29c83fd176a2ee45b285e90f022c944128b511aae0ad415f879d156606a41b480b30552226c2294d5796ca0ff45da87cb0a722ee42f48781164a18bc3e3913723022cee1a98b3a904b209416093130fe91e064728bb70f96157c8c492008ceb0b9433c44ad8f96069c09480eb01da23945db87cb034e37045c18b910cbe0ff45da84ad0c76)))) (q (q (ReplayFast.packedGroup 6 0x195c32d8465116e51d42dc821d0c623c1c864901ca09b2124606904d209f3c1c00c8da901a21142826cd3d209a3b2c80e504d9a7a1a1c28884611dde407269ecc0d0f3a34f27adc57d1eb534f64248c0d14f6423c826904f0a720054ab987e91eba4c2c2678d3d0fd9413e78392352b424072783c2cf2b965664783504d91522eb280ec5e1140d3d6e10e8eeb228e07ca7a0d2eb1e8207440cc821d24f13d0616795cb2b32327a791c66308c61972789c70500613c2e3318f51179d3c1e2ff8c9e9df347fc0ab4ead8a9e068c2904c5981e606bc7ad484990923162722cef9066a391264fc2811d5a0a0a648c5eb0bc2327c26a8c9094f717ac53d4cd9800a46d22d7c6570b5e1332486c90d047641e2424c5e10bd621225c3cba5170d16b62da85ad19b20c4c9d547058e0a124a653c6870bd617846534ef992be177c4b44ebd89de504272ac69f0c7139164c285df131d385e5d28503170f0f145c34db59446125a652c4f7194931ce2028bac983f06a405f48258a762092606c68704a9302e5d58c07866a311a600c335174d2ffe10e907c97970cfc1a18b4c96e72dcc9ec49b586be02fa4d6cbcb06762c6246ec46b1fb1229e33381c106923b948f547f381260f122aec0f11ddd152e19290fe898b0beca99433188c214b419844a58a062e1a198d39f0a06157217dc2fb203a0ce478382fb91ba0bec5e48f1e85f70becaca88dd11be0bec820920f094a14ac8c287d9226e0d4c453853905ca1f6c39b84c52642052c19b833506622a9412285ff059e226ca8d8450898b3d0470b8ebc894b237446f82fb2082483c3368c07180230142528c1f06921fb43f98539180614ac990815525b64cf42f0875917fe226c78944a5980a30040d591ed0a7214ec601852b264211a4262952885f7237c46e854b2082483c25282fb099e1f561928bd2894b19b40e5834906a64bac6038c0d18150bee8c287d90e6219b43f685391b7e140c63982e505f636d472289b5135a257c2b884a50fa939163f28ebc9b6b26c43f28c9e98e7261460186790fff0b8c596454b91be23749b69041241e1ffc0e58c73099e2c946df854b089a3f447ba95cb066e545a639c8a70a7236fc223850f230a1f6c3b6833519c22d6420c840525791ffe0e58c070ffe0d2460fd2eb1e251ffe6008c1f0bc21ffa60fc1cb0a6246143ed876d0eea111c5ff83af083e53dc2404c0f8a564c82262c513103e132c26283dd262930369718ac691bb54cc46d904111be237419a8b6b16c22d9c1a98e45181a133c0e094f316bd30361a98c1e91bb410446e8c07165a30343368c0f08c6303477783a303fa4daa607c0f103fa3f6a46ed53311be303c785833516d62d845b38b191c8a0d4c46e8c1f9aa6055a46ec4cf03822372607cf1f11be301c6008c0d17862cb46088c0f0ce60d0c8f78a390fb631cc26784d5183e300c2a38dbe98e71edc791930917fe0e8c963840518161834a854be98c1a3be25e9c1cb10be36d46df47ff899e307c60881c1838250721a5c34b17960d2c6398be8869739541a587ff17a541169c2825a802755fc0094cad8baa32b2820cb19066a2f0a80ecf0b147125b6779896c9f5706640964e29809209ea162c2c51c52404409d8faaa02b07e40fd8b609c530b14714500d930a0cd44af48c99192360a805c4972ac23b2a800c32523a93bf6a9a83c4981f3bf46074e6f8cae196c73741218326036c090419b8342066cafc84352739299e1a18a669fff3d24a1f4ff98bfe45449754ff18166114a7f6cfed06860d145524fed942a0d044fe4eaf8a1e36da009c0131d5d1efe00987be9d93004c7644471802611c2237c01308dd1cee009873a9447004c5114e77802639da440c0131101232e00988ca9203004c4804db5802636d2500c013140134ce0098d32979b004c5e644ab802612aa7ecc01329d93f4600991749f8b004c8e44fbd802649025e7c013179d3ee600992ee87af004c1eb4f2b80263caa7dac01323953ade0098eb69f5f004cadd4fa7802657827d2c0132b153e5e009953a8893004c2244f93802655027c3c01325e93dfe0098fbc9ef7004c9ac48538026214a7bbc01323893dd600992649ecb004c91f4f5d802645ca05fc013017d00c600980309ea3004c8984f4f94de0d0c5b44f4981f203d44af49a9875e26a27a2c7cf149e0d0c5a14a6996c60d0c5344f41866a2d7a79bc3072be10eee32083ba9e5b0d045634759875e1d6431d863d2766160a791d4571fb132ae2778caa9e3f3c4c78dc337066a2a92789cac706822cb2785c33527f13c1e51c834316593bf660385d918193bee302809705093be635c910f0c593bd619a8156996715442274caba8ae4922573cae7180d3266603833516c1322e64c8c8b1965328e6558ca29de3207c8624eed8766366a775c21d2a0d3ba60708128918f231c0944ee7870e0ec26f4c525275d070629c8dbe80a308542e8805083773ddc6f4822d1ed5028e0e080a303753b9615a86a29dc7172c9f84ee18a4e4c0a76fd4db1f093b76700822b1bfd3b6e1168fc49db308a478e813b10c51f7e3ef90131c7608b480f4ed78c06432276ac5472189248604b892088fb11f41b84ed3814601a2768c48d27bd3b3e11b8e609a03071ca914a07940e51245574a0b94160d0c55a4cbb9d9e34042f18cba9d9f175c2e58cb28237) (ReplayFast.packedGroup 6 0x4840de8732981b02f4442c0b105b121ae0598fe48e6717ac34387330baa32e217ec5750d060054a5283bf076e0bf2427c661002a164434f8db4803b465400e421f8aea0efc785401d8aea1a0ca3a9155043e00720dec155024206f42ba90070406180c2c8959b0d06198400a844f076a3e4c23841bd82aa04842278601285a15d4ae9804f040a3bac96284568243055409081bd0bf60ada3a0c017077e21ac375d4970cc200542c886570ca236d2187c9e1020d06f609088f702aa55dc22381bd0bf6113418786390af6508437582828af737b42cc430f824223dc34381552aee111c0de830f192615ec2fd83950cc200547bb929b229e16c442783e30e823034adc8885065226ca3a0cc930bd61354650457b82aa17ec3308c91110a13bc6848ff8837b05542fd959b233215d42bd83910e825664656815523320e440de4e19889a4a92588cb1106822eca69ecb4906662cca656cb9b0505329eac48b4893c31a14ab349df854e06bc0d989e08af717eca04928d0b250486090838f02a915e6a10828282430484187857b02aa55dc2fd89df195a329c3f48579060e4bac69e86571c32456c2c684949c33055443580e1261515e60aa85fb110a198472286570cb219442bc890d2906342470c4e4582aa17ec00a94972812164c1df8f9310ae520c6848f6325d613ea69ec5fb0b2652b496c88572ae604a2656c9df02aa17ec0908885061e15ec3439577002a224c6538d0902161fa47b192eb195a55cc094801725b2234a656c1251fa1277e0aa85fb02420c3c3439577099e144c28894970d0a329c6568d0913be048c69e84891c3d34f60aa85fb002a16447dc820311ed277e00a89df2812013c7c98e450639277e2fd865913bd34261a4837328d244ea656c5fb0cc2166424486a0994f324447b486b802a16642c983bf1f711e2e32c8cac8af715eca418ca702421a1c0aa95770bf61e2c19481551ce221aa4d9ce8d1f1a04f481548858baa17ac4d9478b824205542fd8ca70af619846848d3d27b617eca4195771dee16442bc888524da39dc10295cb25d6550c3c54e7784063c7a738c3b9263a3fda684c12102aa17ec3308d3d27b63422722c5fb160a54fcae582049c330c7415c953f059618e2684c5fb1dee164432c865113bf15e418e953f270e18e22bdcca702420554abb857b0d0e05544838893065221ae0858f8d0baa20ca2bdc687194e055448388930d0a04842fd8661002a0c3c69e857b024a048c684886b076a0ef42c68fa490d717ec2c886570aee00548ab8f5d098618e429c886a8af71a142fd8661002a2434a0483b5077a3e4c4ef857a9a7b00541ae835f0c61342600a8599076a3e1a656d4ad0b25329e34381550a2617ec9594c91a3720054465d5cb1196244a606d26d1e8929ee9c3837c93bf2c1418e490d8aee393a2bdcf930e750e3eabb85eb1e890c3e2f59484824305542fd80150d064664a508575009e15ec090949705fb51d410e8f0a824315ec34381550bf655dc8cc94a1121a520c288830f009e15d434182f10ece0f0c1ca915f072204249e48741269a1824180831305fa43d487d8e8d1f1a3f741c783f1024124362bd81552332528402785750d06198400a83b528ea3e4c10e84708af71a1c2bd8154861f4664a50804f0aea1a0c2fd8015061e525c3f6cf931e450c3e3f691992942013c34185fb07860e541c893c9269a0c3c180891329591fb68cc85ad885a4eba2bdd1992942013c2ba85fb0cc200543f6857b292e11845e7457b8cc20f0c1ca8513177216b42bd47ed802a4664a50804f076a19842ba8fa48c63112c05f461b86660cec59b45b993be139c4e3415582aa0ace2f085eb195905562dc861b181a21243188447056607140aa4631981a21242dc86630a5a113468482b306be407494e91ea856711346848015017e3d74103835d05660e022dcc61b181a212434385b90bfa112c69e8631194e144c3f6810b040e14dc3508d2f047635fa3f6c35f25d6070c08546318b721e7460645b9aae616e20aad39b021614acaae8155298516e660688490c36005453d85b9121a042c9cd8ca7082611a4295851b0a7211447ae86310fd924362dc8c0d1092186c00a866308c2243444081051eba1fa41c0838305fe4d3c73b490d981a2124827901c8b733034424904f0c361a1c28894830b724e6c1e08f1f0c3b455493645b9981a21243418a7b0c36005480e8881020a18742dc8eeb246e3caa30ec6090c3a44ec7ae80bf0c630d24a3e461b981a212430d85fd089634f42238631194e1a1c289890d033a069c7b18e44921b2124606861b0bfa112c69e835f1922081c2238631194e29ec3438513121a18d41c08529032e41da69ec0151eba4a0405f4c91981a186c2238631194e212453d844b0bfa005416795cb0c12187489d80bf06924bac0e18d3d1e81186e3188849181a38642268a7b1922342430d42b3889a342400a81c5017e3d747da835d043e0acc7388f5b04b5186e80e95a10c364af2684c0152b96187405f835f1e0d324634380150a1e3244826901d0a62072c6df81790a72068c68487eca09b0054ae586090c3a44ec05f83491e0f07149754e199092303482788f69a7b193c1738e19193d34261a48fd091ef17ac78f4631981a1a1c69e86311a12111c47b46319a7a303442486630d064134296939f092e)) (q (ReplayFast.packedGroup 6 0x29d40ad82fb0cda1a243f086b916520c64432886704be2d5c3078d532a0a0d541ab835305860d1a594c33507fa29d417d866d0d121f8435c949d17f926761fe8a7491c30bec4ce83fd11d2430c33686890fb61e8c47048e985f623a258dc33b067e31aa474c687064e23a24cecfc9297226741fe8e22933b267417d866d0d121f6c3db8c6d0631267617d866d0d120ff47e487db0f460cec6489069163523a64a38c9091c326744d1841d12b90ff647483fd05f6238250ec5031d1923866f488e08f8743c43e149b383a6284c5a5895d168606c49e948e18cda1a243f1879b11c20cec19f8925067e4bc450e461383a61a1c28889b30c2640aa470cb2911c1338608281031f7132eeaba822691d355dc1fe42d18bfe02cc1688e1d05011f3e1a1820e87fb0ff465d90cf067632ea1feccbb05f60ff43e7866d0d121f6c3d1833b067e1f0ca1c8a148f9f0bec33686890fb61e743e743fd86320bec65d83fd067619b467043fd87fa0bec33686890fb61e8c87783a319761edc23084a506763bbc18c80f118da0ccc4748d3d12c241a44af4d3d8fc61bdc0da8e5f165923a65af906916dd0ff665d88e919760bec33686890fb21cc47ff833b1a7a0ff4670c6890fb61e8c87787b718da434467043fda18a0ff4a2a8aa0856f17fc15b4fff895a0c6265dcfc905f619b434487db0f4632ec77f81fd11c13f2617d861b0cda1a243ed87a31f921edc2b88eff21de07d41d18a590cda15c486b950f16893f26a1d8eff1d2f07f40fd8aa29c6f4944490491b9d2e246c4e647cf8f461f3c8348e36936f1a042308503136d3e1e1f58e909977439c5a64c759e923ffc50a4009825604b4015800898db53942b8922f169307d41d18a5894c304b49a395f514c126ce636812d2bea06644d94a8196920d0c52a46138c262a0249bc93724423f2463a490d8aea24322d7c6510b5d1d66273875885670acc65d421981820862371c0270dc539de2bb8f869ba300b4aae45778aee39da689c4651a2505ce0b9848b02151e36143920305091aae33e86aa831f063c3c64b91806e2e42699c2a11ba11b8e00c8d328bab050437141df852a077a196c5d5065943462b890ef1dfe41a478083a303ea29645b650c58666256a543d5f90259296677d950d258d24de52c8937036a2a1a790c33f1e422872635ca13144a31ac5144b1b96ea2d1458d8c6b16f1260e4c190c3867e0ccc494498392560ce44c149d989ee137c4ec50c1a23244941f58ec4a15b445c89083eb1d8541de8838e9d07d6441282ed1ef17d21f824dec3ab075226f282cc65d239a121cad7505789d613dc4e8505587560ea4609505383ea5392827c1331fd53f669cb84691fb13fee27884f71ff5308e5c283351845413619b834116792cc60e585312a4e5682367c6cf15520cdc59846cf86821b3a80ec353166529d653a93ed16a529d61998a748c37186c5f9833516993a6e3068e0e98d7183474d42df84ee0b7a233c12b2bea119c3d249f598d640744fa4e718c0239c280ec3371421401e1a1943093ef0d1455844d589ce13545c546eb86861bac4fb4a35868628d27fcc687267d3fce0d8855a9fbb18346814e7d9fae04ec7434bcb979650f452c4bf5972e2b4e2738b7e948b4fac5a7470d866a0cec5fa45798bfe15e417c411b8c9e046a062c70d1cfa03147f94a0986820cdc59b487f90fe282419c8ad290ff0d1419b8a448b7321fc2dc4fd1868a2b6a7dad1e3266d2aee55d8337066a2a7a55dcabb06822c527d2cf0b166e0cdc557487d816602c40e383691fa10c6618c887d2aaa2a8a472c44511c931ae1a2833915411cce1d78c6a8dd70d04a2745478a8e0cc21c7c3b90dd50bee17d838f0e653e3619a8c0891ef15e4140484982aa06f23a0c603056d0bee4248f8d0a6a23dc2f5801d0d0e005417d8bd10c06566c3a094972aba00c27c6c5eb11b532e665c84509b0f18149594c9782422e1a5e8c57519252e1e55a833716792bae0689420936f4e7c5c383dd1b0d21261c785eb192e21241c788f7291617ac00e85e70aea401c0fa8bd10cda2bac4db4c978bce325a7adc34f263d2ce602495a095cf48d4ad04a0b94162ce41a28a24871f2b9c1c7884895cf2b9c47b4f41a50e16f2648c68705f52b9e648801d242d2126573868704aa0074343832519222122785c33506822b42573c5eb0bc22b9a783c0e1115d3bae1db8f96843b15d400a94970b2251d410e821e9cef0ed4ae94e45aa5e04226f6c047009605fa6dac57527920e44a3a4cb981a20a0a427c4610cc200542ba8ac521c2213a656c2af063932861a18a929403040c0828a0093c311b44f0484f909e087e1db821e909f15d4a52859120b2213a649c3b92ba52ce61a08a0a8dd714d430082f31dee040c3754aeb81ee13bc34641bd95620cdc59c415586820cd45694121868257da00ec1210e6605540908aeb037a14b46498ca10c06007417e4ca182aa15d43418015292e1d043f64c9382aa198400a84610a062e9439993250aea0edc7d24aeb82421ccc2f585e702420554649860316ce17ac2f3812115d52bee1a08afa92a70d044a94aeb992e26dc6628aeb09de03dc33381f90d19324e09085eb0bce2d9c0aa8575024217ac2f38c97136e331427780f70cce324a346c68d0fb61dd439492c105dd324e34687db0eea16441d18480837b) (q (ReplayFast.packedGroup 6 0x3d147f64ee585f63b927c3c15705f619b434587e10d723e1ca4e8a289f0f0bec1a2833915423b963018ee4946b28d45934f7d868628b27bbc345153d304e19a8c129ed3256c19c892494570d0c19a8a2a871b11041c64f618dd63d6ea278a9e9e8b1a3c3f1879b0fc21d6c3ed876d11c21554201841f03120184033834304213b967728f449eb3180c17d8b27100a3d4615a8f449e9b180c2cc83a305f61a2c3ed876d02ce23827a2c2811e7f07a403f4edf864a4f3a74cce990bf61e0a735ce6b13fd3a6674c844e9d9f15a48174e7d9cfa3fb274cc66113ea180c99349f59d3227d2765c92309de3a5680394509d272e742788b669cfb13dc491ce7d06860d044914e7d92860d144924e6b868a0d0c5534e67819e2cac059825c90d756b4435825c9937415c64d84ef137528365068fd11499283619b8339141907ce0f9865c9a730afc82f41f383e63d42050c4131a71027e050809f002e4bda72fd157091d0bd617a8e9c9cb70a6c9f38e5c84db0afc1364e3d876a3bda716c1e72569388e61d8c2509a230ba627c81307010b7e02382de852f17fc14b4c45989e17746224ccfabe204b40cc92ea96072c0c0428cce99df404c7e181371ca133a651b8380991743dc7c390f293d327a46454ce7824e1f025e6d08f239a15fa547c031179a03842634a5fabb23d6471681331f59278e0988e0a934b09247b4493f93c624fc0da8a8e927f26944f18a5e90c714b49928705246d08a64318133045106ce0d9893e91fb124c97d865329dd1f0647e87c11bf1339674e9031027a3e52671d07719c63a4c1f8910299c70fdc1f48e94935326ac4d489b099a3133c95484d899934f04237851c97df43fc81781391fc12f167178e23204d27ae4f58ce719c9167e2cf859d214129de059862485b70a9416d47eb8fd629dc1a98bc517dd27ae6778ce919d9033e067828093d327a467183a7075633424f4c3a9075633221acc9f113d60d644f44c799cfa43a2540c51d1502148a4f1c1b1035e31e20d9c9e303662692711c3eb205138864ef899e9bc3050c8174d578cde355a6bec60b1fb9354e2a7851c9a7b3a4481781371fc133c6ae1827e998b46ec2644ca384aa328a08ac1151fad2bbe1d483ab15dd328e289889321fd3236687910098db02c41b44c6b9f46413c75f45f1a24e17c48654c5da53a113a50ec353128103160628de0919f4ffc11688ce91fb38f409e8f3e891f49b424788fd143924b625b85be8e4f1c9c6f083eb125a000462e815f1e99318688688dd006131767af83eb1ec12bf66f2822b1bcd2556a8b8afd09da25525f5c02d078d29ee81b8f991d51096612c81f2919714d429b83c08f83574470a4455aae61f02062c455045a031217ace1505ea39923e6c8cb23711e3e3e68a7a89b3136465147778f1e1dda26cd48309b12f0684c813b1f8d2df672e83e71cb516865be859f0b4243e25bed0950b3a427a125c24b1cba16747334b4b85f23834ae54b49a3e64d5c1c04b47968e5004726823120bd2d1e8458ecf20912d0e02683c696532ca41188ede96533df40998fca963745448f048cb9e8e232a56cc42d2555092e2cf824a952b0fac8594267a0863c5413390829503108c2094a4f949e398252ad0eb1fbe0bd484d4a53a33646741be45f18be244aa527d0a707d642ba51bc0b3017a07424d6c037006a00023c7c78f135906fe06381be943b123c9fe49db8c1a323226cca1d09e613644ed4a1d93c6138467849d58772113a4d9c601256526b68c78cc4933b182c54a4983a94e18ba0b3c167083d1be62ad86f902911dde3bb8cc0910b0e0c1bf933d05462212269c3a709a525de7dc8f9310ad256627b84df13a923a625288a92579015e231805707261482251d34f09562f3a14fc9211df60a7cae1438d80b20e34251941491c313c42ad916522691906320847e90f7139c2ad43bb8776578a41ac07900ea0a123a3c57126d22d2477f45738ae6185c33b46798c061e0a309c33517d5136e301955e852f1d1c7bb911b017d076e973950b25be0a5c0ed44d589aa2dec26d8b7c8c1f15c48d443fd87463bda1a5c2ed1dfd0b0e1a98d5280af118caad400980120d2c8fc400980120b0c02b400980120b0c27b89ac86af0e8c0788eca85870d5c161898286af002427b8f4505870024161834b06ae527c19d82c286af19b417d868b0fb244dc19d835712d255dc4b78f5b12e50d5e17d84cf26d20e8c98d434b801213dc46f42c38592002427b866d05f623a4abb868b0cda1f6489b8c5d06964c7c63041ad8682055a004c0091df1015e4bb833b12b10026004805706760ccc58a405780122c5c19a8bc080130024161898280130ff41618b1b058627ec4ce82c311c20bec33686890fc61bdc3ec87310d0e015c00486030cda1a243ed87290d0e0c9c08581ad06862d1c5a180f500ce37aa0d6ca5306ae284a004c32700120d0c5a18067143a2a0408c8145028e381c0ae881f1c4100265098a4f05c6019c50e8a55023219e4703881f00123884735832f146d015e0e9866d0d121f6439887e10d721eb43ad8687064e35f44d982e30686015c41a861314ae293c24d860f00ce4f2c717862f080610040d6887b070e4f5a432c57501591aee19e8ad886af19b407b86bb278a0e8c0fa859886ab025c6438920868f019c74642c3858652e44ce42c387fa) (ReplayFast.packedGroup 6 0x47bc3ed87a30a8a16241d48ae487770ebc1dd434780c20d1c34394df29ba1c4231bc01916910d1e35e87ad0d0e18dc1a380610d0e281c0fd8711864a41aa1a3c687068e18de19291d5219218dcaff4347a3de018438887e10eb639ac4918347099e36bc7f6434780c2248c34383251fda26dc57183468e2347bc3ec87310d0e2abc56082e3140e072c4db8325129a2bfc388837e8f5b01848f787db0f461eb4504834127861fb4a648b6c8fdb53ec4e447ada3de1f6c8c387a30fda1eb456f84eb121d1fb65548ae103fa2bbc2c447ad875e34642c481fd15491af617d80610fda47bc3f087ad00c21a1c19286bd101e1fec0fd906a901f07f483547fb95621fec54f46bda3de1f843d6880f06821af4583480f97462c8c3fdc57302ad1fb6a6f94dd0b8e2c4235ecac10d7a2b422e1c6872a790df6192837c8b170c9465145619b0236241168d30897f21141a2820e87bb07f40ab41f3907a118c5e7406183e6018426d8318865b0ccc5a2430f808a399a12dc25b09c6137c4dd425b994a27720f9c06111d507c632b8ce11ddd018603081f12aee57fa0f8c06103e20cb204fc3bf076e25da030c30f07ba55dc12d8535013e133c030868703e6203ca418cd125f60efc1db810312ed0f763fd832d9cfa027a187c30f013e1a1c7a88892861f027c17d8687061e224c26791eb1b7e0d2429c941d19350c3e765809e861b0cd4140c3411289027e1408661013e180c9a142cd989a055a04fc2812aee027c15a82fb192e3ed4a8282c791c2055a140c09f13ea07c630182cd058e16647f281f105090556a408190813f027ca50828102aa096e30189f882ab0a04030815506fa0e0c1ae835f038e0c3a0aac28100c2027c186832d0d0e1a0c2ba8661109a0f740aa825b097e144423080ad21c23bbc18081052b9225da25fd30b020a3caa1eec3bf076e1a0c2ba87ec865b47548f582ff08c64d32187c84d017d0c36140868700c2027c18694a10b32113c34f85750cc247540e591eb05fe4d3489f94c50a2e4eac2878dbe861b0a043308061013e1a0c186868705f6144c75f907b046e437a186d15f23aa072c8f582ff27be345402492aa8503018404f94a10aea27d43018281050e240c9d48fe500920c341db8f9313961a0c96285c3015a4552186d49b10d5096e1738560841b3184018865b07ba13320aac683041a0af412d9147208a07bc1869279097e39ba04fc09f061e3b5c187957705f6055434741f38a6a475442f91eb05fe0c24182820d260a07cc2ca865714023bba0f9c661077e162c0f9430f8ff60c3c19641bd88c24bec38281bc861f17ec3c1809e837b247418741558fc21ae40aa8c96813f027c0de8801aaee113a0dec1bd0ff7180c14085992b3621aa371ca3704b906f604f82fb0d0e144c08581bd0bf6437c7d1891b057e21120dec10b0d0e027c28982fb0b321b8c86f8fa30ff6096c78c8844813f027c03091d523d60c1403f409f90021654328866110fe042c3018657208a1a7c43892c9013e06f42928ed490ff1664400c0610cc2457c40091d523d60bfc18493df16724aaa400d49b10fe180c400487f9bd20cb65058a0d065a21fa400c86b050106f6343850f1e3a21147c28df5046e3dc2042c8fb2939018604284db00c22aea0aac1bd066a0d040aa91af15a906f60ab91af03791a266a78eea80c3238c04289f70a6a01843438689099e4c6c985805702d60c9440f8607066a263427889848d1327dc042880100c20bec76b866d0d121f8435c8341192e0cd44fecad5293a2b6a4fbc80113ee180c042800913f3431c22949f780c20bec47189f9066a0d04aa28acb09ce27da4fcc801192d27de902866d0d1227dc3f048e186824812030c66d05f6055c400868b0fc21ae40308b7516f2084630693cb16b101863368801010a00244fc8df702ae0dac0ad8ee505f619b434587e30f361f843d6875b0fb61db412f8b9d177a27f42ba89031d262d9c1d185550806238420f853f00ce018410849fd977a15cc5d749f9900219b417d81570d161f8464b89f79f6a1ae4a4e48e39002002404286872bfe4002442c32511092006abb80848dd7238c556408593f23a64042942911d6200474a40859d3227e4a509429044a23ac3438a3113ee021437549f7810a27e474c942911d63d6c400c2cf294208943438ede810b27f44fc80852942288410a866d05f6055c4ff86890fc21eb42d48a28810b0bec47589f913fa3a64a1489ff294208943438a310cda1a243f087ad02ae1a1c40080850ae627da042cb7915722ecc0428215064a3c524ffc15729420bec2758b63042a2dac8f794470b5127f674c8a3513f25284a14822511d6299c1b582fb14da0d041a189fd140a27fc1d38f9494db0b3c03f4a6789d6139c5334a359bd227e2518c2cf1dbd27e64fc8a351d3227e45189255170928c64fc8a310cc237145054a318cda28c41a189f914162e745ba8f4d16cd28c633689f911d60dac17d8a97151a289434584e70fc20d0450587ad14622a4c2b98a9c946328945398a8d05f615d44818a6d07463d124fcc9f914623d641a18f511eed3d6650786eb1ea319846e24a3193f23a645188f7d163928c651889f906862c847b084e71eb128c64fc82fb1462139c7b088050c063d427c3c6870c1a0c9490649f99f0e19b419a834106863b944fc4f958682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e7414242c7817a189a161c1c7001109863868a44838f23ec27781c704c2198c161860517925474163435783fa2702163c4ef038e0b0c43984571136248405991bc858709840e3879d09de0b0c0e592be858709840e3879d0bc20b1a130c4ef038e14dc13082c306ae0ddc44d8921047e4b6c0f18bdb25a10d5e13083570d0e160419289131945162e4bb8a22858713bc0e382610d0e0d5c2c580970a6e05ec16792eb25b6226a130c357058e170c31d8fb5192e09843fd82c3157518ee1ab85c3038e17f427783570a6e1a1c19285132b6117867da9239192d0aa61548db086af13bc0e3868706ae08fc27ac3251b410d5e1ab84ef0d0e072c4424357888e071e02d81f509de247c26788e5038e178427a863b0d161f6c4e083572b6513d68a286670cda13d45ee45e18d0e1f520e3c8e5123e563c48f805b03ea071c2c084cf0bc213ac64845e189de17848a2857119da229c67545e18cce1782472c05b03ea23cc4724977805e43522c5c5810b15247e0e3844f12ee160402d84ef03ea247c34787db138203c4ad0827d21921a1c277805b0b02247c0e58531064a321c13b91d492ef016c0fa88f329ca055a4b6d26f190d071e27786870b02247c16781c72002114248fc20700b5245648f87d9226e199c98f91d92a09243e78b85a31e49240e88385a3214513be27788fb8bbe160464848e1883a21aa277c8e109de1072470c86b09df239c4fa91ef0fc213bc3028be91c3623848f787db0f46239c27785811922462c3ce83431a99238647389f523de1f84277860517d223843ce8a2511c70cd452448e1a3de239c3ed87a30b0232448c58d5b14311fee8f787e10d72527456b4261a3de1f6c3d1834102ae15c477f8b870cce183413044ef8b0213ba27ad14511fe19b427a8980805300b401444ef8ff6238427747fb8ff6238617d88e10686238419c88dd03ea238c472d1450ae2055a471c66d1629238617d88dd03ea238c515866d11c1238e17d8a0f0cda23740fa88e18d161f6c3d1858907523242187c30f0f1911fe1d7847e91bb016c47548bf90fe3da2427cebd2a3121364df89c7074e26c2407c9bd13511fb6555834514351eae24987051b9a1242375d5450dd51cbe2958cc880af149c02b4711805a278235ec4651dd900a601488dc8af7180c2bd4675853a23922bcc2cf0af119ae340884e8c7f0dac4ef45b98cbe32c21a3c6710ce90b360ad8e26856f149c4b6930a85530fac6d541c7838e1c4214bc66b11dd016e17d805b00c20aa414b8c0703fa0cd41668c3d0ae223fc27a8996852f16e431f834700b60adc154868703fa0a5c19a82cd18a2265c2b88fdb11fe03c49cf84e3186118fe2dc82b70552016c60e81fd066a309c1d783bb0b121f6c3d5868b0e5e18fc17788bf01e201f4ad045b98552016c20ec343066a293215bc2a900b6018460342a980b601848f787db0f460aa415b86bd23de1f6c3d1841d03fa16244e083a301e23b8215bd21923de1f8435c8335101d0aa615b8347095a0aa402d91ef0fb61e8c35e841da3de1f6c33383bb066a436c61042a9868e0adc2568347056e0aa417c82cf00c21a1c2dc89cb10990ade15b805b00c219ac8f787e30f361f843ad87db0eda1e8c1a183351b2228ec3f68a38856f47bc3ed87a300b6018415b866b083a1af619a81fd1dfe305a20ed1ef0fb60d0c35e87a303fa10742c483a914d51af633390db152d0eee3d183ba89df0cd41a18a3a856f016c1a386bd11c20adc3338915182613bc07b81fd0d19238635e834700b60adc6ad8cab10ff0d0c6e746bd80b60184335c3350686290a332d2db273917863368bd880b71af40308bab16f2178402d8ba112e613d434787db0f46055c8348b6a80b7238435e8061175617845bc853102ae25cc6558b8910fe19943358b950a06016c5e9487f8bc221fa14bc1cb23724bac192835d052d238635e886b90d628a243fd36907522daa435c339168121a60598c6d07011af617d86bd23de1f8435c886b02ae21fc8f787db0f461f8435c886890ff52745ba486b868e1af48f787db0f46199c0ab8bc910d62db47808b5890d741a4a988b5a8e230c941c142a985f20b3c38891eb05520a5e1af829690d341a4a4e8b66909b144c5a347fb942e0ce459746bd85f60d1c03091ef0fc21ae43fd86bd02ae52745e48ba68d7b01845b891ef0fc21d6c5bf86bd17ea25a45b08773874e352235ec6bd00c247bc3ed877503961dcc5d3923902ad1dce0e5806116e22dfc16792eb23720f045b08ebd060e0c144b483a700ce1dcc4f18480901f527462047fb8ff647bc3f086b9068e01845cb86bd101e2e9ca4e8156901f47bc3ec91370d0e0b3c17c837d06924b6ca0e91e90a72303c5c647fb868e018435e8711174e3e1c0ab471183961a1cab546bd80c223ba1a3cfb50d7a0d1c388834110d200741a091ef0fb61e8c19a81fd0b120ea45634711868e1af4388801d23de1f6c3d18f5702ad1fb654487ec8e232a9c00e91ef0fc21d6c4a18aa509ee36ba35ec0611f490d1e17d80611f4a0d1ca6e86bd06820cdc5a046bd95862bd4336868b0fb656cc1d48aec868f01847d28667068e0d049718156868f0d1c4348aa6868f018435e83471f4a47bc3ed87e30f361f843ad876d0f46166c3888c910fdb13c42aa83a920d214ec20c840f07f51eb60fe8ab48e23) (ReplayFast.packedGroup 6 0x31c0298a7702a22d6c0f193cf04e239ca0f7c6212126424480289df212a014c6c2849b096212ec16c8f152b8609320afc2570356050c84c8ae5029604f47bc8d7301c2361456e81290d0a12c4aa3815f1e2a01d40228fb90b1620e20afd00513be425484d8189018e057c01a80e10252126c037805315be3b442629093251e2abc3a881ef212d095e0d5814321322b944ef909b031204f47bc8d7301c2031c0cf86d71e2a230c4f2849b212a038401a8257212e3b4426290932bba105c96b425780da279424d819f01c2014c56f8ed1098a424c947875103df473c1448fc4829706ac0a1909915ca426c0c4813d1ef235cc07080c700a62b7c6c286550cb207bc78a806d006a0d6c178831105ce3b4484984c50a8242544ef825702964014964819f13ca3f14a94414ba1360624063815f0295095e05e8289118e473c24d8751251d052e0a59091006a426c029832f04ae0546841829902a1095e03682571c1a097c84f8087053a47422a0c4b913ca40140af8aaf167113160708ed1212600d431084b924ce455484b891d02b62aba1adc1ef1e2a06ac0a1909915ca426c0c4813d1ef235cc07080c715ba485440f95f5147602f4802849b212a277c0af8aef065f2cec16cd091006a01b484d805315be2abc94790970e961d4436688bb239e021c841828f053a097c842909f22f60b620f7c6590caa06ac0a1909915ca426c0c4813d1ef235cc07080c700a62b7c6c280450e3a06940cf9005065e57d451d81ef0136457472292f9091a4d8431084c483df277c84a849b00de424405e804500ea056c12681ef00620e141ad83d50ea2473c147908504e2095a1adcadf1b0a188491a84311349093684a806f21060a6444188bb0dba003c00687510e3e09341ea825f246a1882197c19f008a0384173872f020d0546197806f02a20d6c8e1854096b7095c1388273279d1c7602280750cb219545728d7301c2361456e88c706220b9c38e849b0972424436b810d070a42544ef9005091a01bc31083d50ea222ec8e79083053a383484f4b59a5923f1a5a0cd850d412b9680b8ae51cad2cee76890929673499c84b4b2982c646dcade4b159cae2c4684a8b0b87e24272583c3f721392be61fc909c95eb14648024aef9da21882572cd73027a12d47838f7895c312d47e34adf9cae035c6fd908495bb405c72b8d73027a46cc7bc4adb9aa21a8247cc57111f12b56330946e8e370b3c38d95ca92431a9483f41a7834e153a38dc9211706226a238c6010cfe197c8888575077a0ed432e8471160a1c6a565c67f28852b0e33d86810a1d29162f485d114890a9e1538e208e3b3e4c38e4ac18cc208fa558cab1189119062c3877b0c812ade0e58531176a37b46d44ab1866a2ec2531d60110d2114a4b6c96d040d28565318a151e922d6a531cc7514c603cc4d5422b84562d1a557c389082e3154a748088934b114405795f8849314a47789378845308a412489a4822300640884aad9bda0812359caad0d6607f455b4aad8d662c2a553d3f702ad2a76b0091ea855f15d433d94750f720abc8aa92428f7b44443de8d16952707d402d4a8d8d0615d42bb8bd12ba60ef4a3a95e71d8d29fe17d8fe894ef2d7419a8c0294e70beca574a6d89c253fa535d57713e9299e10182010061297e190867f065129364d680689497292c5268eb304663972526c23d1a95292e86e8e7f046a4222524d0d3149208f411a9086949339ec1198e58948b3e345b14301855e0ae41ec83010235290e2a281b50c7f3a5c5a681f915b90a9e153863f036231da51dc4b9025528e657c81f916fd28d602780490f1927fe25689ff0b02081c02d8318945706947744a019e06162a4ffc5fd2191156651583e907ee38d2268c4d10a76116c2ac48418cc22802212c2fb0d1509f6ab2827d229d108e3738749094e1104420828c8537108c212422b93fe0a6c51a822b1cb612847004a359c9212846ff429b853608dc1188fb68c4b29dc85f86248277050480d813b1e6121b605e8a3490b33d8c4368859167604fc6fe485990da21646f149ff93fe12847dd8edb1c0928d605882dc94633e0c73a81331fa528ae81a83f11c65288606b890a9433376453f8141026a38220cbc17f032e05f2069cd8b017a034a50bc239141a285c09a81411c0a08cc7004a17965239841198e80941b31ac09a81411c2928260f4881304fd281600b8bea81a7034c16e4a018c0245024ffce5b20b527e652f87c104721c0c11e8233026238024fbc1b1035e315a34bc67f0d2d26e662f8a6f137231645b449e387723bda4f0c52b1aa5196e329865a93bf4254220909a86c700741b149dd923620843088832939718f48be49c98a52375a0cbc1971b1523ce34288f28133026400b80471ced26fe34195e8937b118c331945d28e526de29d85552652464236dc6110db526c62c88593009e1cea1dac3b5077a3e4a4d4c6111a0d178634185e0930b0f0483944d989b241ea4c0c1fd03f62a9247ccc8f11f217ca15dc2c105762ad23d6c1fb0f590926000824904d63e0248fc1fb03fa250a47dc91d156523ce174912891cb2474689465b8cae196c5b948a787562db2442c4ed28091fee94183c509291f567518b3f0686292a389c713156e0cdc59f471386821c4a386d267250e10e231dd385019d1786a2280e127b1170e03b807900ea)) (q (ReplayFast.packedGroup 6 0x4c9472940e5807607b2041c041212600e484c815f0aa2052c1f3808308e603947e384a12bfa1e143a486e708465774280909b15ea425a072c15f010614b402080390922039c252847321260e1c84c83e7029656fc80b8cdf0621020e01a80e51e2a020c38e8fc6810700e484c804121260f9c2508a770072044c0418adf006a039478a946d0c0a0f340af8d85229e132a072c0392132010484983e7079a057c0728fc709421d5453b40e58106057c02084470072426484983e70296042472b9097018210ec966859b06b5020e01c90990082424c1f3803502962b7c5958f150106425c20b8e5719ba1b043a28df281072b7c01a8b2b1e2a0f3401c909902be15440a581091f8e128407289df0ac6405c57a8e4b0105042601c90990082424c1f3814b1cae33743608749176e426c28c844281cb00d401c90990082424c1f3815f0aa2052c250928f0e9e1bb439c850109fe401446e80e30ff101060af85250072426401a814b008242545cd8f1501ca425c72b832f05b1039602090950072426472b83ef0072395c01a8b9b1e2a010484a804d2132052c66e86c10d8e1b9c385873901ca11cc08780e101c63f1c80284a10a01039601c909902be15440a595fd09f23f1c24d849d2b7e426c28c90050106405a020c041007200d40af9287276e1f4c24380e5088e3fdc27e40e5809a2b7c39792368083010478a8035173501061c880e11f8e038c802818b01b200e484c814b01de047437686c71cae2be466e4039806a057c6c2803900820424849804d091a0e443e992312b5e039429786010e1a455c2ba910c8213057c72b80411e2a03040a5855f2136042484b843d0712105c0df858b0ec506fe2059096821300e40af803524ce140c085404195be057c01a8d8528da4adc59540398072424c01a848d009a057c2af85651de6042201cc15f0ad2405c2af909b0312395c06389df212a01642a8814b07d600ec03486c10d8e1b143a484230e164a3c7e381bf093628ac4069091239e0d444dd40358072424c01a8f1502e2405c0b790050306057c0ad85510296395c063849f037100e601a8f1502e2405c0b79005030601140ad815f15be10c43688e57212a15440a58d85018e06e4384870b0d8a01048218039046e0fbc8429099103216c2020d23508623614452827304fa421484189df1c0500d6262900507aa405c72b8041212601340af853115be361401a9099091a16c421783c10e5f4ebc229403580ee03040ad855102962b7c01a86d1212a0fbc66e86c30d8e1b3438581b910ea061c84d909112023d9410cd08304324212368d2372aee114a01ac0350182361420a842f0112453c368909b0e1621d2262c3d500fa057c29893d087ab056c0af816b200a13141ea8fc6898b052c0c585630ad2426c84c8e9f0dd21bf4b06404180820aae0608e568083057c020909905563f1c0ad85510296395c2b49017030a127e2c587088557010484c815f02b615440a580e1244e426c72b8569202e06240dc87090d8a131466e404185563f1c0208e57088740140af855102960fd466e86c70e16020c80b83d5a7e656fa020c15b02d6405c1ea909507ce010420b90971cae316c206c51921350106020814b0e3e395a1eac16b202e0aac7e3804102b6057c2a8814b07aa105404486d10e1606e40c48187213642442608a2a87ab05ac80b80770082056c0af855102962b7c22180890d961b443a2870b037202a40c481872136424428c89011eea425c204840c8557133c020815b02be15440a582ab0936128424f909521360f540b59017030a1c1c3668089082e146484b43d5a00a057c5e9804102b6052c1ea80890d961bec3fe935c87ab105c59c42ab82be133c5e9804102b60f543a786d10556022484a84150887105ca07909687ab056c0af855102961bb43858501030a40140b5901685570e1c1f380410aa2052c5db83d52bba426c0548443212e158c84f9017030a2274383825f0d9a36940449085082a099415590828e3f337406092a2865f126c197471d81c2210a36ece5702963374417883923ae3c5225dc7490dce0f54007811c82bf057ca5584ba8bc3052c2a0458b8d8a1506915909c897712ec0af851289fb095484e44bba132057c449938f2132057c4e2435b8eee187c84f432f893a128484d8f071f8d0c46457909a82e71dc427e415f82e6057a16cc3ef049905ce0b9931b085e4aca12bc3ef094209369268cdc82e71054239848d04ae424c72b9017160e031c01d814b00d21b0436186e70d623b9c1d89095070a003c8aa849b09721eec7e3414b95be052c80b8e5702e642645e0814103323de4930824d03ae462444987e904af1e7495f424d8296405c0b98e57178242640a08f792b7e066407092bb27e507be2b38563094a118421784c312f24ebc43141738296405c56f856903de07446c28e5703323f1c0998f7902e61e0494c957283df052c80b856915be115c0a590171cae361469a85371bf64a7484241e38a2614d480541a58216041c073849082bf2b7c228415181c23b420a5ce57035604f40a18d731ef24264070814b02a212e451d85e107c505460a581ab02864264572813d1ef235cc12b815f02a216940854151834a056c05e909b031203840638ed10c4207bc09582f1062e19fc2879005213606ac245817b02b6069484880bd0312) (q (ReplayFast.packedGroup 6 0x105c2038f151a7e01d480281a30f7e02fc7de9083021e42140ad934b2842410a007c00f213100360519099001a003e57c8e56801b003c84f800d2122061c0519099213600e484b8073006a3de456f8e57006e031c0f680870d861b1c14782990d9a1c2c84287bf0082068c78a900504e205742ea9235212501060c380351ef2052c0b18851008206dc12f908506d63692007c00d2122061c05190990072425c03980351ef20a740728f15007a030c0078e57010f014c043400f806a3de40728f1502c6030c0079093001a424414e81870146426484d8039212e01cc72b805307de473c84a8b9125723f1a072c00f2126028c84c80e51cae012456f83ef212a2e6c21886d081cb0034848829d030e028c84c8039212e01cc01a8f791cae014c01b80c7010f468c0f6400f801a424414e81870146426401c909700e6395c02983f5018e468c072400d8146426484d8039212e00d47bc8adf03523dec841800d2126010c23b83891cae0fd407286c10d861d1435883b1082e3c5403a8f750fae427a006ce570146426457c80c7006a3de401b909b03522b7c7bd80a3213207b436186cd001a3c540b1808704ce003c84e400d8d8646b43608717006a3de401b81a915be3dec8418039212e052c03a923517363dd460f825f02b6427c204828902a6094400687e68147426c07380a31629039e84d80351ef2052c56f80e71cae00dc06380690d861b342af8451082a10c40af40e781ce03a60638e5681cf052c01a8f792126010c01c90970146425421d838b0abe039c36180691cad039e3b08039212e2b7c22884150815028e56f8035010712cc2af845122aa4d142948ab3277e142a01cc039010603a485b909a8107028c78a80e7202e00d47bc81630106424c0218039029606fc20a8e570c421c7a074c0e7202e06240518f15006a3de4061803902962b7c933849b09720d447e386e916521b342a8818f08a1028e08480e7202e00e456f8d85014606fa073c03901ce3c542138d3481cf039c03e8083212600e40a58e57018203a4259909b06a21bb4363854081d3395c24d8083212600e401a8f79029642543108a4d0d821d24373928f0152277cab78ae081cf020c07392670c41039e01a80831ef2039c80281611cae424c021814b0e3e105415840e780da00d47bc814b014e3f1c06d85192136064c7d3828924ce42544ef84a705561b5205cc28d094e1bc43a9928e814f03a44134083865e00e6073909b014e401405c8f152132101456f8d851cae020c06480c7210a405c213816905be42541f7814f02b605d401c929d26c9053e24e80351ef2052c5cd88dd212611dc0b98bb681cf039c05c8f15021310ac2148b4081cf16dca4090930a2a00d47bc80a7200a037405c8f152132052c56f8d850136056c93886e10df6039c80b81751ba221c40a7818b031a3f1c848831524b9039e01a8f792132029c80280dd029649c437280e6814f02e478a8adf084e029c0ad8108814f2b7c05c8f15084e029c084c5b70135029e05c8f150a32426c213909902da405c2098553006a3de40a5838507260e64849909508ee0f9c24e80a68173071484d8af50172405c01a8f7902c603740c18273021102e684c807b0296395c05c909507de33740c08219200906062028181081902e620281812136395c84c8af5018200d47bc81610baa02e484941c5880a060672b80c1010505a656f8d85084e028e1cc93f508a2502c6e14083a12e2b7c04184511b0a0a6a041d099006a3de472b80370296020c20a842708423c5484983f502d21c7a041ce57006a2b7c041930b01461b62041c551213200d47bc80370296424c1fa847700d21b0436387490e722edc04184f881470e4ca0587670782163441c408ba49a01a2007ce57002a00d47bc803d02962b7c060871f19ba1f1420a86c10d861b1c12f8749235a1c2c1329085001e40142e9847304160a947de863505b64dfc0c0836b038a06dc80b400fa10a097c02780351ef2052c051909f054a48dc84a8701070a003c405808a854b427c2c688a9212e0a9484a83912926452a152c38b0e01028e0a58adf0c6a0a9416d937f1d920dac2a880a3202d099612f804f04ca487c8414351806a3de40a5849b0972348c7e341b98ad206e480b432f817210840df83119a6a405a16cc06d006a3de40a58adf01b6064c36a956f05121ba476486cd1046405a10cc0351ef2058406e86c10d861bec3668219029d0ac601a8f79200a058472b80c12126175413ecd352131086601a8f7902c22b7c0c690911efe214c10c41bf9cae06fc84a80351ef2052c063827d0d821b1c38582b102b6058c78a8b9b0a32188484d842316b10ac656f84510373052c2a8855f0372062484d427d818e00d47bc8037212a052c5858068837f00d47bc900501ba05740c181bf04e71c1c37e814e837f395c06380351ef240140c1815d02962b7c91d81b8821300d47bc815d2132042472b418f806a3de420a842702bf208c78a40e7806a3de406e818301cd043e0a582a5056242140209090821300d47bc8109018e21d42ea909b21264ae484a83ef1a7d04260c180351ef203747e38e57018e2e44073c6ff029d020e84a849b24cd0106065924e807300d47bc80dd088212740c740358072010401a815f010642548aa84a5021500e60419095008200e401a815f0736) (ReplayFast.packedGroup 6 0x2a40308551192e1a3c3ed87b711120804101846f02ae19843438e1b1ba2299c5de8825172603bc29c9529080a503ca1a8baf005222b4aea40ef81722e1427382fb250903a629486012609039e5d38ff91a8202e45c284eb0d1e1f6c3d1943902ad03961a68b3c817302a405c844e81b3055c063c2fb26d102e605c8b6709ee25ba05cc0a90172018406380d928ba14b4331857503e6569c8ca40d9977a46143ed87b70fb244dc5d780d9175a4bcc0ab40d9880a50d40ab40c7977a151c5c98b27167a1f944b740b9974e02e40e3951e8173547c5de8667003a2e9c054805b20a6055a054ce1b177a0bec8f787db0f6e1e8c333815701522e9c77f87470f5902a65608c96814f183447840a5875a0e941d1853312e615c440180a511ea51dc022897105f647bc53f87db0f6e029c8fd840513fe24940838345067203640ed40a7808a038c0b78106814b14cc4b3948f28d6144435e861c81470854006408b8d2a1a64328867d19261432043c5750b224a1c68b408392860cdc4ad4069a22250b468b804f24f9010e888942d1a2e013c1c885ad0785010640f95ef296e147201cc1fb155500de4a681f912d100d64379024801b395c0209093160e01a484d80391cae00dc00690170296361401a83510dda1b1c66e8f151a6a10d402140358072010484980351ef2052c84c92fd08ee26aa034c0390082424c72b8037006a3de40a584b3097a426424a847707ea26aa01cc037001a405c01a8adf22aa0e6c0438039213606742b1808300d20742043c04121262c1c72b4039806e455400d8e57001a405c0a58adf1b0a00e466e8f15001e010e8e986dc807300e484b843d0086010484983890d821d142054043806e455400d8041212600e484b8adf1b0a105420b80871e29010601b80411cae00dc00690170072425c01a8f7915be361484e928700863f1c0458f150182028c1fc9099010634d484d8415087a064c1a882d90dd2401437e86d2814700d47bc80db213a005472b814b19ba1b04373811d1fea064c848909b1eca20ba045c4310092021a021c03722964a1c84e80150722395c006901703324ae495380a9271e010c0458fbd105d022e848909b213e524c3528575119a331c1618cb48087427400a800d202e214c41740379cae2c4401a8f79006e010c0ad808b0072425c84a838b00b2003480b80730296361412695dd195e3c543a991ad02da1b24802953701ba032435680fd210a07dc8e99043008e2062021c043014a028c0069017033200e495e812c814702940218d850146003480b80a50ac62b7c0218199039e00d42b486970ace3de496a92fb18de1a1440a8821139e0d241ae8e1906c616fc4ee40a5801a405c021819915be0742045c00d202e010c0cc8adf0116074424d800d202e010c0cc8d85025a028e32d803913ca0642045c49b001a405c02181990116209c05380ed0ad22782045d0990936003480b8043033200d46c2812d0cb61a5ca7c8b2480d3426401a94f91389010e7e390950072425c01a8f790296395c01b8043162a022caee40438086395c0348fc7212a129c84d8b0b212a00e484b814b014610c46f98f150ec61b1466e4043806a3de472b8fc701b600e484b90950876003480b814b2126188405c80432136126c250819d27024262051c00d202e2b7c0514069806a3de47e380db0072425c84a843b001a405c0a58adf082a01a484986210172028c84d404380864a3c045c74f0ea61bb43648ed32add01a67e38415212a01a40458f148147158c228408b9cae00e484b814b0116095c84c408b801a0c42034cfc7082a00e484b90950876003480b80351ef2052c6c28b9b02da40140c5808b210a395c01b80c904fa0fbc250806909761b02045cb9b009220648e94087801e1144a8e809a801f10d44859310801b021c00790930072425c006843d031201cc0a580e91cae014c2c591ce810f395c0079093160e003c06380870936029401a8f792126010c006814b15be01a4363870b011642548aa839b014606e405a815b1429028e2288d130a19022e0a580351ef2010c05280690d820a2401c9097087a0f3496684230b363f1c05190852596168484e4087814a00d47bc800f2126010c01c90970296021c7e38e57018e039484a86210115039625c8b0714ed031e72b9093001a00d47bc814b2132154c23b83f5135e3ae44d540a395be0a3c14582912122420c84f80792515021e01a8f792b7a395c37686c7014a003c2f09092801f003401a8f790296003c0438fc701b6028cade86e9238e46b438480c7014a221c0c290990aa2395c01b80ff08e652ac28940c7801a021c7e380a3006a3de406d8039212e10f40c48073029603a436a40a38936129c0514087810e395c84e80a987f20fc484c92a72129028e9439094810f028c8028077010e067c72b8039212e003401a8f7902962b7c0298037018e01a436086df051202fa043c00d006a3de40a58fc71cae00dc06380690d821b9c2118086814700d47bc8d3f1cad021eade90950083126c943400f806a3de40ad816317363c52006c039212e00d47bc909b01464264006843b212a003c72b803703da1b04373804121264ae41c88fc701de56f2020d09b014600e484b800d087e427c0079099006a3de472b803703da1b1c38586c30d621b0438b80a915be11dc1c483b1082a)))) (q (q (ReplayFast.packedGroup 6 0xe4c3db87a30cce0bec0dc8eff03ea029445f874700b60b220dcc39b117e55dc0dc439b81060cd44c741b9810606e419a89928727199c17d9252834b069424c4385870a14bc6eb436386c60e1619a894486c7197c05788be86b70d0c49841dbab3617ec6f4940703b50a962ba82a486a339b40304259858229ca0aad3190a124c6c23181550a5a198c35080e30e0a20f476b8de9076e3ee42c784531f2e253c05986550cf619fc113825884070aaca5241d18ab207420b3d40713c60bcc1018166843b19ac10e43458cda528a197c811141106060758180862b15f45ff431180522eea16fc4f30ee50ac62358cc4843b1a0c10e42ab855e15dc8ca8603292e01a2133c5fb0556466413383b700d10a36ac18e54850300748f7420d8306010a0edc1db0407572c3e682cf0c0619842d6832524ee502421986570ca2571414141db8fd2099493592ea83070cd413140438dd64fa41408b9d008605a419287cc82d3010c5cf93e9030605a41468b9682d3060c5cc816903b62e820b4c6eb27d20a045ce896700862e7c5af84f700ce19842ff81691d822e84abb851306c626cc1a4957316364baa0b4c6eb27d20a045ce804312ce2e7c00e818316be13dc03382cf0bfe566c75f953f0a2601fcad389b3095a20dc0b4418380862e7c00e93e905022e7437588770d062e848f787db0eea0b7c3309199294215d41d182030402572c3e68609043e1f74158853921c21cec0c1820c85bf010c5cf801d27d20a045ce8ba123de1f8437582cf0bfe2e5c0ab82db8f621824ae540438086259a16cc811225e0be214cc3750fee38ac730813f0272379c9118e0085171fdc006404396be019c5af86eb27d20a045ce80431732175c2ff94071d9a2c82021cb5f0dd64fa41408b9d0bfe4efc934831f099e020c033828b2996554c6d18043172d0a2e5af86eb27d20a045ce93bf0106019c18f8b210bfe2e2c667808702322e5c2f18e148503055c5d0860d05322e5c2b8828105162dba140c6eb17420a645cb85dd05010a6631482990dd50ac6aa98b8b09aa4582155d4a10aee0aba152c67b1b6a165214ec5cb102e4cb42b9429984c6363c147cac1089d0a365cc801d292a1f8435c82631b1e171c0fa8687051a007414780971c6e2ed45ce428f8b021512146cb9f003a2e848f787db0f462dbc5cf8b5f07522a4c46c428b90122d7a13ec7c1060e33920f1c1e303a509ce2b492be84c7098c13e8b3484c7098c59a8c33180a09cc61c93350bb630dc61e828181fe3642131cb3504c630f46028c33182a0ea445885e303fa56cc19d8a410f922fc41458c3910fa1142131c281187630146198c1507522cd42f181fd0b121ea43ae828d186a098c8c4831f099e26349ca80672aa60ffc8c983d318510a36934898d099e3522145d49d186d0a066028c15166a30cc2ef83a91ff61a3c3ed87a303fa162213ec341159e136c5204273966a098c375871b1481099e157942c84cb0b3c65c426386762fc212bd4d50c59094629384630922198c86481cb085e298a126cdd307d2375210cc90f1e51082e5818a8483e734c40f8cdb307d636b20f6c7c31425074681c903707d638ea0e2c1b7126506fe1a08082836f0d0c041419f8502020a0cec335010502a65498efe814b0c34041c1d112de020c0db89708107029433e95eb010502964b98965010607444b780a912d206fc0e28967014a25aa054c15703a225bc2ee897312ca19c4041860d0ae254442f9853918e50296a4789b68107257c052896912e6258c0418961075e07444b785db191e055a052c08303a2113c0ce80a5015225ac48881c48153020c4b081d112de257c4b980a91aae1aec491834912ba57fc8f5419d83a225bc2f4895e814b25c44af81d1033e25ba041c0a512c625cc0e8896f010625a44af819d12ce14bc0ab82631bae250a0cec1d112de25cc48b81998c1a055a041cf691582020a052c971014a25a40e8896f033a06647b441d183a23da44b89577014a25a20edc61702ad074632f81d10bf64d0c7b441d192d23da405289710a56518404141c5838a1494ad38082838b15d433d81c512de35d48cc85fb24d2013c6da850d160a1224ad38204838b07140e7c629089d07162bb8601285a201c23882ae837f142448881bf24d225aa0dfce7112ca19c44af852d0c521b6c29c8978814b0b240ab857105f606dc4b789730cce020c53f93690bfe0b3c0fa828700b6111c4af8f01014a258a0dcc2fb010902a632f85cf1c821f243e887a30eda1e6c54489690c06370c301896709b61e0c49289631cd202a20dbc95f033f06dc3f086b9033d06de2f291ef12e5067e2f28157293a25ca0cec95f099e137c427890712c906665608943057e20142f2895e83233eacaf88380831f118c1ca41859896055a0c1c30306490606181812a82f7285441983d3138505ce29685030ad505a697582cf15d646fa0b3c04b09f5058eabe859282bf08bc6e4415d9e223c5c1168ddc82a747f40c2414f829e46548ab414fa2ae452c1ce8596816f02dc313414b8cc2366208ed4dd161a07e45d5410f8d6635da01bc91f006d042635e8f1281ff183447c40fd89ba14ec3ca40ef99260ee435a81f081cf03d40798b1c817305ec5f3800f81a2003a014c0e70cc200a45ce904d1b86180c55a40a9874e059c2ad402981722e1427382fb01ce) (ReplayFast.packedGroup 6 0x51ac1ba8a370c02188c1038303097e00ea001c0030a5e375c18689f4871707f4107803709521dfc51c430da312014424d80030a5e0eb41c483a503960e2c162830c875b3eacaf7856a874b210400143899082081a01dcf7120f22082001c9c90076000c1c48051093627141d283ad24d20ec47b88833142a0f4c1f19074876307e44228f85046e37d21d6c0031392014424d8389138a00ec1d2869906f2014424d91890d26194433d88132b260eb442c812d0f9630321d6d00d0bc6175c4398d7513cd0e96028849b0d32462432f9195040e4b64934860102560e941bc86a110b240342168e5e874b014424d919524d20f948c4881125b204ac1ceca4b0472285c0bd403b939209a434c838915aa462402880030a6e126c530803b0736081c07b955309ba3f047d9876b02320de455e8d3917ad0e6e0fc81fd1aca00da01dc207093600ec4e28f7080070e240858ad50cbe0e4c29b939b00a2126c8c495f5138a34dc6eb838b1c9a41c400183eb22aa41d21c5c38b006d0e4e085935f047e4b621c5c1f9095245e46c14389903a14cc32f94231b3505c60598456807707f47d24003a0e21a64028849b231257d47e0815b06d6393401d8a6520220dd41bc817102d641b45a3905f1e1e400c0f4800320a10d8e08c88cf1c210d4640e8788868f046408984a927fd0c0e1038f3b1ee2046425442d99b0e113a149cd41057e2a92028d26900a1096e5d2844e83bb4e7c22741c586822112060c85906f2030209fc1fd03f22bc208bcde51ee23d4c7a189ad022d0146a20805081cf52440738a2d01ee283a09aca9f15420d4c55c4111943a249a028c051038a29dc0ee85d700a24624033811104b608540789189026a0894015812b141904d6730813f026a38ac7d58e0084b72c7c0798a2e822329dc03381dd0bae01448c4829302220894732821504b62c7a149c0670bae37e20eecb8f03ba0146028829324d251045c789d70ed629dc0338341160212b416c42ef83fa0ebc177872b0e5a1e9c32042d994ee33344eb8b8f19b603dc27683a71bea56d475240c181822d1a149d44105250a6619a8c2a85270144349867b171e0a4c1a08b008073053401c8b8c829b07f40a6405584d2020a028c05500a20a4e8c4865f047e113c29881cb14c5014640e944100a20a4c14c834129f229dc2eb8af709da03dc7d14299a88229dc8c4869900a2015414980670bae166c0788341157e0b8c10a82990e2a07f457f8ad50cbe113c2988a9c853b1fdc6274295850e199413f42938682252a02ad44100a909a619a819e80ab166c1348055231200bc112876b14ee197c14993af12ee4a7403f42938a6a123c1e0839703b646546ba42698b361dac53b83e504d214d434f8293261a4a3472f42938b361dac53b83e504d2232c2474269a75e123c1e0872126150146a2080508273462429881cb02f2207c42c40518b36462458f8b9500a22e4c09c925705b217ec5558b8d053a055a09cc69900a22e4c8c48b1f042a020c13483751e6e0a4c85c8fcd0272407a149c5cb171a14aca3d4269972a462458f821516660d4c85185d714ed01465ca9189163e4074028425f800e4d7a12dc343145d094e217844e849f293c5be83f507de429210dc083068624e20eec343150506fe07a808283772aac19b8b328373462493482cf05b22d1a0dbc4dd068d063647d91548317297c4a741618fda0d04501414d83f22bfa063c9d302c2062c267883d26164c6c1d1805701c6053427b825b0cce031c4ac8351076e299c0df8ae28317058417d89d3099e118c98d8ff70746053412d8f0512b105864ec814da01a138c53b413b96d203cc53740dd8f4a3ae423283c500923582060c0dd0276030409a8edc81bf3f540998e8081bb06ec57e823704623d9a060c13b11a101e608c8e0a80d73ec471981331ebd00f60ab82fb1dfd009e87f849b05e201dc03c807500f640248658f27007a3fac1858307217244245fd81dd031a009c7d180dd02c2094c0a685f10dfe1c3c05b859b0435009e87f849b007a3fac181830b004a009cac9915b26be14d42308857092216347d4403d80ea3c9c03c90cb00ee402401290ff05e23dbc06f86e90e321bf401e8fa300d60c148848bfb252e0a549a8815b245a41ea035c07720123dbc37486cd0e32062c06f807b224e01d47938079219601ac01390b90526564c3d7825f1d7e093c06087b5080e477201ec2f100ee40247b786ef234e1ba406f807b224e01d47938079219643fc0b0803d11322fec18290b90b82086c1c583890b36447c8a59114833f0b2445f819f06c6098c4cb839d132206dc0dc89930e36261a0dbc19f036e263c1b18263132e0e7407f8268836f0d8c13181b70726264c4cb88bf04d226420dbc1b71582067a1b1c2c9014a0e741b184cf0a12141c4c4900d1316116c041899128560e6c4c74363932e02948c489750ce60e7404188bf068236fc29c89912a220d8c4c941a587720bcc736804b03490e761d2898f073a264c1c9c99713220e4c45f43a58bc640321cec5e9201906de0db8928814b26444ca80a5132d0e6e1a0887f1bee25121c9c5fb014a56044ca4269930e06e42ee898f09b6067a0dcc0a5132a020c0dc89930c1a52743e487c70f4644dc0cf8e0f09b6262c4c785710b060eec1d18269131106e604180a5132a0d046e08944814b)) (q (ReplayFast.packedGroup 6 0x196452d408d811a025403a82e905ce1184282811720464bf2046c095011a01d42528108812b01d417482e7012a026a046c2e701ba07d41048117099e04d423080dd05ce0824a2d8f0300ea129404680c51e9d037603a84a505ce118406e8497061e17fc22740dd80ea129446e8f4f011a1a7c41a80c5818a0374060832881bb037404091b9089d03765e2957508a9031634f8075094a0b9c34284610cc6327caba95c2812b14cc30295ab012a23d4018810707324b1a04dc07505d20b9c32c85330c0a56ac04a803108220e8203ac0dd05ce0ba406280750062027c4bb80df0766113c16884ad01350426256844e81bf037417382e9018a01d401883b3013e118433185030a5a1eac057808f08a5031647480c505ce0ba408480df089d04261748109107a027a084c2e716ca037410440df88c214cc30281090d6a3c0c3c640c58cc6122406e8505011a12340bf82e7018a037c3504135803a0a5c8a188e681bf0b9c81f40c58f1a181406240dd811a0b9c04a804d009e012451a81170d3e14140bf80c4811b04d417380dd012a045c2828ba50cb2353c2ff8a35011a2d9402581e3059e037a046c045011a024c0f18a371c3a15e209ac2e701ba04d404ac4610c0a025405d804b0f1904d612d80dc822f1184382869f0a6a28d497e915d061d0376342866301ba140c29681ef0d4103766c382e701ba045c8648a371c3a082406741178bfe0b6206fc2e70d0a118433190c9193e28dcae140dd8c0620f417482e7292e00c2062c8dd0fa90306167844e817b05a41648f210362284a052c19d0149020649f81b2804b3a8401287110d0a005c09185c5255e11b417486850296150a012c02d017a2d0cabf8081002e198c09186850b8a14cc0de802d004a00ac547846d05d216cc18e81a901820a8c03f40c182461a1417486630b8a11b429981bd0b660c74060807f06e60d92060c46d05d216cc47940bd8cc2048c174868502163a841dc890d20b102463028287193e02447bd4027802a144c449802681734f8c041405183860e0201fd21b0705000e9348002807707f4a3c4003807e00ec001844e807f00fc00180510bf61a4c986865102c65024a4d81db040902c60958ccf25b1015e11a85ed203216748104051807e000c1e0803f0076000c028849b231202c4aba822700ae001c9af80b900a2126c1f1815e80af462434c80510936000c01d80b107c655d411380c1007e27140dc822b06f202f472f80572019030634c803f273625dc24780c1201902c6ab9812c807f00fc0588350817b12a42a2803709ba0d8a058d189000600ec01f80b10d26194433d80bd0a6a197c847822518ba01fa05ecd75089d02c601f8535017a20740588490817b081c001803f095a00ec22740b98d3221641bc8a168163163c93b403f856e149c01f4057868e3f0201fc81d007e000c02b8490807f145c38293fb092500ee01f803b0a5a000c05895a7103a1eaa058c03b0a5a000c05884530166197c028849b2312119c01f818d2c0249a4113822b25b248b498c40b1807e00ec29680031bd2118c3d5403f807614b432f81cb007e02e49a1403f817a072c32f8003007614b46df80b12c020e040b781052312571c128931b055a357401f40bd8076000c0aa40b1839600ec29680031d722b9cad380dc8077000c028849b2312197c01d885f0a62072c6df83ad016256840bc80d1034602fc22992691bd20b2c14e83e312da08aa058c0b1201a014424d8003273656bc8aa848e816300ec29881cb2312014424d83ad0006197c09c939b2a3a58048aa80b901c64d7c0868637045500ee001805109361a648c4836b021600ec79b9347025604b47d5802b002e00b48af80bd0162088404d915508a60e046f48ccf23ee0314247820f142a045a01dd26900a2126c1f1810b00a200ec419821b14d2019c2708df48077000c0289189007640340af83d30bae526c06f82251a3500ee02886990216126c8c4885906f200ec408839c80771a64085885906ea28640e6837902ba000c0289189018207a41978229026a21142298f2f1bd200ea0afc48f2019057634c810b000601448c48aeb01a22e6c04d8019044a030480683d30bae093c10a80df92f6134c4be403f8fbe00fc0ae80df1b8e08d478440df8476057a020c22f133500ee254839b07160464181849d1e71000e01d884101be1a6400180832312014424d803b0a5e0eb442c837913920e2432f804105ee0a4c5368b1881bf272401d83890d3214bc06f810b1cda4624028849b075a000c041865f00820b141bc82f705262c6454f84e1048d0a4e08c917905263eea06fd18900a2126c01d852f075a27241c480030106072c1628841008312a48bc9015154900ee028849b231200ecaf7800301060104a9688588083010429b8533021501060208ad5034a042a020c0030086014424d9189007657bc186403b80a2000c041804309ba126c8c48529008200ec56a876b02ae037c186c9c90006020c0289189061a2a8454f8dcb15710c364e4820700a2000c04184dd2312091c16284a9023a07ec08c86b7166d091e4e486990006020c8c48379231a2d1c0f48ed881bf1a644e482070006020c028918910b20c0c060837506f2037c0f48a19146204d412382bf167900ee34c85292312014424d80410006020c02184dd13920adc085885924ee) (q (ReplayFast.packedGroup 6 0x8060e685fb0f1619845469111294215d41de8205096e0c520f4c1cd0bf607a44df91112942141489e416783de17ec1908167040201a40f442098aea24b2100c1cd0ed627d20b3c50504ce07a4077c0ef02cd07be2fd88ed0d2907a62fd86391bd2560a0f2c01b232a525c2bb88d283c7398c4158239027a3b0a0eec4cd0a19076e54093010a450736abb81b8838722a475641bda16208d475841b991d60206acd82cf1bd255dc0dc80810af506e630182cf050637a4330923d04c906ce14c8b8e835316440d1c6512a0106762cf8902832f50cc31c417d87e20fa4753416fa1562a54732416d984e5274610416ba93a2ae20afc55b008504ee1968b2e82470cecac4406f8246007403741238246009400e91ef1f69048e00e91ef19361a3a076cc99024613bc80680ed01c200b400b8a150ff6141409d406d80da0e320aec06d0ce90046036801082ab01b410b40ab80da02aa09cc06d0ebd04d61d781fd05de190c3228587266611fa08bcf030b850426234814a820f320c3998c7081bf2e0406ec3a9114d033e2848002818b12c4a5b40c1a6be198c51140bb88821114ac391b5017608d49228fcf21764a2485a40bb9fde44ac94491248173399475985a31d890286294925e813f465496c80a0812f172c99840958bba03fa039c437273a05fc0718ed080db01cc060806c80e70cec036406f818e1a3a036c06d012a01bc14080b880df0254037866d0cce2282037c06d084a0252036c06d00de1f6c06280ba80e30cd4188406f8cc201bc33083350796027a037c8bd0bf64d0ca01406d812e01b43ed8095038e1cdc0398895121222cc037807125b901ce03987db0e6e033c037807110ba223c96e8860819f03743ed40738fb6033c3db807100e617dc42d8341111d033e0d6885480db1f6c03680c58f6e4b9c062406d80da033c0ab406d8fb602ec19a872301ba212c0fc806c81bb0cd43b680dd068620c206ecac125d222aa067c0cf017101b6036807104d9033e04a807300e23e7414040c59dea22e2060c33310c102ee459833510f102e605c88c4812f228c19a8866812b025404b409fa686027a04ac095280502e619a888e813f0ce4416409791160cd446040958cbe106c9a1409186ba26d201ac535006a02440be8097273e042201ac4ad012a57b4012809f064e00241b0886f1d0e43a401a900d13de27c44f9897f07f2026a01ac36110de43a47438c790286498401a409f895a14d404886631a021cf204dc67313b50256281809e812314d404a809102de040c0828077004a1184331809b0d0212ac05682eb03ca4e1414f82850c063bf405c409b813602e6252809f895a0b6204dc4ad0122009440f8663091a026c8a584cb10e6035c485914e81370244246809b095a05ac0b78025103e01dc04f890d20960804344409f8c3e207c13a8bef013e0dec0048c8c813f0d2414a81f5070600241ac409b804a0c92048cbc9273e0244689844e81231184777939f0136024440083c481230094048809b013e118429a94e10126516c13f92db06f9027e9cf80c0813714d435f4091804a026c29a939f1dae024430280972682065cacb8fe711350246012853529c20c9c2308eef273e0f14048945b032e29f49e7409b8a6a53840048327273e207c689959d02da4fbc05c40959b0e569c355408da44a0a1a01ac36100690206137926b19d2097203acfaf0705009601281f5013e025403a868508c2198c42b81e701022e94027804b28b6011c97e80bb1dde1a7c046844f059e46fc64f86e325d50236267856d24c6007447f8bca81031184331809f0d0a49fc0124049a8b60822012c4610cc600949cf808d0102012447a8ac51696113a024c081011a00949cf807508c2198c0248d8707b2572c2274049811a020404f8025273e198c5dc80490a66454a024c3c500922ed42274081804a4e7c23080810d3e17fc129849681030254012846101023bbc47a80de810300949cf8095256214cc29a848903a623740408329205626e481783f91c5d02463f98eee811b361c03a8025273e027c34284610cc602342ff80911dde215c062801b2aea570c0674091813e01d43428663179a215a046c1dd004b027c03a868508c2198c01286050bfe215c04881eb013615fc8e6808c813701d401285ff0c0a027c2308663269e385c227409180fe288401240458c0a113a012c0450136027c03a868508c2198c42b80dd004a07ac2bf85b3020d009606e807510ae026c012809f012a1a1423086632b9e0c7408b81350afe16ac04895cb0651024604f84a5089e1e044398090826b026c03a885701ba198c2be912d1c9d045e04d868508c2198c083d12d0991037603a809b0d0a198c89682b0804b20d403a868508c21234264839122ae1184331885709462204012409b906a027c03a868508c2198c091809b009a47341e28031270a3bec06e409b820e1a142308663013614cc70f8d9a8137026c187410788c21e2425a81050a6a0494091809f00ea1a1423086631e463f6428d85a5073e1b5c9c28284808b006402240df91ba498a022c0450f19027e06f8603106a041c091809f0b31041e03a8857121a041c24495a6820f4f3406fc07510ae163476b8ee100ea215c8ad890d0916569a06ec025020d03162bf8e2d0137006431d40958a0a1a14349408d894a113a03ac08d00ea) (ReplayFast.packedGroup 6 0xbec2f782c300de1f6c3d1858503ea43bc1d187b714b22c3c1a08f3c817333545398cd2816f32841a1899c812f198405b86170c16342c5de82c300de1f6c3d18096816f19a4330805d0ade435c0ab405d93523412017c02f016e197c0028661040e017419486b301ae1924327935b062e002205bc65f0cc2001410382cb005e1a74324864f0cc602dc05c80a50d6634946bb937d06e6358c18e813d028604946a28d7f021605449d88d790c6227a205cc005005e02dc0028661003a081c0178560816f197c3308207064a34a46bb822d001902c60269230805f0a841118019005e198432f866300760acc1e38dad1a62455c1f58db28077236c01d958101610276001865f0b6101160c58d708077237c058800300760274301860502ae322464c80450a12325405b900c808b02c434f809d28c2011204ec03b013a2ba205bc0f7026902761a08f1b165900ee34f80b1013a00ec6a094611e3500ee04e80b701720cdc2ee833516d62a9458c860505ca00ea05cc09d0d3e3264ad38f1a813b027434f80b91a82177464c95a71e3d02e6058869f28c23c7a04ec0b701621a7c05c8d41000251aca308c990176081c4c080c10cf64efc80680c306f2394403f82bd019a3dcc0998fc30322497440f8017013a03b2066c0cd1191030e34f94610002081c001865f01860e04677807f018a1862061c69f01dd03060588003016e02e46a0869f28c200041038c99130241ac77f87a10f2202ec32f900d0182030c077c3730c6641bc67790811a762482061c3810fee01fa060c3791ca2418411885a9181102ee5b5834115d902e66088b2d0172326434f95a71e5902e605b8bc30172183430289811dfe1e8c3e494b5158d02e63ff803b8ce61a7c01d80bb017214e4a8840bb8ae218342f940b9880a146c5d6845901be183a05bd407016302c405b88da816354cc05882c300de1f6c3d182fb16d633040fe8efe816f02dc0589533058601bc3ed87a305f62a9c87786670fc21ae43db8f1f0e8e037ca4e84ad1a8102de0589533154e15c433390d681632a9ca998f1f19320bec46f80811a82021490740a186b6020a04fd4d300510266106861b003a2fb43ac808b82760cec309408984ee016a034c1c7052d018e08b8fae80b30cd41a08ac880af1a1c2a54047868605940af40338a4e118c04f400181d200040e685fb0f16063c9a68032800300046f485fb008e194c328867d0b22070c2a785292ae5011ea808001000617ec3de8661014200ce6f485fb08a255c4ac240018002000c0238057280e17ec0e681e50f16018c68b80330d22092202bc5fb0002501c00181cd03ca1e2c02380630a0a00cc3488056808f00042fd8de9008e000a019c5fb1bd202dc0008059280e00cc82082cb0d2a4efc1138839014619f405881b3197a32a429d8a5480b3000c1b986952956194447684890b2100ce2fd8001000602dc6f4803306e61a5433e80468067000405b82d31bd200cc0458450806717ec0008003039a1e2c02c80ef0d22198435080330cae058c56c8590806700046f4800300b203bc2fd81cd03ca1dac085940726da02dc16980990cc21a843c5850d00c60b2c9be86910066133440f819f085a338c393811080c7455c257814a80b317ec0e6800103ca501c001805922ae099c282806880b300042fd940700061a446f480470a0a015e1ca84cd103e076a023c7830a1900ce0008033016e37a407782d308a100ce0e685fb00021e2ca0380031bd2198428680330aea12dc68b40338002501c2fd9257039a07948ab8033016e18d40338088806707344244001829e03042fd81cd0cfe1a4c0f280b726461e2cac381a30352455c87e81671f7237a4ab88e77008e14149af84152af2065c144865725fe0c1c0898033099e46d46c586870b0218a402c900d0ed242f402b80890176000402980630271022612580b880af06240ca819d2065000603186cb0f66000402b89a6800327dc09e8089000101660a780c10bf6073433f869303ca02dc991878b2b0e068c0d4915721fa059c7dc8de92ae239dc023850526be0ef420a9579032e0a2432b92ff060e044c019849b099e46d46c5862919c607440c3805900a6019c03280c3217a175c05d90c102de086409c85a30d96208c7d040c393da267c1a6819e80b307440eb82a702b6016412680c301121b2c0ec815d0e9a3aac1f48eb482bb05f40de40599d6643048568ddd00b2030c0ae41d78bae02e20b3c0b7039a17ec060867f0d26053cac393230f16068c330954702cd06a63308208834719841858d33160a16bc4d8414f818202dc0e685fb029e26fc699414f818219fc0e685fb0f1602dc8da814f25b204a40b3d57b0639053e06080b71bd22b2c4f19570818317ec0d480c1034635d2060c0b71bd2163419094ab192655c205bc0b7000636e205bc5fb0c7237a405b80c1029e10b4244957500d2189a0a7c0b7018207342fd86391bd216648cc859125b2053c32b8651058e0a34093853303b903060e6940703d214dc4fd40b78bf607340f2878b0c7237a433081ef0d22059ca0381e9082a112c10080b7029e083c2cc859125b2195c8b482c70c4e03047dc830103ae0a240238a491496040411c870300b2030c41181870d9604e42208e6303c642b481d8998841f02dc33083b9077a143487e9169058e189c7dc873f1959))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8435c89fc80db022464b4047800a003c300801103ea022401d951d07722b041c78fb515761bac64b91ef09e21f6c05387291dc2055c07893c48023003c03089e3001e01840088ac105f6022401d804707fa01b2058cfb5192e1734424406d911a1a3c3ed86cf0fc61e6c3f086b90eb61dd423c863d1f6a1bac64b873510f618ac31783fb0d5e14fc30a80cb00d9011e00280610c025472008c00f00c2278c0078061007602c427580890c0216641d182fb00221a3c3ed87750fc61e6c05c84811c36011c34787e10d7218ac306841d145102e64208060816300ec00780610162210444640b181121a1c0589255062102c6007803b01120184300859907460044058916d171102c617d80a68023055c53c82fb17ca1a2c3ec87310fc21d6c3ed877500c213ac1a18a9714662a641718841151622148b084790902012c22f845d01f6100c0fb822d002102260078a6b039a003e00481c7001e3c2c04b4069800a54740e58072801f01a400780b70156113a007c06905f602c405b8531039602e407892cf112e022404991d523d60d240e084cf001e342422940b980d20bec05891ef0fb61ca405b8097038e0cd45e38a93278902de002823e8163025c0e38c06815700142ff9342812f00ec2f58687064a251c041405f823207e46ff405d8002113a027c5e3007501362e7803a8097199c7a587d9226e14f43f1879b0e621f8435c87db0e5213c42f393c527961a8c39a855b0c2a1a9429d834501b604c40aa402f8bd200ea013c00505ed008e1d5803a804307ec121401faaa624d40214005800a008400f8027088e012a002c0050076007c1fc802e803f001400f80b71a41007e00284cf0076044c00f8d2b009e34c2010c0970009007e00284cf004e1984324865f0cc619341e08447004211d426480b11a3d0016002805d1a5d001600286610cc6007c05580231b2601346d5402380be008a055c03b07ee008c00f8db700bf1a7432690b70966157c756401f803e012e01d86610cc60f04025805e80bb198c025c0230cbe012a00fc0230cbe198c00f8db10097157c289401f804e111c331803b07e2007c6db4023804e1984324865f0cc61934011803b00960174261805f0782111c0108db107e216e202fc2a907ea0fbc6d3405d809600ec011805d018602e202ec05d00461984331804d87225164026405d809600ec01180051b260fe46ca404b8cc61984025865f108e009a026c23d0099012e0118027009600ec1fb83eb000a1a6c02e86391b6608c411b8d891752360202ec0051b29012e02f8d6900ba012c6ac813701750176066803a80471924326805d004634bc26380aa8047197c331850f099e017401386610cbe198c1e783cd0076008c22383c11a5634a44f48325003a01bca12840080bb197c33180b71a5e143c25c8513004e1984331844700760f0402e8d30816f0014693865f0cc61a6c23a8d1f01c253049af8d1d050e34941358955007502ae32f86631649025e32f8663112502360fc8b0880a70fc401d404f87e60fdc6974027816e009c0028d311b2a013611b8d808097197c33184b90a1d00be34e869b0076030c957804d08ea2b6a013c0270076025c01d80050cc202dc6988d95018602e44bb915722aa126c25984b91b76357c01785b504623622017c193000a365406480530d3a192c324869b1b7a16ec1488445005e02ac56d86ed026655ba013c04f000a1984331869b040e25dc96883c908620232002c0270cc2197c698825505f6001410386b31a49009e0258027250e0302025c03b004e197c331804b1b660fbc757404b8cc600ec013865f07f20fc402540cd80ba07c2061c3f907ea36b2060c03b004e197c3318b250a1e02e66d583f71b6d025e0f9805d80ba20fc696405d87d20752025c50f1b6100be025811e804f017404b864f01721924061831706f20304092802f0d3a192c32f86630b7e12e4260856b1126009c6db8f5d016d030e02e83731a5201741bb8373018202e4017864b0c92030c25c85be8187359c32f8d9f02860292060c0b9012e017401786490c9e0c6c1b992788177197c05240b9812e017432f80b906f20c2c05d8d6f1abe029409b8d308177025c05c830b00ba0de4330865f003a029405b8005040e1acc6b18d55026e349205cc0970cc2197c6d0801d0172001412a40b98cc2197c103810e812f025c330865f04aa13d205bc6610cbe095204bc661000a081c32f80971b4235dc17d86b2812f197c192405d812e02dc002805c816f02dc32f83230cc2081c6bb863f09520d9c08e834f1b2d02de66c886c812f1924327865f012e0a8c150952a812f0174002943280bb197c3308255016d00be01786610cbe09d402e802f012d02de1948da0812f197c30f8d0f1b790176331802f0cc20bec30f8dbd13d6025c90e8d81016e0174161806f0fb61e8c3db8d6d07ba15bc122869d0d36185c30585f921de2ef466b8405074607fc21c82711625017602e86170c16342a05bc2fb0c3e36f433080b7017633f205bc2fb243a360412286630c3e36f44f582b50d3a1a6c161806f0fb61e8c3db83dd21de54c496f83a3017210146ed8438812f00bc17d861f1b7a0ad46c68097016e344468686670d4502de33080b7017735f467f40b78cc627ac17d865f058601bc3ed87e10f461ae4a9880b9017602dc12b83108177) (ReplayFast.packedGroup 6 0x2b342ba803301d900f603787db007a009419a80bb033d00963438311004a055a02dc68700de1f8435c87db05f62b0403081f5007a016c038831102ae021404c949d16f102663ad82df00750216a4e8fe280e30bec19a80bb02da308a02dc6870149011e014889080670b9c29580290a3e003c3008ac1076a166495f8aac80130024007808114d50026004800f2aee002400781b90631002653a800900de1f8435c82fb0066055ca4e90a88067002403787e10d720bec854949d23fd00a60198fb5005227d4019cf51001d00a60078de90052006453a801905f6021477c402980520bec8f787e10d7200cca4e91e48067576c0d64029801e37a40908028803b0074074800e803b149c00795a7001e018417d91ef0fc21ae400e9577137a011c34180b0803b003c0198060801f003c00e8296801f00740078157066a3102007c05b00e2027c007809905f647bc3ec9137003a1a1c06383351886029c13140c7a3de1f6489b801d0d0e0c4402180a79d360594063409985f600740e5801901323bd491c8c00813f00746054099803a310462195db15a101c600e94d900b601c400e809f04b2482a038c05b001201bc3f086b9003a0bec63f949d1901016e055801d1f4900f60c18168804b0bec27380a71f69007600e8463013100762c0800f003a01bc3ed87a300e207f40ab90690075007600e806f0fb61e8c2c483a301323bfc012803d138215744824025804a016c038801d00de1f6c3d181f50b1202a61d4803a80e302a40e3806f0fb61e8c03885d9004a016c0fa8eff027101c6012868701b201c460c40d981322f2408b40998586007409d809901b232ac0cf40d981ba02a6012808a813304ec04c806f0fb244dc3ed87b7004a02a4083866701b205441998c69263e0cac3c341518666319a06cc06f0fb600741d783bb01b1041e0548c850152009400e806f0fb61e8c2c090ef0666041a054cef500de1f6c3d1801d004a02a204cc01d00de1f6c3d1809903ea3bfc06e8ef8827703745f64099822e009446e80af004a03742c0809882733bd460b40dd807601bc3ed801d004a016c0fa95b301ba0cd482a4025807604e4161806f0fb6007408b813b004a054419a8c2d006a07f461083ab2b6505460a88025148e04e2012c13906860b0c03787db0f6e15c408b801d0f463bfc0fa90ef0746296401d9439027605ac51e8025147d05ae19a813882770b0c03787db0eea00ec65b81390f4600740b580f106960cd461081fd02763b820b5c2c300de1f6c09c801d06ad05461a1813882770e8cad94139858601bc3f0801d022e18140ab813902760b3c16d413b8586055c08b801d0c0a00a482e806f02ae045c00e87db0f4643bc1d1803d03ea1edc2b88a5910d504e6161806f0fb61e8c01e81f50f6e055c08b8571003a43bc1d18a5911d5045e09d81170632071c00e806f0fb61e8c77f81f500b617f409989f4822f0c640e3806f0fb244dc3ed87b70f460074178836b022e04e409d85711dfe07d402d94dd0cce1834a3f8787263e542c29c819503be101432384591f3d04ee08b91e48273045c56b83350051045e18c81c700de1f6c1a087a303f600f2088c5fd10be1e4c8ea819b0546112203ac00d007617ac2eb8ab107720efc08885fb00ea0c92088c3bf07720edc006803b0bd6175c5588575002a113c296811711fa121c0884117890604460888324821b17ec04780750645023e1db8575010235d42fd881b10ca455203ac575043a49f483e4063874e00ea01fc44f003314c4ad385310032023c0a18116803302dc0e58b31156e57e400c8035025200fc0678255064a34f4052403f83962cc4ad0885f08c601d47d791eb06120d7409d8138803302dc55b81cb2bf25684598810d003205445a48063007d054605b8531156e072cafc815100c601fa0b3c5fd00d9004e015801282cb3e9403787e10d720bec0b2949d188d0596012833515a60cd417d80a71755031e67a82fb018e029c67b41638c0a14bc036415fabda2612002c00512590576002839282ab00141804151800a25b20a7c0050535050e0029338827700145004139800a33c2099c0052685049600284a2823f0014a7540af800a02ba08ec005116d045e002873c822300145e7410f800a0ae207dc00518f503be00291d281db00149d540e1800a5472066c0051589032e00285b0819300140f540c1800a46ea051c0052539028600281e6812f001432e4089859a28f407b8a1080af07f451c404b800a4f1a008c047002202240078687007600242f583250192012c04b80a100ae144c051860114a657fc41740a3800a17ac1a18687064a547406089270b36204405140c1800a0d0ca8e893d12821a3c33387db0eda1dd44208915018224ba050c9470075012e04b8687008e022401d85eb00220c940fa800f128e27344e8897d00960d0405095531bee2522064c687064a00ec0048047099e13dc275888d17a60282061c341129103061d392e50182103c70940c1874e106205dc0f70bea1a3205cc03b031a322a023c04713ea02ec04480b9001d02ee0238011001e1a1c01d83b90a66239417d82f3034a45742428325108214440a59157191501b600286a0808f011c044800f00da02e63a0844e80db00ec17d806d0172055c04184f70d1e1f8435c94b102d502e603682fb157619b419a868b0682)) (q (ReplayFast.packedGroup 6 0xc286801f123600042ff81671076081c25f808102bd007e004805b0c52007c15f88451bae113a00fc00900b6007c001850d280e042c26789830c5e14e43e8879b0ab606ac03980830f82207c258851c80e7016c03a406f801200bc027891b000220ea02ec06f19dd016e004940700ba14cc02d405d8012501c02e406f811205ac0b68e4880bb0024067805b28d6115c95f887310d1016e00480cf2aea55cc3f495712ac500ae004800100b600aa026c17f00e638a2023d3bf001100f67439063046e4332019c00900ba0f02012c05d0013002406c401d80ee01ea004c0c7004a0244227801d001200d42888e70803b0024048803504aa007406e82070a22136200ecd870013031c00e8009017500a6294804c803715544e587ee8023018c8b0400980120cd40428028801303640638019066a0024131803d0022029c090806f22fe4cba008c0c7008e18a419a803d0012006c04e8139016204d401980ff0021027606c801904c6011c5608033013a03b430885d10cde45ac31585390f9214ac23487b70a36101444f8010813b027c031848102121df41708d6a8037031c023862901b20064147801a8137072444b40998a4a152428e408fa1c605f48724035abda02ecaf68035018d01ee03d85208113403c72381371f7d021e8ca8e3c810b03dc052404d88d214742a683d6804b006405d4015804a2132009c0150026013404c8569000501d619a8070809b013403a80618bfe0182040c02301be009405480f314e101d60268de9040e005400984bf1076009c1e0804f1ca241cc0338024809b0054009891b005e208402680e700e20d4c04d893a80e302240cf404d8026005404c831f06fe004c00a891b009a20541af8faf002a27d2026c383002a004c01780990006141c07883811e6e1f0445f40458c06021a00ac0f1002a568406880e1086a114a00bc4690a35005629880a3039614c407895a10032111cab2844d02f2217c8f581a1017e0ab403f40138026033c0e580ba802703c406780a5002a005c00987c0802f03c423180b4802b0054078939f13ca169200ac0f1019e02942af852d0ad6582c42c4013802a005c02283250025005e00b821d0cd6163c17e4015802a0952022c01513aa095200dc13903fa007406e4015802a0502009c013019900566f48017077255d4a5083bf003600540229571021a20ba022c5bd0c6a011200ac017002a078410f87b8808b15d483e8e248037005cabb8b9b1bd20ee4ab985fb294215d41df80811036081496c81e100ea08cc11a821d015a023c7a0854f025e18d47318101211a041a00bc017009a011400d805babda05bc02781b3000233ec68189e71b9630fa026c02f003627540b7804f19fd01160b7802f008a2f8c000802a808b006c0179407009e01140008c7d066630fa022c44f077233fa015c16f009e2f7a00dc017019e011200bc16f01d9004e6b88503091a15a405293ef009a03b40098017003604ac341813c802735c400a85030ad2123405293ef009a03b4943802b00e204e404e84830a5a016c22383c500260e5c0958125062641f202dc0a527de279402d80132bf204a2038cde90772087c543404d8a0615a42468d71014a4fbc4f292870a5a013400781391bd201c40bc8117010a3e2a09ec5030ad212346b880a527de27949438483005604f41df8141809e04e209ec569002a00c407580970aea04e41e2809d088e016e218827902ee016a015c02b062a04aa066c13d002a35c405281411d1a014c87a8391250e452c1ef80cd0c0e13040b94141827a00546b880a50a5a05940ba8e8b07224a1c8a583df08c2033430384c1030d03362308ba5273e158c19880cd151d04f66b880a50a5a3a4409e90ff1bc205042b18f91090e061e454851a827b3a447678d71091a029409e8f90830b143c561869480770ffc01d4183880600ea0bec3eb00750196032803a82eb0fb401d406780ce00ea0b7c5d7007505b61f4803a82d70fdc01d416989da00ea0b2c3f90075045e1e9803a813f139401d409d8bb600ea030c09d0101011e04f8116807f518404040258b02203a00ec01d013e0c4200ec01d0096018200ec01d0272009401d401d803a027c05d803f01b100765608047003900962ed80250752323c008415183a200ea09dc001013d02866f282351ecd01260508048813f0364048c0c70103020422380810bfe0244975856700d902460408f47089a024416785ff0102006422688f7064a244c7bf91b881032f2401d80a50a26224c04080990216019c6fa40818bfe2f24449851300da029401d8081016e232c04f80671d49011e19c804680a301b402881751d6e4e9a004c00927c104e600483d082430024aab41178012350a083c009041503b60048ab081bb002435940d980122d52063c0090e2502ee00487d48163002462240a78012388a04fc00913d1026600489ce810b002448c4071801233e2037c009185d01860048b7680b7002454d404780122cfa01ec00918a500ce0048c1a80530024612402580122efa00ec009144d00460048184801f172401d40098012003c33c8009003a3ed2004c011004a2384004802500de1f8435c82fb1c365274473402580520024007804700b61b3c0198025008500ce00780290012011c02d806f0d9e00f40fa80611f6a1f8435c82fb03f20bb419a80b1197e) (q (ReplayFast.packedGroup 6 0xb418f8b50810f0024167802d063e3cfc17c405980b2007c013952480b3021c02c801e810f14ac01f4027810e009c56a809c810f021c02d8d5b003d009e04e808700b602844e38027147202dc085883b0121028600f81fd066a067c013c02f00ce3944004802f00b6009c314802d063e097c0038781257e339a04ec1cf004f016c04e80190216029401383c1002600bc7cd80910029027602d80a5004e0f040098087040e015c01780a1002a41ca013c09d004e00240538002813b0024001809d014f180c065409d80260272052c8410149009e0438026814b00240b18013010e007c103802f00ae02841a0838480af007c02d8056810f007c04380f700f10286004802d12220c7c02d8f73021657d40e58cee810f007c19a808700f2028405b801904c618a465940a180b6025a043c009003e0d0400184cf010e244404e894b12ae00bc22d847b0ef21ae4a4e8950813b0024001802d1222007c1a0831f00b600bc033809d039614c45308df90abe4e6c0398ec322aa2ab45a48e8300fe2afc1b982f4813b016c0858df8810f01e402d8087012f042c048c02f00ce37e2043c009003e18a4001802d063e133c55d82e31e1a113c56a8fa4808b0f8c0224085a4aa007a022d06720ca05f4721402d80b600b40858045033e01c403d407984d2007a022c335003d00b60048091008a0e0c01695fe808b01141c18873005b00243b5800900b601e40168087001200048dc820700ce390a016c09707060dfc0fa8085005a04ca04bc0090123016c043c1cb295501e6004800100b60f0400a807920ca00dc042c5ff237203bc5da407980124efc00082070f1e3a241678ffc805b002416982a311aa501c8d0402780b6030c00fc009004e007c02d800301061434009802d0216021418f80790782457c000812b00ce37e46ef802f1726046459340798012000c02d802d0216007c28680130106019c6f780090106019c0018085063e1a4402d802d0216007c28680131bf205b46f883e3023a06041018078810b002402d802d0216007c001850d0026020c03dc0671bd500b6004801f00b6000c28680270a6200b48ea80a32bfd00b6004801f00b6000c28685310396004c0418027063e298493b804d005a29ec03d80df0002330a016c009004e007c02d80030a1a004c0e58531063e49dc016804d14c2020c0438075010a0aac03c40878012009c00f805b0006143400981cb0a620c7c93b804d14c2020c0008079804e007c02d804f00ce2dc45c68b7f1646018c03c408580ea013ca528ba6809b002402d80031af6526c0268b49047100b6004831f003e016c0138629005a01ec03a82ab294a0a94a4d8ff1044101ee004801f00b6000c2868531063e29840e580190106009c3e080730f5e00e65a495ff00fd00b6004801f00b6000c2868531063e29840e580190072020a013c009003e016c00180270a6e02dc01680830a1a072c022831f14c22b5401cc207005e33bc01c84a900ce046470a4045801204449b8402d8012020c01380b70ed62b545d3802d1569009e004807b004e007c0228a070c02501ca168087055d011603d8027003e23bc0049407008901ee00489c9003e058404180672896002400f805b00061434009810b022e0f8c6f8406b809e4f0a013c00900d6007c02d8003004e1432035c083009e002400f805b00061434297809100d601ec01180848123375c004408580b63a5203dc009003e016c001850d0026133c0ab90ef0f421ea489b86f70eba1dec2408b7b1712019c338860d028a00ec25386a680d7002400f805b000614340098b93170a116c01194cd02ad00b6033804f193a081c72840298a52059a00fc00900d6000c01484b5097212c404185070cfa126c02d8067003e501c40f8eb31d86113c3c08441082a049c8d9802d01d637e404b807b140a3aa41c380850b360f6c3a587612b524dec75d4085801200a4a0380030a0e020c00f806700d61e04093844f236637e433e84b101d6025c8b8807b8012501c33e805b0aea180407d916f1cca20cc10a80e6803f0024000808300ce01ac0018029096a12c402d9407103e007c5bf851d0a520f045b880631d51007e00480010106019c02d801f0ed60f0406f8ea8803f002404180670006141c02d810b006637e4754801f0a52037a035c009000600a425c84b10a0e010c04184cf00b6501c40f804f02de00bc03580011746046c08f808500f620ec0d880911fe502160048003096a12c43b584130a4501ae03a8ba70236052a014c02900d60212048c0090f321bd40418003099e019c0a4408580520024a03808501ae21a2042c0090006141c042838108ae0024a0380030a0e1dacab9957506d1021600480030a0e21cc3b5845080e7016ca54406b8012000c28387e90ed64afa014c0090006141c041805b021601ac01480671bf21fa4294801e8053002404180030a0e00a403583790356016c085806700de01cc16a406b8012020c00185070086016c08587c1006601ec0d8806f00d501ee004804f005e287c0008a2480d7378c0b5806a80670024001850700b600cc217842d00d900a602d810b27de00240018507146e03543f48ec9005101de0278ba680eb05bc0178bae80830104050407380120c7c0398de31c7e08d48cd8f5480e7002418f8379146e1ee411c401f80b601bc004806d00b6) (ReplayFast.packedGroup 6 0x4afc06787e8811f06d423e92f0807f0cec01f40798c2e482c03c40819a6e37e203cc61700f200f4004808f002605a4033808102de166c75f93451d861a9474e80450182455a040c08f002605bc308859b013201bc04080f700ce3acc2d18117014e03647328df9295205c411140998132019c0b78eb3011e04ec00986170b4602b4033816f0046055c0fe95b30481026630b8078811f185c03c8035014e045c0b7859b00ce01ee1f18eb280cb008c009403f866a00fa003c27d000d014e0aa8006809b043c0034047860a001a022c2ff000d00f605f8008802b001c1788014806700cc065811b016e03b2019cd35019500ae410807101ea0d34001400d81ee004a004c015000f0024019802b027600340958007008e2a4441c402b805600ce05d80528057003409680c7018a4d1c04c8780804f06ec19f81430a56286a006c047004e0034015844f027600cc10384ad01c100ce013802b197620e2015c02b019e0032015c00d004e00ac0b88226805702dc02b882e801b011c013802b0166089c0068873105d00360198047005602cc113800d004e021c01a813b0f2e467c01e8035018e0f8c043848d07c20544022808f01ae08b4032402b808e031c0198027006a01ec026848d091600ac05c407b804e115a026c027010e00f69f780548067011c019883301ce036c10a800d0fee204c408803c8067042c03d88be804f031c066804d030a03341f180c7009a009c01980e71066037c06680ff02f6439410a828a81ff031c0268027021622d408a919f023900ce063804d004e042c06f8f89233e047406683e31f163cd49f780830abe3e3c253803281bf03341f180c7009a009c06d810b019a3cd47c5855f0ad23e3c9f784a70066020a06dc82101ce0d3c07d8003037e004a047c08f1d0d01967038e8f1cf23a2c1b784a7014d009e063815b009a03342af856900ca009c07f80df00ce4fbc8168e072736129c8aa8e8a804f009c74390e302d643b2032c0c70ad2157c01380cd0aa24a1c08f93ef01be3a1c7eb90eb1f124394812806501b6129c0a987ba823f031c02694a91af60574023822510710436061810d018d024e0118063012500de08f80368007000c0f6411f8006290a045c0030115047600192ac8237000c92d41198006565a05ec003017904460018260821b000c52f410980065532069c00301a5041e001862480134c8c004410180063a5a07fc0030fd503ee00187c281e7000c30d40ef800629d2076c003063103ae001893681c352ac00440df800620a206ec94f00110366488800881ab0024001950081a3000ca0f40cf8ed60022066d3b70011032e9348008818f1a6400440c38d26002205fc67f001102ee33e8008816b19ec00440b18006295a056c00318fd02a60018bfc814f000c65340a58006318a050c00314a102760018b448127000c632408d8006284a044c00305b9021e00181d2810b000c49540818006268a03cc003134101ce0018b4e80df000c5a9406980062d32030c00316ad017e0018bf680b7000c52e405980062c5a02bc00305ad014e34a800880a3000c551404d8a120022020c00317e500fe0018bf8807302dc0bf806d012609ea019c003024500060018009005e2d4c0278001169900b60b480230305009e0018360803f000c8544019800623aa00ac0030641004e5f680038012016c009810b002a007c00c80012b9600fc1678087013a08e441d80030a520202001c00900b6004c00a801f00320b3c001810b010e572c04e823900de01842868033004d007e004801500b6004c0858003003e000403095cb059e021c2868033013a08e441d806f0046009e85590d904623aa200fc01f0686009c00988e3003d00560048013004e00540008a0a8033016c009802701090056009801f0f9e0054103805b0026042c00c806f02d6379200cc20700b6004c085802d003d0056103805b0026042c00f801500721d9400c802d838a3dca00cc009003200b402d801302160c7c0378041047a47cc7b5403980b6004c0858f6d00de41ca00cc05b0026042c6f2806f1ca1005600987cf003d004e004802d063e007c02d80511222006429881cb14c20054033801300021dac1e082070072382c04484a90232053201cc009005a014400c80130002081c3b5801500ce015c298831f1222298400f8063004604fc5ea804d1995004e0048051002a019c02b802d0a620c7c4888a610032009c00f80131082081c01c802317c22c2402f8cf2809b04646ff4039801200b402880190006004c42082070a6201a400a8067063e244453081cb004e007c7548089009e0232009c00900a200540338057005a14c418f81cb00320384009804d00a6018c6f78073155a00e2029c0510032009c579801e802b014400c8027003e254c004802d00a2072c00c801312220c7c02d80010ed60f041038037002a3db48398e47273601cc029823522aa2d24823405780a2006400f805b01860024028801900b2000402b802d040e1dac02d83c10a620c7c4888a610396004c033805d1bca4e6c8aa405980a20064013801f00b62bea028c00900a202dc3b58027192d014600480a1003e01e407b8059026a113c02880011f49028602d844f00f21b3c028c009000200b402d95cb059e021c12f8007013a01441ba91a513f1014616785ff2b960144975409d8012)))) (q (q (ReplayFast.packedGroup 5 0x5200bc01d00e1005600e8011000a0d3400c80f10f8227946a380708023007400c80f1177a0184410853100ce0b040088033006e00e402b4011977a00bc5ca8bb3022e01ea002c015003a00640088043001202fc00b8bbd170a01bc2748031036a2e4c03380c30036009401e804f174e15d47188045008e001201ec0110032002400b8067003603c40034025977a2ebc03a80790c3e40f200dcbbd0066041c5d7807500f23b1200bc01d003200440218017002603d4274801b0005005e00b802480633ccc098932a802f00740088043002e2e2403084e90035005e00c8011008603c40188017007a1fbc29584690a72147428d931702fe04647d3403d808606dc01e4017806200440218671002e00f6053801b8582023a00bc66f0062005c00d4031801202fc0244017802214e42958469002e00c401980d3023204240268a488063006400880f1262e05fa00dc01d0032004402180f1006206ac0da934100260274031801a8063010c2ab879f0e8600c403980332682113a018c2c106e100460088c97004b015c033802f00a20aec7424011803a036400c80f1006200445c98b7b014e03d40128a1a8063007400c80f1177a018441080258a62026c033802f05823a1474e82a30111004600e801302ae0074338801901e2004498f86a912362c9c8898033000e37dc03b401189ae1fc43fa87750d72012c008821116e9006600e803d003203bc01f8049006200040338053012e0074033802501020102029c01d0012010c37c844f10e64afc05e852b06a9012626780c2806303bc1608049006257fa01fc03f0032015c028803f00ae0122028c051057e00da01fcb870033006401f4041803a004c75480b70125009600e80911bee042a00cc01d0082002405f80c30676004c06c80a7004a0cd439287790ede014c00c80ec80a7007404b401980320074009808b003a14c4031841f2bfe3fc42b4807d190e05fc13f94a904b90106077844f01da0cd419d802500330064074805f012a0102024c2c1006f019c0178e84806b0074009402586760092018c01d005e019c742809100ae02dc0854025866a02a200ec01d001202fc06e820c803b00242318527003a04340438551017e00d401288d70f2e070c22b8ead034e1144770813b216e10440248151006e040c0828f930062032418e40378aa202f407581fd066a01740cf40258a4e154401280a310e5009601a8bad24ce16942318551006e038c012891d245a05643c0807f2816014c31c4037975a22a47704025806a2eb493380090b4a27942318527021a021c2a880bf091a05440a78025089e0124256803700ba0152043c551010e) (ReplayFast.packedGroup 4 0x40218083036a00aa006c33d000300340008069027601bc02b80510105005603380828003007400080130046003408085890f521d7404180670059003e2b7800f00f2045c2c1932d0b4d0036002801d00d20034030801302ae013c01190ef0f461f2400a950300dd005600e806902ae013c009802321de1ea43bd8019019601cc06880148033007400984cf01560234af28082802b0074034804f0026008c2ff90ef0f521dec3d087910ae219dc02c80bf0186020c26795e500da14ac046400d803a004c0028069001a01cc04180cb099e055c008c04f0046019c87794e30305003615a801d00d2004c041801d0b96166c01180671d5253d41e084311c71001609d800380aa0074001800d0031000e00180d9008600640788011000a06ac0da806f089e4d0400d4005803a004c00180d9008600142748015003e0094019802f0057019c71d402582ae183430f8a45225609cc81e4015802a2ef2008c01d000a009400c4003803a004c002800300860044015806f00c20664268402b800a004400f8003008606d4002834d167a03f40ab4011972a029c1a68b32800700240088005000600bc00a40258056004a001c011000a000c00ac0e500dd000e00e8019002a004c07a80670006006c05b8df70782010200dc05700a1005605f80c30ad2)) (q (ReplayFast.packedGroup 3 0x1e07980ed00020d0c00e80130156027c02d8011010900060028007219e0002003c003003a001c027800917122ecc011856f0016020c0b48d9d003a2e24af2800c801700740048b890046000455c8015009e01ac00580208013001c088801700f219bc004808300ce02fc000804f06da00d401181691dc6003c98487a90de61d5c3f8877b028e00ec353847902260f3429c8213004d005e00e80790ade013c9b987f10f4601942c1400d815628a2003c01d001a055c06584cf009e006406c808300ce001c5548aab004650da003c01d016a020c06a8033000238ec05781af1452042c0038df9069a005a00cc04f0066) (q (ReplayFast.packedGroup 1 0x1c00180010012002c1a180a0801700740798013000203ec09a4009815e03b2003c44f01e6000400380a501da002405580b08013007400980f90269) (ReplayFast.packedGroup 0 0x280010676001c0148002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32189 : (runProg 6 (evenMask 217) (s32189,get4 s32189 0) p32189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h68 h76 h84 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u76 76),Z7309,(R u1 Z4 1)⟩,⟨Z897,Z4927,Z897,Z897⟩,⟨(R Z1843 u40 40),(R (R Z5522 u93 93) u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u126 Z2815 126),(R Z6751 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z262,(R (R Z4298 u90 90) u117 117),(R Z7566 u116 116),Z262⟩,⟨(R Z1124 u94 94),Z5022,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5640,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R Z6835 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z466,Z4666,(R (R Z7768 u28 28) u116 116),Z466⟩,⟨Z1369,Z5280,Z1369,Z1369⟩,⟨Z2268,Z5855,Z2268,Z2268⟩,⟨Z3446,(R Z6936 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z705,(R (R Z4812 u76 76) u127 127),Z705,Z705⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5377 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,(R Z6394 u116 116),Z2560,Z2560⟩,⟨Z3718,Z7107,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4032 u76 76),Z7422,(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4947 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1951 104),(R (R Z5547 u93 93) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2874 u103 103) u117 117),(R (R Z6769 u28 28) u68 68),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z298,(R Z4367 u127 127),Z7598,Z298⟩,⟨(R u71 Z1161 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z5675 u100 100),Z2198,Z2198⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6856 u68 68),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,(R Z4732 u127 127),(R Z7830 u116 116),Z519⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5320 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5962 u68 68),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3525,Z7009,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4834 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R (R Z5402 u90 90) u127 127),Z1706,Z1706⟩,⟨Z2623,(R (R Z6562 u28 28) u116 116),Z2623,Z2623⟩,⟨Z3775,(R Z7156 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,Z7490,(R u1 Z42 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4972 u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1995 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6795 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4415 u93 93),Z7639,(R u7 Z335 7)⟩,⟨(R u20 Z1200 20),Z5216,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2233,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2233,Z2233⟩,⟨Z3351,(R Z6880 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z561,(R (R Z4750 u76 76) u127 127),Z561,Z561⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2418,(R Z6094 u116 116),Z2418,Z2418⟩,⟨Z3618,Z7053,Z3618,Z3618⟩⟩,⟨⟨Z784,(R Z4857 u76 76),Z784,Z784⟩,⟨(R Z1759 u100 100),(R Z5418 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2664 u116 116),(R Z6714 u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,Z7211,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4259 u90 90) u93 93),(R Z7520 u116 116),(R u20 Z157 20)⟩,⟨Z1077,(R Z4990 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R (R Z5597 u100 100) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6814 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4543,(R Z7730 u116 116),(R u65 Z415 65)⟩,⟨Z1235,(R Z5248 u100 100),Z1235,Z1235⟩,⟨Z2251,Z5772,Z2251,Z2251⟩,⟨Z3412,Z6898,Z3412,Z3412⟩⟩,⟨⟨Z657,(R (R Z4788 u76 76) u90 90),Z657,Z657⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5357 u90 90) u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2487,Z6262,Z2487,Z2487⟩,⟨Z3663,Z7075,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R Z4884 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5496,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u20 Z2681 20),(R Z6732 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3862,(R (R Z7255 u28 28) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3996 u76 76) u93 93),(R Z7393 u116 116),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4932,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1877,(R (R Z5527 u93 93) u100 100),Z1877,Z1877⟩,⟨Z2825,(R Z6755 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4304 u90 90),Z7581,Z269⟩,⟨Z1129,Z5037,Z1129,Z1129⟩,⟨Z2173,(R (R Z5659 u100 100) u117 117),Z2173,Z2173⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6840 u28 28) u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4691 u127 127),(R Z7792 u116 116),(R Z488 u76 76)⟩,⟨Z1374,Z5300,Z1374,Z1374⟩,⟨Z2280,Z5860,Z2280,Z2280⟩,⟨Z3471,Z6946,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4816 u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R Z5381 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6442 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3729,(R Z7128 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7446 u28 28),(R u65 Z30 65)⟩,⟨Z969,(R (R Z4951 u90 90) u127 127),Z969,Z969⟩,⟨Z1959,(R Z5552 u93 93),Z1959,Z1959⟩,⟨Z2878,(R Z6779 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4376 u93 93) u100 100),Z7609,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5198 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2208,(R Z5688 u100 100),Z2208,Z2208⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6861 u68 68) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4737 u76 76) u93 93),(R Z7849 u116 116),(R Z541 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5326 u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z5990 u28 28) u68 68),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3564,(R Z7036 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4838 u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z5406 u90 90),Z1724,Z1724⟩,⟨Z2635,Z6606,Z2635,Z2635⟩,⟨Z3782,Z7185,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4192 u90 90),Z7497,(R u65 Z68 65)⟩,⟨Z1038,(R Z4976 u93 93),Z1038,Z1038⟩,⟨(R u104 Z2071 104),(R Z5579 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2949 121),(R Z6799 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4448,(R Z7671 u116 116),(R u7 Z340 7)⟩,⟨Z1212,(R Z5224 u93 93),Z1212,Z1212⟩,⟨Z2239,Z5715,Z2239,Z2239⟩,⟨Z3359,Z6885,Z3359,Z3359⟩⟩,⟨⟨(R Z572 u28 28),(R Z4774 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1553,(R Z5343 u90 90),Z1553,Z1553⟩,⟨(R u109 Z2431 109),Z6134,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3642,(R Z7058 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z799,(R Z4863 u76 76),Z799,Z799⟩,⟨Z1763,(R Z5429 u93 93),Z1763,Z1763⟩,⟨Z2669,(R Z6718 u68 68),Z2669,Z2669⟩,⟨Z3827,Z7220,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,(R Z4264 u90 90),(R Z7525 u28 28),Z163⟩,⟨(R u30 Z1087 30),(R Z4997 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5605,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3020 57),(R Z6818 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4570,(R Z7737 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R Z5254 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,(R Z5782 u127 127),Z2255,Z2255⟩,⟨Z3424,Z6905,Z3424,Z3424⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4793 u76 76) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5361 u90 90) u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u104 Z2498 104),Z6318,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3670,Z7083,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R Z4892 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R (R Z5509 u93 93) u100 100),Z1821,Z1821⟩,⟨(R u20 Z2685 20),(R Z6737 u68 68),(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3868,(R Z7276 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4006 u76 76),Z7407,(R u1 Z18 1)⟩,⟨(R u20 Z919 20),(R (R Z4938 u90 90) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u109 Z1902 109),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2830,(R Z6760 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z289,(R (R Z4312 u90 90) u127 127),(R Z7588 u28 28),Z289⟩,⟨(R u7 Z1139 7),(R Z5041 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R Z5666 u100 100),Z2183,Z2183⟩,⟨Z3107,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4702,(R Z7801 u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨Z1379,(R Z5306 u127 127),Z1379,Z1379⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5865 u117 117) u127 127),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3505,(R Z6957 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R (R Z5386 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z6506,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,(R (R Z7135 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4067 u93 93),(R Z7459 u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),Z4959,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1963 104),(R (R Z5558 u93 93) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2907 104),(R Z6784 u68 68),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4396 u93 93),Z7615,(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5203 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2219,(R Z5695 u100 100),Z2219,Z2219⟩,⟨Z3323,(R Z6866 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z547,(R Z4741 u76 76),Z547,Z547⟩,⟨(R Z1473 u61 61),(R (R Z5330 u90 90) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2390 126),(R (R Z6022 u68 68) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z7040,Z3572,Z3572⟩⟩,⟨⟨Z771,(R (R Z4843 u76 76) u100 100),Z771,Z771⟩,⟨Z1734,(R Z5410 u90 90),Z1734,Z1734⟩,⟨Z2656,Z6638,Z2656,Z2656⟩,⟨Z3789,Z7194,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,Z4211,Z7508,Z88⟩,⟨Z1047,Z4980,Z1047,Z1047⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5585 u93 93) u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z2955 121),(R (R Z6804 u68 68) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4486 u100 100),(R (R Z7695 u28 28) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1224,(R Z5229 u93 93),Z1224,Z1224⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨Z3376,Z6889,Z3376,Z3376⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4780 u76 76) u117 117),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1562,(R (R Z5348 u90 90) u117 117),Z1562,Z1562⟩,⟨Z2454,(R Z6162 u116 116),Z2454,Z2454⟩,⟨Z3649,Z7065,Z3649,Z3649⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4867 u76 76) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1771,(R Z5451 u100 100),Z1771,Z1771⟩,⟨(R u20 Z2673 20),(R Z6722 u68 68),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3831,Z7227,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4274 u90 90),Z7542,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5002,Z1105,Z1105⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5616 u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3030 57),(R Z6822 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,Z4598,(R Z7741 u28 28),Z440⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨Z2259,Z5800,Z2259,Z2259⟩,⟨Z3430,Z6920,Z3430,Z3430⟩⟩,⟨⟨Z689,(R (R Z4797 u76 76) u90 90),Z689,Z689⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5367 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z6346,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z7091,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),(R Z4901 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5514 u93 93),Z1828,Z1828⟩,⟨Z2735,(R Z6741 u68 68),Z2735,Z2735⟩,⟨Z3882,Z7293,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u76 76),Z7416,(R u65 Z22 65)⟩,⟨Z935,(R Z4942 u90 90),Z935,Z935⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5539 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2848,(R Z6765 u68 68),Z2848,Z2848⟩⟩,⟨⟨Z294,(R Z4356 u117 117),(R Z7593 u28 28),Z294⟩,⟨(R u7 Z1146 7),(R (R Z5053 u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,(R Z5670 u100 100),Z2188,Z2188⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6852 u68 68),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z503,(R Z4716 u117 117),(R Z7817 u116 116),Z503⟩,⟨Z1390,(R (R Z5315 u90 90) u100 100),Z1390,Z1390⟩,⟨(R u109 Z2336 109),(R (R Z5871 u117 117) u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3519,Z6978,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4826 u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5398 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),(R Z6538 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3760,Z7148,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4076 u100 100),(R Z7472 u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z983 20),(R (R Z4967 u93 93) u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1975,(R Z5569 u93 93),Z1975,Z1975⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6790 u68 68),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4407 u93 93) u117 117),(R Z7628 u116 116),(R u71 Z327 71)⟩,⟨Z1186,(R (R Z5207 u90 90) u127 127),Z1186,Z1186⟩,⟨Z2224,(R Z5699 u100 100),Z2224,Z2224⟩,⟨Z3335,(R Z6871 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z553,(R Z4746 u76 76),Z553,Z553⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5335 u90 90) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2401,(R Z6062 u28 28),Z2401,Z2401⟩,⟨Z3603,Z7046,Z3603,Z3603⟩⟩,⟨⟨Z780,(R (R Z4847 u76 76) u100 100),Z780,Z780⟩,⟨Z1755,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z6698,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3805,Z7203,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4248,Z7514,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4985,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,(R Z5592 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6809 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4508 u100 100),(R Z7710 u116 116),Z387⟩,⟨(R Z1231 u84 84),(R Z5233 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2247,Z5754,Z2247,Z2247⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4784 u76 76) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1574,(R (R Z5352 u90 90) u100 100),Z1574,Z1574⟩,⟨(R (R Z2479 u40 40) u64 64),Z6202,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3654,Z7071,Z3654,Z3654⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4872 u76 76) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1790,(R Z5472 u127 127),Z1790,Z1790⟩,⟨Z2677,(R Z6727 u68 68),Z2677,Z2677⟩,⟨Z3858,(R Z7249 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4291 u90 90),Z7561,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5017 u117 117),Z1115,Z1115⟩,⟨(R (R Z2157 u46 46) u58 58),Z5636,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R (R Z6829 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,Z4616,(R Z7753 u28 28),Z459⟩,⟨(R Z1363 u28 28),Z5271,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2264,Z5814,Z2264,Z2264⟩,⟨Z3439,Z6925,Z3439,Z3439⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4801 u76 76) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1649,(R (R Z5372 u90 90) u127 127),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z6370,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,(R Z7097 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z875 20),(R Z4923 u93 93),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1838,(R Z5518 u93 93),Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6746 u68 68) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3895 u76 76),Z7298,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3985 u76 76) u90 90),Z7316,(R u1 Z5 1)⟩,⟨Z909,Z4928,Z909,Z909⟩,⟨(R Z1844 u40 40),(R (R Z5523 u93 93) u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 Z2816 126),(R Z6752 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z265,(R (R Z4299 u90 90) u117 117),(R Z7568 u28 28),Z265⟩,⟨(R Z1126 u94 94),Z5024,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R Z5642 u127 127),Z2164,Z2164⟩,⟨(R u121 Z3059 121),(R Z6836 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,Z4668,Z7769,Z473⟩,⟨Z1370,Z5283,Z1370,Z1370⟩,⟨Z2269,(R Z5856 u127 127),Z2269,Z2269⟩,⟨Z3447,Z6937,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4813 u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5378 u90 90) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6398,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3722,Z7114,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4038 u76 76),(R Z7442 u116 116),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z4948 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1952 104),(R Z5548 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6770 u68 68),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4371 u93 93),(R Z7603 u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5195 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,(R Z5678 u100 100),Z2200,Z2200⟩,⟨Z3230,(R Z6857 u68 68),Z3230,Z3230⟩⟩,⟨⟨Z535,(R Z4734 u76 76),Z7831,Z535⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5970 u68 68),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3528,(R Z7014 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R Z4835 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5403 u90 90),Z1712,Z1712⟩,⟨Z2632,Z6570,Z2632,Z2632⟩,⟨Z3776,(R Z7168 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4112,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4973 u93 93),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1996 7),(R Z5574 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u93 93),(R Z7641 u116 116),(R u7 Z336 7)⟩,⟨(R u20 Z1201 20),(R Z5221 u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2236,(R Z5705 u100 100),Z2236,Z2236⟩,⟨Z3352,(R (R Z6881 u68 68) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z564,(R (R Z4768 u76 76) u90 90),Z564,Z564⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5340 u90 90) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2423 u45 45),Z6102,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3619,Z7054,Z3619,Z3619⟩⟩,⟨⟨Z787,(R Z4859 u76 76),Z787,Z787⟩,⟨(R Z1760 u100 100),(R (R Z5419 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,(R Z6715 u68 68),Z2665,Z2665⟩,⟨Z3824,(R Z7213 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4260 u90 90) u93 93),(R Z7522 u28 28),(R u20 Z158 20)⟩,⟨(R u30 Z1078 30),(R Z4992 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5601,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6815 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R Z7733 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5249 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,Z5777,Z2252,Z2252⟩,⟨Z3413,(R Z6899 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z663,(R (R Z4789 u76 76) u90 90),Z663,Z663⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5358 u90 90) u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u104 Z2489 104),Z6294,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3665,Z7078,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R Z4887 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5500,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u20 Z2682 20),(R Z6733 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3863,Z7261,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4002 u76 76) u100 100),Z7398,(R u1 Z14 1)⟩,⟨(R Z915 u90 90),Z4934,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1893 u45 45),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2826,(R Z6756 u68 68),Z2826,Z2826⟩⟩,⟨⟨Z270,(R Z4307 u90 90),Z7584,Z270⟩,⟨(R u7 Z1132 7),(R Z5038 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,(R Z5661 u100 100),Z2175,Z2175⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6841 u28 28) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4692 u127 127),(R Z7794 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨Z1375,Z5301,Z1375,Z1375⟩,⟨(R Z2289 u100 100),(R Z5861 u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3472,Z6948,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4817 u76 76) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5383 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2592,Z6446,Z2592,Z2592⟩,⟨Z3750,(R Z7130 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u90 90),(R Z7449 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z4952 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1960,(R Z5554 u93 93),Z1960,Z1960⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6780 u68 68),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4379 u93 93),(R Z7610 u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5199 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,(R Z5691 u100 100),Z2209,Z2209⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6862 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4738 u76 76),(R Z7851 u116 116),(R Z543 u76 76)⟩,⟨(R u30 Z1449 30),(R (R Z5327 u90 90) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z5998 u68 68),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3568,Z7037,Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z4839 u76 76) u100 100),Z758,Z758⟩,⟨Z1726,(R (R Z5407 u90 90) u127 127),Z1726,Z1726⟩,⟨Z2651,Z6614,Z2651,Z2651⟩,⟨Z3783,Z7188,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4199 u93 93),(R Z7499 u116 116),(R u65 Z69 65)⟩,⟨Z1041,(R Z4977 u93 93),Z1041,Z1041⟩,⟨(R u104 Z2072 104),(R (R Z5582 u93 93) u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2951 121),(R Z6800 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4452,(R Z7683 u116 116),(R u7 Z342 7)⟩,⟨Z1217,(R Z5225 u93 93),Z1217,Z1217⟩,⟨Z2240,Z5719,Z2240,Z2240⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4775 u76 76),Z599,Z599⟩,⟨Z1554,(R Z5345 u90 90),Z1554,Z1554⟩,⟨Z2434,Z6138,Z2434,Z2434⟩,⟨Z3644,Z7059,Z3644,Z3644⟩⟩,⟨⟨Z800,(R (R Z4864 u76 76) u117 117),Z800,Z800⟩,⟨(R Z1764 u100 100),(R Z5431 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u20 Z2670 20),(R Z6719 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3828,Z7223,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4266 u90 90) u100 100),(R (R Z7529 u28 28) u116 116),Z194⟩,⟨Z1088,(R (R Z4998 u100 100) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z5607 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R (R Z6819 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R Z7738 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5255 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,(R Z5783 u117 117),Z2256,Z2256⟩,⟨Z3425,Z6906,Z3425,Z3425⟩⟩,⟨⟨Z679,(R (R Z4794 u76 76) u90 90),Z679,Z679⟩,⟨Z1606,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1606,Z1606⟩,⟨(R Z2503 u128 128),Z6326,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3671,Z7084,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z851 65),(R Z4896 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z5510 u93 93),Z1822,Z1822⟩,⟨(R u20 Z2686 20),(R (R Z6738 u28 28) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3875,(R Z7288 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u76 76),(R Z7409 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R Z4939 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5532 u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2833,(R Z6761 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z290,(R Z4316 u93 93),(R Z7589 u28 28),Z290⟩,⟨(R u7 Z1141 7),Z5048,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,(R Z5667 u100 100),Z2185,Z2185⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6848 u68 68),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4704,Z7812,Z493⟩,⟨Z1381,(R Z5311 u127 127),Z1381,Z1381⟩,⟨(R (R Z2294 u76 76) u100 100),Z5866,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3509,Z6960,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4823 u76 76) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5387 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z6518,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3757,Z7141,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z35,(R Z4068 u93 93),Z7460,Z35⟩,⟨(R u20 Z977 20),(R Z4962 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1965 104),(R Z5566 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2908,(R Z6785 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z321 71),(R Z4399 u93 93),(R Z7616 u116 116),(R u71 Z321 71)⟩,⟨Z1177,(R (R Z5204 u90 90) u117 117),Z1177,Z1177⟩,⟨Z2220,(R Z5696 u100 100),Z2220,Z2220⟩,⟨Z3326,(R (R Z6867 u68 68) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4742 u76 76),Z548,Z548⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5331 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2391 126),Z6030,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,Z7042,Z3575,Z3575⟩⟩,⟨⟨Z774,(R (R Z4844 u76 76) u100 100),Z774,Z774⟩,⟨Z1743,(R (R Z5411 u90 90) u127 127),Z1743,Z1743⟩,⟨Z2657,(R Z6646 u116 116),Z2657,Z2657⟩,⟨Z3793,Z7198,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4231,(R Z7510 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z4981,Z1049,Z1049⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z5586 u93 93) u127 127),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z2956 121),(R Z6806 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4488 u100 100),(R Z7703 u116 116),(R u71 Z368 71)⟩,⟨Z1228,(R Z5230 u93 93),Z1228,Z1228⟩,⟨Z2244,Z5744,Z2244,Z2244⟩,⟨Z3378,Z6890,Z3378,Z3378⟩⟩,⟨⟨(R Z625 u45 45),(R Z4781 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1566,(R Z5349 u90 90),Z1566,Z1566⟩,⟨Z2461,Z6166,Z2461,Z2461⟩,⟨Z3651,Z7068,Z3651,Z3651⟩⟩,⟨⟨(R Z807 u76 76),(R Z4869 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1773,(R (R Z5453 u100 100) u127 127),Z1773,Z1773⟩,⟨Z2674,(R Z6723 u68 68),Z2674,Z2674⟩,⟨Z3833,Z7234,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4276 u90 90),(R Z7544 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5009,Z1108,Z1108⟩,⟨Z2136,(R Z5624 u127 127),Z2136,Z2136⟩,⟨(R u57 Z3031 57),(R Z6823 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z452,Z4602,(R (R Z7746 u28 28) u116 116),Z452⟩,⟨Z1355,Z5265,Z1355,Z1355⟩,⟨Z2260,Z5804,Z2260,Z2260⟩,⟨Z3433,(R Z6922 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z691,(R (R (R Z4798 u76 76) u90 90) u127 127),Z691,Z691⟩,⟨Z1637,(R (R Z5369 u90 90) u117 117),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z7093 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z859,(R (R Z4903 u76 76) u127 127),Z859,Z859⟩,⟨Z1832,(R Z5515 u93 93),Z1832,Z1832⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6742 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3883,Z7294,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u76 76),Z7419,(R u65 Z23 65)⟩,⟨Z943,(R Z4943 u90 90),Z943,Z943⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5540 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2850,(R Z6766 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z295,Z4360,(R Z7594 u28 28),Z295⟩,⟨(R u7 Z1148 7),Z5054,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R (R Z5671 u100 100) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3204 126),(R Z6853 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z514,(R (R Z4720 u117 117) u127 127),Z7822,Z514⟩,⟨Z1391,(R Z5316 u90 90),Z1391,Z1391⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5872 u127 127),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3521,(R Z6980 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R Z4829 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6542 u28 28),Z2613,Z2613⟩,⟨Z3762,(R Z7150 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R Z7486 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z986 20),(R Z4968 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1990 7),(R Z5570 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R (R Z6791 u68 68) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4408 u93 93) u117 117),Z7629,(R u71 Z328 71)⟩,⟨(R u20 Z1193 20),(R Z5208 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2225,(R Z5700 u100 100),Z2225,Z2225⟩,⟨Z3337,(R (R Z6872 u68 68) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z555,(R (R Z4747 u76 76) u117 117),Z555,Z555⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2407,Z6070,Z2407,Z2407⟩,⟨Z3608,Z7049,Z3608,Z3608⟩⟩,⟨⟨Z781,(R (R (R Z4848 u76 76) u100 100) u127 127),Z781,Z781⟩,⟨Z1756,(R Z5415 u90 90),Z1756,Z1756⟩,⟨(R Z2661 u116 116),(R Z6702 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z7204,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4251 u127 127),Z7515,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4986,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R Z5593 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z6810 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4518,Z7714,(R u1 Z389 1)⟩,⟨Z1232,(R (R Z5234 u93 93) u127 127),Z1232,Z1232⟩,⟨Z2248,Z5756,Z2248,Z2248⟩,⟨Z3386,Z6894,Z3386,Z3386⟩⟩,⟨⟨Z652,(R (R (R Z4785 u76 76) u90 90) u93 93),Z652,Z652⟩,⟨Z1579,(R (R Z5353 u90 90) u100 100),Z1579,Z1579⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6206,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3656,(R Z7072 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R Z4874 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5480 u127 127),Z1791,Z1791⟩,⟨Z2678,(R Z6728 u68 68),Z2678,Z2678⟩,⟨Z3859,(R Z7251 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4292 u90 90),(R Z7562 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z5018,Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5637 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6830 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,Z4650,(R Z7755 u28 28),Z460⟩,⟨(R Z1364 u28 28),Z5274,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2265,Z5838,Z2265,Z2265⟩,⟨Z3441,Z6932,Z3441,Z3441⟩⟩,⟨⟨(R Z702 u94 94),(R Z4802 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5373 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2547 121),Z6374,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7098,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z877 20),Z4924,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1839 u40 40),(R Z5519 u93 93),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2809 126),(R Z6748 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3918 u93 93),Z7299,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3986 u76 76) u90 90),(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4930,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5525 u93 93) u100 100),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6753 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R (R Z4300 u90 90) u117 117),(R Z7578 u28 28),Z267⟩,⟨(R Z1127 u94 94),Z5027,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R (R Z5649 u117 117) u127 127),Z2166,Z2166⟩,⟨(R u121 Z3060 121),(R (R Z6837 u68 68) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z484,(R Z4670 u127 127),(R Z7774 u116 116),Z484⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨Z2271,(R Z5857 u117 117),Z2271,Z2271⟩,⟨Z3469,Z6938,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5379 u90 90),Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6410 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3725,Z7124,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4042 u76 76),(R Z7444 u28 28),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4949 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1953 104),(R Z5549 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6773 u68 68),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4372 u93 93),Z7605,(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5196 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2202,(R (R Z5679 u100 100) u127 127),Z2202,Z2202⟩,⟨Z3231,(R Z6859 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z538,(R (R Z4735 u76 76) u90 90),(R Z7832 u116 116),Z538⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5974 u68 68),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3534,(R Z7020 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R Z4836 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,(R (R Z5404 u90 90) u117 117),Z1715,Z1715⟩,⟨Z2633,Z6586,Z2633,Z2633⟩,⟨Z3778,(R Z7170 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,Z7492,(R u65 Z66 65)⟩,⟨Z1023,(R Z4974 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5575 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6797 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4419 u93 93) u127 127),(R Z7643 u28 28),(R u7 Z337 7)⟩,⟨Z1206,(R Z5222 u93 93),Z1206,Z1206⟩,⟨Z2237,(R (R Z5706 u100 100) u127 127),Z2237,Z2237⟩,⟨Z3353,(R (R Z6883 u68 68) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4770 u76 76) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5341 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2427 u45 45),Z6114,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3620,Z7055,Z3620,Z3620⟩⟩,⟨⟨Z794,(R Z4861 u76 76),Z794,Z794⟩,⟨(R Z1761 u100 100),(R Z5422 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2667,(R Z6716 u68 68),Z2667,Z2667⟩,⟨Z3825,Z7216,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4261 u90 90),(R Z7523 u28 28),(R u20 Z160 20)⟩,⟨Z1079,(R Z4993 u100 100),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5602,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R (R Z6816 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4554,(R Z7734 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5251 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R Z5779 u117 117),Z2253,Z2253⟩,⟨Z3415,Z6900,Z3415,Z3415⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4790 u76 76) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5359 u90 90) u100 100) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u104 Z2491 104),Z6302,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3666,(R Z7080 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4888 u76 76) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),(R (R Z5505 u117 117) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2683,(R Z6734 u68 68),Z2683,Z2683⟩,⟨Z3864,Z7262,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4003 u76 76) u100 100),Z7400,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4936 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,(R (R Z5529 u93 93) u100 100),Z1894,Z1894⟩,⟨Z2827,(R Z6757 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z285,(R Z4308 u90 90),Z7585,Z285⟩,⟨(R u7 Z1135 7),Z5039,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z5663 u100 100),Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6844 u28 28) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4696 u117 117),Z7799,(R (R Z490 u76 76) u90 90)⟩,⟨Z1376,(R Z5302 u127 127),Z1376,Z1376⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5863 u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3473,(R Z6949 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4819 u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5384 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,(R Z6486 u116 116),Z2596,Z2596⟩,⟨Z3752,(R Z7133 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4059 u90 90),(R Z7450 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),Z4956,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1961 104),(R (R Z5555 u93 93) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6782 u68 68),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4380 u93 93),Z7612,(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5201 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R Z5693 u100 100),Z2212,Z2212⟩,⟨Z3319,(R Z6863 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4739 u76 76) u100 100),(R Z7852 u116 116),(R Z544 u76 76)⟩,⟨Z1458,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1458,Z1458⟩,⟨(R u126 Z2386 126),(R Z6002 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,Z7038,Z3569,Z3569⟩⟩,⟨⟨Z765,(R (R Z4840 u76 76) u100 100),Z765,Z765⟩,⟨Z1728,(R (R Z5408 u90 90) u117 117),Z1728,Z1728⟩,⟨Z2652,(R Z6622 u116 116),Z2652,Z2652⟩,⟨Z3784,Z7191,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4200 u93 93),Z7501,(R u65 Z70 65)⟩,⟨Z1044,(R (R Z4978 u93 93) u127 127),Z1044,Z1044⟩,⟨(R u104 Z2076 104),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2952 121),(R Z6802 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4464,(R Z7688 u28 28),(R u71 Z362 71)⟩,⟨Z1222,(R Z5226 u93 93),Z1222,Z1222⟩,⟨Z2241,Z5720,Z2241,Z2241⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z4778 u76 76),Z620,Z620⟩,⟨Z1557,(R Z5346 u90 90),Z1557,Z1557⟩,⟨(R u109 Z2440 109),Z6142,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3645,Z7060,Z3645,Z3645⟩⟩,⟨⟨Z804,(R Z4865 u76 76),Z804,Z804⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨Z2671,(R Z6720 u68 68),Z2671,Z2671⟩,⟨Z3829,(R Z7225 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4267 u90 90) u100 100),Z7535,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1099 u54 54),(R Z4999 u100 100),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2125 121),Z5610,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R Z6820 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R (R Z7739 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u30 Z1305 30),(R (R Z5257 u100 100) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2257,(R (R Z5785 u117 117) u127 127),Z2257,Z2257⟩,⟨Z3427,Z6918,Z3427,Z3427⟩⟩,⟨⟨Z680,(R (R (R Z4795 u76 76) u90 90) u117 117),Z680,Z680⟩,⟨(R u30 Z1609 30),(R Z5363 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2507,Z6334,Z2507,Z2507⟩,⟨Z3672,Z7087,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4897 u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5511 u93 93),Z1826,Z1826⟩,⟨Z2687,(R Z6739 u68 68),Z2687,Z2687⟩,⟨Z3880,(R Z7290 u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u76 76),Z7412,(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R (R Z4940 u90 90) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,(R Z5535 u93 93),Z1924,Z1924⟩,⟨Z2834,(R (R Z6762 u68 68) u116 116),Z2834,Z2834⟩⟩,⟨⟨Z292,Z4347,(R Z7590 u28 28),Z292⟩,⟨(R u7 Z1143 7),(R Z5050 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,(R (R Z5668 u100 100) u117 117),Z2186,Z2186⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6849 u68 68),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z496,(R Z4708 u127 127),(R Z7813 u116 116),Z496⟩,⟨Z1386,(R (R Z5313 u90 90) u93 93),Z1386,Z1386⟩,⟨(R u109 Z2332 109),(R Z5868 u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3512,(R Z6961 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4824 u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5389 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),(R Z6526 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3758,(R Z7143 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,Z7461,(R u1 Z36 1)⟩,⟨(R u20 Z980 20),Z4963,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1966 104),(R Z5567 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2914 104),(R Z6786 u68 68),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4400 u93 93),Z7617,(R u71 Z324 71)⟩,⟨Z1182,(R Z5205 u90 90),Z1182,Z1182⟩,⟨Z2222,(R (R Z5697 u100 100) u127 127),Z2222,Z2222⟩,⟨Z3328,(R Z6868 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z550,(R Z4744 u76 76),Z550,Z550⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2393 126),Z6034,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R Z7043 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z777,(R (R (R Z4845 u76 76) u100 100) u117 117),Z777,Z777⟩,⟨Z1744,(R (R Z5412 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2658,Z6650,Z2658,Z2658⟩,⟨Z3801,(R Z7200 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4239 u117 117),(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),Z4982,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5588 u100 100),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2957 121),(R Z6807 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4496 u100 100),Z7705,(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1229 u84 84),(R (R Z5231 u93 93) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,(R Z5746 u127 127),Z2245,Z2245⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u109 Z629 109),(R Z4782 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1571,(R Z5350 u90 90),Z1571,Z1571⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6178,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3652,Z7069,Z3652,Z3652⟩⟩,⟨⟨Z808,(R Z4870 u76 76),Z808,Z808⟩,⟨Z1787,Z5458,Z1787,Z1787⟩,⟨(R u20 Z2675 20),(R Z6724 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3835,Z7244,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4278 u90 90),Z7548,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,Z5015,Z1109,Z1109⟩,⟨Z2140,Z5632,Z2140,Z2140⟩,⟨(R u57 Z3032 57),(R Z6825 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,Z4610,(R Z7750 u28 28),Z453⟩,⟨Z1358,(R Z5267 u127 127),Z1358,Z1358⟩,⟨Z2261,Z5805,Z2261,Z2261⟩,⟨Z3434,Z6923,Z3434,Z3434⟩⟩,⟨⟨Z693,(R (R Z4799 u76 76) u93 93),Z693,Z693⟩,⟨Z1638,(R Z5370 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6354,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z7095,Z3708,Z3708⟩⟩,⟨⟨Z864,(R Z4921 u90 90),Z864,Z864⟩,⟨Z1833,(R Z5516 u93 93),Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6744 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3884,Z7295,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4026 u76 76),Z7420,(R u65 Z24 65)⟩,⟨Z958,(R Z4945 u90 90),Z958,Z958⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5541 u93 93) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,(R Z6767 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z296,Z4362,(R (R Z7595 u28 28) u116 116),Z296⟩,⟨(R u7 Z1149 7),(R Z5055 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z5673 u100 100),Z2194,Z2194⟩,⟨(R u126 Z3205 126),(R (R Z6854 u68 68) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z515,Z4724,Z7827,Z515⟩,⟨Z1393,(R Z5317 u90 90),Z1393,Z1393⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5954 u68 68),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3522,Z6988,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),(R Z4832 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5400 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6546 u28 28),Z2619,Z2619⟩,⟨Z3763,Z7154,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R Z7488 u116 116),(R u1 Z40 1)⟩,⟨(R u20 Z989 20),(R Z4969 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1992 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6793 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4411 u93 93),(R Z7630 u116 116),(R u71 Z330 71)⟩,⟨(R u20 Z1194 20),Z5212,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2226,(R (R Z5701 u100 100) u127 127),Z2226,Z2226⟩,⟨Z3339,(R Z6878 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z557,(R Z4748 u76 76),Z557,Z557⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2409,Z6074,Z2409,Z2409⟩,⟨Z3610,Z7050,Z3610,Z3610⟩⟩,⟨⟨Z782,(R Z4849 u76 76),Z782,Z782⟩,⟨Z1757,(R (R Z5416 u90 90) u127 127),Z1757,Z1757⟩,⟨(R Z2662 u116 116),(R Z6710 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3808,(R Z7205 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4255 u90 90),Z7516,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4987 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R Z5595 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6811 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4531,(R Z7716 u116 116),(R u1 Z392 1)⟩,⟨(R Z1233 u84 84),Z5241,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2249,Z5759,Z2249,Z2249⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩,⟨⟨Z653,(R (R Z4786 u76 76) u90 90),Z653,Z653⟩,⟨Z1584,(R (R Z5354 u90 90) u100 100),Z1584,Z1584⟩,⟨(R u104 Z2482 104),Z6218,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3658,Z7073,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4875 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,(R Z5493 u127 127),Z1805,Z1805⟩,⟨(R u20 Z2679 20),(R (R Z6729 u68 68) u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3860,(R Z7253 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z247,(R Z4294 u90 90),Z7563,Z247⟩,⟨Z1121,Z5019,Z1121,Z1121⟩,⟨(R Z2160 u58 58),Z5638,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3047 121),(R Z6831 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z461,Z4654,(R (R Z7757 u28 28) u116 116),Z461⟩,⟨(R Z1365 u28 28),Z5275,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2266,(R Z5853 u117 117),Z2266,Z2266⟩,⟨Z3443,Z6933,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),(R Z4803 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5375 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6378,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z7103,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z879 20),(R Z4925 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1840 u40 40),(R (R Z5520 u93 93) u127 127),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u126 Z2812 126),(R Z6749 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3974 u76 76),Z7300,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3988 u76 76) u90 90),Z7367,(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4931,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1874,(R (R Z5526 u93 93) u100 100),Z1874,Z1874⟩,⟨(R Z2821 u117 117),(R (R Z6754 u28 28) u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z268,(R Z4303 u90 90),Z7579,Z268⟩,⟨(R Z1128 u94 94),Z5036,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,(R Z5652 u127 127),Z2171,Z2171⟩,⟨Z3071,(R (R Z6839 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4688,(R Z7780 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,Z5298,Z1373,Z1373⟩,⟨Z2274,(R (R Z5859 u117 117) u127 127),Z2274,Z2274⟩,⟨Z3470,Z6939,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4815 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5380 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6422,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3727,(R Z7126 u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4046 u76 76) u127 127),(R Z7445 u28 28),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z4950 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1954 104),(R (R Z5550 u93 93) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6776 u68 68),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4374 u93 93) u100 100),Z7608,(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5197 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z5687 u100 100),Z2207,Z2207⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6860 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4736 u76 76),(R Z7838 u116 116),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5324 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5986 u68 68),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3550,(R Z7032 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4837 u76 76) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z5405 u90 90),Z1723,Z1723⟩,⟨Z2634,Z6602,Z2634,Z2634⟩,⟨Z3780,Z7179,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4191 u90 90),Z7494,(R u65 Z67 65)⟩,⟨Z1032,(R (R Z4975 u93 93) u117 117),Z1032,Z1032⟩,⟨(R u104 Z2070 104),(R (R Z5576 u93 93) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6798 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4420 u93 93) u127 127),(R (R Z7650 u28 28) u116 116),(R u7 Z339 7)⟩,⟨Z1210,(R (R Z5223 u93 93) u100 100),Z1210,Z1210⟩,⟨Z2238,(R (R Z5707 u100 100) u127 127),Z2238,Z2238⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4772 u76 76) u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u30 Z1521 30),(R Z5342 u90 90),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2428 109),(R Z6130 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3633,Z7056,Z3633,Z3633⟩⟩,⟨⟨Z798,(R Z4862 u76 76),Z798,Z798⟩,⟨(R Z1762 u100 100),(R Z5425 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,(R Z6717 u68 68),Z2668,Z2668⟩,⟨Z3826,(R Z7217 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4263 u90 90),(R Z7524 u28 28),(R u20 Z161 20)⟩,⟨Z1082,(R Z4995 u100 100),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z5604 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),(R Z6817 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4562,(R Z7735 u28 28),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5252 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5780,Z2254,Z2254⟩,⟨Z3422,Z6903,Z3422,Z3422⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4792 u76 76) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1604 u127 127),(R (R Z5360 u90 90) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u104 Z2495 104),(R Z6310 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3668,Z7082,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z847 65),(R Z4889 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5508 u127 127),Z1820,Z1820⟩,⟨(R u20 Z2684 20),(R Z6735 u68 68),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3866,(R Z7270 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4004 u76 76) u100 100),Z7403,(R u1 Z16 1)⟩,⟨(R u20 Z918 20),(R Z4937 u90 90),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1897 u45 45),(R (R Z5530 u93 93) u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2828,(R Z6758 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z287,(R (R Z4311 u90 90) u127 127),(R Z7586 u116 116),Z287⟩,⟨(R u7 Z1137 7),Z5040,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,(R Z5665 u100 100),Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6845 u28 28) u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4700,Z7800,(R Z491 u90 90)⟩,⟨Z1378,Z5304,Z1378,Z1378⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5864 u117 117),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3501,Z6955,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4820 u76 76) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R Z5385 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2605,Z6502,Z2605,Z2605⟩,⟨Z3754,(R Z7134 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u90 90),(R (R Z7451 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z974 20),Z4957,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1962 104),(R Z5557 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z6783 u28 28) u68 68),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4388 u93 93),Z7614,(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5202 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2217,(R (R Z5694 u100 100) u117 117),Z2217,Z2217⟩,⟨Z3321,(R Z6865 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z545,(R Z4740 u76 76),Z545,Z545⟩,⟨Z1461,(R (R Z5329 u90 90) u93 93),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z6014 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,Z7039,Z3570,Z3570⟩⟩,⟨⟨Z770,(R (R Z4842 u76 76) u100 100),Z770,Z770⟩,⟨Z1729,(R Z5409 u90 90),Z1729,Z1729⟩,⟨Z2655,Z6626,Z2655,Z2655⟩,⟨Z3787,(R Z7192 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4204,Z7503,(R u65 Z71 65)⟩,⟨Z1046,(R Z4979 u100 100),Z1046,Z1046⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5584 u93 93),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2953 121),(R Z6803 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4478 u100 100),(R Z7689 u28 28),(R u71 Z363 71)⟩,⟨Z1223,(R Z5228 u93 93),Z1223,Z1223⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩,⟨⟨(R Z621 u45 45),(R Z4779 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1560,(R Z5347 u90 90),Z1560,Z1560⟩,⟨(R (R Z2452 u103 103) u127 127),Z6158,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3647,Z7061,Z3647,Z3647⟩⟩,⟨⟨(R Z805 u76 76),(R Z4866 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1770,Z5441,Z1770,Z1770⟩,⟨Z2672,(R (R Z6721 u28 28) u68 68),Z2672,Z2672⟩,⟨Z3830,Z7226,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4271 u90 90),(R Z7537 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5000 u100 100),Z1103,Z1103⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5615,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3029 57),(R Z6821 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4594,(R Z7740 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5258,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2258,(R Z5787 u127 127),Z2258,Z2258⟩,⟨Z3428,Z6919,Z3428,Z3428⟩⟩,⟨⟨Z683,(R (R Z4796 u76 76) u90 90),Z683,Z683⟩,⟨Z1614,(R Z5366 u90 90),Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R Z6342 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z7088,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4899 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5512 u93 93),Z1827,Z1827⟩,⟨Z2732,(R Z6740 u68 68),Z2732,Z2732⟩,⟨Z3881,(R Z7292 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u76 76),(R Z7413 u28 28),(R u65 Z21 65)⟩,⟨Z928,(R Z4941 u90 90),Z928,Z928⟩,⟨Z1931,(R (R Z5538 u93 93) u117 117),Z1931,Z1931⟩,⟨Z2836,(R Z6764 u68 68),Z2836,Z2836⟩⟩,⟨⟨Z293,Z4352,(R Z7591 u28 28),Z293⟩,⟨(R u7 Z1145 7),(R Z5051 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z5669 u100 100),Z2187,Z2187⟩,⟨(R Z3120 u128 128),(R Z6850 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z499,(R Z4712 u117 117),(R Z7815 u116 116),Z499⟩,⟨Z1389,(R Z5314 u90 90),Z1389,Z1389⟩,⟨(R u109 Z2334 109),(R Z5869 u117 117),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3517,(R Z6969 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5397 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R Z6534 u28 28),Z2611,Z2611⟩,⟨Z3759,Z7145,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,(R Z7466 u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z982 20),(R Z4966 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1969,(R (R Z5568 u93 93) u117 117),Z1969,Z1969⟩,⟨(R u104 Z2920 104),(R Z6789 u68 68),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),Z7622,(R u71 Z325 71)⟩,⟨(R u20 Z1183 20),(R Z5206 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2223,(R (R Z5698 u100 100) u117 117),Z2223,Z2223⟩,⟨Z3333,(R Z6870 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4745 u76 76),Z551,Z551⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2394 126),Z6042,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,Z7044,Z3591,Z3591⟩⟩,⟨⟨Z779,(R (R Z4846 u76 76) u100 100),Z779,Z779⟩,⟨Z1746,(R (R Z5413 u90 90) u117 117),Z1746,Z1746⟩,⟨Z2659,(R Z6694 u116 116),Z2659,Z2659⟩,⟨Z3803,Z7202,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4243,Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z4984,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5591 u100 100),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z2961 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4504 u100 100),Z7708,(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1230 u84 84),(R Z5232 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2246,(R Z5751 u127 127),Z2246,Z2246⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4783 u76 76) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1572,(R (R Z5351 u90 90) u127 127),Z1572,Z1572⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6194 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3653,Z7070,Z3653,Z3653⟩⟩,⟨⟨(R Z809 u76 76),(R Z4871 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1788,Z5470,Z1788,Z1788⟩,⟨(R u20 Z2676 20),(R Z6725 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3854,(R Z7248 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4288 u90 90),(R Z7550 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5016,Z1114,Z1114⟩,⟨Z2151,Z5633,Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z6826 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4614,(R (R Z7752 u28 28) u116 116),Z456⟩,⟨Z1361,Z5268,Z1361,Z1361⟩,⟨Z2262,(R Z5806 u127 127),Z2262,Z2262⟩,⟨Z3437,Z6924,Z3437,Z3437⟩⟩,⟨⟨(R Z699 u94 94),(R Z4800 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1640,(R Z5371 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2541 121),(R Z6362 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7096,Z3710,Z3710⟩⟩,⟨⟨(R u20 Z866 20),Z4922,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1834,(R (R Z5517 u93 93) u117 117),Z1834,Z1834⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6745 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3885,(R Z7297 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u76 76),(R Z7421 u116 116),(R u65 Z25 65)⟩,⟨Z961,(R Z4946 u90 90),Z961,Z961⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5544 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6768 u68 68),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z297,Z4364,(R Z7596 u28 28),Z297⟩,⟨(R u71 Z1158 71),(R Z5193 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z5674 u100 100),Z2196,Z2196⟩,⟨(R u126 Z3207 126),(R Z6855 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z518,(R Z4728 u127 127),(R Z7828 u116 116),Z518⟩,⟨Z1427,(R Z5318 u90 90),Z1427,Z1427⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5958 u68 68),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3524,(R Z6990 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4833 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5401 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6554 u28 28),Z2620,Z2620⟩,⟨Z3764,Z7155,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4098,Z7489,(R u1 Z41 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4970 u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1993 7),(R Z5572 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6794 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4412 u93 93),Z7631,(R (R u71 Z333 71) u103 103)⟩,⟨(R u20 Z1195 20),Z5213,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2230,(R (R Z5702 u100 100) u117 117),Z2230,Z2230⟩,⟨Z3341,(R (R Z6879 u68 68) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z559,(R Z4749 u76 76),Z559,Z559⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5338 u90 90) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2411,Z6086,Z2411,Z2411⟩,⟨Z3613,(R Z7051 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z783,(R Z4853 u76 76),Z783,Z783⟩,⟨Z1758,(R (R Z5417 u90 90) u127 127),Z1758,Z1758⟩,⟨(R Z2663 u116 116),(R Z6713 u68 68),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3809,Z7207,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4256 u90 90),Z7518,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z5596 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6812 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4539 u117 117),(R Z7728 u116 116),(R u1 Z398 1)⟩,⟨(R Z1234 u84 84),(R Z5247 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2250,Z5768,Z2250,Z2250⟩,⟨Z3390,Z6897,Z3390,Z3390⟩⟩,⟨⟨Z654,(R (R (R Z4787 u76 76) u90 90) u100 100),Z654,Z654⟩,⟨Z1585,(R (R Z5356 u90 90) u100 100),Z1585,Z1585⟩,⟨(R u104 Z2485 104),(R Z6226 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3661,Z7074,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),(R Z4883 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5494,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2680,(R Z6731 u68 68),Z2680,Z2680⟩,⟨Z3861,(R Z7254 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z261,(R Z4296 u90 90),(R Z7564 u116 116),Z261⟩,⟨(R Z1123 u94 94),(R Z5020 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5639 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z6832 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z462,Z4662,(R (R Z7764 u28 28) u116 116),Z462⟩,⟨Z1368,Z5279,Z1368,Z1368⟩,⟨Z2267,Z5854,Z2267,Z2267⟩,⟨Z3445,Z6934,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u94 94),(R Z4811 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5376 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z6386,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3716,(R Z7105 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z882,Z4926,Z882,Z882⟩,⟨Z1842,(R (R Z5521 u93 93) u100 100),Z1842,Z1842⟩,⟨(R u126 Z2813 126),(R Z6750 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3976 u76 76),Z7308,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32189 ok32189)
