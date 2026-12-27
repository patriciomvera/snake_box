import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286634503) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 837764094462738476) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 999876089398525960) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 8191291205416773091360) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552966797) (lf 16644137080) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 1080983764853276724) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 104465953177608) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 891817192172601406) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 14630469704) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772475619) (lf 8191147079233580695564) (lf 15772475619) (lf 15772475619)) (lf 3309887)) (node (node (lf 15944730714125) (lf 94562832187432) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 119852807929928) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 7674584207470803320854) (lf 1957999) (lf 1957999)) (lf 3211631))) (node (node (node (lf 1204363) (lf 102263909990452) (lf 1204363) (lf 1204363)) (node (lf 15302230181) (lf 9150503889449974857772) (lf 15302230181) (lf 15302230181)) (node (lf 101553901283135817486237712) (lf 1071938082556772360) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130793) (lf 1044943976207532068) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302667) (lf 1144026463994478603) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 936859778536783880) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 130857454469230) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 1080947480969412632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576050203) (lf 139651667968076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 1044917586854330388) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 6375612447) (lf 14227767336) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 8486511192379956658252) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203907735783) (lf 8191210135125922136086) (lf 140203907735783) (lf 140203907735783)) (lf 3252619))) (node (node (node (lf 319495) (lf 1144014369970962486) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 13690830900) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839151123) (lf 747685501624123400) (lf 5839151123) (lf 5839151123)) (node (lf 17114587327) (lf 7674737338654227218470) (lf 17114587327) (lf 17114587327))) (node (node (lf 5436219409) (lf 1144034161180262490) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 1116992771199778870) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140202833862875) (lf 7010429357724455305228) (lf 140202833862875) (lf 140202833862875)) (lf 3277089)) (node (node (lf 1261021641035644936) (lf 1035913683047612444) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638576148527) (lf 16643981398) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 1044926382947483668) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 14966841503) (lf 981901273039798312) (lf 14966841503) (lf 14966841503)) (node (lf 58829979639883) (lf 1144050653250650198) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194345) (lf 891813891624452122) (lf 16175194345) (lf 16175194345)) (lf 3506559))) (node (node (node (lf 1138699) (lf 1106006) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1008918473160097844) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 855775192826560520) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 127556636950570) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1144046255204073483) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 128655343566906) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321425) (lf 7453205258689818394636) (lf 15101321425) (lf 15101321425)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019321196298398) (lf 128658162139236) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 136355549880550) (lf 8781541973183208931348) (lf 136355549880550) (lf 136355549880550)) (lf 3490145)) (node (node (lf 725166411895472272) (lf 1144046255204073512) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 182524299550794) (lf 9150666047623862812768) (lf 182524299550794) (lf 182524299550794)) (node (lf 1666396739890462770) (lf 7674593220167616217120) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035911486239457304)))) (node (node (node (node (lf 548869) (lf 123154362794024) (lf 548869) (lf 548869)) (node (lf 55528357404707) (lf 11543314476) (lf 55528357404707) (lf 55528357404707)) (node (lf 1712209) (lf 693635708220506120) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7305658340891777351716) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 9060401224) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1053965465221333044) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 122058139484168) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 1071961177267748926) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670547) (lf 112160387203096) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 15704342600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 127555697999884) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 88521223397525) (lf 426024) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674947) (lf 1144034160575987784) (lf 15369674947) (lf 15369674947)) (node (lf 62129856929839) (lf 1044926383081701398) (lf 62129856929839) (lf 62129856929839)) (lf 3342703))) (node (node (node (lf 1597587) (lf 1138740) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 8634058105779951190060) (lf 30239724216359) (lf 30239724216359)) (node (lf 132505178579089) (lf 792716001010696200) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039993) (lf 127554489237542) (lf 2039993) (lf 2039993))) (node (node (lf 1433759) (lf 123154362794070) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 12214517814) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701911) (lf 127557308121096) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 1044946177512521798) (lf 3293463) (lf 3293463))) (node (node (lf 100615582834835) (lf 1026904284635775000) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454618) (lf 125358553464916) (lf 104466155454618) (lf 104466155454618)) (node (lf 65427854647335) (lf 828750302298767380) (lf 65427854647335) (lf 65427854647335)) (lf 3440973)) (node (node (lf 4228112407) (lf 15301640232) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 9150666036628746534988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485231) (lf 7674755344256643710998) (lf 140203773485231) (lf 140203773485231)) (lf 3449251))) (node (node (node (lf 1630343) (lf 102263641669690) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 15033172020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 855771894291628040) (lf 14295916691) (lf 14295916691)) (node (lf 140203773386943) (lf 1044946175365038118) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 1053965467167572064) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 9371972910223507357750) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373598) (lf 8191020978444014092300) (lf 123160269373598) (lf 123160269373598)) (lf 3227941)) (node (node (lf 10268893333) (lf 94568469331996) (lf 10268893333) (lf 10268893333)) (node (lf 11732412989545260630046) (lf 126458467762266) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8781695141208057757862) (lf 7305703368091958116372) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359067)) (node (node (lf 53328528744465) (lf 128649974693928) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385788735498) (lf 9371972930014716657754) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194289) (lf 7674737332057157451802) (lf 16175194289) (lf 16175194289)) (lf 112159246352395))) (node (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 981901273039798324) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248672326) (lf 999890383049900040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3350935) (lf 855785096081817648) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 8855139800492854706200) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 102260353335354) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101206689) (lf 6493992581253686394892) (lf 15101206689) (lf 15101206689)) (lf 3178801)) (node (node (lf 102814874558611) (lf 125354795368476) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 128658296356966) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 1044949472692011028) (lf 61030076801067) (lf 61030076801067)) (lf 3424613)) (node (node (lf 1008894837821472912) (lf 94562832252972) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 182524299550732) (lf 9372063010803357253738) (lf 182524299550732) (lf 182524299550732)) (node (lf 1859795) (lf 828759099197227040) (lf 1859795) (lf 1859795)) (lf 837755301926486044)))) (node (node (node (node (lf 548875) (lf 131950455947304) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 119858310889516) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843418185) (lf 792714901499052040) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 7674638258362913259556) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 136348502523976) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1035953265466703924) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066907) (lf 936853181466918920) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 127556637884486) (lf 3260687) (lf 3260687))) (node (node (lf 116558434312338) (lf 125354526933016) (lf 116558434312338) (lf 116558434312338)) (node (lf 12416630936) (lf 116561923440716) (lf 12416630936) (lf 12416630936)) (node (lf 195719848542244) (lf 1044943974596919308) (lf 195719848542244) (lf 195719848542244)) (lf 3293511)) (node (node (lf 87971467575444) (lf 131948911951912) (lf 87971467575444) (lf 87971467575444)) (node (lf 15302557890) (lf 1080990361923141704) (lf 15302557890) (lf 15302557890)) (node (lf 61030076833839) (lf 1044931880639922198) (lf 61030076833839) (lf 61030076833839)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 12214255623) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 12214255668) (lf 56628540203047) (lf 56628540203047)) (node (lf 131955422757008) (lf 999881586956746760) (lf 131955422757008) (lf 131955422757008)) (node (lf 1720444884563640414) (lf 1044931881713664038) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731789) (lf 131950455947350) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 126456051843126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69825364451415) (lf 5534689831825006821388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 1071984267951456326) (lf 3162395) (lf 3162395))) (node (node (lf 819738705199775878) (lf 774704900767809564) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 483381) (lf 136353669906516) (lf 483381) (lf 483381)) (node (lf 131407277777123) (lf 6493992585651732906004) (lf 131407277777123) (lf 131407277777123)) (lf 3211601)) (node (node (lf 10805829783) (lf 17046683688) (lf 10805829783) (lf 10805829783)) (node (lf 126457193447558) (lf 1080983764853276758) (lf 126457193447558) (lf 126457193447558)) (node (lf 1144046262788341934) (lf 1071984264730230806) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 589831) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 16107044916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 999887084514967560) (lf 1744981) (lf 1744981)) (node (lf 2089185) (lf 891809487940616234) (lf 2089185) (lf 2089185))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 12482838586) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 7305586270103599759372) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 10805780629) (lf 1026906483658752028) (lf 10805780629) (lf 10805780629)) (node (lf 105015911309487) (lf 139652607492186) (lf 105015911309487) (lf 105015911309487)) (node (lf 132506789404901) (lf 891813891221798932) (lf 132506789404901) (lf 132506789404901)) (lf 3490139)) (node (node (lf 10625756950164884619280) (lf 1035951066443415592) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314768067) (lf 9372063002007264231514) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789224625) (lf 738678302637850656) (lf 132506789224625) (lf 132506789224625)) (lf 702645113813434392))) (node (node (node (lf 1155085) (lf 15301640203) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 123151745466420) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711852185) (lf 108856349114376) (lf 16711852185) (lf 16711852185)) (node (lf 3383707) (lf 1071957878195994672) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 1026904284635398168) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 1080966172667199546) (lf 135802505339063) (lf 135802505339063)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 120409073868947) (lf 136349911810076) (lf 120409073868947) (lf 120409073868947)) (node (lf 11880144581317376917571) (lf 131957099724906) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 1630363545428901930) (lf 7010456384819777716246) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408231)) (node (node (lf 2885984291) (lf 1008900880973856812) (lf 2885984291) (lf 2885984291)) (node (lf 14027432077) (lf 720652908340805640) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 855785095008075808) (lf 2023543) (lf 2023543)) (lf 1008892087498440732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543830572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544076450) (lf 128654404042796) (lf 11544076450) (lf 11544076450)) (node (lf 53331750363153) (lf 909808493555515400) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 127555698196516) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 1008918475777507404) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1080992560946430004) (lf 16040468655) (lf 16040468655)) (node (lf 122060489244826) (lf 936857579513495560) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195157) (lf 999913478834339920) (lf 3195157) (lf 3195157))) (node (node (lf 30238650343447) (lf 139648178307096) (lf 30238650343447) (lf 30238650343447)) (node (lf 16644513944) (lf 126457528238156) (lf 16644513944) (lf 16644513944)) (node (lf 128108474425509) (lf 1044957168736649228) (lf 128108474425509) (lf 128108474425509)) (lf 3490121)) (node (node (lf 1302559) (lf 918836583665713192) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 1117024657037197384) (lf 56629748359235) (lf 56629748359235)) (node (lf 110621361574202983892762670) (lf 999900282413105174) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3391859))) (node (node (node (lf 2483200005) (lf 954863185621057590) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 12482723892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839167571) (lf 891797393312530440) (lf 5839167571) (lf 5839167571)) (node (lf 17114783983) (lf 936849888703545382) (lf 17114783983) (lf 17114783983))) (node (node (lf 3288473609) (lf 1008926172358901850) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 139650191573046) (lf 132503030833297) (lf 132503030833297)) (node (lf 105784551419033653416149022) (lf 6124985642184786214924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 1044957173300052048) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768341) (lf 954848888546983964) (lf 18143619768341) (lf 18143619768341)) (node (lf 434205) (lf 15301640278) (lf 434205) (lf 434205)) (node (lf 131407277777095) (lf 6494001592850987663380) (lf 131407277777095) (lf 131407277777095)) (lf 3375445)) (node (node (lf 12819095707) (lf 1008918473160097832) (lf 12819095707) (lf 12819095707)) (node (lf 180325276262408) (lf 1053967664244621398) (lf 180325276262408) (lf 180325276262408)) (node (lf 202317723713616) (lf 7305658335394219212826) (lf 202317723713616) (lf 202317723713616)) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 13690830855) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732491784) (lf 116553870278708) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 22817710100) (lf 127554354970632) (lf 22817710100) (lf 22817710100)) (node (lf 139654621692128) (lf 114361557975082) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 5570207763) (lf 1117018060974129252) (lf 5570207763) (lf 5570207763)) (node (lf 3557072917) (lf 119859250413626) (lf 3557072917) (lf 3557072917)) (node (lf 193520556703776) (lf 6051252709085342334988) (lf 193520556703776) (lf 193520556703776)) (lf 3375401)) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 131956428636256) (lf 140200551866527) (lf 140200551866527)) (node (lf 1117024664621465828) (lf 7453376399873705295892) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342687)) (node (node (lf 88521223381137) (lf 1053968763756265512) (lf 88521223381137) (lf 88521223381137)) (node (lf 8634058123378647646346) (lf 9371981940512506298464) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974931) (lf 7674584212968361459744) (lf 974931) (lf 974931)) (lf 10200743947))) (node (node (node (lf 81000834017453136196747268) (lf 15704342539) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11812577420) (lf 136347495612468) (lf 11812577420) (lf 11812577420)) (node (lf 136354475966616) (lf 936845484885409800) (lf 136354475966616) (lf 136354475966616)) (node (lf 3260681) (lf 7674755358550294872112) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 10200973336) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 9372026955618059157562) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 891789696731267084) (lf 15504023779) (lf 15504023779)) (lf 3309885)) (node (node (lf 1286173) (lf 8855392004271011168284) (lf 1286173) (lf 1286173)) (node (lf 1859779) (lf 139654083887216) (lf 1859779) (lf 1859779)) (node (lf 15973834978) (lf 7305631311597431685142) (lf 15973834978) (lf 15973834978)) (lf 3391851)) (node (node (lf 6644129827) (lf 100067101294636) (lf 6644129827) (lf 6644129827)) (node (lf 6376005711) (lf 101164465094664) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 127555698163744) (lf 8121147447) (lf 8121147447)) (lf 9328558120))))) (node (node (node (node (node (lf 90117) (lf 116553870016519) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 8264979109117012951084) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 127552744161288) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 1044949473497317408) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907479523466) (lf 17046757502) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 1117012562409111604) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 108863999754248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 909831590682116158) (lf 3244301) (lf 3244301))) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 15033172040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 1044931879968833548) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 18143888187405) (lf 954857684640038952) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 123151745466440) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 828753600967917590) (lf 62129856929895) (lf 62129856929895)) (lf 3244399))) (node (node (node (lf 1335435) (lf 425991) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 9371900847131911159852) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298487312) (lf 720658405899026440) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130745) (lf 8191291207615796346916) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433739) (lf 1035944471588290644) (lf 1433739) (lf 1433739)) (node (lf 26941189365801) (lf 12214403126) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332690034775) (lf 999910174259494920) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543))) (node (node (lf 84023517438318590189256710) (lf 8265060162915189489688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 14227783764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 61029808365639) (lf 6051252713483388846100) (lf 61029808365639) (lf 61029808365639)) (lf 3342667)) (node (node (lf 2080595991) (lf 704552) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 9150593979034708475980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192058031) (lf 7674737329858134196246) (lf 132507192058031) (lf 132507192058031)) (lf 3375481))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 14227767348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107586579) (lf 87963749056520) (lf 6107586579) (lf 6107586579)) (node (lf 140204310388959) (lf 8191246172719034187814) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715085) (lf 1144034160575987723) (lf 10805715085) (lf 10805715085)) (node (lf 131953275027600) (lf 1144014369366655030) (lf 131953275027600) (lf 131953275027600)) (node (lf 123710025195679) (lf 7305577262904345001996) (lf 123710025195679) (lf 123710025195679)) (lf 3326241)) (node (node (lf 1261025489527685128) (lf 1053928081825529884) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823216705591) (lf 17046683734) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 8781397857995132813332) (lf 131407143297191) (lf 131407143297191)) (lf 3359063)) (node (node (lf 1318945) (lf 1035944469373550632) (lf 1318945) (lf 1318945)) (node (lf 58829979607107) (lf 8412724223781565628506) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192074449) (lf 936849887898239002) (lf 132507192074449) (lf 132507192074449)) (lf 83571943604235))) (node (node (node (lf 106507) (lf 704523) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1080976068271767604) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 891803990382395400) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 1071965570347876394) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 85772107743256) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 131953878499386) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025113761) (lf 7674566187574735667212) (lf 123710025113761) (lf 123710025113761)) (lf 3260715)) (node (node (lf 87421711769747) (lf 10469687324) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019321196232862) (lf 131956697071716) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 136355549880548) (lf 7674755343157132083220) (lf 136355549880548) (lf 136355549880548)) (lf 3514795)) (node (node (lf 8264866511433774596240) (lf 1144050653250650152) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1495239061920104460) (lf 9372026976508780085344) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 1044926383752790048) (lf 2023651) (lf 2023651)) (lf 1080947482513244184)))) (node (node (node (node (lf 155655) (lf 126452897726504) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 112161729380396) (lf 29140078370853) (lf 29140078370853)) (node (lf 53331750412361) (lf 720657306387382280) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 7674593222366639472676) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 119855827861576) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 1080987063388209204) (lf 4228243499) (lf 4228243499)) (node (lf 1558295504352788506) (lf 15570763784) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 909835988728627270) (lf 3162383) (lf 3162383))) (node (node (lf 117108525703317) (lf 10201251864) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 16107044936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 7674701295563557027852) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 88521223397517) (lf 112155286732840) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369674957) (lf 1117015860944044104) (lf 15369674957) (lf 15369674957)) (node (lf 69826572574823) (lf 936831191234199574) (lf 69826572574823) (lf 69826572574823)) (lf 3375473))) (node (node (node (lf 1597603) (lf 9060286516) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 8412724198492798189612) (lf 56628540153895) (lf 56628540153895)) (node (lf 132506252353681) (lf 101165136265224) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712016057) (lf 828759099599880230) (lf 16712016057) (lf 16712016057))) (node (node (lf 783713206245867654) (lf 123151745466379) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 62125695672337) (lf 119858981978166) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690001951) (lf 127558247759880) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 8781560015069509140550) (lf 3326231) (lf 3326231))) (node (node (lf 100615985488019) (lf 8412724187497681911832) (lf 100615985488019) (lf 100615985488019)) (node (lf 12752216218) (lf 126458065109076) (lf 12752216218) (lf 12752216218)) (node (lf 13208400242012121219142) (lf 7305631310497920057364) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457357)) (node (node (lf 6375596055) (lf 15704342568) (lf 6375596055) (lf 6375596055)) (node (lf 13356253318) (lf 9372062994310682837068) (lf 13356253318) (lf 13356253318)) (node (lf 1144046262788374758) (lf 8191291199919214952470) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473785))) (node (node (node (lf 22541666164741) (lf 102263910105146) (lf 22541666164741) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 15301640244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 891800691847462920) (lf 14698569923) (lf 14698569923)) (node (lf 1148553160883421374) (lf 8191291208715307974694) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14027071633) (lf 1053965465221333003) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 9371981917422762115126) (lf 3959873587) (lf 3959873587)) (node (lf 1144037465621479582) (lf 1044916486805815308) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309861)) (node (node (lf 101715631349911) (lf 8412490002516081475612) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732696719070832476190) (lf 128657491050586) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9076843046387410583718) (lf 7453277320681902964756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391835)) (node (node (lf 10625473221738958618640) (lf 136347495612456) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 120410282221763) (lf 8855491117547673960538) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507191877809) (lf 8191246166121964421146) (lf 132507191877809) (lf 132507191877809)) (lf 9060401163))) (node (node (node (lf 1155211) (lf 15033491552) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1080980466318344244) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 127554489204744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 891813893100847152) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 774702701744554008) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 918836584336949306) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843361) (lf 7674584201973245181964) (lf 1843361) (lf 1843361)) (lf 3309873)) (node (node (lf 120407060603027) (lf 126454307012636) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 131956831289446) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 8781587009179482718228) (lf 61030076604459) (lf 61030076604459)) (lf 3457381)) (node (node (lf 1008894837687255184) (lf 918828887084269612) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027432139) (lf 666609712007053320) (lf 14027432139) (lf 14027432139)) (node (lf 1859763) (lf 7305703374689027883040) (lf 1859763) (lf 1859763)) (lf 10469212171)))) (node (node (node (node (lf 286739) (lf 136348502523944) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 123156845821996) (lf 55528357404677) (lf 55528357404677)) (node (lf 62128917192781) (lf 101165002031112) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144050661371723958) (lf 855785095276511268) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647199) (lf 139647037456456) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1144039658134208564) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 999903577189629960) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 1071965575314260038) (lf 3293455) (lf 3293455))) (node (node (lf 116558702747794) (lf 128653061865496) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 13690912844) (lf 16644513974) (lf 16644513974)) (node (lf 195719848542244) (lf 8191291194421656813580) (lf 195719848542244) (lf 195719848542244)) (lf 3342663)) (node (node (lf 87971467575436) (lf 139646432870440) (lf 87971467575436) (lf 87971467575436)) (node (lf 15302557900) (lf 1144040757645852744) (lf 15302557900) (lf 15302557900)) (node (lf 110620845065368920025317422) (lf 891813891356016662) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 100061329932340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1080987069898653840) (lf 127553415331848) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1720444884563640382) (lf 855785095410728998) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473613) (lf 136348502523990) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 128655075131446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825364451407) (lf 5682263784414951669772) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 8191291228506517274698) (lf 3195163) (lf 3195163))) (node (node (lf 819742003801809030) (lf 85765396955164) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 483373) (lf 139652204838996) (lf 483373) (lf 483373)) (node (lf 128108608643271) (lf 828752501322055700) (lf 128108608643271) (lf 128108608643271)) (lf 3244369)) (node (node (lf 12819112095) (lf 136347495497768) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 1026943867054456918) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983726) (lf 720660605593452570) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 1105992) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 16643981364) (lf 26940786647049) (lf 26940786647049)) (node (lf 22817710162) (lf 127554086502408) (lf 22817710162) (lf 22817710162)) (node (lf 2040049) (lf 127555160375338) (lf 2040049) (lf 2040049))) (node (node (lf 1543675923) (lf 1144037459715145824) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 112162668904506) (lf 12550824099) (lf 12550824099)) (node (lf 53332689952801) (lf 7674521151578461880332) (lf 53332689952801) (lf 53332689952801)) (lf 3260711)) (node (node (lf 12416393365) (lf 1080949679992504348) (lf 12416393365) (lf 12416393365)) (node (lf 105015911309471) (lf 125359358771296) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904835916005) (lf 936849887495585812) (lf 136904835916005) (lf 136904835916005)) (lf 3162463)) (node (node (lf 10625756950164750401552) (lf 1080987063388209192) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 981896882577490058) (lf 9371972933313251541088) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16174948529) (lf 6493992592248802672672) (lf 16174948529) (lf 16174948529)) (lf 83571943735320))) (node (node (node (lf 80999653353768227677749252) (lf 15436144742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 126450683002932) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950489) (lf 122052099260424) (lf 16711950489) (lf 16711950489)) (node (lf 3178761) (lf 7674737344151785357360) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 774702702281457688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265123232001670463546) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181475939) (lf 7674593209172499939340) (lf 7181475939) (lf 7181475939)) (lf 3522871)) (node (node (lf 6862900449933387776138) (lf 139648446742556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630403) (lf 136355146301546) (lf 1630403) (lf 1630403)) (node (lf 1630361895557480490) (lf 7305604289999667413014) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424615)) (node (node (lf 2886000675) (lf 1026915279751774252) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 738667307118723080) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523817079) (lf 891813892027105312) (lf 8523817079) (lf 8523817079)) (lf 1035913685262712860)))) (node (node (node (node (lf 1204359) (lf 11543085067) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 131952938975276) (lf 125355869642914) (lf 125355869642914)) (node (lf 62127843385361) (lf 936830091722391560) (lf 62127843385361) (lf 62127843385361)) (node (lf 25233924214) (lf 1071957877390688292) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1053954470104891403) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1117021358502264884) (lf 12819226791) (lf 12819226791)) (node (lf 122060489179290) (lf 999907975236206600) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227925) (lf 127557308973136) (lf 3227925) (lf 3227925))) (node (node (lf 47830836387863) (lf 918817891968155672) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 128656551526476) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 828744804740546580) (lf 15369789605) (lf 15369789605)) (lf 3162443)) (node (node (lf 2214846491) (lf 1008908577555300392) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 1144046255204073544) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192090855) (lf 127555698081814) (lf 132507192090855) (lf 132507192090855)) (lf 3424627))) (node (node (node (lf 1105927) (lf 100064618528822) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1026922976333217844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 936833390257324040) (lf 6107603027) (lf 6107603027)) (node (lf 17114783935) (lf 999900283486847014) (lf 17114783935) (lf 17114783935))) (node (node (lf 5435957257) (lf 1008926169741606923) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 8265060179407863906358) (lf 97318457409680) (lf 97318457409680)) (node (lf 105785658228184424664121374) (lf 666609713483513868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 1071984268622544976) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 85767678656540) (lf 13745439023113) (lf 13745439023113)) (node (lf 368669) (lf 15435874390) (lf 368669) (lf 368669)) (node (lf 131407277777063) (lf 828753600833699860) (lf 131407277777063) (lf 131407277777063)) (lf 3391829)) (node (node (lf 14966579355) (lf 1053954470104891432) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1144039658134208598) (lf 1663051) (lf 1663051)) (node (lf 202317723713584) (lf 936833390257455130) (lf 202317723713584) (lf 202317723713584)) (lf 3408255))) (node (node (node (lf 79791760533807327459983364) (lf 13690830859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 123151745351732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 91262283989000) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 15570763818) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 1080990363466727526) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 123157785346106) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321425) (lf 6125039685380314759180) (lf 15101321425) (lf 15101321425)) (lf 3457321)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (node (lf 1117024664621465828) (lf 7674737328758622568468) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375457)) (node (node (lf 123705863938201) (lf 1080990361923141672) (lf 123705863938201) (lf 123705863938201)) (node (lf 1053962173196812426) (lf 8855491120846208843872) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 811091) (lf 6494001599448057430048) (lf 811091) (lf 811091)) (lf 83571943997464))) (node (node (node (lf 95118293082253) (lf 16107233392) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611177100) (lf 139646433148980) (lf 11611177100) (lf 11611177100)) (node (lf 16644735128) (lf 999895880608120840) (lf 16644735128) (lf 16644735128)) (node (lf 3293449) (lf 1044946176036126768) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 83567715975192) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 13690830920) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772459235) (lf 828759097855049740) (lf 15772459235) (lf 15772459235)) (lf 3162431)) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 139654620758136) (lf 13624729795) (lf 13624729795)) (node (lf 15973834954) (lf 7674566193072293806102) (lf 15973834954) (lf 15973834954)) (lf 3441003)) (node (node (lf 11208532131) (lf 102266124582956) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 891789696731021320) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 8191246169420499304480) (lf 8523800679) (lf 8523800679)) (lf 327687))))) (node (node (node (node (node (lf 155653) (lf 116557292929064) (lf 155653) (lf 155653)) (node (lf 1017911383462019235) (lf 8412553061706957799468) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7449731143) (lf 1071933684510195720) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 1044957170078826528) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379338) (lf 17046683659) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228259887) (lf 1144034160575987764) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275530) (lf 111063023042568) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 936853188446388286) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 8486340027006813945880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 15301640264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 891813890684928012) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 2214830101) (lf 1008900880973791272) (lf 2214830101) (lf 2214830101)) (node (lf 14295867587) (lf 139646433149000) (lf 14295867587) (lf 14295867587)) (node (lf 69826572574827) (lf 7305658333195195957270) (lf 69826572574827) (lf 69826572574827)) (lf 3285391))) (node (node (node (lf 1597579) (lf 1105972) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 981879282807259180) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553901350691461298454544) (lf 738672804676943880) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040041) (lf 1044949473765752868) (lf 2040041) (lf 2040041))) (node (node (lf 1302663) (lf 1080980467862077524) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 112162400469046) (lf 62125695688745) (lf 62125695688745)) (node (lf 69825498701915) (lf 127556905418760) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 8191291221909447508030) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279848181766) (lf 8855355973274968883224) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911276699) (lf 119860995244116) (lf 105015911276699) (lf 105015911276699)) (node (lf 56631493189671) (lf 6125039689778361270292) (lf 56631493189671) (lf 56631493189671)) (lf 3375437)) (node (node (lf 4228112411) (lf 14630469672) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 9371954907919625748556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485287) (lf 8191246163922941165590) (lf 140203773485287) (lf 140203773485287)) (lf 3408249))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 704564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 792721498568917000) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 1044943976341749798) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456909) (lf 1026943869403299936) (lf 11879456909) (lf 11879456909)) (node (lf 131953275011216) (lf 8855446061760190873654) (lf 131953275011216) (lf 131953275011216)) (node (lf 140202699612319) (lf 7453151215494289850380) (lf 140202699612319) (lf 140202699612319)) (lf 3178789)) (node (node (lf 1261025489527668744) (lf 1144000075715117084) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823216672815) (lf 123159932829786) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 127553281277972) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424599)) (node (node (lf 53328528793625) (lf 1053958868151468072) (lf 53328528793625) (lf 53328528793625)) (node (lf 99739700883462732043010058) (lf 8855446081551400173658) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192074417) (lf 8191210137324945391642) (lf 132507192074417) (lf 132507192074417)) (lf 85770966892555))) (node (node (node (lf 221195) (lf 1138774) (lf 221195) (lf 221195)) (node (lf 3288703019) (lf 1144026463994478644) (lf 3288703019) (lf 3288703019)) (node (lf 65427317907479) (lf 909818389160312840) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 127557308121130) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 702645109585575960) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 136351925076026) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321377) (lf 8191075021639542636556) (lf 15101321377) (lf 15101321377)) (lf 3309867)) (node (node (lf 102815008792731) (lf 119857237147676) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019320927797406) (lf 136354743648356) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925227) (lf 1044946174157078548) (lf 1925227) (lf 1925227)) (lf 3375461)) (node (node (lf 1008894837821505688) (lf 819749693805723692) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1495239061920104460) (lf 9372063005305799114848) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 891800691847544864) (lf 2023635) (lf 2023635)) (lf 1116976279532273688)))) (node (node (node (node (lf 155659) (lf 128649974317063) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 62127843434569) (lf 738671705165299720) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783975) (lf 828759099465662500) (lf 17114783975) (lf 17114783975))) (node (node (lf 647185) (lf 123154362794056) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 1117015860944044084) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287405265141786) (lf 130854232637448) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 936857586492899398) (lf 3211535) (lf 3211535))) (node (node (lf 85772108734610) (lf 119856968712216) (lf 85772108734610) (lf 85772108734610)) (node (lf 9076653868811560468630) (lf 16643981384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23891583074) (lf 7674737324360576057356) (lf 23891583074) (lf 23891583074)) (lf 3227975)) (node (node (lf 86322065875085) (lf 119852807651368) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228750530) (lf 1144037459110920264) (lf 14228750530) (lf 14228750530)) (node (lf 69826572574799) (lf 7305703369191469744150) (lf 69826572574799) (lf 69826572574799)) (lf 3408241))) (node (node (node (lf 873787397950750854) (lf 125353654517812) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 30239724199971) (lf 9150593961442522431532) (lf 30239724199971) (lf 30239724199971)) (node (lf 131956429430988) (lf 891795194289242120) (lf 131956429430988) (lf 131956429430988)) (node (lf 2089087) (lf 7305703377987562766374) (lf 2089087) (lf 2089087))) (node (node (lf 1187857) (lf 126452897726550) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 123157516910646) (lf 62125695639569) (lf 62125695639569)) (node (lf 69825498701903) (lf 1071978764487606280) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490073) (lf 1044949476047454278) (lf 3490073) (lf 3490073))) (node (node (lf 6715326495144419672198) (lf 8855446045267516456984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550815898) (lf 128657088397396) (lf 12550815898) (lf 12550815898)) (node (lf 13208400242012121219110) (lf 1044923084412551188) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490125)) (node (node (lf 6375858207) (lf 16107044904) (lf 6375858207) (lf 6375858207)) (node (lf 126457193447558) (lf 1117009263874195540) (lf 126457193447558) (lf 126457193447558)) (node (lf 1080995317913796782) (lf 1044949472826228758) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3506553))) (node (node (node (lf 40133852209157) (lf 918836587893719098) (lf 40133852209157) (lf 40133852209157)) (node (lf 26940786663461) (lf 15435874356) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 909815090625380360) (lf 14698569875) (lf 14698569875)) (node (lf 2089209) (lf 1044949473899970598) (lf 2089209) (lf 2089209))) (node (node (lf 14027202705) (lf 1080987064931844192) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 9372026953419035902006) (lf 12550856883) (lf 12550856883)) (node (lf 139653010940062) (lf 8781316788803793485836) (lf 139653010940062) (lf 139653010940062)) (lf 3162407)) (node (node (lf 10805780631) (lf 10469408796) (lf 10805780631) (lf 10805780631)) (node (lf 11732696719070564040734) (lf 131956025983066) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9076870068535266164902) (lf 7674638249566820237332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987)) (node (node (lf 87046200935750735069642768) (lf 1008926169741606952) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129206375243971) (lf 9150639022727563657306) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175145169) (lf 1044943975536443418) (lf 16175145169) (lf 16175145169)) (lf 123154362793995))) (node (node (node (lf 1269899) (lf 15033171979) (lf 1269899) (lf 1269899)) (node (lf 3020251149) (lf 1144030862041055284) (lf 3020251149) (lf 3020251149)) (node (lf 16711950549) (lf 1071947978161569800) (lf 16711950549) (lf 16711950549)) (node (lf 3514795) (lf 936849889374634032) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 83566373699608) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 9371864826031473524794) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206689) (lf 828753600296828940) (lf 15101206689) (lf 15101206689)) (lf 3391797)) (node (node (lf 120409073885339) (lf 128653330300956) (lf 120409073885339) (lf 120409073885339)) (node (lf 5570617411) (lf 136354877866086) (lf 5570617411) (lf 5570617411)) (node (lf 1630363545429098570) (lf 1044957169273520148) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506533)) (node (node (lf 1335331) (lf 94563771777068) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 675616911396012040) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7674638256163890004000) (lf 1728691) (lf 1728691)) (lf 954848891969896476)))) (node (node (node (node (lf 548883) (lf 139646432772103) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 125355869110316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750395921) (lf 855765297221763080) (lf 53331750395921) (lf 53331750395921)) (node (lf 2039929) (lf 891813892295540772) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 112159246434380) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1080990361923141684) (lf 11879702695) (lf 11879702695)) (node (lf 120410684874907) (lf 127556100014088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 936859785516154954) (lf 3326223) (lf 3326223))) (node (node (lf 116558702772373) (lf 131951596797976) (lf 116558702772373) (lf 116558702772373)) (node (lf 136351858475160) (lf 123158993305676) (lf 136351858475160) (lf 136351858475160)) (node (lf 23891583012) (lf 1044949472155140108) (lf 23891583012) (lf 23891583012)) (lf 3408201)) (node (node (lf 86321998758028) (lf 12214255656) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 1080992560946430024) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567638062) (lf 909828289865531414) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3506545))) (node (node (node (lf 1409392645) (lf 12214255627) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1026920777309929524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429430928) (lf 720660604922314760) (lf 131956429430928) (lf 131956429430928)) (node (lf 1720444884563509310) (lf 891813892429758502) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957261) (lf 139647037456470) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 131953610063926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825364451359) (lf 5903624713299868942348) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 1044949476315889738) (lf 3244315) (lf 3244315))) (node (node (lf 819742003734659206) (lf 10469310492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 483357) (lf 14630469718) (lf 483357) (lf 483357)) (node (lf 128108608643239) (lf 7305649324896429572116) (lf 128108608643239) (lf 128108608643239)) (lf 3260753)) (node (node (lf 14966595743) (lf 139646433034280) (lf 14966595743) (lf 14966595743)) (node (lf 180325276262470) (lf 1080987063388209238) (lf 180325276262470) (lf 180325276262470)) (node (lf 1974385) (lf 7305631313796454940698) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 589835) (lf 40134926016521) (lf 40134926016521)) (node (lf 1333091880732508196) (lf 17046683700) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 186922681647124) (lf 1071944679626637320) (lf 186922681647124) (lf 186922681647124)) (node (lf 2040033) (lf 104465953177642) (lf 2040033) (lf 2040033))) (node (node (lf 1812111379) (lf 1144037459110920203) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 116560715481146) (lf 12550824083) (lf 12550824083)) (node (lf 193520556818512) (lf 1044917586317459468) (lf 193520556818512) (lf 193520556818512)) (lf 3309863)) (node (node (lf 12416458905) (lf 1144000075715215388) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866551) (lf 126458870415456) (lf 140200551866551) (lf 140200551866551)) (node (lf 136905372803303) (lf 999900282278887444) (lf 136905372803303) (lf 136905372803303)) (lf 3277151)) (node (node (lf 88521357631641) (lf 1117015860944044072) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053954476615417994) (lf 8634112177562782056544) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1085498367650955440) (lf 828752502127362080) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 10200743943))) (node (node (node (lf 81000833945388945089052676) (lf 15435874315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634421388) (lf 128649974693940) (lf 96768634421388) (lf 96768634421388)) (node (lf 16644833492) (lf 15569600520) (lf 16644833492) (lf 16644833492)) (node (lf 3211529) (lf 8191246178216592326704) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 8855419042361449857082) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181492323) (lf 1044926382410612748) (lf 7181492323) (lf 7181492323)) (lf 3391803)) (node (node (lf 8043492070650799079562) (lf 954848888547246108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663171) (lf 139653681234026) (lf 1663171) (lf 1663171)) (node (lf 131407411962059) (lf 8191048005539336503318) (lf 131407411962059) (lf 131407411962059)) (lf 3457383)) (node (node (lf 3422871587) (lf 1053936877918650412) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 747674506507681800) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 936849888300892192) (lf 8121147495) (lf 8121147495)) (lf 1116978478555529244)))) (node (node (node (node (lf 1335431) (lf 11543863340) (lf 1335431) (lf 1335431)) (node (lf 15302172834) (lf 136350985551916) (lf 15302172834) (lf 15302172834)) (node (lf 62128917192721) (lf 999880487445102600) (lf 62128917192721) (lf 62128917192721)) (node (lf 3080313) (lf 7674737337554715590692) (lf 3080313) (lf 3080313))) (node (node (lf 1302673) (lf 1080976069815566412) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1144042956669141044) (lf 16040452263) (lf 16040452263)) (node (lf 120410617757850) (lf 127556636950536) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277077) (lf 1071971072872398928) (lf 3277077) (lf 3277077))) (node (node (lf 47832447000599) (lf 981868287690866712) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341803) (lf 131955086458956) (lf 4228341803) (lf 4228341803)) (node (lf 15638241445) (lf 7305586274501646270484) (lf 15638241445) (lf 15638241445)) (lf 3195211)) (node (node (lf 2214846487) (lf 1080966172666970152) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 1026932871938097228) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203907735787) (lf 1071957876451164182) (lf 140203907735787) (lf 140203907735787)) (lf 3473779))) (node (node (node (lf 73735) (lf 1008906381149601846) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 1144016568389681204) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107619411) (lf 999883785980035080) (lf 6107619411) (lf 6107619411)) (node (lf 17114718431) (lf 127555698212902) (lf 17114718431) (lf 17114718431))) (node (node (lf 3288604689) (lf 1053962166686400523) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 8855355989767643299894) (lf 131953275027628) (lf 131953275027628)) (node (lf 105785658228184424395685918) (lf 6493920523659648335884) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211553) (lf 1071984269562069086) (lf 3211553) (lf 3211553))) (node (node (lf 18143619768329) (lf 1008892084880736284) (lf 18143619768329) (lf 18143619768329)) (node (lf 1423169371576303644) (lf 15704342614) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 135805324288199) (lf 7305658332095684329492) (lf 135805324288199) (lf 135805324288199)) (lf 3424597)) (node (node (lf 12819095703) (lf 1080976068271767592) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1144040757645852758) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792661942320) (lf 999883785980166170) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 14227767303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 131948912115764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745045) (lf 792724797103849480) (lf 1745045) (lf 1745045)) (node (lf 3187075) (lf 909835981346619434) (lf 3187075) (lf 3187075))) (node (node (lf 3422740499) (lf 1117019160485757030) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 125356808634426) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 6493974566855176880140) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 10469572636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 139653010145376) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131957033582820) (lf 8191246162823429537812) (lf 131957033582820) (lf 131957033582820)) (lf 3408225)) (node (node (lf 123705863938193) (lf 1144040757645852712) (lf 123705863938193) (lf 123705863938193)) (node (lf 1679437) (lf 9150639026026098540640) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 828753601639006240) (lf 811059) (lf 811059)) (lf 83571944112152))) (node (node (node (lf 112710479126669) (lf 16107044875) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768634421388) (lf 1008926169741606964) (lf 96768634421388) (lf 96768634421388)) (node (lf 16644833432) (lf 127555160375304) (lf 16644833432) (lf 16644833432)) (node (lf 3326217) (lf 1044949474571059248) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 1026904284635496472) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 14227767368) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 7305703363693911605260) (lf 15369789635) (lf 15369789635)) (lf 3244351)) (node (node (lf 18143888236557) (lf 837764092583575592) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1117004865827602504) (lf 14161600707) (lf 14161600707)) (node (lf 15772434634) (lf 1044923084546768918) (lf 15772434634) (lf 15772434634)) (lf 3457387)) (node (node (lf 12013838499) (lf 837764093523214380) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 909804095508938760) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 1044943975939096608) (lf 8523800663) (lf 8523800663)) (lf 327691))))) (node (node (node (node (node (lf 286725) (lf 9060401192) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 8486340038001930223660) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 675621309442588680) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 828753601907441700) (lf 17114800375) (lf 17114800375))) (node (node (lf 918828891648401546) (lf 116557292929096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485359) (lf 1026943867054456884) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275482) (lf 114361557975048) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 127556101013566) (lf 3293453) (lf 3293453))) (node (node (lf 86321931657363) (lf 10201137176) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 15435874376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442819) (lf 936849886958714892) (lf 15772442819) (lf 15772442819)) (lf 3457347)) (node (node (lf 2214830093) (lf 1144008871808172072) (lf 2214830093) (lf 2214830093)) (node (lf 15369609411) (lf 1008926169741606984) (lf 15369609411) (lf 15369609411)) (node (lf 62129856929871) (lf 7674593214670058078230) (lf 62129856929871) (lf 62129856929871)) (lf 3309935))) (node (node (node (lf 1335443) (lf 425995) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 8265123224305089069100) (lf 56627600613411) (lf 56627600613411)) (node (lf 132506252353741) (lf 747680004065902600) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712016057) (lf 101166210170918) (lf 16712016057) (lf 16712016057))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 1433735) (lf 1433735)) (node (lf 26941055115281) (lf 116560447045686) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332690001999) (lf 999913472794427400) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 8191264204709729747014) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 8855392002071987912728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12752216242) (lf 123159530176596) (lf 12752216242) (lf 12752216242)) (node (lf 61029808136231) (lf 6493974571253223391252) (lf 61029808136231) (lf 61029808136231)) (lf 3391821)) (node (node (lf 6375596059) (lf 15033172008) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 8855473095452583051340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411994799) (lf 1044943975268007958) (lf 131407411994799) (lf 131407411994799)) (lf 3424633))) (node (node (node (lf 1368199) (lf 12482723851) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 14630469684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 101165807435784) (lf 14295916739) (lf 14295916739)) (node (lf 140204310257855) (lf 7674755353052736733222) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 9371954895824997842998) (lf 1466419) (lf 1466419)) (node (lf 139653010940122) (lf 7674512144379207122956) (lf 139653010940122) (lf 139653010940122)) (lf 3195173)) (node (node (lf 88520954929301) (lf 774704901304713244) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216672799) (lf 125358956118106) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394278) (lf 828759098391920660) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490135)) (node (node (lf 53328528777241) (lf 126450683002920) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 9371954915616207143002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194321) (lf 7453376403172240179226) (lf 16175194321) (lf 16175194321)) (lf 9060024331))) (node (node (node (lf 352267) (lf 14630469639) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 116554004594740) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 936839987327189000) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 127558247759914) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 8043483061248158040088) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 139650460008506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843409) (lf 1044923083875680268) (lf 1843409) (lf 1843409)) (lf 3326251)) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371806279240076607646) (lf 139653278580836) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61030076801099) (lf 8191291198819703324692) (lf 61030076801099) (lf 61030076801099)) (lf 3391845)) (node (node (lf 1008894837821505680) (lf 11543150636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 182524098199564) (lf 9150639029324633423974) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023603) (lf 127554086584352) (lf 2023603) (lf 2023603)) (lf 85764591550471)))) (node (node (node (node (lf 286731) (lf 128652189450280) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 11543429164) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750395977) (lf 747678904554258440) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 7305703376888051138596) (lf 17114783927) (lf 17114783927))) (node (node (lf 385035) (lf 128652189450312) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 1144037459110920244) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066955) (lf 891817184522125320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 999907981276201030) (lf 3244303) (lf 3244303))) (node (node (lf 954848893111279762) (lf 123155503644696) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 136901614297241) (lf 17046683720) (lf 136901614297241) (lf 136901614297241)) (node (lf 195719848542244) (lf 8191246158425383026700) (lf 195719848542244) (lf 195719848542244)) (lf 3260743)) (node (node (lf 88521223348365) (lf 123151745187880) (lf 88521223348365) (lf 88521223348365)) (node (lf 15302492354) (lf 1053968763756265544) (lf 15302492354) (lf 15302492354)) (node (lf 69826438324327) (lf 7674638250666331865110) (lf 69826438324327) (lf 69826438324327)) (lf 3441009))) (node (node (node (lf 872488965) (lf 139646432870411) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 9371972904725949218860) (lf 56628540137507) (lf 56628540137507)) (node (lf 123159329734800) (lf 936831191234035720) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826438225983) (lf 7674638259462424887334) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 128649974693899) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 125356540198966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701855) (lf 130857453862920) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 1044957172628963398) (lf 3522841) (lf 3522841))) (node (node (lf 711652314142883974) (lf 9371972893730832941080) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 104466155454618) (lf 131955623329876) (lf 104466155454618) (lf 104466155454618)) (node (lf 13208400242012120989734) (lf 6125057704176870785044) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178833)) (node (node (lf 10805829787) (lf 16643981352) (lf 10805829787) (lf 10805829787)) (node (lf 15436669062) (lf 1026940568519524438) (lf 15436669062) (lf 15436669062)) (node (lf 1144046262788374702) (lf 1044957169407737878) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3539321))) (node (node (node (lf 40134925950981) (lf 1080966174479351866) (lf 40134925950981) (lf 40134925950981)) (node (lf 22542605918217) (lf 15704342580) (lf 22542605918217) (lf 22542605918217)) (node (lf 981901281160872082) (lf 936836688792256520) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2089201) (lf 1044957170481479718) (lf 2089201) (lf 2089201))) (node (node (lf 936845490254913676) (lf 1080987063388209163) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282388643) (lf 9372062982216054931510) (lf 12282388643) (lf 12282388643)) (node (lf 139652943790238) (lf 828744804203675660) (lf 139652943790238) (lf 139652943790238)) (lf 3211559)) (node (node (lf 12416393367) (lf 85766739230748) (lf 12416393367) (lf 12416393367)) (node (lf 96114251522628260181950494) (lf 136354072559706) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076870067985174806694) (lf 1044931880505704468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755)) (node (node (lf 10625756950164884652048) (lf 1026943867054456872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314784459) (lf 9372026973210245202010) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145137) (lf 6125057710773940551712) (lf 16175145137) (lf 16175145137)) (lf 131950455947275))) (node (node (node (lf 1663115) (lf 15301640199) (lf 1663115) (lf 1663115)) (node (lf 3288703013) (lf 119852807929908) (lf 3288703013) (lf 3288703013)) (node (lf 15101239449) (lf 12348375048) (lf 15101239449) (lf 15101239449)) (node (lf 3547567) (lf 127555698294832) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 10200875032) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 1008908577555529786) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 7305658327697637818380) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 120409073901723) (lf 131951865233436) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644359235) (lf 139653412798566) (lf 6644359235) (lf 6644359235)) (node (lf 1630363545429098538) (lf 1071984264596013076) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359079)) (node (node (lf 2617548835) (lf 981879282806980652) (lf 2617548835) (lf 2617548835)) (node (lf 13758980237) (lf 693631310173929480) (lf 13758980237) (lf 13758980237)) (node (lf 135255098540210) (lf 1044931881311010848) (lf 135255098540210) (lf 135255098540210)) (lf 85770967367708)))) (node (node (node (node (lf 548899) (lf 11543085063) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192777) (lf 891794094777597960) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 936849888569327652) (lf 25233924214) (lf 25233924214))) (node (node (lf 81605370723245044590002182) (lf 981896874993221643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1144040757645852724) (lf 12819243183) (lf 12819243183)) (node (lf 122060489244874) (lf 909835981346619400) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178773) (lf 127556906319946) (lf 3178773) (lf 3178773))) (node (node (lf 30238247673875) (lf 136349643374616) (lf 30238247673875) (lf 30238247673875)) (node (lf 136351858475160) (lf 125358016593996) (lf 136351858475160) (lf 136351858475160)) (node (lf 15638241507) (lf 8781587004781436207116) (lf 15638241507) (lf 15638241507)) (lf 3457353)) (node (node (lf 87971467526284) (lf 12482723880) (lf 87971467526284) (lf 87971467526284)) (node (lf 47833655337027) (lf 1144042956669141064) (lf 47833655337027) (lf 47833655337027)) (node (lf 110621361578709332299202606) (lf 936849887629803542) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 100064618414134) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 1144014369366392884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 101165404733448) (lf 1728595) (lf 1728595)) (node (lf 1720444884026638398) (lf 909828290939273254) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214731785) (lf 139646433148939) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364418639) (lf 6051198665889813790732) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 1044957172897398858) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 918820090991149084) (lf 1253401) (lf 1253401)) (node (lf 434221) (lf 15033172054) (lf 434221) (lf 434221)) (node (lf 135805726957799) (lf 7674584206371291693076) (lf 135805726957799) (lf 135805726957799)) (lf 3342673)) (node (node (lf 10671579287) (lf 981896874993221672) (lf 10671579287) (lf 10671579287)) (node (lf 180324806475784) (lf 1117015860944044118) (lf 180324806475784) (lf 180324806475784)) (node (lf 62129856716849) (lf 828753601236353050) (lf 62129856716849) (lf 62129856716849)) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 1138760) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333091880732508168) (lf 112155286896692) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 186922681647124) (lf 101166075904008) (lf 186922681647124) (lf 186922681647124)) (node (lf 1974497) (lf 108863999754282) (lf 1974497) (lf 1974497))) (node (node (lf 3422724115) (lf 1035953267681312868) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 12482953274) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 193520556818464) (lf 7305604284502109274124) (lf 193520556818464) (lf 193520556818464)) (lf 3326247)) (node (node (lf 828750302635278484) (lf 100066027552796) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140200551866543) (lf 128657893703776) (lf 140200551866543) (lf 140200551866543)) (node (lf 136905372803301) (lf 127555698065428) (lf 136905372803301) (lf 136905372803301)) (lf 3318163)) (node (node (lf 123705863954589) (lf 1144039658134208552) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053962173263995018) (lf 8855473106447699329120) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 974947) (lf 7305649331493499338784) (lf 974947) (lf 974947)) (lf 10201653272))) (node (node (node (lf 81000834017446539126980612) (lf 15704342535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11812577444) (lf 131948912230452) (lf 11812577444) (lf 11812577444)) (node (lf 15034122392) (lf 101166881308680) (lf 15034122392) (lf 15034122392)) (node (lf 3227913) (lf 1044943977012838448) (lf 3227913) (lf 3227913))) (node (node (lf 29138736029715) (lf 8412490000317058220056) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015642841255) (lf 9150666026733141884986) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181459523) (lf 101164465340428) (lf 7181459523) (lf 7181459523)) (lf 3178813)) (node (node (lf 8043618172539877081226) (lf 954848888681562140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 130857656139978) (lf 828750302432985110) (lf 130857656139978) (lf 130857656139978)) (lf 3359083)) (node (node (lf 6644097059) (lf 1144008871808237612) (lf 6644097059) (lf 6644097059)) (node (lf 5436465223) (lf 792710503452475400) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 999900283084193824) (lf 8121147479) (lf 8121147479)) (lf 3489988615)))) (node (node (node (node (lf 1597575) (lf 1008900883591462956) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 139649520484396) (lf 125355869642914) (lf 125355869642914)) (node (lf 101553310987325458780586000) (lf 127553281097736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 8191246171619522560036) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1144046255204073524) (lf 16040583343) (lf 16040583343)) (node (lf 999919527894007962) (lf 1071965570347876360) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293461) (lf 127558248497246) (lf 3293461) (lf 3293461))) (node (node (lf 47830836371475) (lf 1008889885857742872) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959775259) (lf 136353133035596) (lf 3959775259) (lf 3959775259)) (node (lf 127558718603428) (lf 7674521155976508391444) (lf 127558718603428) (lf 127558718603428)) (lf 3244363)) (node (node (lf 4228128799) (lf 589864) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 8265123241897275113548) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090799) (lf 7674701301061115166742) (lf 132507192090799) (lf 132507192090799)) (lf 3506547))) (node (node (node (lf 188423) (lf 1035927978913873974) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 589876) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151171) (lf 738678302235164680) (lf 5839151171) (lf 5839151171)) (node (lf 17114718399) (lf 1071957877524906022) (lf 17114718399) (lf 17114718399))) (node (node (lf 5436088337) (lf 1117012563415990362) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328720) (lf 1008906378532274230) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105785658223678075989245982) (lf 828743704692031500) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244321)) (node (node (lf 18143619751945) (lf 1026906483658653724) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 16107044950) (lf 1564735) (lf 1564735)) (node (lf 135805324288167) (lf 7674593213570546450452) (lf 135805324288167) (lf 135805324288167)) (lf 3473749)) (node (node (lf 14966579351) (lf 1144026463994478632) (lf 14966579351) (lf 14966579351)) (node (lf 58829174300739) (lf 1144046255204073558) (lf 58829174300739) (lf 58829174300739)) (node (lf 202317723467824) (lf 7305703371390492999706) (lf 202317723467824) (lf 202317723467824)) (lf 3473791))) (node (node (node (lf 79791760605869320014209030) (lf 14228217940) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267569981440010) (lf 981896874993221684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641470487) (lf 101166210138120) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 936857579513495594) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 1117024658043895920) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 126456320278586) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321377) (lf 7305631306099873546252) (lf 15101321377) (lf 15101321377)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 112160655638556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019321196298414) (lf 126459138850916) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 136355080093924) (lf 1044943975133790228) (lf 136355080093924) (lf 136355080093924)) (lf 3440993)) (node (node (lf 123705863905425) (lf 1080992560946429992) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921869) (lf 9371999954911015813216) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 7305658338692754096160) (lf 679987) (lf 679987)) (lf 1008889888475185176))) (node (node (node (lf 112711552868493) (lf 16643981323) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1053962166686400564) (lf 1433647) (lf 1433647)) (node (lf 136354475966616) (lf 1071953475719790600) (lf 136354475966616) (lf 136354475966616)) (node (lf 3178765) (lf 1044957171152568368) (lf 3178765) (lf 3178765))) (node (node (lf 46731190509573) (lf 1080947480969248792) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322663) (lf 704584) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789603) (lf 7674638245168773726220) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 2214830107) (lf 11543085096) (lf 2214830107) (lf 2214830107)) (node (lf 15235342531) (lf 1144026463994478664) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139978) (lf 828752501456273430) (lf 130857656139978) (lf 130857656139978)) (lf 3162479)) (node (node (lf 15235063971) (lf 7527109346167288709164) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 936825693675814920) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 7674755349754201849888) (lf 8523800631) (lf 8523800631)) (lf 9060286504))))))
set_option maxRecDepth 524288 in
private def p33056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0414131808a04c2097c045025d3b260368ec882eb01b40ba417380da05ca7fec37b07551b7636e825c9ff7098410c4ff980ca03540bd815c9fef141c0164f7b81723dea7fac285017a0aba7f9c4e31ddd3d2628e838e812f025c2698f489fe3170c7f7c4e908693fb626f81e4876301241d847018eae1c026cace3705c23652512c4a914491c8e38187228d631ec43584feb9e7208ea7c7c063016609c401b80728dab00647c786d49fd3034c09c81209fcf01b40dd86cc9fcb083c76b4fe3836202aa7e1c33312b5025e06083f9012d1a4634880969f4b01047d246cd819a02aa352c6cd00ed1a763c2869c8d1f00f404b803d0d1e1e843528fc302413f862db84209fbf019c7bf4fc58e1219ca334c03d00d219a47e843af808e15041d747718f321dc27cccf9903a13d961b58fc49ec73d8c04b4f3785123cda4f0c70b0e3b1ecc38e43d780de0f5a4efc2b901551c3604b8f6502451a2e04b868b0d1e1ec43d086730e1a016c00483a293b7276c4ef858f13c13f76023829501553f660d280651fb13f6e26884249e8f0b847a34fd981b63f361708f7e87b73f341ed4fd7805e01da7eac6770dc13f461fa803d06d63f427e9c03d1fa30ecc1d24fcb9f96025a7e7c72f08413f3600f80aa9f971a3c33b805c8d2b1a5404b4fc988ba052423f4fc7807a04f40914fc58ad60f227e1c2dd04853b862698ee09f831a2c04b4fbf9e7208d23ccc7b50f3217827dec5d105853eee01e824f006601627dcc3f1085d3ede09e80b704a20a0c7a34fb589a610927b6c09d015218bc2cb85b505853d1e01e8f6d0eae1b541198013000e3d1a7b6c03d0cf61aa47b64f639ec608e237fc7850dfd3d267a481d09f67098415d4fa581b6068c033832105c205747d28f670d693d4600c80971ea2197a372c7570dc93ec602281bf025d1c4e38187129f5f171416146cd8d9a025a346c68d012d3eb61908f53812e3d4c0ae4ee1812e1094770868a9f573e0c0e54f5983f63d627d4c03d015e01cc02d8fa78cee1a0a7d2c0db0241096e190825a9f4710f425184869f43128c5e94f2d808e3cb27cfc43b08a53e76033825a9f173e2c5704f9b86622b8237ac7b50de93e667b386be9f2f1cdc38186888d0f1b943ab86869f2b031413982ba9f2717cc25286f29f2301ac06282730105199633287369f1f1d5c3314f8d852a090a36dc7930db50c5631583148cdb19b43a04f2d852a3cb2781cf0309ad3e2e1988a4e9deb1eec3a5c7b50e951e9e3d487a68d271a4c04b473b8f6a1cea36ec6dd1dea0aba7c4c5fd095218d23dbc7b90f6e3c8a7c3c7b10db93e160f9852704751b463d086d09f071afc33bc7a10ced3dee02082511ef53e0609e81ca9eff00fc04b8f65024d3df606584e903d13dee01880588d031ecc3404f339e660ac27bccecd0ec93dc6033804103e63dc412e86cf0dbf1ecc36f4f639ec61b427afc0411ee11b3634587b10cfd19a63898665812e19a434a465d8d9a1b5432e86650ce61c447af4f778d1e025a7afcf5f00b93dd63d0870c9ee71b543ab87109ee307cc11a4f6f86d6118c1d44f6d80b2001409042b38566025a7b5c06f01553da67b280969ec33d8404b4f678f421a927b2c6a51ec71e843474f618d2214f409042b38d260acc375c6650dd53d7e00483a48d431ec43504f5d807e00cc05b813d1eb70164798c0971e6219ca7acc29b008e0bb412146b78f0a1ada7a1cf430d993d5e0d181209eab1ec436646b38f661aca384c7b10e113d4e3598f518f661a327a7c6bb03993d3605e8f4b8396025c7a4cf310d751a9e35387850da53d1e09080591e8b1a847a1c7b10ce51a663d986989e8302f479a4f3f80de0f6a79ec6650da93cee3dd87798f6a1de279cc6d5012e19943494f3783e608ca79ac2af1e67025c3748f318f621a2a797c04705363cb60fd82429e5711740884f29808e0a6c0fd82448f231efc2dd866b8cd61e42767c02b043105de036817686c317cc767435f86c202a41af46f3882e3c1a337c66f0de5080e10082030bdd3c9e3a0861b0cdb19b43d646718ce21eda792c5f50c2d3c8e2f986348ddb1ed437646718ce21e8c30d4f218c020e7c2344f1f8be6186a78ecef300593c6e2ff86348de31ee43784f1783b23c5a78cc1c31e2f042c0c84f1588761152789c11d05cd1e6e3cd85e08e7b1ea439e46ad8cda1ab23a4c7b90e913c4623487390e871ee43a146ef8f521bba787c6051e1b04742354f0b8c6216e4784c7b70f721e2a783c6171e0b1354781c7a70f521d7a780c43908a53bfe014838c9dfb07f41964efb86f60f4a77cc06f06f60f6a77bc6550cae158a77ac7b10dd11bee14282b306961ba43d886fa8a7b1e1435343ad80920eb4299c5330a7a17ba779c1fd03fe17ba1d5c04907553bc6315815508fd3bbe0da84c89ddb054423f47538f621d4a0f5c09b014a079a0f2c1eb013a0792775c4e308693ba61618ee78152079a772c0c905813b8e06482c29dc31ec43974edf853216c21e9c06f07a53b760da81e09db301bc1ba8ed89db701241b983ac9db30fac1e94ed78c32143c76ac7a50ecf1ed43b34ed3877a122a768c5f30a9e1604767c6190c661e8c766c7b90f6d3b2e2fb861a9d9303c40ba4ec78bf2186a762c447089200b2761c4a31d8310f42424ebf881e3afa5d1c411082e2e8a75fc39f0769) (ReplayFast.packedGroup 6 0x197c33a470d807e1c327eacfd51f3943fe13390fd83e63e7287dc51d0439140e28190f98c2217ba87bc09f0c9216ba87ac07f04f143ce14081f104c6097215ac5b7056943c60db80e902693da60ce8f69024943be26a875d0ebe1cec3d384550bb2185a876c33f064d1dde3a887c10e9e1ddc2c2856d0bae18c2162c0c5010d0af6162809f057943ae0408196a1d33b3431850e78386135a872c4f10a1d438e21c8454a1c31d843e050df8b0a18ca86ec0c70865436e1bd83b0a1b3143486bc7690ef543560638086a1a70fbc868c3750719433e25284d6a19b1cec3b3850d0bb6114a246c4b10919432e21c873b08a54326040816d03290f8e20783e2a18f1c9c3ae50bba17615c2862c4a909ad430e1bb838ca183128479145718b0a15c285fc4fb0aed42f61e78496a1771dbc39250b98e7612a485bc75d09a942d60b68498a16713fc01650b1894a1222857c7ad0c3542b627f84fd005942ae222849693bf0adc4ef50a983ba075c05550a782a60642852c4fb0a3d428e395874ea14301a4031909ca13f01a40339094a13b104c1f2509b9f4642663a690978f4e186a84ac4f30ae5424e21d848aa12301043888f751e7a37167bb800f0469368603484010ec535d603580c301551dc63b8852c869f0c841a74d719ae2068c6d04d719aea35c40d58dc49aeb06a40d281ad1ae94136065904c9b43069c0d28da0a11f1a04385508d874a3f1402e508b836a422606580aaa10f060c03950858a0215da841c2850d261c041a450819f8a016a83fc2971f79130603684c10156006c0ba507d836e03a40b9507b89223b2283cc5010b5d41de0d482e10241407614481f320393f0614481f31f811b5636a8234a0eb06c40f45073831e41ca7fbc5091fed0dfe31684ce86fb0dfc1be85ee9f5b019c1458fac9d071b7c12f4d959b2a3a0a839c4ed03c941c67df838ca0df1df43a68484a0db10ec242506b9dfa0872834c1b103c1419e0f78fbb1e873d0c1194103866e040a7dec0cd1f79419629c83b0a0c70fe43b1506186e60eaa82fc045037a02aa82ec2970575416e7d38074a0b316d42c950578ba60b0a807c1bd052e403a82ac2990b8a0afa7f1c0451fc5414e1ee8074a0a3195c161504f851a3dda826c4e303cd412e19081a502b941261b1904786ca4116166832ca0870a5c0e086cca06f070481b46c983e209743648214a08316c42d7903f8a0215f281ec7030dad40ee01483aaa073073403a86810d791be67df839086e30dc437c5037853e02aa81ac4fb0af940ce34d86829f073e0c0e650318c924052817c02f015e3f02816c02b043940ae0a98318a0533bcc10e50278b9a030c7f750258ce63dea811c3730719408610f901f80560e3a80dc7630d2a19cc389901aa03b3dec3398f8704ca097280dc05d203300241d1501788c6049a7a7c7631e9d3f3e3b18fcea02b0a7c2d850139dfa0862808c1790225403e177835ca01b0b741ae500b84c2021a804c67700b9401e070812ca00b192414f8364a00714741c850018e8e17827f4c0db03361a0c33f8f670d6204840ae82dd1fb30c6c1ae4fd7818e0fc40434fd386e60e427e3c6e504b93f06039868704b91b76033826303e21b727dfc37906ee17ba7dbc26101053ed60d387629f5301647a28f569f0b0a7c31f83648d931b243704f718ec213527b7c13d1ead3db6315856086170cc408143038606179c185468f808e1a3a04bc0c1012d3d962038f6c8dbb0a0436e46a580c61a927b1c0411f7d3d760208f628cd30ff4334465d80861972774c19d1eb9096e033825a8f730fe47da47b5850a0ad23d9c0691ec91ec61478fd88f53010c7c247a187fe3dba3cfc0631f511e760648ee88f3706747f44797833a3f1a3c9c19d1f6d1e261fb8fd28f0f018c7eb478585123dc202ec03d00b9016601e805880b700f402d405f807a017a0aec06502b908ce020823280ef018c03b407980c601e212ec06704b9057e032815e82c301940b043a580860e92039c06300e50f1e03483c68747010c1d143a980860ea21d3c043074d08de02082368477010411d4235808208d211cc0410471049e01f8126824700fc0914125807e0492090c03f02410f1603483c480eb018c03a477f88260f8212fc06704bd0f2603483c88efb1ea43cd47738f521dca3a2c7a90e891da63d487688e4f1ed439346618f421982364c7a10d911a6e3d0869a8ec71ec47e0465b8f62196a38dc7b10efd1c163d8871a8d5f1c1435747618ec61d823a8c7630ea11d1e3b187468e831d8c3a0472d8ec61cb238cc7630e310dc63c983708eef1e4c3be47758f261dd2395c7930e551c5e3c987168ed71e4c3b546f78f721bda3b7c7b90eed1d663dc876e8e071c0c3c447578e061d6239bc7030e6d199e3ab86668eab1d5c3c346cb8eae1b2a383c7850ea91b063c286c08cbf1ecc32f46c78f661b1a2f0c79f0bc11be63ce85e08def1e5c2f043718e0e0dc219ec6f70679199e37c833c8033199c00c46638cc60062330c6610031197e32f80188cb7196c00c4fff8642069414583489e6f010479b4f5781b600fc7ab4ff983363fe27c6c0471f193bae0658eea810f01ac0434243808e090a1eac06f07a90f6603783d88497011c1254247808e091a122c047048909260238248825b01140964133808a04ca09ac0450269021603580848107)) (q (ReplayFast.packedGroup 6 0x18c3e483ef180147e624080a50136011c022803b18be31a46138c6d18ba124c1438c6500d20dac1e287230d2a067462091f782aa07a2639c4170832102c1d9864f0b82173c15387ff014a133424c8c3d88b611d2153c0a5008e011401d801f099632246348c31195a31ec148852718e630f403281a30d2a1c0c2c985651e7e0a9a639c047014a132c6348cad0a4e0a440228c310ffe00ec00d817508fa054c0aa819718a246b40ce82a799460a9c63951f586d60f128f9c5270b2d44be0d1912e861710ec22987390e92121c0bd830b1ff12fbe5f78bf1030230d25f7c18302f62fba3f1c7e30272135a8f8c0a5013604dc0f49078a3df02948f6c64f099947ae03a9033a06604128f3c06300d21f245fc83ef1909474e3e5870ca3930a441418c8d0b8a31da3ffc0a501361d7c8f3862b10a621ac3ff847103d2472422e90790fc615543ed51c988e218ac02480471c6a1f843f187d30aae470c8e447ff814e026c0248047003e474c71a83910aae1ffc16191c4a3a7029c04d8047003e0ecc62f83910aae1ffc28e82c323a547a6435841710f5423600b8007211946fe0228c32907f231c41f91bea3cf1d7c4298811014a1934266508f89e2143283cc04520f1045e08c81171ea138b684780749023012475783b319551f8e3ef84170fc51ffe2ab87ff082e2042118cfbb0ce608c43b14e098092011c6318e0904a638b2705c04718ce382c1298e2ea39f026c2ab843490170e7c405483f907a231c11588088ebf20fc3af5079992641e4609804521d304e46155079808a311c649cc93027a04fc68d4c939a5204ec6bb48ad84761a9c09348838036044241fc629107d21ce09e8df69083026c2e68434907f04dc052809b0ca607a421a88609077011461882e1192520e67278eaf0faf149c75e475f8c4a193402480470fae11c44568623061e473c3af883910e6153441d8581116a22a42ff91e29077181402480470a9a160444191e310d520e60248047107a20ec420883f0bfa153426a858121d21d6a3afc5210ebe08ac41c48ad88e219348f39079115a20e441f48ad8c9a41e405284cd23d221cc4298603073e22b283cc0a70092011c304854b0a9a194c83c48ad814a133402388b5115222b426a875b1d9a18c42938e4ea3d3012474751e7814e029402380450606182c18482cd06c547967b88634a3c718c47b8cf710f8147860b68190a3bf011409e813f1a41477609e813f1a3d476e02480470b4215328ecc73b08b121161988844a3af011c6548e4d049e38928eac057188d1f8602480451b26320c09e8df28fb71f843ed839f0fb9474e62b824d18ed47360238c5f1c56094c703488784a2093c7064861808a365c643813d1be91d7e3af88c711464734456475f90c246fc44688870ebe13528dfc049008e0e7c722475f88721d7c3a28f2110a520e641b883d107646fc41c51d18092011c8e551cf9012201c40291cd89aa432c3ae51cb89f2152a8e4c0491906471e1278e14a38b012464182511cd5470e00e821ca38318048008f20a37f10e479084d50e861d6a8b5c09b22d546f607e90e2a37719e438783b30746002402d51b985063d8a32ec65d046946de07780e5032146d61668328a36707bc8d8c2910469402620f90090e6546be32485b2a35b0fbc8d5c37507a546a606484df03cd469e14380b31eed46961018242a3470f1c2c987550e4146862418160a33f068c06d8126a33b00fc0d58692a2b70e0c2f746e786ea00b20a3c147025d0aae144823a854f01a42b581f3054e3d8c11a87850dae0aac3818592854f0a9c12e86e70dbe1c0c34682ad0b250a9e15482a722b6164a8cdc193032e038c0bb51998aea465e1c183d4a32b011c12280230155464e3d291918ece14322eec5130bba0b6a8c7c4f30a19462e252918b0bb617648c6c56d1e7618c28c5c4a50eee46028c4c5db0a25461e396876ca30b13ec2bc51838b0a436627990d90ad946062528484a2ff160c27a856ca2fb020413c517b80de40fa8bcc2a10b7545de7138e370ad638fa8bac2070a1d45ce3b4878ea2e308ac71e516f882216e28b6c06f00da126a8b5c5c3086945a616b85ee8c673b3431951678e82114a8b2c5810c65458e0358023043a09ea8b0c06b04f1457e035806d03294576200859722b71d54349515980de01b48ab4f138c0a3c4a8abc44509394556035827aa2a7008c10c5151805e0162298c5310bdd453e33585b8a29b17e48a642e78cde0b9a8a6c2e72297186c337c66f0f5d452621a83f2a28f12942435145805e016c7d38786a28701ac0368192a2831df43de4821867220827a2cf45024144fe14a9138a27b175c2ed8468a277019c1408692a27307ec12249e187fa0dac1d489e1079144de26f84cca26b03342195133808207bc32d513188020dac29383a8a25f036c386512d80d20ffc3b1512b816602f45f851298bf618ca893c0c9224b06cc0555123819206d405551219a1200d46ab47b78f6e1e8a88fc4f31dad447676a8618a23713cc28951198156445e036832ca22b16ec889c66b0f55420684083a2a2233bd4243510f8196030c6634d4385060a1c6a1510d805e0f7c03a510b8e061b9a343c1f300e61a1c7ce51098346036c0ae50539f4e01ca826c0af005e4134271842f02f2414a883c29b0485441606980db1965440e0778176a203) (ReplayFast.packedGroup 6 0x1e6420884f311320e2c4624511913a18720fbc5670092011c00f81f71a7a305c6af88d90a220e3c28e87c88a2323640fb8049182e159c46e856703ee012460b85251ab6357c6a8862b11b223443e680bb008e34f401d813718120e2c4548511118930260248c171abe011c69e8e1f0f931f2469a48d983ee012426e8d5c913b47643d245118bee185c3d287a30ece1d0c89e84690a2210fc220803303de44047dd454d8092305c6af80471a7a007c1c6838f08de147444e8d348a4b01240fb8d5d09b6159c0fb854d0092305c0238d3d013610d42e88c091a9107de2b3809b008e07dc1d985251ad235046b684db086a46a446385270b8e35ba292c1f70ace149442088d89813094440448d98766236246ec7df00ae202246cc8d90d3a34da46cc0471a7e1f2612788088a4b07dc1d984dd09ce359a0fbcc1d11ba1f240238c0f008a301c609803b09be302c0ce84db1836307c1fb80bf0c5614941cf846108ce07dc60a88d900c601a40328beb1832302424991ac982b011c60780a701360a441418c211f5e304246cc19d0d263cf460a41f7982618ac0238c0f03de07dc0fa8c0d0eca1e8c28e85110c2e236260ac23b0a530b7418b41f583ee07d437b4525808e303c0228c0700761f2c459836d182a0a3c1708f771efe3dd400a80dd01be0ea429485251fd5305660a8c2086db149c1488f771eea0ea400a836f06da3dfc17182df1fd7185c37b87a291bb304c46e81551815237660e84dd11b9305660a83610c9222d246ec045180e06740238c0f183a159c052804900761ffc3e688a9099a13244688475073e1184233839b088a231c30688dd1836307c05f86170f4a1d9c6a185ef0a9e0b1c3248799182a07dc14782e11fd5350e27785170a1a231246ec62d008a301c0ce8047181e026c01d8435085e16d42d083eb07e2308460c8beb052202c48ae4567814a026c0248047008a00ec26885950ace1ffc46e8c1b182e304c6038c1d086a10bc1ee847d02aa302c0ce84c909020fac1f88c1917d601a41fe836b183e0f1405885d122d61c8c6088d430d2940ae3878f750a7a3ddc006812291bb134446e4f47886a17346454e758c3a1f9272bc4f90a3d390e023804518be30ac6468c7703de06742028527049a02f43e391b88e331c643d64117850600ec34686932372197c79e85290a4a037406f82330dee045c3d186170fc9159e2b388dd8ffe40ac72148d78e3a1b3a451c28f1e8d159e2ca87ff0136011c72b8e751ad235046b68435085e0fac2da83dd1aca0ff41b591a90b8e35bc1488527234623742b390ef0c3a228c3d2838b0ece143446b51c18076477c0ce8f5aa353029441dc83b099939d672b854d8092357a2a4c54d0bc6152272bc595108239d472b91c31a6d395e0238d3f049e1ffc72b5003814a026c8fb4e75808e34fc3ff851d1a6e093c72bc8131e0a1872721c5950136343c6a984350b9a355a687c7ff1a1d387e00f90029b97221c8e64db58092011c71a91c50ba23a42639c5cd1d2116563ff8049054e16546398d511a1f117423a4c738b2a01241538c831d1e01146c9840b081e106420b87ff014a03d409d803101a631cc33986750cf61a0434c86eb1a1e34146da87c902ae46a40bc8dc1820a114423a4db5808a01246c980d3190600c409d80f5008e38d404d803b1cd6471414182b104c2021c04183ef02f23a2c082806908a21d8c23f81a302ae062c6e04d0f8092320c01880a500ea1e1c0bc81831be646a472b82671cd531ce0248c83008a364c09d8e91008e38d47dd8e150d3b14748e14595854e01240228595195a36922cac417054e31cc05280490b2a357434e84cc90f71474139821a8d3b193c43d45958ffe106420782a70b2a1f2423a845102aa04dc052809b0092006c01880d3195a37ec22d8cd71a1e1a740bc817b010a372c1f7849702e91a7602380491c8600c405381050d3a19e47dd8f7b1c3e3e5473a4cd7830647aa656c0a5099a193c8f44c9f993e36d40c08cde993f060c0bd8cd6992f187463dc66d1e0131ce0a987c891bf01240228d79027634aa46dc7c70ec522962f98630913b093c3e947e3879e15da3e7c2e1051e3da22cac417081e0a9c0248c9b0f9e011c6318045185a102c20c80a50076007c3e4813702a6055460b8c4b01a606743f184c9099a1204316889d1ec23ddc346869505be0b8438e8703191e192464f85950b2e159427a822f238210fc33083c5006a325c5fd83ef07a92276023804918c60a441478c9f0c92323a3f1c049008a30b40ce80d3008e318c386828918e11f3e02480a500d201943e78c971872124c63d47c98ffe11f2153c4170ffe0a9c46f861d0f4a1cec3e488a51e0222c23e4c7c9082e0a9c207889d0ffe0e2c2b147c98ffe105c15388df0c3a1eb43b083b3081610644088c8b237e30c460f80d30fc6011c1d98c6b237e1f3c0528049026e055445884cd18a60e7c0ce88db0f9218342a6828f18e532563ff8474854f0a9c8f7881098f7193c2654c738c923252618c15308ba11fa41dc60d23b51f26316804718d600ec7b0869505c21c0c64a85970c9232ba153c3b30816103c20c84170ffe0294022803b0c9e17042e782a718e647e42668c89186231ec23e847508b604dc0a98155092e307462880d3033a1f2441d8cad050e3d8241dc0a7014a0b741b2883a8f93))) (q (q (ReplayFast.packedGroup 6 0x8bc08b84e71ad1045e0a9809702a20514117823108c618ac08b83b90e2e1eac30e88b2822f05443158153012e0514117823108c606ac20180470cca12f429483f107de34fc6a68d6300d20dac08b4529808e00ec6638cb9197a0fac2748cc5196a01a409e8e22897b100c1ee8231035618ac33284bd07d6109c27480af005e018c23181ab0806011c01d85630ac2147429085290a9a015c09e8d250b42348a2a6c0470076388c6978253100d14a6023803b1a72349c6a58d31027a1e847e28fba897b14a46a64231808a139c68f422f828a025c0a98045045e118c68f88411a4108be0a28153012e100c0a88047008a08c425e862b1082347c69f81ab0a9a331c1f78d6306d619946a68069022f0a0c12880b90076388c7bb8137009a3dd408b83a9002608bc7bf46658b9e30222a6c84107ba00bc05785291a9a011c69f80a7013600ec60482bb0b8a09846b582910d4914a6057802f008e34fc01d801d04a20a0c2d086a51a6e098428e821a897b08c4201809b008e01146b48d411a420fac1f88435035635946658069005e02bc25e91311ade172c6a78251050647048018d2c897b02bc03480471a8200ec7ba8f7705123512118c403008a306c60384bd07d60fc40d58c1917d6307c04d8435008e303c01d916b0ba2308460891311eea469a0a2c153012e100c0a880450766301c60f8463028a0e2c11884d109a63bc46054231897a1474606838b182a011460381ab07ba00ec118841b017e302c2758ef0883719942114231883608c225ec06300d22fac1f78c18846316d40238c0f03de30540228c07035600ec34a8757097a08c47b1824d18123042118c62d0b6a029c290858b0b6230820a2c0970766054460f862b02a60114603846307ba100c118854d183e30543158045180e06ac01d8145181602fc211872f0ea644b43b184b91832018c24091ad17d505160e181550fba22cc0a286af0f5e1872118c151012e0ecc0a980a50136134426991f71815025e0a88153014a026c02482310f9e356c04b84d109a647dc69540978092305c6af88830c56011468e81ab07f202ec0238d3d0076007c04b88131eee1a5433b86d10e6e14a41c783dd084615362da85628a53147469a824f03de3eec11981370a51025e0248c171abe220c1fc80451a3a011c69e801f117e34ac09e8097071e153428e87cd1a6a093c77440978092011468e8c17027a220c0d580bb008e34f4250803b07ba025c66183ef1ab2125c89684450ce6387c7dd8d34812f01240228d1d182e04f444181ab07f202ec01d80630d2a1cdc04b84231a9216d460448bf8092357c3158155117313ac23e489d87de0212441c047009234f414182911a923584430c5c51811204e024806300d2330c8d68d588f9f23240a845118b1614aa118c4e702a2054c250809b086a10bc1f5823108b6125c28888a9117212c432788d28a23054c2508151013610bc1f58231086a116c24b86290812144445f861d0e320ed2288c4a50946193c45a42318c5211d20a8c09b009208c40a884e718e610d20a8c2310f9e144460984e7013610d46458e1f02a245ac2e88c571c86311a288c153080608c400f87cf071a0fc41f5809b008e011401d88610a223a5c6cd8e3d1a1201a40d58463015e139c21a88131cde22747114813808e38f40228d9b003e0e341f58e970076172c7508883052244c409b902a8a2308c400f87cf0722387c273809b086a473c2e88dcb100a144440948618462007c3e7838d07e20f740a9809b008e011401d8d1b1a7632fc6ab81ab08c600bc0578e1f1a66093c2d08d470ba210d4274815720f21f723e7c23102a60124022845d1aa2346c2318d570f9e34a43f0c4e910811f3e0228d1b1826070c09e81570fb908c6024823108ba304c6a883b31aa508c60a98047008a00ec3f084030f9e354c6438d971c7206ac2318e9b1c3e054470b88611bea00cc12780b700b219cc38486a1024a1e5c006801504620ea23e7c1530fc2100c00f838d07ba011c022801b0766322c6098c5f1856479c0a881ab08c6311c05f84d3118a18943288111007604dc3e788b31c2a22d2462c151188e011461584630356007c1c683dd23ce100c0228c2b008e317c01d862508fe234409b836d0f9e32341b08c810c7e234a3f0c1530092354474681511be6134c3f0415182a223723f0c04919061f844628df29f5f19b42294f5f849e201a75cc0a7014a19441b24e238172094414187630e1a19cc00280589c2b0db41b04e01814e026c82b4dfb89a6118c4544d6d83e63d8a6b3c2891ebd357612790669a1f09c43c38fa700b1316e15082511c111ede3db8f1e983b09c479945a1850607bc13886a500ee0e7434186d1046907de02382830502316a0a9c15303ee16844648c889813029c04d82c28b4313742d0456782da46d20a9c5a103ee159c26e8152918b02dc0248047008a006c1d98d931d2238d40ce8e1f1c2a3eec33c86c1202207320a9c8c502a6237622e888282a7054c0a88df69193117446448c58092006c4628e8f11b311740a98110918b22741d984e7118923260a98882918b02dc023804500363a646d58e4b1d7211740a9819d1c3e043c71181791f063eea44ec01b026e3caa3e4ce01076637ea2d0cd0f03ed149602480470f4a1eac3b387171a860ee42a785ef0b42169416388cd1192) (ReplayFast.packedGroup 6 0x387c1c88dd70a1607bc10a82631bc90b7e04b83b70092011c02280b7027e138416f840b077e06746c28da31b1a1a1c7bd86790d82074a1dfc3b7012e04fc0248047008a1ebc7208da31ce63dec12882830f8e0efa3d7c3b7012e04fc05b80310092011c0228687039a1afc33b869b00b21ebc3e58f7b1b0a1f1472247cb8092011473b8d8d0f8b387c06984f788a2041221fc049008e471471a440b887e1a1c1db840b05be025c09f80b7006203d4053809b003e13dc069819d039a1afc15d869b21d60414228838c8d0f13443e744f7809201143328da6887f138402486651d59102e16f84e1076e025c02480450f8a102c21f8da31b9213dc884831b008a01246d180471c8204fc01880a7014a00ec3438673077e1a8414787e50f351a1e02280491b46011c72080b7014e029404d8fbb1c3a0aec13982611a1a397c0398fa51fd23a8a27bc19d027e02dc234c6b10d76072a21fc3b7012e04fc3e8880b08de11cc3f687ef192e1fd2205c7c5076e025c09f80b70076102c27b843f1016134423481a107f23d3a27bc049008e1994722443f80920a243e588611cc1102e00d80a502e60c6c3e28049008e390420582891cbd102e02280491b46011c720813f016e00c400e83bf1f76387410c826104e634343438e5e877f0674069813f016e00c401d86730cea19e435087630d321b043cb8105039a114426884a719290b7e27083b7012e04fc05b80a501360124023801b02f2060c0bd82df1c8234346e4808302e6098418d83bf1f22387472f8fbb03de0a247ea43bf803602940b9831b0092011c7208e7311663dec3398f8721fa397a16fc097030605e41db813f016e012404d8047008a0b7c6c28cd11b4e020c13086651b1a22cc7bd825106e319ec37582ae85bf006c0bc80a5012e0edc41f81750306012404d804705be38d46778e45010a020c1f7862b0cca029413b8e1f0a3a116c77b856323da125a16fc19d012e034c0bc83b7107e060c09f80b70062012401d840b1a22199467e88b31ef61e4c339867505c60b7c350879719f2019c80e87530ec610fc1df84f706e1102e1db8097013602142058f91009222c41f78665113a38847308069049e1d1a458c3f507de227602486651d51102e00d80a502e60c6c02488b3113a22fc20588b107ea3aa244ec09b1139102e45980a5003605cc18d8049117e22c41fc840b07f60fd42068ea71d5613742e088cc917f019c0348e5c9167012414182891ca122c604d808304c20674069813f016e00c4024803b0ec61a347b086730dbe01647bd82251f3a394241fc17b02f204fc05b80490136011c022803b193e36e46b98dcd010a06741f78dc70cca01a41fa8dbf1ef60a0c798474785123ba2234c7d108de11cc3f687ef0fea10e42fb84690e8e42ba405c7cf0fe11f968068ea289c31f940ce8045009206846d284e1008a012404d84350b9a369a3f2c3b7012e026c273842f086a1f94405883e91073d9c069879b044a198241fc3dd009217342e9813f0062344473b85a110273e9c7bd480b813610d421783ed009217342e985c71d620a4409f80b7009200ec7548e771b4240923f2c09b086a012402385cd1c891f2e14882891cc51ebe62d80491c12093c7074529814e026c15d43b78092025c64183b70a9a312c3d7852909a201240228c2d033a034c09c81231ece1afc3558757014a006c05f81cd02f205ec61c81750902137464d83f909711ebe0248045185a025c64183b70a9a312c0ce80d30272048c7b386bf0d461ebc64c80bf0f9e07340bc81830f962fea3e7c4d30b291f2e024809b0106098463880bf00920114616819d01a604e40918f670d7e1a8c36f804718c6029400d8067051207cc3868f9d08160c6c0e6817302f630e23d7c0491896026c21787cb006a1eba3e5c3dd0d0201243d785a1830616823d7c3f117f51d4e03381f30cbd1abe01a85a1816201d22a6c4eb200511b6082869b0d690ede02483b7012e0114616846d02721532236c5a1076e1d4c23686af0fc91d4e32a847a8b43025c0248c83076e16840aa8c99189602fc0228c2d033a1344069804718c600ec3d781cd0d7e3d9c3cd907705ba1d4a3d7c185012d1d4e75c8c8e8e33060c81c45a189ce0eda232c0b119ad0ede04d83b7086a17340248c9c876f012464185a102aa312c00f8c990e32134c1db862b0c4611c4187839123a220fa1dbc0491932320c2d08045185a0554625871909a611941db88d08e331ffc2ca88d10d5f17dc1dbc6170e320eda2d0c62908f915362758c4a8a53139c64c44bda22616e21b6c2e10f2508c609e8f8300b1054e138807682a31eac30e411789ce10d204bc1530136011400f8097022e0e3422e815104620ecc6908d6908c610bc23784e90fba04f46964231803e0e3422e8c1e82a3007c08b838d08ba0e3c04b815102a6026c022851d046211bc0aa842f06da301c6058dfb18350db602380450766347c69f8d3708c63d7a118c1510c56007c08b838d08ba0e3c0a980970806026c0238045007608c41d984bd0862347c69f81ab08c61f2c45987dd1162187402987ab06da453a25ec5510fb6015c405880684630544315847d003e045c1c6845d012e054c0228c0708c6195c44a809b086222c42088c1a822f054400d88d9022d08be02281a10356308a0a2c04718ce02fc6204117828a)) (q (ReplayFast.packedGroup 6 0x2dc1d9803101a6011c01d86cb0d7a39341cc8e248d9702dc1d980a5008e33cc675824f1f7619cc3508f550f9e1e5c83b8d13073e342c26691b30c92345a35ec62b016e0ecc01880d303061af436580590cea1a646e046cb8cca382a35ec0b7076600c4069803b073213047bd869f8cca3842260c183033a02dc7d5439980c60e62227c3b30062034c023803b1bc2380c2278ce300c602bc34e8dd9073307bc1cc8fbb072e4402227c44f0d3a3762227c0471bc200c401d824f03de0efc1f786651bfe37b4034836b22023dea1ccc1ef049e018c0578fbb0ce61a847aa913302460e640488234876f1874171c43b1f5d0a9e23784d10766055409b82a705c60ecc0538047003e0e341ee86651c9a380c1db81831a2a434c7ca8eb523ae389403483fd0e8e39921dbc19d016e00c40538231039a475c35e8f950d02168468a42e38062026c023801f1bda39f471780b7033a0e4470f850b1c22093c7dd81ef046219d40bc81830d8e33fc7db8214854f11bc1d982a70542011c1288e4d1c3e382a153c13702aa034c05c803100b219cc35087cf0766011c15384dd1c950a9e3e783b320ee137415342c1889e17ba153c0490f923a943c982dd1d7107ae0f5809701ea41e427591f083d70b7c04b8045003a0edc61580d30d3e321c1fb8c8b054e06ac23182e318ee07ac01a803917f221ec62b41eb83d60f743af83b7012e011461580d30d3e321c16f83f7054e06ac23182e318ee1b2c35186990d021304645804718be029c04d803b0f86387c62b81ef0cbe0dac64283ef17f202d403b870d04c2472416047c3808a30ac06980a501361144082817903ce11bc3ee41eb876e025c0228c2b01a61b2c35186990982322c052809b003e0e341c784510a3a315c01c810502f207ac23781e08ebf1b2c3518699076e025c0228c2b01a6018c00191e717f20f7427b42e3808a30ac0238c5f050603048e942a789820edc16f869f190e322c0238c5f0092011464484df054e1ffc46882e3107a0c0c19f87b711a619243238c8d0612149c2f5854f118d0b8e3ff88d119120114615804718be012417082e319021edc30b88d30f4a19243238767191a149c4638d430a9d1b2e26083b705be1a7c6438c8b012e011461580d3008e317c024907719021f3c64484df054e1ffc46887b711a619243238c8d0a4e231c2a785eb1a860c243b5883d0f560b8c30b44c1876e1a7c64382df07ee025c0228c2b01a6011c62f80f5014e029404d803b02ae311c3e1819d017e1a1c3ef86cb1ece41dc3cd812319020b742318c890ebe1a4436081cd02f205ec1b284c1186d1d7e0238c5f04521f4a365c045185606740238c5f00763ddc1448c6e8d3f0edc04d869f1e8d198601a806301a606742d080b10d0619fc7b386610ec608b4090469f89d201141db8c2b05be025c07a81570fba118c26d8c888a9b026c1f884e0876f0b7c04d83b3076e02bc05b854d1d3634246fc83f109d210ba2a6c3b7016e02e405782df076619947368cfb204e37a21dfc09b003e0e3c04384f70a16098434f86cb04290ede16f83b3008e0edc1df8e391d363eec34e8e16877f025c01883b700b20efc21f869d1b9510fe0538fbc877f0edc16f809701360124023801f1c7a3dec73783bf1d2e0fac2178431071a172c23785490fb50efe16f83b7012e011c71e8f7b1cde01146cd80d30062016401d806907fa0dac21f86a3077e37e43cd819d110608a47bb43bf813613a41df443f808e38f401d843e876f0b7c1d980970062026c0238045007619d41db8e3d1b363a6c2a684e901a610bc1f58e9706d610fe3a98e5a876f19cc350867505be0ecc04b80450a9a1d7c6cb80d30f960edc26f87cf1d310ede04b82df076601146cb80d30d321a04018801f087e0e3422883b7020910fe1ee83ef087e341a3e5c09705be0ecc0228d9701a6011c71c8675006200ec74a836b0ea639623afc7e10a9b1d7c04b80f5008a055c3e186730d4219d416f83b30062011c01d8df51b2e38e43cd819d01a6048c1cb839b0a9a197a3afc09701ea01140ab86750d020b7c1d980310136139c21787df07ba0fc43e887cb09421d7c7828e748fa335dc2d08cce8f97025c07a804502ae1f0c33986a105be034c3e58df70f9f06ac23181228f97025c06986730d4219d401882df008e00ec3cb879b033a0e5c231839b0cbe38ec2a6c22d0ec50b7e024854d05be3a4221fc075076f05e40f542df85be13ac1db854d0092025c01882df008a364c09d87cb1d1a02ec0238e3500761f3c74781ab07f21994735843f05063dec46d86728f9f153402483b7012e00c416f80451b2604ec3e58cad1d191f2e02280491b26029404d803b09d2409c217843522d634141f58db50ba23a4c03180af1d1601647358287080219cc33a87630d0206ac8268e8e89ef026c00f8085071a05e427b47c58b9a3baa2a6c54d05bd1ebe1388072881713a480143bf8ba610d216fc04905be0efc2058dea89c3139c217440b8cca37f21dfc09700920b7c0238ddf01ea0edc46f80a500363dec14186731f0e0efc0bc840b19be327c0b98de5063643fa205c097076e0b7c02483bf02f203d446f80471bbe3dec33d86eb0506094405c809b0106098415743bf809201146bc80d301ea237c0238ddf1ef619d436386990062041422880470092377c128801f1bfa) (ReplayFast.packedGroup 6 0x1a1c454839f08c6119c23088c70ffe11d41cc83dd08220e3c4668551107620421ccc2df012e07ac153869d06161a1c22d88c70f9a04dc069803b07320efc3ff88d10c2e0a3c14182910d361edc63f88d30a6e14921ccc09705be07ac153869d06161a1c44c80bf033a0fdc0aa813701ea061440581cd21d61b0c1cc87370b6a108a1dfc0bf033a0e6e1df81d08617055409b801f06160e441c7846f07ba10fc23285291942313c1cd80bd0d950e6e06986cb033a0dac1fe8069014a00ec141869f0736118c38e84c1194d14a609b81550616007c1c8846f087e11941c783dd01a6029401d854d17fa2fc403483fd06d638040ce8bf7017a0a0c34f839b08c61c7460084c18e320f12232c04718ce15345fa443f803e0e3c1ee839108a2034c0238035087e1194620443f806a01c400f838f07ba034c052809b007619846278c4d086a0ff41b585b5098210fc622912b0f8606ac0d48c51189213343a9862d0c921e048f98c54887f10fc62944c185060a4462285cb18a90c2e0aa813701a6011c01d801f0d5e018c01a830b1942319c62783fd06d606740c180b10cc20f741c6845108de11c408284c10d2e1a8432d822d0f350c2e3578155026e14a41ee838b1c0200d406980470f8e310463280b106151f1e038803b0cc23114626912b05060dac3e181ab18a2136c64a475380761d4a3e1c03b0cc200d403180d307361d4e3a98c428cc300d403180d3033a02c433085a08d5f055409b80d3014a011c01d86af0a9a14a45fe8bf117ea0f7403483fd06d606747008bf7017a0a0c34f839b08c61c7460083c50e8f136c38cc48109911abe0aa8c4f0d5e1b2e63c866519511abe0ce8ca107fa01a40238c67026e034c01d80bd05061a7c7b0846305ba0b846538c911d72029432084cc8d3b0a9c0f58155026e025c06982df01ea026c023801f0d961a741c6838f07a60f54228846f0e8e319c627819d0e3231e43578283017a2ffc04281910926329c201846323a51c6634e801f071e0f541c6846f0e8e13ec36582a7014e1c645ff86651f2a147a3a3c2df0e8e226444a84630b291d1e02480470e8d1c6600f869d071e0f541c6846f08a20f4c36582a703d6055409b82df012e012402386af0e321d1e2078411115223341cf88c70aa2166c2a446af806a12040698c4f033a060c08286970d421ac43e7815f194e124c61d469d8d960a9c0f58155026e025c06982df008e00ec1ee83ef0d3a1d1c3e1871918ce313c0ce818301621abc330c6830d023d9c1cd8123012a0e5c3304719812e00d415381eb02aa04dc05a866518a6067434387188f870a9c0f5815505be011c01d8bff17e22fd41fb80bf0d0e06746018c090b6a171420d829118091d1e031866518051a761f786cb054e07ac0aa80470d3a018c5ff8bf117ea2fdc3438c030f9a11bc70f8bf3049a1f1a34ec3ef07ba1b2c15381eb02aa0b7c04b80f5014a006c3a38c4f188a2fc41fb8c5301821a740d581a318a230d4249819702e91a7601a804718820a0c01d86a504e21a7461f474787de0f7436582a703d6055409b809701a60b7c05280470076006c0ce874717fe2fd45fb83f7017e1a1c141869f077e118c0e68c0102f22fbc3afc49302e91d1e0ce82a7026e025c06982df008e00ec01a818301621abc38c86810d0e0e6c633828318f11b2e1f585288d7b133432784348d3f067405e870c8d37011c63e828318d50e6e351839b0d1913de7ce86e52275130606987630d2e37021dfc6bf0d763d9c3b1839b8736048a1ccc0a701360afa153c2a70a9a0efc1538097006207ac0aa8137008e0e646f18cdb0d3a14a40578dcf07ba10fc6ed82531a1d0e661538e01077e0a9c0f5815505be025c1cc80af017233721ccc52907d60f740aa813701a6026c1cc8f7b0ce61a843e784c109ee33942da84db086914a604d801f085e11bc1c644c19ef619d43408031098201da1ccc03101a600ec66e8def07321a746e944f78062034c7bd8251050619cc33d86eb056213046738ce10d3a01a41b5913319b11306069803100760e641338dd10d3a379a1dfc2a705be025c09b83bf09ce153404d842f07ba10d401d86bd016e00c426086a30a7a1a0433c85a11f76174c681869d19d1130604d842f07ba10d401d86bd01a602943e78797072e0e6c33091ed1a32174468043bf854e0b7c04b813709ce02dc01880d30136011c21783dd077e0fac4208cf51c920c2e2d08cd707fa0dac341867f0d363d9c35887050f9e0c2c1e2444f80c601a467843bf81363ee2153c2df0766025c01881eb02aa04dc02382a7089e02dc26083bf1c9a13dc02c86650d3a382a27bc3b3008e00c406980a50ce619d435087050d321f3c3cb84f71c960e5c1cd83dd07de1324723848107890efe05b83b300761af429483bf0d963eec34f46cb877e00ec35e83b30062034c33986750d421a643cb84f7072e0fbc3328e791c2201a489943bf816e0ecc01880d30076475c712805903de19cc33a83bf0d420fbc3cb8eb5072e01a432f452980761af41d9869d1cfa09cc29446bd833a02dc0698f7b04a20a0c33986770d423d543cb839f07363712260c3b30d7a130434e8d1489830ecc02384c10d3a3932260c18300c602dc018803b003a130402c86cb0d461a047fd80728d97067405b803101a61e6c3cb8229044a0e5c1cd8f508d7b)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec2c58630972713cc3624b91a1ca16ec126852c971f0334161496d8c121512404c809149d259e19c896492af0ce44b74951867225ca4a5c5850b1e2e424a3c5850b1e2f5a49fc43b2301237621d88dd2301237e08080fd11c523762f9909891b70ce44b448d986ea3cfa468c33912ad233625287b69193055c23e475b8e921d6a463cf2708b1231652188bf86622b5245ec39f0a5522ce2c2814491631d043d68f1e8817102c5ca48af8b0a0d82338c5f30ce23e22454c58b2251229e0d780aa913b292444cc33912cd225601f8f6891071e9478f482b803220aa43dd0d70a1d218686687a50c3921062f98ed6907f187c2f7483d8b9e147a402c80b100920ee0e38910903f290c409c33912c12046071811290170ce4198895a90130ce44b648078be617e451b4805929a0cd451c41e7835e079a118c0b704611fd605d90088fe706947d645118bf614423f8c0bb23751fbe03191a6856b030415a434f85160d3a334c0bb0cd11fb6064907482a700dc0a947e58b0a462a3f0c1a723411f7e14b91268fbb06d489b47db806a421a246c43d0919096e145825a8f7302fc3dc47b5817a1ed23d9c3fd0f651ea614687a88f43010c3d0479f805e1e7a343c2010d0d08be0dd822e8fa706ec3af45a1806a16820a3c1b1028d1f460e090048f0f02bc3c341d38a6a074a3e6c1bb20f51f2e1ba83d48f93149c29247c782da126a3e1c16d0f5f12643cdc5ed06591e5620984d48f030cc44234753866e206a396c069115e3b0c45e466da37a19b476546d582da0e6a365c1fb04851b1e16683048d8b083c28746afa1323b0a34ec72d0f291a6e14a82488d2f009c10e468b8d16000c00890808d0f0bac123466183f6091a32ec5bf222618722cac0b90a4914a61318ff48a4b423432e44c18382192426542ab83e60aaa232c33111f110fe74b8ea10ad6396a211c40b1726160c5cb440b8b1616145c743bf8c2213e42a242a7805e0a9a1cdc44509310e662f78fbf0a0a00b20a2c5f302890c2e196836685bf14743128562854f02bc8298058845f124c265422d8a0e0f342bb4229845208b44a3820f129508b6105820d12a108a6498893f042224ca10ac0c920a207a20f5c1bd06c9074e2f185e90406025e14a82448107019406d81a31ea100ee2fa84f12326186201cc52723610066022801903d60b7c01c803b0106400c6114083808a026c04183b3008a400c6bd4083886a102c2e68d7c807700e4022801905be025c07a80470386074c01883b3027e020c1ee803b032e08546c38dad19a619942d088131b1d0856022809b0092011c21a85cd0b8e33546c48db10a92060c29387f28077020c2a683dd027e02dc1d98045014a011c01d8d871b5a0fbc3328da91b1e01a41fe836b05063dec33987050ec60f140cf81a10902367c6d586410995020e09f80b7076600c4022809b008e007c2178d871b5a0e3c285851d0cca36046c7824f03de3eec33a86810d8e020c10a900b19a5074e04b8019008a08a45f68183038600e407a809b032e202c6178435008a074a114c019008a00e404b8229185e46fc3438665185208bc11681850fe108be8df8045008e309c00f838f0a3a30941268808845b00640228047184e07ac16f8039045230bc8df862b0cca30a4141868711a20fdc1ee8081103e08b446682a9101108b63e680bf038600ec2da864f0836234c117819f0f6d08a6022809b086a074e2e68c328107060c3d7403989ce011400c8229185e07ac16f91bf0c56025c18c91bf09a2011400f815508de308c1c8838d1c3e142c1ee8c25007219946144039808a011c61381ef026e0a0c126822d008a011c613824d03de00e405f809b0cfe1aec36285a1042a2fb4130808302f2074a116cf55046a0e7c403422985be006402281eb012e03d4023801f00620ecc6d68d870c5613ac6bd91dd016e08a423783911c3e142c6c0824f03de3eec33a86c7042a19946c782631b1508a618c81ea83ef062c04241458ce218c2047c62b0ac500660f580190c520c6200cc2df012e07ac153869d06160fdc2048155008e00640a28c4118ca31ac3438069011e199462e408f808e0554620819d026e034c04781f70e19023e0238155188204dc052846318d2023c142828718c231b407fc64909ba133200cc09705be07ac153869d0616055409b80d300760e642378019189a314c1df806906d6387c332839f187e311401c81ef049a0a0c36a40198732025c16f81eb054e1a7418584d1026e034c21f8463003203fc03484dd194503fe05f808f833a034c01d839a80330b7c04b80d3026e07ac153869d06160e64239801f08de0e3421f8467072e02fc0ce84d10076023c141829108461aac361879b039a08a4116801901fe2012211c2df017e0f7426883f70e6e108c23088a70b76432c3c64461a22a185a21fc0bf033a13447cc812288331afc0e843bf803e0e341ee83f701a6029c01d8c4d18a601a41b58e1f0cca30fc622803903de030414180190e1a1c4c39181ab035244c41d483c718a2312462a85210aca46ba1ccc2df012e07ac153869d06160fdc0aa813701a60e646268c5300d20efc2ca84190356118c38682830cca31121dfc1eb02aa0a9c16f8c530c5611d422d80a5115223441cf846308ce118430b88c718a2133430685248733025c16f81eb054e1a7418580a5003e) (ReplayFast.packedGroup 6 0x30c0434acb8826345a54ec02b07192a6e27c90f8953310ec8a34a7f94fe147c1c38efd1a792a566318a42951b0aa46814a8b85a60c9a541c2c90bf20b9253fc5eb065929e655689a722e22d5253bc8531a792976035806f0132452252dcd37064d1dde2f985f90bea2b2a3adc4750c471d6c326838b0eb6194c2168d2f071233442638777152a2a1452b87ff08b611748af8d3d1a4e188c74c475b871634bc3ad864f19a2296c5208a5d14ae29dc54d8a831a6229e253bc8db153e3002530c3bd148d296e53e8a7114c22a245468a8b14b60ef42fb841119a9295e209841714ad29d654e84a514fd1d6e1c58cd114921d6c0ac847d14c7042c78b808703291d6e5428a41147e103c6078a6f14ea0ef43ad4a5d94ee298c5408a9914ba34361de840f1a45303e5238fa30946303a600c6170f4a293c3a58a45148e3b0c1de8a40953f17e42fb8a328eb713543ad8488952b2a1454a8a9f0c123be46004a9f94c62a0454c8a5d077a344a542cd49150a128c53d4a9594ee298c5408a99153e2a542518d0c9a9312a42528a6e897b104425e477794fa29c45308a89151e2a2c1de87769a8b0c646a1c3030c2535064578a549a3b346c19481b3032133466978d1d0c9a3342679c06d0655334668e838b199e334432788db19e534fe04c80a103d2450a69ecd37005a34e60b4832c9a6f0b4c16a802c9a6b13fc1024d338bf217dc5544d1b8322065406181e899e7346c2fc8cf29a372aac5528aa9156a2acc2098d3099e70cdc6308cf31a362842698c3bd1a452afe2fb85f9157d347668e8d2f888a05b424e8d2d87161f2a695c5851149349e16984ff0bdd34961de87e49a3b34746514d238946303c7614d218bfa478a68ec38b199e318468e8cac9a3f163c87691289a3b129419b8a0b14120ef420783e1218e135268dc3bd1415345e2c285b89a2b12a47b888a49a27103c7594c2f8be616146174d118be612947834d0f89522cd2686c3bd18c9342e84b878e9a0b12c44524d03a22a3c7a680c58b0b7133fe1d5854a99fb07041954c0189f2154c6004c2f897a186a614c4a902891dde21e84b10eee1212613c4b10c6130065f9854b053a16ba5f3c43d184d2f760ac8bcd859a0d5419448db859a0d541934511873e14423a2c7450e991f5e32b87d71a020f5a3ebc8db149e193c67f88db16ea340c0408c2f1a02236c3298c011df233f45e68bdd094a09ec13c85c90b9e30a40fd85491c9e3abc3eb8be699fb340c0408c2f1a02236c60083bb0be630a4169832d064e056419f8b571696129467e4d0391b63182680cc2f0daa33fe40488db8ca6236a5d7c4a5175d2616108820f130933f631a8ef5216133ee3088cf98a0a17ba67ac4b1094a2eda62ec5e90bca317246dc8db11b1336619685e70a9e336414d832a99e7186c3d283370e96284c5088ec3141d33c6279919099df103c26a4ceb866e2822674ccdb1dad31a619b8a1698bb08fc2a74bb389622eca620c697188130d62f58326939f08344c948db91b630bc3e589cf0daa01bc1e58c69088a1b5424c8c4b104a31740b78c34939f30bc2228499079605bc625806f10a630d24a8c20b139d236e46d8c2f0daa31a446d8c2f0daa317246dc8db185e1b544b848db985e193c222849902de1b5446d895099af0b341a8832692a3193c037882514aa292c4ef84f30be6335c13b48db92a217cc46d84f306723f9449a43998c220e62673c4a50e9a1ef48588bf597ea3c8a672c2cd0c1617ba671c5e70a9533867828f1e99bf44748c74cd7840e3b5a632cc651e76335a3b6d18f22ce1db266ecc6918b9336e108820f12fd317662e894c98d30ce46344cd98486153a514ca29066e29fa66bc58f0bf618c266ad0970e520f82669c2c91fd5334619b8a1c999f0cdc5094cad866e2842653ca5519470cdc50f4ca18e9a1da488d4c9f858e0cb2620c17518820caa64ec20f130d326e254863099330e7c30d87ab0eea14aa64bc4f10bea3b5a64ad0b30a3d32463a08f00991f0b343088308990b12542f74c7f943a31e619b8a5291cb03f44724c73866e2852638c0c50ba9315662a8a5498db0f9c8c3851298d30cdc4a44c678702456a1dfc551189a15242ea83bf1e59319627a858f0ad9318e19b8a0c98c30cdc50c4c5d8676279a62dc08504f131562c78a4c98a313cc2868ed51e3d313e2fb8b42910743344414c4d89f2154428f4c4b889a05c424c4c49841e4392622c40f07c1140e166850298870dec1ea4c4182ea411a61fc2cd06a60c9a61dc21d04ed30e61968327037205d261ac9df005a085c13b4c2f8cae30b63298474905f30244174c2980de0dd422e802d02d20652613c4b109091b9e03786e6984b083c4cf483b907625a2611c4b102892ebe2548bae984328fc1988ad09837105c26c4c1980322242429c01910a5305e30a865895c70cc45714c1580523cfa608c1b906c5303e3a590b6981b00a40884c0b86622b6a572c33115c930261988ae695b30cc456c4c078a3a09f2602c64d1661300e16482da9803007c79f48b1887622c25ffc1d5015522c64588452927f24fc25287518ea21f043184bfd8c1a13e42a74bfb8c1a153a4b8c97114a5177e2ef845497f3032c21a4971867225c24abc95714a12fde4a88a5497eb0cfc0ac832897e7154c27c896c97e31de45f7c78d0b712fb620b85b8972b)) (q (ReplayFast.packedGroup 6 0x5ac24c84e50c2646dc2f74cd98cae13ec1e9802907020b5c2f785370ac11ebe27d857919b205b43d7832b053e19240e0904899b333646bcc4fb235615f26b7c64d0ac1336627d857d00de15e4040917d079a09ec14c85c9042e0b0c04d80c9005a05a40c94cad865a0c9c0b28f8490f7169c2b0478b8c8a17ba134c5851e15082604186571abe21ec3c5826909e6287c4f385f304111e2e1348ca70f160cdc52847458c0a10f41de84b114361d142424acd8be617e45664ca188de0c6264fc16d093932461d9852498c332847694c43813e02741b24bf589e615b25f7cc571afe381c7068e1306da375250dc4b114352eb614b8364958322bc6534a9f887610e459a4a1b887a3c3245ec583117927be3b38bee90f721ec63f49e58bfa17fc560487b8caa020a2f0c5fd096210f488886308797007405543c1887610f45d642698ca2020e6b78bd9010631840418a4e84133f944bf4083878208241668a1b010609a41e58a9f09e60b1c64f8a45087a3faa1e5c9e513dd09a613483c18106286c2798209059a32b419b83c084d3020c50d84f304120b341638a4310f62a7c64f843b148a32442f040838412020c2f6816d093a2fd408582cd04d2286c1638337141e27e447a811d06560cfc8a6426984120b342f68d7914362a7c10480830bda05b485a849d0776456450d82cd05a617ac41283cb0656310c3248cd9149a3c9488f87a50ef2425413489e699d3161420b8f0a97eb06541f787ca890f12c4243420997b22fd4630820897eb082450d8bf509e617cc6744d8b866e25fa5fac2091b16286c27983370782329c5e681591946283a1e0ca0f087a0f044fc478b8b0a1e2a243c7a50f461d2c7668bf5090d363e19f8d7c93db17e466f42098412286a4f2c9ed13ca128c21e8ec719461e8c3d681590e861d8478784d71e3223ca0a8c1510a1d363614280c11e69362e6c58d811959362e5238d8182da0cb2669c137062d288e511833714d9188e16485ff0ef9020e04185ed1af1020e0418623142a188c04183371495303e7cb841e90f727bc60789e482a31dac0a8478b90f61e343b38779223609a46c0476d8942160432544f7850213da1e1c0c10b6e0a1c79943c18bf2334a041c08317b1084e0ac861d0f4a1d2c5228fa3148d020e3b68a951436193c46d80828413279c5278a45131217dc106911e8107020c19b8a0f143217dc3c582d9223d020e4f38823149e294454f8a45148e10e425186af223e185c1e083c304d2084c104826f0f4a1eac3d1874b0ef219ac3a184871b0216fc2358589083a020a3b6ca95143605b45e6876d066e283c50c89f90bee10e42798cd28edb293c52284390ed9286e50d8c7e8f17186c3d2873b21c6115421d8b34879705b4222832d07961272319c6330f15361e02b82589afb0b341934ccf8bfa10f425891110c692f666678a4887b701bc1ed4a1b9436333c6be4947928e2f645f14d7d9436292264ec5850c623de488d49cf993a0cdc4e74c9d993a27da4facc6113e934c619b8a4e90f713cc2dd826504de21ec6c04a1b943605643298d7d1b0e34c46bbcd7714a134c66878d8b141e28446988a189b17343c64f8337148a293c698c5fd1f4616143a84c9f866e291a5d8c4a509522ec250dcd6f208a19346be8d87193e194c6c5833f06520b1c687833713f2283c50d8a11143217fc6984d8b8c9a35f46c38c9f0ca6362a512c4a51449362e6bb8c611a1e13cc2c286370f7a0cb4163833713f2283c50885ff087a1df264fd045150a194c64f833f06520b1c6c58a47149e28c45288a451a6313cc698843d2281327e5428c9f149d362e2fe85ff1465327e2798a47146229142ff8f1b087a1eec64f87989a1f12946874d89867e0caa6c3c64d194d36162c78a169b0313cc2b74d7d8c9a05b43cd8d789af734dc19643cb879634da6bcc16d216a33f426648ed841a23b26bbc337143535ce8b985be9adf188c6394d6b82b23e8a6b4c16d22ad35961de83e098e731cc5254d6399d628fa6b0ccad148d357e6308a4e9ab7282c19b8a409a5f0df41d84a7f88220f823ffc11103211d6e14e91a48c47188c0b6875b0ca634bc3e184a10ffe189453f4d2f8c4605b46974d59882e1972651c5f72135188e65186229aa71d147614d4985522692311c6230eb5206615485ba8e7f0aa432e47398b0a340a311c6251032292440c862314861cfc40c8a470ca6206421d84530e721d2452a84a515321ffc0ac8a7e8e7f1cfc40c8a408e7f2064311873e9a2742e4780473f9492291c521873f147d328e326875a97db104c2078b0a90331d6c3268818903b10f42518f0e90331d6c3118d53103205b43e1865309421ffc53f8d129033333c3ad833719463184508881914160ef43f286531435206650884a5103220743298a1b0b0a0e1c69b8a091a922fb26a9cccf0eb6155c2a983371946318450d8a09142e161420b85fb1e16128425287c3142134be697832c9aa30ef48bf4d4f82da41126a6c155214d1d663ac878a97b3160c5ec4a7f94ba29fa6a5ca130552269a6a4c78b1d9a43b431b4d318b0a17fc3184d2f8bda1f2c24e4d2382da344e86890c3093929d614e82428e7f10ec207873f1f3e0ef439d8a75216d334621d8cd08e7f103c39f4cd58e763e7a668c40f077a1cfe22983e10e561cfa607c5f91e4e3e7a600c191032a) (ReplayFast.packedGroup 6 0xd7c18984750716021c04f82490a9a1b244438a0797be2652443ce551c26098c734454d8a9a315c4438e06940710fc63c8475087e09841c58087013a1334855809f14060914013817704c211746004a0380d60e2421f82610716021c04d868b0a2e0274266851d0d9240d41028ec5092e2f1c62a4a01861227fe07685ee91830e1c41ec8530d151b261308ca6887f10fc36480c511811b2621f8fd70d92175432b89ff21a60fbc8cc91ad0a3e111410c8ef30be2287441e861a93ff10fc3648fd70baa40d457988c1810e0e2c46046c98a2e1b248698d2d13fb17042bc483d8f561c5c41e89878662279a41ec9fd140e280c5008ebf13fd1a2e167868a9057011c053882a8d93195c36487ff871611d2364c5c1087e2ba428e8edb0d92021c04e845b099a125c6538a2519b11b26043809f013a0d8c06190d5071a3bfc0158377048a20f424b817718023bfc3ff81371862261c364483d89421b2665386c91b0a2862364c145144220f43648a2c95e7027c2d94a25944a2f624c3c1911f9235c45f78d9d0a9a101c648898695d3170485f454d9b4e308a21fc43f0a3615348698d2d003f007c2bc48b5898e111445a468b85a200b22a6c43f206a09cc28e821700f6020403588c107121a2c76280a70a9a27362d985d48d17195c23e8657085e195c45a83b10b6a17542c08aeb0d16322c7488e6f1d3e3a6c71e8ae90766094419f89b306c226d2345caeb026e125c189814f02aa0b7465582dd15d60ec457c868b134612c425489cc8d171a2c25884a914fa0cc4579468b986639347228de31c6231ac71483f901760ecc02181a105021a2a619c04118fa0a0c1288c75194a30cc6548c5300ce0ffc0608f6898fb010473d8d911bde31f473b8e7d1ca60ffc0d580bf07660a243454cab995636bc7028e7f0f26393a5efc343132d2bae14e824495d3322c74b8e5b1cde3a1c71e803d017201a41ff8281035a3692460c65708e922d6263849d02ce133241ec6310bf62db23e0c0411c451b263e0876117bd10fe6d4843f1a5a434a1f1c4a915d20f8c575443f84ee0adc45a883d1182142c22e83190b9e147c27f82451cb638f4645843f1d42355c70c828d049e00c43644ba5885e1752563cac7174a36526d5c40f09b122d641e886b8cae11fa41ec07b00d609dc15b883d0712042c2e7851f0bd213fc32b8dab0942125c6d688b50032222c252886a9b5b00b405581d502c606426d5c853005a36ac263816b093936ae74f80ab02c6353241ec27701020e3427e883c99b336ac57c4bdf89aa103c6104bc799b22ef25d2cbdf174a0ef45e34dab95ca31560a28c5506622b842c78ade98ab31545274da991824612648c62f1d023a147348e33190237c405f82870a4e09346484d9d9c7e386c6468d9d1ce23a2412680b91145369e129824d18bd234e20783b89183172413b48b591a6230425188b49b4b09447994da3991639bc6d0c2511c79364e6fc8c8b1b363a1c737836d1c7920de41b89889a8b02041f94cf58bda0c1266ccd0f1815308e715888718ed2b965728a529833076c32c4c0995aa0d0c5534bff99ea2d3a57ccc0914a92bde7df88249093182c4244af181ca039c2f749e581de20fa449c5f313c921ee0aa819690930b441824845836a1332419c1d917fd2096429802c85af3a446458e9b1a120ecc3cf401f8f5e13ec2be806f05ae147c1ba8217003e166c2cf82450ca620cc1e985c904f2209403d802d015605ac2268499206e06fc0da91b7032217bc0838d44904b211441248338b9245f21f2c0451d0e38f46cd82e11065007e27d82d70a3e085c2be8375003e01bc1f288490cb221ec2d880a7015200b40b584cd093121ee27d86090b4e47442f7802d01ca46dc0778195093206d46ba43e586ea01bc1e991ad22fa0a64161809b019200b487580e303250b5e28e82770b8a224a00fc4fb0afa01bc3d786571126085c66c82d7003e0dd41e9887b0c22169c8e883e490f7195c1ba83d3109201bc2d880a7005a05ac6c9401f89f615f432b88930f5e336410b858110f6007a415c045014a0d8c181401f8cae1954037882b003e306457883d107c92bc657b8b41163e2c345bd84110bfa2be200fc06f003e0f4442983e5a15200b4611816b00f6064a00fc65700de0eec1e9801f1b4202741618af104f201c41f24da1a15202ac03d919a9847368405543e598123c7c3d2872706622b44569841107c920ae32a8a53105601bc528861d222a0a8413c807b0156308c1e88da182ce130c0168d9f889a1262611ca55177a051243dc6570caa21ea5deca470962291257ccb4f09623c2a57ac6191e3e17dc2fa8bbc95e30cc457a8af118462be26c9c4dd09313366040917d079e0a64161809d03ba466a449c27b04ee01ec3c2c29905850b5e3d7835f0cae195427d857d02f2159410b831305ae0dd41e988491b261e142d3824311252bde1988af69127098471e8e5b1d0e39bc0f9828f04e634248178c8a909301bc2f2844d005a029c8e885b08f0b13ec2be82610f5e195410b82d706ea0f4c18985651b2614842d382430f0920de19889968f0b38f472d8c8b04a21e1216bc65700de13ec66c83d105ae1794226802d008e012405380190b623064449883710920d0c76842d787a201bc27d8d930b4e14dc2f782d7236e006c8544d938cae01bc2d880a7005a))) (q (q (ReplayFast.packedGroup 6 0x28962a18aea856b0a1c15a434f834a0d3a09cc1391449054e05981528fb702c43ed414781c2051a622c2931ec9301e01f8f6094f3067c8414a2d8a4e44c47b98238944b067460046d38da619e402c800704691fc609e87f1076614f43cb8015000a4202510ceff021d27363b38514916b0a64891488d894a3c6a444c09f0b5d221e05485ae90f70bc42f7482b8bca179c07945a380da0284051904919e50efe583858f16110b5e359867483b307041b141678c22152a053cd371111006616b838b0cae059c16b8019014e11740ca8197035e07a415c8278814f00640b382d7014e313410b89fd139a21ec1c484f903b220ac3088ec51459076642982d702ce00640858197032a27f40538c4d042e0e24016816b03b2168c41941d985ae131c05380190216065c2a88c4d139a0654878887b06be07640e18a2518f23cb41df8cad110e288243dc167014e313410b82d70712154432b89fd111a22d21f2c10b10f5029e32b80a705ae00641f28a791056273618c810b139929e60b382d713fa00641c48a7914c2029c0168109032a03a44e68c0718630adc13c4c079822091418149cd90f60c621f2c16705ae27f400c8a7914c2029c189835f048e0f944e649fda2be042c69f49cd82ce006413c81670712006453c8a61005a04240ca8197035e0ae415b8dad042922d64298888814f059c4fe8a61139a0b3488b87af0cae0b5c1c488b51112006c04d80a691133b14444802c916b0b5c1c4816713fa29844e682b9056e214c45a4a6189fe085c28f48b5859a445c45a8353223127360b38853062627f432b82d700320e244e68d3f04f6085c69e49cd8712059c3d7865704c200640bc81370216457c0ca81970c260ec40b481d908b6349c4e680a685af059c00c827905ae298400c8cab077f3ff41df4a6185ae059c1c68373003209e41dfc5d30b920efa435c1af02ed0b5e16b886a942f065c0c980e302210b5e0b3801904f200640b38a610b9e195c09b826102f2285c2e98d4521b60b5a576c853116929e62e78c0694c3195c00c816713fa04dc1308179071a0dcc13c85d305ae285e618887a93fb059c00c851d04f527362e982d6930f147c27e838c916b00b40b4832a9117324c62390e91825059e32b81668b3f3e7c508416782ce329a1f1c33115d9059e23a816709f20e2c63a8d2d116a31fc78f87a501060f8c4c3416788ea0e2c63f847502ce167c44590ab0942020c62a488b9e3e1eac38b87a50106285c1f1c3e31abe356c19b8a608b3f059c0418f1f07760f8c3d2416798fe11d41c5816687c71c9c2cf83e30e4e0cc45208c45147d167e5698adb188a2b420b3c47510a6222c00c84fb206a01bc4fe851f184608646bc857903f611142c0859f0b8e17240a2836109420cfc24c81670156033c4298f1f0f5a1d840e188330632273453c8c211b56356a4fec4fb13f9222e1c4903500de222a4c3c7ad0ec2282c5048a13130e103c26a84a1094a1b545084a179416282450b8a131d7e283a6c8c4cb045e36160e083289b030ccc51c4d71871a0dd481a4987930e27ea68ec33115ad338e2f28cfe99b33ff42a44cad82aa3a7c750862f1d0d32ae2e983f2994b05ac6cf4c91899a126a63ec2990af131e627d8c758b3615e2638c1b7025d31ae0fe8218986706dc074812c9847009c10c4c0181a6048a5f7c56b04b92fa61c083d2803f13ec00f49b38a9a26ca5e3c09d099d0c36182814f06192eae14d82448b670a7c2d9416382c606440d880f2974b118c8974ae7943e0ccc57349cd825e0c0a053c02d085e029c4e64af5889a05ac574c3d5093922460b3849887c70cc4524401980d60f8c32b8ae907160e2400c8551111a22440418fd7010e166c63848918aa2313432b807b04e628942d1832d195a059488c861123a122362f391d11a6d0066574838907160f8c32b806b0032020c043809b111734dc6c0843f87a640d200cc3e30f5e01ec57483890716195c0358a03003209cc5d2843f064e32b41a885b2887f10fc69b401994060f8c03d8ae90712195c035851f0bd6178c27f8277065a0c9c15b816520be0d94122801906112226084816901e606440a68d1c803301ac18c810b1a9a05640b68dad0032223444888891946222a574c3e315d213e42a88c4d21a6195c81a8083010201ec10b8273071a430c51283730a06168c656824319c52ba61f1865715d2020c869903495d3020432b807b085e0f8c040838d140613f428f827315d200ac2ea8aeb071a0dcc6458e9b1c7a3a4473782510766267a574c313059a3efc17883269407147450142e78be60b9c78f4a038b9e09da1f1c65707c615446268475071611745018fd7010e027406285d50b3634b46008219004e05dc45ac8b52155280e23a845d07120e2c1f18c4d00f609cc5018a24958f1844516c68b0bdd28962a88ba494432b3c5f48bab17a20ef46ca4a03989a01ec2d1821700d611f44298dac910f0d7c5638c210c3a2b9c3d68761066236ac53243e38cae0f8a21fc0a70b650f8e443843f04c23f5c23a838b010e03142ea858115e613ec81a851f235a08642228ef3077609843648c7f0be2186c0a287ab0e2e1e94393807114060cc41f18ada943b00c402d48878b9e195c21f888707de098450e8af518fd28763d58717066e280e5248a3f148a290475f8a4c910f147421f82611406) (ReplayFast.packedGroup 6 0x15cc65c4f338fa646e2793c23b0d4e467a4ffc0eb13fd3c660668cc71e4a02b45f580cd198e032465a8f191972027c7938cc31e6339e41224f27819232d45f5813d033a019c01e80cd198e02b404e83b30fe2118c6f68cc90ce619f433b87630e6e3ae41468cc1199a40c432485b51fb61332792c3f507ee3c6e66290db19853c66033813d033a0a241278d5d1dd2228c16e83f907f633047468cc89e2f04dc09e8f11825a32c2787c28104c63f647ce4f0d8a76332a770c3f91dc13c1665f8f59196d3bd629085b10b8a332a778c5b505793b5e1d984db198d3b5618d817902e53afe0cf82850ec53ae6033828b1eed3ad63248eaf89b61332756c24f197e0bcc65c4eab829a3ec2754c2631975093612684249d2f443c5f5878304a600cc70b4e83826a32c270bc0bb00b91e0e1d98bea8e3715cc65c81fb01821c6c39787831eea1d542028043076610941268521227232ec14d913b198206a4658824704cb0bcc65f424d876610143c48fd1074e099466284ab049a33226b6c28d04ba442c2c9464785da32fa248c0671ad901160cc81a1033e06740cd8cc9198232c465984db008a01b407484cd099243c4323849105f23bcc29b4d9f84723d747aa80031c2d1f4e1288bea8ae72fac1f3c0c1052209441d987c886df0fac3e543698c921f720eecffd198902461ee8091198206940d48cb319621f4c0ee863d045d024604480910332192481885b306c616d42b2831b084232ec7418730849b0fdc1b787830e363dd439783a51b3e0da400b83dd04990dbe14385b701820fdc2c985970aca18b41b783a51eea1ccc21284d1045e32cc0d281a3198232c414d82fd03d50dbe0cc83691e7e124c65981a503463304658829b05fa0d92126cccb050e16dc1fb91ab07aa124c2b28cb31e9206940d18cb7198232c41b78cb90a4e09342c9903d04690dbe17e82b39d2e32fa132c01106d2332c14385b701820fdc02186931f9e1b941ee82651e9232dc8798cba84cb0dac1b7801101820fdc02183e70e4a1dbc2b9826505653a9e0de8ea582663a8e0a78cbe9d2f066474b8cb5029604ca74bc19b1966053c6194e8d8fa2333229bcfbf005914c629b85309d1701ec0cb4d819cfa3602564cec715913a06556834315b539fe05b8f809cfb0cdc19889fa88cb11944814e7b944a150c73cc02b076139de20387629ceb02bc8a24e739f2e1082738c015074539b670c8e3d049e322a732c32d03720c9a731c8ef134e071c49a4e6181de05ca72fc98919b626a272ec473098d39661c8821f8056087a72ac02b0721394e051809900d60b0c13c4e5188261362727c06f00d60fca648c0a100de01b46484e4da2c208622a2c5e70bd61512725d0410af5392603690449c8f05f40e64e4588ba0e42704c60d0a023822546c585151933e63068cf89c8717dc66f4e41852e0cb40dc80aa9c630fcc1dd91829c5f00a416a9035065a05c41e94e2980de40d2711c27704f603140424e1f836a3df270ec29f0af12a1e7d387869457124c777423783de093c11b4977867225da4f8c98f150e08344f84985a05a0e424a8c98512a228aa70dcfc51b29385e33980589c2b0fc40424e118a0216942bc4bf185422fc2707c381091e3cfa705c305061206f4500812e88730e5421c4d738bde153c1018d729c1316942a24d7385360bdc1214cad9ae614523e3c3cf0f8d19be1a185f9195a19bc78f4d8583763612702c60d0b4a151a1ccc68b073132b61158cac839f134c0e74e01807a02e414086909bff378c1298370914b12944524dfb8bee128c78344399e0210e47884c85990a0cb263ac50118e937de07180e70931166e2cd908499eb179467a4ab196de2b7c1a18ab08f9310143e44df5815e01726f7ce191cde093471e4d0b9a1616fa447c56b111d378e0198de29bdb00cc02d45af853e16ba1cec043073a1d8a6f5c02f00e537a606d815e9bcf124c8d5437986f20e3a6f2c5350bdd023e28e808e9bc7094c02c4de186d60ff41d24ddf805e016a6edc0ed026937660df81328dbb32f465b86dd1975375e014838e92f70fec13883c2806f05f401b807492b3256449e822b12f5374e27c85530a3d374614a82c29a37346c6e7c1b1032131c60748c709b9b004400b8f629b97101c1fd84d49b93101c2cc4631807e0104174458d879e1272256c58d095a18c26e3c0e10261371614e82489b831cec8de4dbf8946135a6dcc23f043136d62f49197093936c68a086349b5f16144f7911a9b1b16e48b9850c8adf0fe40d68d8c89ef0f4424b431d8b0a17cc27a8f1f06c2051454687a50f5606b43bc87750cd615bc2958043063a13da6d6c0c107f23cd25f8c4f30ed631e4287456d97e215b21f6c3ed21b936a6022832b01d200b2000c065000200147a94da78a4e3a422cac2830b2936963b3873b0a2a115e16c84569b3f03047f04d9d807a3f2a6ccc03101aa05ec05b82d782be0b5c02d46878d0e0ec4697802b05ea091a6cac3fd06d60e8a6adc0d50336057a3e9c0e90fa534f60d590169a5b02e402e4d278a0215e2235c6910dfe349a220c0d3088211aa439cd9910e63222693c331069134061dd857682b7056c7d14cad85960b92649c581028931e61038276972313c43dd87bd0f7e1d9c3b9866b1721315661a857889ef162c2fa917f09ea15bc6808d0307fe14b40f980c109ed)) (q (ReplayFast.packedGroup 6 0x155600e8cc707ee005465c81af036a06cc5f58cb31992330405d84630f61014e2018053198500765f5801d069f41846614053880e0ffc6668053198904ae08b8cb8803b007466081b9196601940d98cb5016e070466481bd19620d3c00a8cb908062e9408bc2891975007666580a9003a1552029c37b20c90076029801d196206c465a80b7036e32cc03281bf1992332c00a8cb903320274128811703a2134421a801519720a3c02081990b6a170c3da8ccd1cee1ba208bc053003a32c40d88cb5016e06dc6598065037e332400a8cb9051e01040cc86bb0d821d8c36984030a4204ac66140539996014c66685c3013a045a00ecccb013a0074029813d199a3fc465a401d802a32e41708ccb013a172c00e8cb506da32f42e881168b97005465c8ccb01521aa479e85cb04a215522e5c01519720b84294cf3719750d3e0d981bd196a04f4658412b87fe436c66240b981722faa052c0b91bc500760d881af19623d5c659401597d600740548015026e3d1c65f4015814a00740d88cb5016e00f40df8cc9036e32cc0de8cc1002a066404e80a900b219cc33d86771f0e1bac095824303da07ec65d8cb70a523ae412d8cbd080e0fe413082bf199a172c663412b84ca0072052c01d015202940508033196e07ec12282430c2204aa091c6471981036e2a08244803b048c6668cb117d6014c00e80da82473dcc091801d1961048e0fd8cbb0402005465a81af036632cc1978cc10642048c7b28cca824732ec65b8cbd04ea098c4be40db996a06cc66081b5199206bc65980a9024609141218f730a420b746668f57080e0a4c35480db0eaa02e41a74123996a06cc66081af196600541008cbb065e0c844cb401d97d6005405b813d0d0e33347b981fb196e32ec01980590ce619ec35086eb003a330429488d8803b06640dc801d220a048a343cbeb136a1a1c01986ff9e3232da343c13d002a3ba405b81990d0e01640068f448d0f014c01e8015033202dc7748fa91eb632cc14981b91981005600a8beb0d0e32c40548053199a32fc7b882f30d951a1e054868705ba2fac00a8053027a015c6668cb51ee206bc0da81fb227244146648a250a42330c69e846308061aac38983a68d0f02a412181fb002a2fac0298f71199915567de8cbc802b06640548beb1996005489c8249196e3dc465d82dd04a63ab46668067051a32f46588cbf05da3ef43438cc7196a3c9405d81af220a301a00acccb17d600f40cc809d0152148429d85410a7e33346618405002a32c40de81b7037e06c46608cb3199232d4149862f00ca02dc34686930dbe1d542cb85b50aaa090c0f68cbb04b6098415482bf1979155605280a1047e04ae17d812b0a6d0056665853b199a1504661840517d6155400a8cc9038206d437f455599962fac04e80a9048607ec65b8253197a32fc161855506251bfe3438cb4802b330c2318ccd0a42066416e81250d561c4c37f83a900aa004400a8c07051a32ea7b9c0a91e1b3c341224f71996e094c46ccccb1eca32f2029c8d900a632d246cc137015204f46588cbf11b232e47a3c2f31e8d236609b89b5199604f46588cbf0c5602dc0cc803d037a330414981b71966019434887070d261d540df8cc90c5e3b8c6e48565199232cc0cc847d08f613441cd84bb090623646624ee38a42149c44acedb1985014e4da8ccb007a02a40d881af036a06cc6588cb3199233040298cb91dc63dc405c80bb112a32f27b8c2930c5e01940cc86950f621c0c23185971ed3330c622c5211db526d6202840103ba330a1a7cc451979014e09e8cb5036633040da8cc90c5e00fc04e80a9069e02e40298cbd0586193c02889b48dff118c1d3434f8366330414981b5199218bc20381af196601940cc80a90d221a5437f87031dc6165c290824905ba0d3c65d4ee3813a02a42da8ee3197a16dc7f78cc69dd30b7465d828d00ce02a412181fb196e09245f58ee9199610142a08cc28d0f332c5f580b719820664054803d0d0e0b743658249196e32ec2a0853b04a6330c6668cbd080a3ae433b8ded076622567de8cc68d0f332c5f580b719823c6465b8253197a32fc7b28ccd112a330c2a086869ecb027413d9054912b06641498405112a118c66481bb196644140328c06912b22547b1c06719753c666658e0f83f643ea347cde3196d036e06d8065033202a43474cf985ba090a1e5c0bb1b39047e65d806703f632dc6588f630536118c66481c103da148400e8ccd080a0f2c67c8cc5023e331c88780cd196a32f41298ee899f308fc100829b038214147078cf9178e124c1854e0f8af2383a1e5c0230795047e1b5804300663f44334870b023e197a00ecf0d197607ec65b802b004600741d88cc308c6332481b864903823c643ee8eb5019d3d8e65d81fb196e00ac011801d051a33347b090371992118c661854307613d861468ccd050232f47868f189ebf06f409a4f53850a32f40668fdc9e8f090c01381309d5f14847a38cc719760a5465e829d199a00fc13f809f22761d5475785970b3216d42b58f51998a10c61f584309d5f02a4316862f1d5e33227a3ccbb00ce0a5465e829d199a00fc13f80a901820fec2db86950d1a1c0c35985930b2e15ac316862f198a33242678481092632cc882832102c13cee0d4803f05c222b47bb8f7f0da2004c11d48ad801a003c45645738536) (q (ReplayFast.packedGroup 6 0x1440ac882b1962068c032812301a200a400d8021004e301c09b8905197a3e341688ac7060e3b14315847a920b14846608ccb0a76333429a837f2076330c20287f399761f8681d8cc300a232c403281a301a2048c7bf84631992301c09b803f0d1a1acc825832102f229e47f68cb486ff40ec6618ccd080a014465881a300ca00fc09180d10052005418f8cbd01721a343498cbb0d661d541908161090215e479f8cc50ad61f842cc837f1991124614b8cbd197602e412884908f930b843d8c7d119811ae60288cb10036008400a9043019a33047ee82e119710ebe1d78cca8c8b191402e46a784a21ed4322c00704650cbe35382aa863f0a540138cf885df3dfc0efc2dd048d052e35c870105c23ffa028c02902963c3465f814f03be0144666829d19720bbc65d8299197a1f4c79b82dd002a04ca177c1df00a2333414e8cb9008203a4659829f198232ec19081f3053232f405c82ef00ca048c06880290d9e1b4436f86b31eee097c0b083fd0aca19120a5c051199a03b40758cfa80a30bbc0ef80e91966019407680eb02460c7c65e82950f9201445f58ccb029614cc661414b9972010400a84050d1a023c05b87b1198d01463e486cf03be0c7c65e8295197201040748cb3052e330465d832103e603ac19782ef00ca048c770868d0fe6330c2938039197e2fac05b8051196a052c48247f380520ec23e4c0e91966077c18f8cbd052e330465d8321052a32e40f982ef0246034401486df0d66097c0b085650ad619162408f3f19890c7e18f8cb9004e03ac0768ccb197e0bcc123859d8a7e379218fc7d300523ab405c82ef01d232cc0328123005200541d58cc30a4e3d7416e8ea485df077c04f80e9196603b407581230052006c0108089034e066c0d28cc9196a330481b87df053633345f58cbd197209441778cc30f920f9c76b8cc7086a173466542ef875a332a0efc02903be34b2132ccb902461fca0efc31f199a0bbc010801b002a02ac05681df1982099465c80e91966048c29384050c8a32d40cd859c8fe7124465d4645815a443c3c187c917d516760328f5d05ba3a9a177c0ed01d600a466582ef075a330a177c0210036005405580ad03be33041328cb9008203a4659806502460344014831f199a149c3e98405197a1f7c0668beb196a331c0cd8cbf0d221a4c33482ef201e1adc3aa8cc50636310c0b0862d090216642b28f3e863f0c7c65d442b8fa632f218fc02901d203ac07680210036005405582651972332c298842b015a077c66080411966019409180d10c8a17bc3f986491992069c34886b7063e33142ba859c8fe7005418582ef197d1916322830106150c7e18f87e08f631ec465a425ba0fe332a0efc1df01da03ac67d802903be1b8c0748cb300ca048c0d282651972010407580ed0042006c00a80ab08561a4c37280d1197607cc3f9833b04b5167624c8f3e885710ac66484031e1910ae00a83b119860fdc663842b07fa3312215cdd9085210ac1ea859d099937662d685b10aea190c2f746e38036008400a86e283bf006c010801503be1b8e05680aa83bf33340ef80e91966019409181a504ca32e40208ee10d261d540148dd919921b8c2938f0d8762330a371c62f024637242b286e29bb33b8401483b1198632fc786814f1bb13c361328cb90a4e01040748cb300ca048c0d286931e7a0b741558cba9dc310142008f1a83bf33341328cb9008203a401480150a423c34306861102661b8c75685650a42333465981a500ca048c34986910eaa1b042cc862f199204dc0d2801b0042005405584cd09a2077c0e88cb48dc703a465981a504ca32e40208123197607cc19086e304b609845f58ee10922093c6118cb69e1b33340748cb3034a099465c804100ca03b4075812301a200a42f78501197607cc19086e304be15ac6628ee10d221adc0b08ee989023cfa770c0291d5b1014696c3ab19851b8e032812301a21b8c36f86b70d1a058420284010902330c77c8cc484cb09946964e7b8a6a332a6b7c027048934b60138242824704ac13f8027048604ac6968ccd0526048a696c12b04fe009c7864cfb8a62332a62ec1a11dc12fbe1678c5d19f51bf614884630a4e3c9a347c62d196a067416e80ad013232f414e8015027a033c65f82ed19823d4c1a68ccb0dfa14ec33b91390d1d25f60d48677007e023c512400d835200fc047813d0d5626d433986770d420484006897d199a39ec66183f7144b3ae465d49b5811e3efc02d83b31986265e665854107611aae0d4803f011e000c00480050066048465b86ab1ece44fc38985210f12330c2a18ccd12fb0fec1498f7691b333040d48cb1034a32cc074819f196a00540a5812e8f6b094469647b1829a3df2146c28d17dd1a1e79e82aa802b00541a745558e6e107a047c0bb17d5007602d80090749005600a8cb90aaa32c40de8cc1051e06640db8cb300ca007466381b1196a02fc0df8cc900822fac1d98ee10b6a0fdc04785270d0e3332047c525049e32dc65f808f19951a1e00e8cc70aaa32c40d88cb5017e06dc65980650332005465c8041037a330414781bf19922fac1d98ee10b6a02a429085b11ade332a2aac01d198e0fdc00a8cb90332155465a80bf0d0e118c66481c1037633046599105051e0b840328c070da704f45f54687803a331c2aa8cb507ee02fc2e5c7f117d5) (ReplayFast.packedGroup 6 0x3cc664803919660144658812301a2124c662806903be079c666829f198206a47e641e7807232cc0798cc9092633142408161029632e481d8cc30a4e27842b58cba83bf05840798cc900a232c40688089011e02e46638cbd0d720a640938ccd19761a8c38e81f482c3052c65c80f3199240ec661801502c2023c05c86e3198e32f426d86b9053213246668cbb0a4e0aac46b81f482c340ec66180511962052c65c80f3199200e4659801b004205840ce81a9196a33041b48beb199a077c8458cc707ce448c65e41df89be027c777816b03cd05860a58cb92076330c1138cc102c20a5c14f8cbd1976333403381f30a4e3cca0b0cf6300a232c40a58cb902c20b741138cc12076330c0798cc9007e048c00a86950d1a1c0c36f81df042a08943e98cbd0fa233341ae836519760c6c3168f9d0b2e09847784215829609920efc2dd0a4e3a320b0c227198203cc664801b004200540b08215199a3d8c75a83690c9240dc0ef8ef5019d089e81d8cc300a232c40a58cb9007e048c06882e11ec63ddc3468c070cee1b440ef839f0742089c3228bea844f052c65c8051196200fc06882270cbe012c5f541df80a232c409180d1180e00fc7bb86d11eea052c65c903b03be330a10ac161029632e40798cc9007232cc81d8cc300a232c401f81230036149c7b18f771eba3dd436887d3047632f400b8fe7074a1e0c66341619ec6058465e814b19720144658803f02463ddc3688cbb0fa63cda0b0c14b197240ec6618051196200fc0918299199a32ec29380671e720aaa0a5c16100a232c40a58295197a02e414d8cc103523aba0b0c0f31992052c65d829d199a019c0918295197a02e40288cb1007e0a6c66081a90d2a1c8c0fa87630d761a4c38080d1004e00540b08cb505de06a426484cf09a218b40e8811d069907d601c8cb32076330c24084930f6633120b0c14b1976019c0918295197a02e40288cb1007e0a6c66081a90d2a1c8c14e8ccd01e6332401c8cb32076330c26f8a2b1dde331424087b2829700e465980f10052006c01080270486091473d8ac681e7009c0798cb902960a6c67c80f31972052c14d8051196206ac81d8cc308c6048c06886e31ec63dfa0a5ccc12076330c06880511962052c69e8f6701e632e40d5803f144a02e465e82950dc5052e0798cb9063e32f405c82dd00a232c40d58027048e3abc12140f380a232c407982e102c23302079c0f3197a40ec661814b199a149c0fa8051196206ac231812301a21b8c4568f7e82c3058465a80f3197a40ec661814b199a149c0fa80511962048c068801505ba32fc1b28cbb0c9a019c10a80b717d508560d5846319a61c320b0cf6301e632f481d8cc302963334293816103eb40ec66180511962034414b8cbb19820b841978d3c82c31b8c81d8cc301e632f40288cb10356118c09180d1002a1c3409b8214829703cc65e8051196206ac81d8cc308c600e4659812301a2005414c86e31ec61c347bf814b026e0b741708cb5198203241ae816903c1052e0798cbd05321b8c0288cb1035640ec661846302460344369870c81ff149c3e9809681e702e46658f6300a232c409181ab197e40ec661846301a21c347bf813705ba0c5204bd0911b9a0ea201cc0f30072333404b8cb900a232c40d180652076330c09180d10036008400a82990dc602ac06480cd17d632d4663813d07ee2e946038cc905ba1f22079ccbd00a232c404b8cb901fe0b8466082dd01e60564014801b004200540a580390c7e33320a5c3671a6e0c2a07fccbd01e6025c65c903b19860144658801b0042005407f83f70156443c5f58793196903fe65e814b198202e401c8ccd00a232c40d180652076330c09180d1002a3dfc23180ff1991052e07980b9012e32e43f9903b19860144658801b004200541fb80ab221e2fac1b68cb481e702e401c8ccd012e32e40288cb1034640ec66180d10052005414f8cc119760b84190814b0fc2058420183fd07ee12046648cc5198e3cfc2d484db099500e604b8cb900a232c40d1903b1986048c2938405007203cc65e80b903ea2fac1708491198103ce01c903b1986025c65c80511962068c0688015052e32ec66081f306420b8437e87a903ea3324367808f0d66331c3a3816080731b8c81d8cc3080a025c65c852700a232c40d18065007e048c34986951e7a1c4c0fa80f3197a1f4c01c8beb002e001c1d4811d1eb503ce0288cb1012e32e40fa82e1198240ec66184050346048c032803f0d2a1c4c34987550d1a1acc079852701a200a400a836506ba18b418d85970b3205842da856509022fac5c78cc71e7e3f4466241f5a076330c20280511962068c0918065007e1a5438986931e7a025c65c852701a2301c0efcf5d0476005c1d2805717d503ce81d8cc3080a025c65c852700a2056465881a300ca00fc09180d105ba0b4407984370dc61a4c34a8c071efe3d7479e871308ce1f4c11d801703de07d41d286d91b0d025e013837f03be02e404b8cbc83bf05641bf8905004e2f1c14d82951976330465e81df0fc12f1e1bf8d6e920b40ec66180511962006c0108027002a101420183f7199a3324663829d21121b3412580ab05a203cc5f5844d0d1e2f1a1bfc02706fe0a6c415c64704850dfe665837f011e02e46638cbd052a3ef21bfc5211982332c29a853b06fe40ec6618ccd080a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b465981a7033633247558cb4812f06ac66485c1206101760128cb903e6019c1fb8beb076601241418251017200f400b80150ec63ddc80d86730da2017c1198137023a058201fc025197207cc03383f717d60ecc024828304a202e401e8017002a00fc3b18f770ce61b4402f8233026e0b840b0403f97d60ecc024802519720a0c12880b9002e00540d48cb1007e08cc7aa867300be04dc097403f835232c416e82b2804b012405c8beb004a09fc65d803f198e0ebc66183b30dfe00cc129826306e2017201fcccb004a0a7401f8cc506de0dd41f59185071d00fe0128cbb053a33342b5804901720a8401f8e0f0db900fe5f582531c1e32da012c047009202e45f5803d002a00fc6638f6b198a01a40128cc3012e0ff41b582531996014c65b8cbf199a44e47ac86cb05e60bac17a82870a4214d46608cb10bde06a47bb8f75074a1e846648ed70c5630f2012c047002a02ac0128996812f00fc6638047002a0eec0558cbb00a633342b580530af6203a01fcccb00922fac00a803f19860fdc04b85210a7614fc29a8ccd050e16dc06d812704a632dc65f871b1eb21b2c17985970b2633041758cb10aca18bc2f781a9199219a4662848f07b5049e05c8beb03ea00240198789196e1c4428e81fb0dd6086c13082b081b716dc1fb8beb076602e4339867d0e121cdc1264097802a4652047c28101b5012665e8ccb024e012465c82950a82025a024c1d3198e32f40938049002a023c1fd83f5199a331414c8f6a811f32f4665808f03ce3332047ccbd03be32ec14481d3198e023c5f5803d04b6019c7bb86d105560b7465f81270092005c00a81dd198a01bc055829719820b84658814f0259077665e81df19760a240e98cc7011e2fac01e825b00ce3ddc36882ab0d261b9434a870303e607742b582970b32097c1a18cc084b732ec0f98cbf197a049c02481df1996005404988d9052e02ac0f382c3057601bc66685b504c233142b58d6c83bb15ac03386950d261c0c3728593051a16d413082be83a732f400a8ccb024e074c65c8cbb03e6174421a8053199a077c15e826104b61b3c36f828d03b9096e15582dd197e195418941d3852a15048ca41279996049c2e881d31ba232e20e9cccb024e17447a88127199617445f581d3016e3fbc65a41d380d2049c0298ccd0522330c2028ccb0ba22fac01e825b057a32fc13088d919761a4c2b581f31f8d049e65d8265198a330c5f58cc70766332c00a82ef1972074c0938fdd0afe223c66642ef83be2fac7e8870b0dbe332c0f982890cd2079c65f8ccd11b20a3414b8fb284cb330c66383f717d6023c665803d002e00540378fdd1972099465d82c303ce32fc14b8ccd1982236475c86d10f520b741708e8284cb173c66542279e5a09ea112c00d196908563aa859683eb0ecc70b41df9996079c66681df1dc632e20f3c5c50f09077e2908015052a46520a5c2030489036e13182b0812f332c73c80da81231a6c0648cb5019a331c006ccbf05ba0bcc17682f505d632c40068cc080a7014c5f58091197a332c2e18cbf0246025c65c8251050632d405c8017002a052c290862b0ac6147465b81ef046a3d543398de3026e04f40b0c12f1961052e66585c31eda32fa04bc09f0a7609242d882f30d1e32c2029cccb002a052c0488cbd0506332c0b08cbf024632d405c85c3002e005431584350ac2136c29085391992330c02981a1012e118c658814f025d058600a81270fa632e20a5ccb9024f0a7429d91948247032c7f840f386e64192048cccb05323ef2046c14d025d014614a882a807f15047984039834244b200dccb517d6006c01c8cbd0cca332a00dc03f002a006c14c86cc807f00940378cc519960ff48328cc28073011c01c8cb8803732d45f58cbd003600540558039197200fc34784db002a133201fcbeb003604f404680950d9632dc7548dfe80731e4c1b682dd0f61006e14e829f19720db46604017805240ec6618039196603bc0788017080a100c1fe83f7199a33246628cc709263cfc2ba85ef0c86136c1174017807232cc0288cb10246034400d8021002a03cc6648161024e3d8c0558017198e443c7f38cb5197a2fac09e869e802f005c0f38cb4802f07d409381df199a3d8c0798cc90dc605840a58cb92076330c0288cb1007e048c00d8021116a1e0c5f58cbd2036005c38887131e7a19f4353811900bd005e81d8cc3029632e43c180210036077c66680f3199222d465e81f517d6165429080511962048c01f8161024e1b8c7b1901b002a02ac01c8cb3005236541d18cc5002e124c04883d283eb077c666814b197203cc664801b0042079c65a88b50855079e09386e302c240ec66180510b9632c20efc0f31992049c3718161007232cc81d8cc300a232c400d81df197a3f9c66381e70b9632d20f3c12701e6332400d81df197a008489141dfa076330c0a58cb90a4e03cc66481270dc605840288cb10246006c01087d3012e067465a908b17d60f9c663412782c2052c65c903b19860144658812303be049c0f38ccd0a4e3cec6608297197a32ec3e985731ace331c36b871322623b64662412782c2052c65c80f3199240ec661805119620344044808f0172331c65e86b90532049c6668cbb0d52149c34341e782c2052c65c80511962048c068829f198232ec0d482e11fbd077e0b0814b1972) (ReplayFast.packedGroup 6 0x14c0228f1f012217942f380530c1a01245a24091887a121a029c05301222bba049c58522dd014e56d8053008a0d0c04987b709620cc453e409380a601141a187b7012612841cd81590bca125c02284b700a602541a182cb0be2148478f914d06c21e943d1845f0b021bd43cc86f106660c8c17281f90ad235b411185b50c12158c66c409586860b2c2f88f1f229a0d843db87a508be160425086f50f320e6c0ac8331064615a48c28a888127182423a4091866229c2047c3bb1a89014e3088aac80a3006432c4049a16a361426640458c1a2d7201fc1c109990096178863b06c9006e1e7857c802f026c06586e707e500562f585e30609004e1fc81ad0ec5003e14f9124801b04dc08a888a8013240448c83431205001e05f9062800b002416e800d197200fc6588005004a001c7968cb71ec232ea003c007000a003c0124009800e00140128009001f32f4067828701b500260068cb9000a00fc65880250012330465d8f61196e07ec0284009804a0334663800d1972002401f8cb117d6001c65a813d000a025405686ab12fa0162006c11700090026002812b000e32d40028095004a02645f58015001233041428f53197a331c00680908013001404a8008800f001401280c9197a0a0465d4005800a0d3c01f8cb1004a0fdc2028403198e443c666801b19910016007800719720014004c647007e32c401280ad013e2fac12182491e5e32dc1298cbd199603340648541198e32d4661811f0fe100160038cb9001e001409b8cbf05da0c42002c03f196200140228005002619ec37586731f0e00fc65881ab1992003c0038cb91ec6012465e8025221e002417b82ff002e32dc65d8025015a43cc04785650b6a16dc87b8ccc802f009404d8099002e0172004c025000a004c3398f87001e001c65c8f63009232f404f801519763c140f88f0e800b001c65c8f63007e32c401280ad17d600f47ad80050066301c65b82dd01fd001e004809300a619cc00386d70da21c4c7b18beb004a00fc658813d196a443c056803d1eee046c8308cc3076640640fa40078012009401f8cb117d6024c09e8cb5221e014c3398007197e04dc11982dd062a332a003cbeb004a026c04c801703da001c01681f506e6330a029cbeb0126002401280ad007a3d547b1876300a614a2049c093197a0024007803f196200945f58f63012e06ac0ce8cc9196a443c00986731eaa046466183e7199a1f4416e852882330094004809b0132005c1b9802d03da311411a4013804a00fc658819d196a443c056801317d5025e0498cbd001200fc6588025015a2fac01e87631eee3d6c3e086730da2001c02f8235073e3da2049c0091ec6012601f8cb1004a032465a819d019a331c0568beb007a1d8c33980138026017a004c03f196200940568beb007a094465e80cd0192331c65a813d033a3d8c3b18f770ce63dd40248009000a301c1158789069d012601280ad17d6016c009c3b3069d003e01f8cb1004a02b45f5803d198206a40248cbd019a03246638cb5027a003c65c82e10025003e0248cbd001e3304048cbeb1e5a32dc0198025012200fc65880c9196a04f40668cc7035202b401e8f8d1996080465d853f1d7219dc4da4049801e2fac049825304a2012465b81fb1971024e01280ad17d600f401f8cb1198206a47b18f770da23d9c3b186bb0ce6024c65c82e111463d7435380970a4201340fa88948127003c5f58093006632dc07fc1fb004a027c1214093801e00fc6588cc103522fac01e8025015a3d8c3b18673013e005c00a8f5b1e2e32d43658093196d0126012809f17d609441218cb8801f33040078cb91ec6012205cc4df1455024e049802480930b7401f8cb1035200940568beb007a1d8c7bb86bb1ece012404bc03f196206a401280ad17d600f400b8015198e443c0668cb5197a3dbc53c8cb31daa39fa024c03f196206a45f5803d004a02b43b186730136026400b8409009232f40678cbf05d60bd402e8cb701273a5c1d78cc280bb07ec29b4049804a2fac0648224801f0b7401f8cb1198206a401280ad17d600f400788a304a232f40668cc700273d8c3b18f77180e19cc36880050026016c11d83b31ed1003e16e803f196233040d48025015a2fac09e8cb5221e032465e825120c2330c1d9805d0006003c7a187b4807f005c00a803e804b00941a74045833a32d2012c017002a00940498097007f3a8c0974025802e005402282dd1d06049c5f58049004a32e41288283007e331c07f80b90a4a00540d5819d199232d465f8ed723ed014e16e8017002a04dc08c8f10808b049c01f8cc717d601240128cb90506094407f8053199a08e436b8703008a046c5168cc506de10c42b29058823704dc00b801502360582022c025197200fc66380ff17d60124128828304721b5c38181270172014c6668017002a357465b8045196a023465881ab19923bac3ee85b50c5a165a093c025197200fc66380ff00920a0c5f582510172005c00a8097026a04bc16e81371b3d03fe29380da812f00fc663809701b7014c66640978092009465c8cb1007e331c14180b9002a101407f84631992136c35e403f807e32ea02ec03d0ec63ddc6ce901b0ce61b44003805f023a08ca01fc02519722fac024825105060fdc05c83b30a4a332c29083e7199a005c01f8cc1053e017404b8cb120be)) (q (ReplayFast.packedGroup 6 0xce44c94a09888a17ba184c86b11b105560aa814d061128061a88353015527fe26384cd03761272407c2cd101d27c630a847e8513184414b82990511203e407832882cf08fc0b349ef850a004a4efc339149526d607083088dc720f42f746d381c6043a246c7d3160a267455185f918423c7c4ef87a50e962c2c42a8851160228fc4da833f068e0d14369848d16111b4e19b8f1f0f5619ac3d287670b0a22cc5c986e30da512363c1832b077605642468afe93bf05b42fc8b0b1b1226d678f87a31d9a0d8445490df0b022c1c6938b08933b15645874997869e12942588b82930302040c9497d8b4e02aa0fcc1f91545088e019822283f307e456847c98f9242124bcc43d20dd156632785590fa51fc604f8ee68e371c6c0ca45598c9a358c3f88c210ab219440858b03161a2bfc2fb86170f4a1d2c4bc8081219206546b58b0092f32bec4bc8bed1bf62c024bcc16d0daa35a4381c6bd0f9515666b181790c5a0984582885510a22c2c5868907147e1944581861d0f4a1d9c3818afb0102463c58483190ab11c0e30e87ad0ec21eac33587a50ece2fb40958e510f2a16fc6e58287038a072479a8695041e2e4c3818c971b911566130856504f609e4708913f0ab225d672d8c8b1c7a342401780af1f81254e87390ea92a309dc13d8905818a0b0a481cc711a3514fe2f485ed0a7d23fe138898091cb03ec472485392ea0ce452c469f90a61a7a332c8530cc91136429844c91f7214c78e457390a615ca094c853025115d6429857484cb214c132421b90a6086a007c853001d23a64298e4091b3214c56348d790a642b245ec85314b520ce4298832814f214c05348b590a634da373c8530dcd22b64299122914f214c88c47df90a61f7a451c85313bd22564298d74911f214c845487b90a640da055c853015521ae4298ec481f7040407d88fa8fe319343f8482b82da2f32407cc71060d1fce39185788fe3194423a47e192ba0cec50447d392ba1f4619c8a3e8f933ff42a747c18bb614323dac3bb0b351ece040827a8f6319ac5f885ba8f530ef486c47a188263a523c9cad1066628223c2c8530b1a05c41e782648f0730d42be475b82da0caa27bc5ed193d00b6429844d09ee00b23a3c1711b691c8e4298ff68e3721ac0cb44bd897a185a388c0e1025d1bfe4ff812e8dfb13d445e46f582b23532371cdad0b711b766238c8909a6321a36cc08104f90226044805a8daf06840e642bf8b020afa369c5f908c11b462c185b88d9f16945fd46cd8fc617a485e46bd865a0cac2f582cd03823e142bc46b98bd6179c2f6854b0eb61512206c587081a16e2355c22b150513fe27f81fb0a3d1aa61ef87868d4f25444f8469f80da229a2ebca850bae29f2347cd09030637e2345c3fb080e100475946879cae0e42247c48f17d1121e2fb84868ccf0fd41ef841f1f2e01da332c5ef089b1134225802c8cbf0fec2db8424823f1cec08f4647854231e2147c28f1481191622e81148c7f194423e46378a1215e2319c4db085918be4a38bda8be301947da45dd83720c947304595876616522ecc09d0869175e54784b114e1172e5d98bd28b8b12942518b848b5f1f5c85545939d42369c71e457f823223a408088fe8aeb35ec1af45738d1621ea02cc031016e04fc02c456980ce0a047bb4547819a10d22a0c3cf210914fe112854e8a6f104c2df4527816a149a297c51d1fa514b677f81128a5302bc8a8452787be0fd43524275858609d2292ce851cd216dc74444cf9656163c596428f8672257a145c28f0516389a25bc0eb1ebd12462548cee890f17e42f98ac288cf224c3028ace88bf2ffc5e84399882e10445cf412982520e621a6c19b06990b962fd82e48477066c11d445583823ad2215c5fd193502c60338e00806f02c401b43698bd20da21f3c3fd23e90f6e1308d80811b06c404643c38c9216ba1d7c5011c090e860578dde86ff00bc6fa437d82f6356a0eec18903b90de60638e1486e30b44500436f87f60f0a1b6c5f719310da62258ce286cf17f450d434f97022e242548b8683ef030c0fb40db8926036a1a6c0b11c8d0cbe1338dea86470dd41f7838e863f02cc60e431585360922188c28304f90c2e25491e485ff199c34942f59e063b2a179c60917e6472c72b829d0d9505fe7d1817f1b7d095e115825685e308fc10242ef8b162e445ca424b84960c9a172c4f50b1e14b2170c5a521090b2e2c289ef231d0afe31985b8812f162c04b42b388ba08ca158c0c903d10aae6ee8d83027a317a125c29b04950a461038c96851b13bc2eb91650af10a2600a8546850709e411042659fee15f2131c3311339097e31b8f0922f1096e14f81c10c92064c1b1816d099d09360ce81cc847704fc6cc42398a76371211acfc3129108ce6068390846302d40178e2d1fa108961be83aa84470674118421b804e00ac64a839083f30d0c58741f39c5e1ebc61c41f18b660c9a0efc1c71b5505d6071817483bb038c0d7817483a7030c04241a98afa46b413d416197fe2f920a7c509003504b663a8ef88257104c2dc41278ece1bb42ee411f8bb2115208dc0290219046608c80fb01fa254a08cc97901f229aa08bc4a3177d03fe5e28bb1179d036e0dd84c8819f2bac2bc409b873e14ba04bc4f11b19017685f83790aed011e023805c812b193c00c4053859a0122022cb370bce) (ReplayFast.packedGroup 6 0x214442a8b0b15f62fb4728812b0f2a16fc0d08dcb064316247a642ff8bf2185c3d68761021615644f68b390c9e2d8c20b86f309b237ec25081c3168e065c19190aa85b3291412bc337141d004e0098ab30026244c12b80131011095e16c801304ae2d8452785f90c2e1e947cd833117b626ac2fc86170f5a1d843d187430de21eac335838b16360bfc328831116ea2cf41b38b4a85ff2dc443c88770c2a2d5c32c8e5108261e54095862d038a07242df8407054a1a4c380875506961aac2cc42d98026185412b809516c1095e00985f90c2e293c4d587a502a3083c4e6401380260544480424f93f228c20a8c1510026077e4688a3082a3004c4ca81df0c3a1e8c76687ab0cd62ad441a8831146205443288ab9115e161439c8d2b050a06b42dc82ad07f211aa0a8c0131462077c0a88aaf0c3a1eb43b087a50e76185418b824f154e03f422c424f955a2ad44ca838b154a39443ca81c309422a8c21680570db9077e009861502a202545574151932a28c40a0c4f3041e0542009c141002631a20a1c1c71425050600985f90c2e1eb435687a30de2185418b8aeb03be0ce451f8057183a04740a08143185605ec6198c3683bf25344ae82c900ae258c08e8f13185630cc0988133186e31bc0758e650642256a009c01303be23d419b88f883bf004c0ef85f90c2e1eac47787d90faa05e412b87a31d9a19ac30a8317049e13443288919115e161439c8d2b035a0d142dc82a1055a0fe47a782d9120e12f4484851d0db10b662758df8849f004c3ec87d511de077c0bc85f90c2e1eb43b087ab0cd6243c12785bf0b720a94156858709b23c1c0d08f4a849f105c48341df8026077c48a401385b2093c0ef80131aee0cf417f824f0026262419ec337141a19b4507401385b2194423f86fb04c205e42fc86170f463b343d5866b104e26244118a55115e161439c8d2b06860d142dc82ad00260cf237dc47f03be294223fc1df05b2093c2fc86170f5619ac5d7847f0bf203f4463447f8ca22bf4599858522de2c4427582e98102285a16cc9f1049f077c12b82e908fe05e42fc86170f463b343d5866b0df6093c16c82ff93ce2a343288a5485b3208c41382610ca228fc52a840d115e1ce41a2834706860ab417f424f84ae185418b82e90ca2077c23f85f90c2e1eac33587a31d9a1bec3d686ad0de21e94376838b049e300c07a84eb032230cc445424f859217e416c824f023a2d0c5898585097a2bfa37dc7fb0ffa262419b856f0ca226c223fc65115c60e2c3a2831189ba1b52174c61508f9093e0a0824f05d10a3e2b18d9a84af077c2fc86170f4a1d9c30a831704ae0a3c246856300ae322a147c911172623e212bc5f90c2e1e943b3918f1351077e62283110cae33740ef820704c217e430b87a50dda185418b8aeb051e300c12b82e591be207a147c1e5129a292447c8a3f038e475212bc5b506620ce43e988e300ae0e2c645855104ad077e30a847f100a17e430b8aeb189a09842da87ad0ec20c6c1c58257129a292447c8a3f03be290212bc5f90c2e1eb43b087ab0eea1b6c19c828f13be22643e988e304560b946778dab00ae2a0c0d081c90df6095a634c8e3067223e2622c615012a0c4261ec22b1499249e0b4857491a71b9c6a24311862215fe2fc86170f4a1d9c8c78968862317e430b87a50ece15fc30a831713da0c444698b16862324444d48081160a015c64585cf0621234e4f685f90c2e195c5a9891113521eac38b8b0500ae234a2bfcc732236083666d8e5f041a279a2b7c5850e7222bc695856f0b7104662bf8119124d253e20883e891cb160c09540fb81f623944a74c39826643c46e38dce975f2ebc5974c1d948a301e19c896297f7291452686fd14a120ee41d8b5293e727cc66e4289852a0a2232fc0c10cbd119e2fb846685df17ec177432f815e0cba10dc0230435073e05f81ce852f0a5c7724af580522bd225bc2f9096d01f601e8f5a802f01f400b48e980d623a25f8c55305e508c61ef823097d702f475f40078342001a0e7c1a1039d2f966798da8917b33cc45e46fd8c021bf25edcb2d1226370459e49f9866e27e25e9c94d11f2071c524453f8bca14fa18fc063063d229e1ac8357114d2f466c58988979f31a45264bcd89421f0a5e3cf15219e3fe454c4ae395c629425e2cadd177f0cc4525433381060cca5d9c58508552ebe528866d167d0b1613982c4974b161468a49df949a0ce44b5496993be25a25cfc1b91f09172e5d785ca971307ec13b4b87951630ea4fdc33115bd05be0b789fa970b05bc5c2849b0bda36125c2c16f09392e0e73288a297031f5c24d4a0592fe24c64988337126527ce0418aee8667281451d833313e52bbe73e83db13cd1f8604187e08e8b2dc458e8b79122a2cfc3a28b4c9507452c5414a5984e62962575c989067224d24bfc33b12fd2816198833714092b6e0708fb094b7146c52d4ac781da0c1a561c4f923960dcc67f430987120c22547c0fd0bbd2a26226849694fb0b3468f45df8c361e9439d86ed0bbe0b6a131c263132129e653c8244861313e41844889911210d2265c1c1099529e614a827694e32bac8c24a6b9a3a291252dc45b0bdd29661bc85d4945b1fc40ab4a2b8bd631ac28f49c79a26271a214c429015527ee226849e846b08d419a833b13f5172e2e58bc2944b02742664a1b928a))) (q (q (ReplayFast.packedGroup 6 0x19444a6817900261ebc4c482c906be134430a831313622f7c7098c8105ce13ac1118df0840b004c32889270b3e2bbc1c48e29067a13ec102459f92be17e430b87a50e76259419b859f18c525965238f9f1529257e4938e2915de256e0b688310ca215d4195494d802625344ad8615120342942d78659120215824adc9270c2a004c4a7c94f12a7194400f494f862642942d782bd0a99253630a8095124d247e3d5866b0f4a1c9c48f494b8672250a496c33912b1249e009892309f6006c0098cdd09f606a2492c64f0ac11f06543852883f31f040fc839f1561248e7118cdc840b0b4c102491f8efe04ac1dd891e924308f44a845398a723bec85f491f8b0242fa48dcc19032d081685285af0409246646b866484eb01ac04c80a304e9244e04e84c88f9314043e4490189f618342d287c891bf16a405548d18c7a15fa463c583077a15b2448ce631bf116361e7858d093617a431e87e28cdb091c2d784fe83b3178c2f28e1d03b118c62bc857b0a0e0f4a262c4c5112107d6318866c806700cc0fa42c19f7e0b020eccc1103b21262132c82507a2099243bd15910ed22ce7408b5c90ef1c8c5044859864e39941b2442388ba108c1c84343954a0d0c5694851826a055a418c16d08960f4424e47d9813e16c23eac72301461bf23e0cb4315520d0c56b47b198122cca355cba30d551dd629d85788e8b3e845e446fd8b6215fa37dc3cd0af9117e6458df9027a366a0b0cbff02c2117c2518bc08deb0f3481a44919d62124465746f188ba288214ac29523491b7601483908d5b1ab4207841713791ab64e9841113711aae5cc8b7d08262e2a336c9211236104c48f46318c6224b420889228b5f08e48c244158b5e317a17fc41505fd18c62078417124917161e58d9d015e341a2d7ce35076638e22ccc5b10af116267fe8539217d161e76f857f8af215ec03787228ad727444e189c713b9135e28e8e5884d7381c676826b1c4d108e014810e869f265c1a785c517190016018802f000910562118414897b02dc0e844a79d7a399c2b58eb689230ecc75d447f871610b208bcc8b1d360ecc74840ff822e03fa20ac94b1735102e2078ba881ff2ed45f184b101fd045e5d8811701fd0d1611f8e0a85ff102c5cb41df888a0bfc1ba849c828305ac412401382822acc00981df0282194424386190f4a1cec5538f011551004e009846f03bf0d2c0ef838b0689077e1a2814103be050400981370c2a05e404a861d0f561eb44188835155a2a945548ab50cd61d8420a434582822abc6998cde82830d140a08d5e868b0d140a0880888d71f046d2442b882604ac72887950b7e372c14381a11e990d160a08b3d068a2d5c009846f0ca22cb45ba8c7b1e3d0d160a0834516e221e443b81790bf2004c09b86170f561eb43358761082a2c6c63d8b2d02820d145b885f90c2e1eb43b08013021643ac58481c31835105672884130f2a04ac0d085bf094e0a1c7a6434582822cf432b81410bf2004c5ab8617068a2c6c20a8c7b165910562fc86170f5a1d84085864f21d62dd40e190c4868b05045ab887910ee05e40098137068a193c5ba43458bf2185c3d687610f463b342548f890856338426b8347068a372c20a8f4a881b259c52343e994820f661988ad286cf2b64523433d95da249c412432194f63c0453642038ac229820c2c61501290506101814106cd05fe21e8b008283050423780128283080c2fc8013026e185c3d287ad0e761d840bf8141067a0c844a68a49148a28fc5218a5121c6105c0c284d8867b17e430b87ab0cd61dd41908a49148a28fc5288bfb082e1bcc27c85b91bf62e942508581148e295485584450c1a3ff46b9864a864317e430b87a30de20b2431886170f5a1d843d5866b0fa60ce444c89630fd60c844b74141840605fc24681410bf20cf20a0c5f90c2e1e8c37882c90c62185c3d687610f5619ac66e833911320cdc4b489630fd625bc0a087b1082e1bcc20685891a1613642558f4082ff05fc1b3c5f90c2e1e9439d8367148a3c0452143678bf2185c3d28339103e432c4b1417f8afe17e430b83671492291451f894d0f5a1d843d2874b066a05fc51c8a470b5e1284677838b14810d9e2fc86170f5a1d843e983391132202c4b183670716257a1b3c40f19de37ec25085af12c90cf666f8a4a8407080c00985f90c321e9419e836707b2076c0cb8615012a1cec1f48aef23c2116654f845287d301c439390eb21962bfc59f894f16250f662fc80f5118d0d9e2378615164602545978a4306622b543288b331166128425887c316490cf62fc86190f4a080c009846f0e7633c419e420384060d2e30a8474867b2ca47808b3885ff11145744203802617e430a82ff166e2c0c19e838b012a2c541018b59097a16145ae42039606185c3d587750c9e2d6437e8b55008a0e243d2874b13fa2c542168411097a16041018b4507b210f41de8ed30dea3a52101c389088a2bd41d5882504062ff219ec9ed16a50bfe009861505fe014400982ff0bf2185c3d6876102160cf44f68b3906662d9c2548952867b17e430b87ad0ec20cf44f68b3916ce124458b433d960a314458742ff85fe193c1c585f90c2e1eb43b087ab0cd61e943938179026e0cf41a5885b1626216458e8321881a105c37985b90b7e136425583208697042c6d58bed0386065c03883e8867b) (ReplayFast.packedGroup 6 0x3a7464683b31d25299624084c694730e1c0b146f58776160485f8a4e8b4f13ec3c285790dea22f445a9015065a39942d38ec9101d288681683d2835313ec3d781a90036388a50bc1e51a51285627c85530c1233fc365829d07562fca509c8db0a7128263088309123d1a1e30884f9070e0e2c67f8db90d0d27ee1d9800493f3194c04a8375117a20124f8c34314c927b610b8824800b001402d46138ca6184a4f0c5ef1de603bc373405f816e017a157c04300d20ff47bb40bd817a09c4157420d841a397c525820b142925be4b781c716b1277663a87458c3a1e943b38515231e293c10789aa8b971d142e58bba93a7194c04a822091af0cb42f5857c8f170f3c46b85e90af914e63c284fb230a1bec45e88b5053e0cb473288591d921e2a11ec7a50f461d2c7668538816702cc2b440cf847a033a4e8c1151a51271e578811093870c9488144038d421c2423184031ce21f3a3a2c5cb0e8926f64de88f4858702a416149bd85522452161c09d058526d650389b0933716943e44791832e1e440ca411b98ce0f4a086c11b021a20f44da44278bca109a4ccce35080638ea4cbcbab064d2646530882485cf085c1734791835e0ac228bc60f0a2e1e424c7cac70bdd261e1e79034930713ec3e390a492e713ec2cc496b8c2215446268db9158510a621483f292070e2c0b148f3907a296a3f1c4fb0fc523b625488eb89aa43845ca47c783f6033a3bac5010ee91e4622d86e387121b8a108c21111d6083c47946d98f2244a2355c7111205109e2f485ed1c15102e22280528617105c18543cd882e36ba19ec6ab17c2102c5cc4211842223b2141c60f067908b62f98c4e841b142c106400f801e15fa096cbe90af901e6009827500f208b4040812d04f20adc2e4864f10b217ac2bc412d84ea08b403c850b025a174c141412d84ea004c03c822d0a16185414185cf1a8a0f341e783131842045c09683b08507020414186d8845b09d40098079045a193c57785c7084e1f1c76c857a845b01e432b822c929f31d42af44cb870a22f2116c50b044218541898275002601e43278aef0b461f1c63a855f1c321a9c26588bd04423864015822d048e17246f78e5e89973a6c62184cb20ba3a7c2ea84d3001e37e203cc275129e25ac285807909d60204159819692d7185403c847c92cb27ec526458d8b1a1f1a4afc5df01fa23d203cc27507ba05e430a850b026e0c4c4a782610102257c228810b032a43c42b18d9b1a12355c89080d3206601e24afc275129e0204285898504f5253e2858221057a185418985631cde38645e8826f041e279a3e0cc8b0f8234222c6c16d0b192536652802c82ef30540bb48d7879e327a3e3c3cf0f8e2e1426642918f5a1d843d5866b0f4a1c9c850842a84eb004c46b827519ba2014708894d0522277a4a6c27b00fe1bec03588b5114e22f213ac8d7002609d44a688048c2f09dc13d86fb00d622d430b88bc929b2fdc4ab86fb128a0d8419f88bc928b16042c58d2713bd09d63278657128a235c13a88051132004c403833f17ee1edc2528966900f1bec45e4275900e18643d18ecd100a2fdc5248013148e09d451849458cae004c46b892510090db6278836c8d9b1284366492599221e12480c5811a4d14e6452853923011e161e7857d0bd21e12474cf15153205ec86745a79a4e169c42c48d98eaa372246bc8d90672004c46b8923040e295464b8e111499236646b8923040e004c4b98c971c2225aa46bc923040e3c7c446c9cd0f49203e28088d88a2313c4288459584a21652173c50505cd1bee28386fa8d9f02fc62e416f814205ba016d16d005916561fb8594861717f418540539056014a30bc0c511d111ae19c8944887f0f4c2be43b58ece11aa13ac88d114a0cfc2c08c54840b423c10242638b1645ba102ccef081e463c25284a907c227841da41e7866e260a0b1c163189a098c13a84f9040a079c1c4845b11b1090627c838906b610fa0f3c16309f2098c28f8c4d040a184413d838d1c4609dc1b9807b0586079c120854e868b12842c0814515f10cf61aa880e84c70cf40b18263040a0c348528e290b4a0c242c48bee867b0cf4577820502c6098c30a8319068a1844626880f067e357c5608d76868b184427c8e2906120b3c1a2435ba2b2111446c433d84c60cf423789f2867b098c102816309f238a41738308861b19444f9426382c6081430e87a50e76185c21b8a9b059a2bba101c6e71511058e1018923040a18543678901067a098c4fe8389107a1584490851f0bd2235c08481630c7e183c186815506b63a2c055426384c6240632786ce867b0cf410189f2867b0cf4367c6150406014449142038ca2185449186cf0cae2494480820315f22b8c7c58739054209da101c5a30712080c53b490192022bba490c92114f1199e05a8666924b195c131c61504c5247e16690709203081416686cf194e18743d18ecd1abe347c5e746cf8ca2429449186150032158230bc4531529167e8b78a7f0a731604680433d8c2a249485242f195e2044a173c2cf05e1098e2b08986847b08f42cc4205840a004a111c4fb0a721b3a102c205124e185404a8900840b081449386150cae253c4ca42058026249c11187af040a25342fc86150c32025419e826306620b9a19ec9911316247c4c742e79336247c4cc4223929a2f42102c205124e)) (q (ReplayFast.packedGroup 6 0x22b412e8e3d056a054e7158e0700223e9c0a942b58a3a15643ee425d8132000c04f80cd1c6a01740598ddd115a38ac62f8ced043e016471c83dd07be38dc1ba825d0cee001c7a4801084bb000c02e80591c72026404f80cd1c6a02cc6ee88ad1c56087c399825d08261f743278b0a84bb0f7402e8ced00b238e400183df1c6e123c0668e3507ee087c056809f084a197c71e85b51c7e466429885ef0c8616c2059cced18be00bc02c8e3907ee087c05681c3006602cc34186bf0e3e1ccc12e841f069a0f741ef826d9b6e379c71b425d80b238e405684d11226120412e83df1c6e124c6db817d0336072a12ec0ad013a168403a83e705bd01760668e350006087c02c8e39015a03140618c5f01660174008805b006238f469d845d10a601fc26b405d80b238e400180cd1c6a0fdc10f80ad0ce619ec33e86eb0e6e0974210842507ba38f426880c31bba031471580591c720fdc021821f1616061c719826d1c7e017471b83230a3a058c2ab89b280bb1c241dd8de100ba148415a83bf133a0a0628e854c84db1924512425d8e12000c06680c31bba03147158c5f00b238e471a83f70086087c2da85b71c7e38f40c38e33206214842988fd108b6434c71b418790aa2faa059cddd080a317a001c003016638d4066ce3d01e63b6c29f85328167027404f80591c7238ec2698ddd112a33b40668e370166027404f80591c72134c6ee889519da032471580bd013a027c02c8e3909a6377444a8ced18be00bc01e80c91c560fe410f80ad0f0e1a0c3448f750cee1cdc003837f002210842da82a50d4a12ac1d38521025f14742ae40cd80b238e42698ddd019238ac04e809f112a33b462f83f9043e0dac1ef80bd0d521a0c33f8f750e0a365425183c4800738ec8308e35000633b40668ddd019204bc22a8e36825f317c0648e2b00b238e41fc821f015a02cc20f87310d0202f43c340b3819238ac62f80630086016471c83f9043e02b404e83dd1c4e0dd414083d50aca02cc37086df0dca19dc346919d0742069c6c181371b6e03a409740b384ce0a041ba804304ba43cc0f68e070dce061c05981a7035636dc0748d82830f19dc7a48006819b317c056802f00661a0c713826d030e01ca019c1c3043e19dc37483a08007418471a80431c76087c02c8e39018a030c7158ddd000638dc03480331c7e0a1c2db86ce806738ec71b8069018637740d080c51c56317c02180591c72087c04f8e27050219a436785210b6a1f642d690350ab1004662f854d0066381a001c0c31bba06840628e2b0086016471c83f9043e02b4001841f07ba38f471382810ad200447ba83a2802303147158043015a004434686df01990e8e10f80591c720314715865f1c7e0fe4056841f07ba466421285b5018637740d08c5f013a0e8c3c484630a42360c3ec8e270c5a02c438384bb09022fa41e985ef0052183c09a40038186377462f804300b238e41fc821f015a1cbc00180c51c5617c61408e26800f36841bf4003800617c409b82ab18e236da001c03d0e661cbc33b80070006016a333c65f01e638fa22acc5f005e38ac02c8e39043e02f433342df9a761c6c71b421fa0c2016420a40cd86ea0f541c78e270aca14748798e0680b303340638e2b19da317c02c8e3f0e22087c05285291c0e36842e182de843f016471f80cb1bba031c67680cd1c5602b433a86770d02115410f906118be00f44cc80b31c4d087e62f802f09b638f42e1842d07ba087a38dc17902fa36dc071875e88ab06840cf8e3b08aa38ca388cc5f01963774374c2ab026e04fc69d80e181c23caa202c137055604fc56d8d3a843f01dc05ec2671c4d01668308e35080a0334715828718be00f40638ced005e018c0658ddd015a02743ff87ef0d1a19dc34080bd043e01f402c813705561c4469d421f805e368428e871b043e098403b87db07ba34ec22e8852817b018c62f803d0ec61ba4715854d017a381a3ffc0cb1bba031c0d0819f0336067471d8e331b6e360c26d90f118e228940a48355032e41f238dc38f1c8a0f742d08d3a8d7b377462f82ab027e401c69d463989fe29d200ec3f70176107c3998f750cee00722c6c0811c62102416541778aa605da1b4c16d0d7907562c68082835f085c48c41778c1613e446085ef0cca13fc1b4414192de2452083c10721d62604071806d0f660e1c4f641078282041c27d817715e20754084861f1dd905de1c38e29156105061c38081032a06bc08381d502ee13ec3d781410cb2006c38d910301e217bc262c639230907564a98106828302040ca81071c5213ec55880f113c9041e04084c503aa1ffc1f98e4f070e041c0ca87b3042e27b40b48140820f13143ff83871c9e041c55847ff95660e1c26281db107e1ffc4c8483fa2c2174c52e47ff898a1ffc0408107032a03c4077827b0a3620fa3ffc4c503b61ffa262c4eb02ee29745568845070e3cfc5598a61089a1314158917c908b05dc556838710892ab66a280cb155921160bb8a5d1562211479f4ab38a3a1eca558c9ed0f6521164228ca482ef194c04a414182ee0e1c0a04aad886a35122d3c7af0b4d2aa663e8c5a8d7b1af43e144c1898236442bd4aa58d2e17243f9426582e2099254fc5fd0b0a309a544c0b71e9d214e28e839281f703ec4294a878c0617ec5674a838952348253fc49307a529e6033904e94db) (q (ReplayFast.packedGroup 6 0x13a40f280111bba001c71c84e917f205e40108ced18be00bc057803d00c6001c71c80111bba04dc71e81230ba238fc715828700ee01cc33f8f7d1c3e066473b8e3a80ef098413889d31c0d00860088ddd00ee001c71c80111bba04dc001802109d2078a010cc5f000e38e40088ddd026e06c46c1813b20e634ea003c1370006001c0088ddd03c2008471a80111bba06c46c181b51c76118c204841515fd001e00380111bba01de09b8003031e34ec62f813b1b0606c40f4801109d63772010cc5f000e00446ee813700ee34ec09d8d830362008203bc137031e1912003d06100ee360c0088ddd000e06d471d84091c6a10542318afe800f001c0088ddd026e13ac1584077800e00446ee8137117219543f6405d85323f8a003c137081200446ee80991b0606c40038415004338f41b982b5076204cc2138532800f00840bc8ced18be00bc71580071c0e15347c78fa71c2d001e010817919da317c715805d1c6e0dd403b80070cea1a041978e2680ef1474110917d071d01760088ddd0132360c0d8802102f233b4001813718be00bc71580b507be0fd4886807700ba1a0c2da85b71b463dd471f851d01e6157471a85211fa10266010817918be00446ee813b1a7606246db81a31c7a11746768c5f005e10240588e35082a02b41fb80990b6a0e4c1ee80768163317c01e8e2b00c603cc2978e3f1c0e15344bd40ad98be33b42048e35082a0264722855d06ea14841188e36813338ac676851d1c0e153413e88fe804304dc62f8e2b19da102404c85b50b6e38fc71e80f31c6a10540108d83027634ec378842307ba14740a940218022377409b80030362078c0708d3b01f61954099808d0ac6158401380210611026671e8003026e317c0088ddd0132153428e84231a7604ec8348d82813300446ee8003026e3b7471d83f91c7a317c01e8e2b19da02d40318409013210540798e3f050e079426880ad06de0c7c20d82611c0e0f7428e9020815b069c0d58db718e2360a04cc02f016a385c33e8737084a13440f24077816a39cc03a405d805e385c33a8681016a01d43fa817909a2078a02cc08d1b0500460088c5e80673ff471b401183861ba2001c099013a000c2f380771bba317c02e8179002204dc09f86bd021a34ea008c03319da317c0628e2b002238ec03b8ddd00b238e40568e270342134c1fc80b10d82074202ec03302ea33b2019c0111c7601dc6ee80591c72134c1fc821f015a032420f87350d82073c0778d3b00ee3774019809d02f205f402e40ef80b238e40088e3b00ee377426983f9043e02b401a81830192303c03a40c98066016471c83dd07be46ac71b4077813a027c44a80c919da38ac05e80ef0d06027404f889519da317c017803300b238e405686a900ee38dc1ee91aa81df03bc69d809d013e22546768c5f0006087c33b83a102760ad46c140ef819200cc0088e3b000607746db81a702e607f407790fb1b4503be04e809f112a33b40318c5f005e032471580591c72004471d83f9043e03ba0b9c09d013e2254676806318be00bc0648e2b00b238e40088e3b07f2087c2a680ef8be21712019c011000617b42408499030e05e402c8e39002238ec1fc8003013a03bc2ee81731c660b340d68e27006633b406280c318be38ac6ee80b109a61b0425e81370d7900ce001818702f217747198e27002238ec0d680591c720fe405682671c5603246ee8c5f007a00cc75c42678006061c0bc8e2700ce1774719828b002238ec0d682a104ce317c02c8e39002238ec1fc80030bd6179c2f6821f007a00bc1e585270a9a278471b418780b238e40088e3b07f2000c10f80ad02ea33b403181871bba032462f8e2b007a00bc15582b51b060a8c6f48db7017a0b7c0398e3313de19fa151c02f007a018c35a86b70cee1a14348837f054601ca16fc0c91c56317c001821f0bba02f40c4879f027634ea15ac0eb01190aae0088e3b0006069c0d581ad1b6e360c71982f921e1061e02c8e39002238ec1fc8003015a070c26981a1030e38cc25b8d83056a12e43ab86c30556073215ac0111c760976231824da0c238d20c3c0111c76016471c817519da073c0088e3b0342016471c806307f202b435d828b20c21d8c0218e3482eb016471c80111c760fe4001821f018a030c62f8e2b1bba00f40ba84b71c66073c0c386ba82eb016471c80111c76030c6ee84d3018a38ac10f80ad1b060aac12686bf0d761b0c33b84030e6e09743338e348023004462f40b3833e067471984b71b05004615a8ddd0746360c0ce82df007a016471c80ad20c238d41fb80b3018a38ac00886770ad2389a008c00300b238e4008817504b90e8e16f803d056a3774001821f00b238e4056809d096e03ac09a8e33059e0e8c69d803120c2016c71a867307ee02cc06286e71c5638dc0348bea8747000c07581491f610b7e15a80030bd6179c04e81370dfe0aaa15ac0030bd6179c04e8c5f056a04dc37f8d8302761f7426f8d3b08ba193423c42b58132027c4568e2b013a22546768c5f0006179c2f6821f00b238e41d086731f0e0ad41ee83df1c6e0dd453f83d51b6e159405e879f030234ec07288fb1c0e43cc71342b5843e02f473a425d98be087c1d0805f19da03146d1417583fa43ea066c3f51c6d01760ba8db68007017467680591c72033471a8003043e027c04c80b31bba) (ReplayFast.packedGroup 6 0x102400e8d3b01a6001471b8e3507fa010c0058ddd00d2001c3e78e3b036a317c20a803100b602b4339400b8016418400884150cee004471c80bf003a34ec0038a1d18bd002e008800b1c72134c05f81a1000e1062010c5d10b860292008c00b0342007469d8007002200846c1825d02723d9c35f80350116072a01ac00b0042360c12e801d1a76034c0028e3707fe068403480070e1a02dc62f40218022001471b800b07fe0684034801d1a76001c62f803d006202dc01c8db7036e38f483080211c6a0dac02c807d15120abc2518f750752148431280988043008462f8e3d007236dc05b803d0022001471b800b07fe0684034800720c238d401a839f00be2a24346869309a212a438e875507ce0f7421685b50b86165c71f4035807236dc02f80051c6e0dac62f8e3d016e00f4008800b07fe0684034800715120abc346869509a23dd438e875707520f9c1e484bf07ba163c01a842c80bf06dc02cc06d0006016201ccc5f016e007469d8011000a38dc00581a1000e120c234837c804300846db806d00be06dc62f80051c6e002c00e8d3b000e000c01e8031016e016c33980590071017e005801d1a76001c6c18c5f006202dc02d867308060932010c00b000a38dc00e8d3b090608ec62f4011803a34ec0bc818306f233b2005d0610016105471d84db0006004421a400b9c76007469d80070006317c01880b700b619d4340800b09b610bc1ee83f10041002e003801d1a7638ec62f8031016e016c33986b10d42001471b90611c6a0ff40218069001633b40388d8301a60674090876300be06ec0e08db71c660d047fc40719c76002c676806b15fe418471a80051c6e0ff41b58007003a34ec62f8031016e016c3398709074a18040218069000606fc02f819b0166067c6db8e3301d243c443d83011c7e3efc291882503da196c06b80d92002110202fc06b000a38dc1fe804300d2000c3b1805984fe02aa005c01d1a76060c0054051803a34ec06880d300b1001600e8d3b000e01446768ffd1c6a01dc71c800b016a060c0c08ddd1b6e317c20a80050ce601746c18403017238ea02ec0e90119014600183ef00a2138471c405180060fbc043808506ea0e341918451003a34ec62f803102f23ff471a806f000e0ecc05d805b0cea1a6408280d101a603544128d831b6e29840db813518e2189428b846f00a100de06a817b08da3fe201ac5c31c7d00be37385768017001c62f800b1c5600bc6d180bd054d00be0058e2b18be01c400e8d3b006e03546db80d31b06001c01780bd0f3d00be036841506e614bc1d88c7121e2116c094400b815e01cc1308c5f003a34ec01b80d51b6e01b40698d830016017c71c80b5006a001c001807507420f741ef86771c6e0dd453f8e3b1c4e0fe40178ddd00ba0a5c71f8e33035a29e2038c07100e7317c00380af0f3d01c6038826a806f38e400e8d3b006a001c62f80371c6e0f7c0578074806f317c71c80b5003a34ec01a8071000e3ff471a841513f600dc3cf405f8b6a38e405a801d1a7600d40038c5f015e0e8403a86730cfa0f741ef86b10e6e38dc0378ffd1c6a0fdc21284d100be38ec06d91ab1b6e12041be80731bb9017e05a83f7084a001c3dc84031bba360c04680e900bd01de1f58032805f007469d818309a600ba039c01d1a76060406a86730cea1ac4340815f003a34ec0c081a51c661f7c058405f816a007469d8db70302035401a8007081e317c3cf805b006f19d434c81028067000c27040218b4233b200ec033003a38f422e80730225007603b8c5f09a2001c71a80211c7210541fb80bb08ba00dc1ee801d083e148439986771c7a37b4703851d0caa157a01bc0bb006601dc2688007000602141c68ced06ea0e8471b867d07be1552010ce3500ee00cc27484db1bba38ec22e8037029211cc6c18463004214b201bc03306f233b422e807709b638ec2748ddd000e1bc4369810f07d636dc6fb8e3702fa120c473403380ee139c0198ced031e37740c68db7033601940bc807709a2001c71c80bf039a1afc36186770e6e00dc71a804307ee3d3c62f841500be37b40628425054a381c1628e2a806f00dc62f40c587ba0fbc066841e806f0dcc0198ced031e37740c68db7033601dc268800702f238e405f81cd0d8201ac71e845d09ba0e342978073130200dc412403380ee05e42688c5f006637740628e39005e02be8308414805f02bc00383a1005e19e471d86c10dad031627380768163389c1978e2a806705e403b818903ae36dc01981471b0500ce2748c5f015e00f40318e39016202b41fb83f5006638d2058ce3918be02bc003867f0ce644341d08e371ffa1052056c1a3000e1a8435887631eae442413f834105ba0c6c1ae8e32814b38fc1438e2a80eb0e84057905a805f02fc003802f074219d433c86810d8201d4886834d07ba09b203bc45d08ea189471e402198be001c1f88ced07d638dc0108e3d07fa0dac057844f07ba01dc1d48521013214a40ce8673073a1a843828797024a0f1c06e80df0c0613d42c88770813315842af85d1050101de62f80af005e0f74385868100ea05e40be88111b6d01ce07380e506e60eb201bc6790d0a02dc01e806507ba001c0018e07043600dc05280f319da38ac71f83f121a60aec345827f0d21008670d83a08023173471e40078022377409b80071c72))))) (q (q (q (ReplayFast.packedGroup 6 0x1a403181bf10da0704392887d0387427442d41c190d21d240328069216220ba0dfc12d0ca619340b481bf01af035c2be41bf8ca6193403281bf1196233c46a88bb0b0a178445541bf810206fc42d41ab80ca01a403188e1118622dc84e90a31f4504b6329864d010204b40d541bf910a21f40dcc06900c642740d387250e921cb2096c1b90c9a08bc0968495129a187c779412d8c9a06e400f808110e206fc43a86090a0204b44f041bf840e216c034806309e231b20ddc07b02ca05a413b805d0b0d06e60dc83230c4a42920dcc64d0ca602040d5c86d10b606ac0b683d6836b216c0d5c87d10f220bc0d3c06900c6019c85d909c808b142c0098079034e375c80f803b036e3084022840f0c3a1e9439383e1077606d44b2404580762d542858013034609d403c89fd0356407c6eb81b7157e18643d287670a1a13bc0229168834f01e4009850b1bae407c0db81a7184106de37381b18f06235c5cf857a834f09d40d180790a16004c4fe81a7203e375c37387230aee16045898c2906da06c20dac0130c2a2774170865883632c842d28b18835711242228447030220920d3c0791629068e03c8013034621845888aa715fa17e4207803b0c362cac3d287ab0e4e03241f087b5165d068e4308b2682530cc45214037994600dc761404d8662291201bc1590776235a000c00102521b22000c3db009a04a40d185a304c2020c01b8615066e175c3db833f0002069c19482cd00f2298c18b41a784c2068c19b8a490252168c04180370425000613081a3066e04a42d18083006e175c3db833f1afa04a419b81a304c20cec30a800108f900de2228831116a0122000c31b08a204dc08580ef0be618643d687611492175c26387b7028a35541498a45049e291c17a83471a22328c6e580bf000200da0d1c12904c2329c4418a9482530cdc094861d0f5a1d843d5866b0c5a0cec13089f3104e208c2b281a31482193c528812b08561e5429b8e51050e372c0e281c904de1a4c64b88d883470984577807906aa132c00e419d8b721db426a404d84c23372025c04d0096267a051c06f0146392a0cdc9f106860f8a0ccc01315c9063e3c88278831b40a413b418997ae08ac562418792e2060e13a8968830300ac284843e82fb08740ff843e82f722d4196417586aa20120b9c1071009059e44984671781057e3538011038e08a20a9c69b04ed053604f8434828f18443e44143929e158a09fc8a7064d04f61158aba827723d40a18948827324dc207893c82530cdc524412589f615e44b987d91551017e0b6805e8247251c5ea4121870e40b2087c1690df61c8c45e8b9f0af1043619c88e2820b041447c40bd817a169a082c20f11dd040e1e789ff217903ee20b88ec81e70ce44c440ef888a35a485a816d0e0643240ea40b59c5202d202cc78b00b1039e11c863881cb17dc35740e18a0a059a06fc1b9138503761c5824081b745b410140d984460eba06bc5010fa90356166805b03e5034e1698c3a81a3302c52440cd89f638a42be87af0dce14e471740c98cd61cac3b5850d09de167a062ca011af902f60838a1281770c4c01c40b98c722b0a05bc251000502d602d81a881670aa44d840b189d22fe2057c9bd11dd02b62c28a82814b237c3f940999aa62072046c58b0a221d642dc408b8c5637ca044cecf0755021e63e890480fb111486140238046393203bca01002501ce32b807303aa337203ac9cf13ae28bc1058a928023084400840738cae193c03a807100e6020403b87cd13fd01de3cd849c80eb01cc249806f00ea33f4451407580ea01cc24982771dfa1b9a03ac07309260b541964073a2da1e143eb8c4b22da125c855844b00e2209403985cf04e6086a039c497089645b46258825215617b42f28277042e1be2038ccab04f101b60b6858517ea0eec02fc4f7065901764be8d2680b713ec2be82171c5e0f4441240599a9e004a028c61d0f4a1d9c8c78a4e808710ec11e403d820e35da01cc22b0005001600289da806b408c5f8403385522622018c20d18e631fc010c88d0c39007630e87a5219a2a52008c8f711fa082c478400b9afe315c09e8dd4800f17d454340058b1616144ec4003a0c200740058ddd002206c40028e37000e000c046814d00ba03b476e81e31b6e38ec24f84e90906105448e401d8016377400881b1000a38dc00e8d3b000e05e462f8031029a014402e8db70042137c2748e3b1c7210540d3848301760b5a010c00b1bba000c0f440119b0638d40028e37003a34ec0038c5f0062008400880351b29004600e8d3b0022360c06980051c6e38d41b583fd0016377400384151c7a048c0198e3b0f9e1a8c38e9177078d00ce00587c51bb9008662f80111b06001471b8e3507fa002c6ee84631c7606d426f8033082a0e7c7758ff3099a38f42da84810c5a048c01083e71c7e085439040338016377426f81b5003a34ec01880051c6e38d400380331c7202ec02d86730e0a1c641f340339c6a002c6ee80051c6e001c7f9803309020fc41f38ced0e3e19dc1d04033801637740018032806b1c3c389853d0cfa0224600403389c610ba008cd83002238e41ee803280230f740028e37001637741ef8ced03a607dc0bc8db7002202ec62f40118346007469d80d31c6a002c6ee80051c6e00443518f670d660abc0af827f090638ec0da88948023) (ReplayFast.packedGroup 6 0x4a101c1fd03e62cc20fec2030caa2c9c3268b3303fa2cb455385ff15fa05d45978417041a082c1c9420d8caa2c9c3268b3303fa2cb455385ff15fa05d45978417164a12944808f0a841724942a087b1057d07f655385ff15fa05d459781fd19d1080e3268afd02ea2cbc32a8b27082e2a9c59985ff04062cb40fe8268840705d42a9860910be461407391cb2046290c19b8a0d020e02f44b0833515a907ce0098a4306622b540f98a9483ff349c59641758c9e195c5998b2702ea07f625084a5164a290c1988ad50f86204a0bac65316622ccc0ba81450f6e1604267833f18aa23120fbc8c503e71ebc40f41758c9e05d463a8b2c82eb2ccc52181f3165213cc329817510822cc20f9c5650ca62cc4011801282eb083c4d040dd987a28c2044ca33045629ca011c0dd066e008c27c8611059a17bc0ba80891c92075e173886a8113008c0ba896b11b6075c27c890322a6184416685ef0892185465080470111075e4b5802311b6305a0bac6110046051c27c82cd0bde10dc30e87a50e76114c50641478c2213e40118e49059a0b9c33280dd028e0d2c3288107059a17bc21b861d0f4a1cec16080f1236a0cfc0ba8bf70f6e12c44b3417588a625da0a3c611123e008a08dc57d017a321408d402381ba008c30e87a50e760cc44628f0115ad008e011823501ba0cc4011814710421fa20a3c903042e0c22011c61515de02540838903042e037430e83310f5619ac184884b109a008c4278411054216fa06ec1470716075c52880dd147e2904208873f131103760ba8a5503e6293c06e814683e7051c0eb8a51120618743d18ecd0f5619ac69581f3042e2ef48ac830883e727ac04989e883af05d427c81471206184432b855114920e24561835b150a131c74f82eb14b505d60ba864f14a105d60f98147120618440eb86511492295c4f381f70c3a1eb43b087ab0cd605d40ce41f7842e27f418441f38716051a0b9c17315dd051e0a3834a838f292430e8615100a05e44118291026e11e20a3c4f90c2218743d5866b0f4a1cec32b865103e60cfc52881fd03fe16240e38775028d071e30e87a50e76195c32881f3067e071c0b181ff1c521e8c76680d503ee0c845de8f2283ff07fc52841c78cae19440f98a51067e071c0838203149e22bc5fb4203820e38a405e8804838f19440f9833f0cae07f40e38a5109f2184430e87ab0cd6080c2c48147828e3b442c08993103227da101ca511a82293a0e3c1f30cae19440fe8a510c2a0cfc27c86110406071c3ba8a4f115e2b9a101c2ed05fa185408382f1040507f60f984f90c22185428f81fd0d0e04840838cff05e20bf4176820388f613ac0ab41fd83fa07ca0ffca4f115e0c820fec61115860bdc83841f38ca207cc65381f303fa33742b38aee83fb195c528861d0f463b343d2874b148e07f452241f38c3a1e9439d865103e60c8432b8a510f463b343a581ff14ce3e7c53741ff83fa3c0453441fd8962341454f86f51d8107ce27c81f30c2207f441481f782c6085c27c86510c2218743d5866b0cca0b440b182170cae294440281f70afe0d144a641f7949e2be46108093148107ce27c861103e607dc083880503fb0b3472488bd005619920fbc1f300b3337402c8aee83e719440f98bbd14a907ce328861d0f4a1cec190865714a218743d18ecd1a56051452781ed8b0246120f1c8db15ad078630a803083bb1c040e741d784c200cc3288a490c3a1eac33585bf082e358a007c00f0add074e007842a83a3003c34841cf801e1a4a0e6c00f0cc5072e0078f34811313e430881cb0a3e02248e541cb9ac6184415e82cd060a0cfc27c851d0a9a41844d682bd1da202cc7358c7707661972059cb790166287a0e3c611059a071c724856318fe14d451c82cd0c2217bc11f882501e241120e3d1531846011a0e2c7d90b5610c42be41c3853e171c2d841538cc2054a0e0c62d036906fe28591628373015c1dc81510e2906d63268b508357352450841a786f60e0c2a7418596522ccc1778b2a82d70994196412da1ae2e4a092c10722fa2a943d9406982c220e45b64067816a07ca032c0bd0249003e032816b10fa003c034806703561e943d187791d9a0614442857110f2069c6be833f06c222a4096418580ca236c0d34065904e1d4c007801300ca21c40c283390fd506163d7878080cb003c41a85f90026019403482750c321e943a581a706d221a4245843d10c505ae32b818502d621c40da882682d7081c0b587eb001e058c41381070ffa082c40d4185837221e40df8871001e05ac0c287ea837f446c86b909e837321b40b587eb001e06e44388045104e0cc442382cd0c9e0da4193888510d20cfc46641b9904e05ac3f58331108e1ebc3a941b5841e1ff20d5c61d001f003c3f5816b8672209a096c90110e9003e43f8655001d018e0b688310aea1d6a007c00f0ea6209a007c00f00c6019c3148cf6801f19340074061865a0b5419583590149003e329808102d621f4030800f10da01a403181c10e4a070a030c8d503562282007c12d02d621f403d808110da01840328067036a0cb446b82d507da15fc6dd832b001e21ec6d984d31b7906d603481b9112e1f9444d416b90da21f4040816b034f211c198882682d70da442d8879034e2212096c64d0ca604b40df886d02d6035c0b68081036906fe329864d0102)) (q (ReplayFast.packedGroup 6 0x3a743138eba833b2c2c0ce8d63020e163458240a3814606760718b0e814705f4585858b1ac6028c45487bb18421f4c3b387af160a439432386d881470cfc61083270f060b5416986e680cb028c032417d8ca60362071c64d01b1037657d841316050366586861d0f463b343d287671ac6038c31687d301ba30842d187af160a0364087cd7d01e20cfc13d828d22e903663e980dd1ac630843d78b0d01b21232078c07b0189038e3e980dd1842358c3d7899c81bb2c3406e861d0f4a1d9c8c78b0881bb2c243e98c21161a03740718b0500d2004c729861d0f5619ac0be80f1021d05f60838163042e01ac06684fd014d043e58680dd01c62c140348b0b171a041c5bf84130b720bfc57f8023090e37ec7838bcd160103c658680dd01c62c140348b0b0b0a051425087c3069d038e3f0879281bb2c145868013161a2c2432b8b0b0ca2267c587831d00462c1a066c06b0c1e240c10b886b0dc502865018a61019a028206ccb05014b195c022406b80d602940f88012814b01ac30a80a500d607c4035880501b201ac3278e2903d60b4c1068cdc81b301ac0668cdc814b07c40c3406b81e2193c06c806b03d6004c30a8031014a185401880e30025029671484fb145640d41968c85021e46aa035c0130f5e0da4030827b1ca640b40be810f02f50186035807b00c205a40b280a481b3194407881a3178a03640788aef0026041c0b18217129a18f48c240d9838e03c40098aef020e06040ce824301b2185418980030ca2193c0bc80c90082058c10381ed01a203742fc861b0f5a1d843d5866b0f4a1bb416482db15c60fa407e81d283db28c41988aa0838f194407881a31789067607880130b52461407880130b52078431b91850c6208743d940f18c9e236c078817303fd03c61f488c50ca203440788861178a18743d5866b15c607b409540f18c9e0234078830d020e07cc09b81790ca2080c4158ae307d206740e3420381e20c3408381f3026e05e446d865101a20fa40ce8a47149e334451f419d8c3a0cc43d687610f5619ac0688ae307d2210c0e940f18ca2193c0ff882b06aa18743d687610f5619ac3d2855901e20674597873b0ece3e7c8c78bca833b07ac866819d164d03c6328864f03fe156441583550c3a1eb43b087ab0cd61e940f580f116c6067620b819c83ff23144308bc483e7185431f41f191b620120f5c6510c0e11d20ccc6ad133d05be28c82f081e32f0c66a8b2681c716bc2b0860d1335036e71488f2814301a40cc409b900a01a632b864f00d2131c0398657098e01f43e589fe80ef07ac5f240698c9e280c32b80a100d22b0c2f386090c2241841898013222e14842a485811706000c7378e911b46322c2ca89d513c62a0c4e5406980d2193c32b809b00ee036c6798a030a3e0cac45a89ed01e2184c2f740778136280c76d87d70c9e298432b8c430b66038c03b8365175a30c47dc85d481c7195c06dc3891859026e034864f0cae35f404d838906ee339423a409b859a3924501851f0cae27b4196816901e203a40718ce50ae6036c04d88c881b70ae45798a5904f102865018a610142091c16689968143280c53080a1220e0c9c45e83730d7102865018a610cae39241848c2c813b312c06d4077814205bc45a865300ed01a661a85eb222e13e42f185e90fae193c5018a610cae07c46978653092e01dc45185d500d22804063851b04f901a6009806880ef07c488b809d06a601dc034c24b00d1037606e898883bb01cc3eb8d85099105d63d18ecd13be2fdc68f880881371fc434f832c811b05d459781dd1622023408d8b310c3a1eac33581f3164e04ac521833115aa026c46d8b3283e7290c0ba8b2f011a046c598861d0f5619ac16e885d06621944599809b1a0616e41b08145050a03041fc81ad0309026e04d8b2b02ea2cbc2c0858503fd077654a81dd03e62ca20eec11b166218743d28767152a207c094c0810a2a081c13d411b8c52193432a809b1656023459988c5025208fc166817514862cbc4d08afd0c22217c593841702362ca410783cd165a1404196857d0bde03c46338824823702341668a9501362cac3088175165e217c27c811b165a02b459141298caa023404d8b2b0c221b1c19f8afd02ea2cbc593830b1645026e54a8175165e04a42c18b2d013607dc5944129918a2a5404682cd03ba2cc43058129166605d404d8b2910be080c89487bd0f7e1dcc335820d04162cb2106c4fb0235082e0ee8b3102522ccc2fd81750a422cbc2b284f50b5614ac368839508122bf4536862b0921080e6c7808c839f03041fc81ce83bb04a4599808d06c20cfc6be88c4830b07741a4409b81362ccc094ca43011a236c45f409b82ea2cbc28585210c5a04a404d8185134104a60ba8b2f0bf6162c8948b911341026e0ba8b2f0b16026c09485b8813705d4597858b013616ec094c78d0ece290c62489a081370fe40d6808d05ba217414280c1039e1c040948348811b0324598865516462bf40ba8b2f164e105c04d8b2901922cc40fe8b2b011a1934599409b83fa2cac553809b0456268204dc203162207f45958afd02ea2cbc1058b3304c61e3c3b98aa70c06162c04d8b22841703246024203952a07ce083881e819303240f98b2881932bf40ba80c9165d07f60ba8b2f04062ca457e81fd1662032655385f900f22c4430c87ab0192) (ReplayFast.packedGroup 6 0x374016806b0c2a03a450180a118ea0c4c1af8edb1d0e07e474840e998ea0374074802d230a160403587770cae261c30d80210f4a1e8c39d8ecd00d63e7c59388a5144503a606e8d71005b0374016851d120500b60168c75002500b606e861500260e2c6bc831300590376051804504ea037432880e906222be430a8053014609d406e804501d211bc328831106be0c5c77b8e871916002402b8a0681d3028c03c839281bb008406e806b011a3e7c3a087ad1e3e3b1c55c40dd814609d406e810b05650376051804508de028c02282750026185418b8079030230e42758dd7036e222c23240a396722abc2fc805301ba2d4c30d87a30e861e943a580c10146004c0748911021603ec01080ef178903ee251843d1d863c8437983bb16be166c5b140e98c2a04dc23e40dd81462abc060861508de195c59c8c39062e244408e828e8147185403580131652061c5e2836901460b8c01040b986d20082051cf1f159102763c58020812f1e5472880a30342072a03ec021017200b64c384fb00a63b6c03e8097005a40d48c280dd13f2027206ec98700fa461404b802d1db6014c0e18116813b071408b402d813a2344016409da14a13147794097930e3b6c02980fb130e01f406e849901d213ec24b90a513c2009c04e8097130607646a140dda14a308c76d898701ba014c07dc64f0ca210b408b40dd930e009c538903501ba18cc071cedb01b5037606c84fb13f207641b8835e817302e401040db822e014a06cce290f0a02d205cd03f1c2231d402980971ffa19642738116812f1934329865500a602e476d8097022d02e6852860901b2261c1e890d101b602e48c240d98c9a261c03e89ff092d025e27d842d038a1f8a010c0970042014c3298b4d02fe2d1420b80d9121a0374555840d166a11dc08e838b085a18a461c8d9681b300840d180530042194c5a68b3501b203ec5a440d981b2025c01080dd081a291c19b8a11020e00d206cc4710041025e04b802100a605dc5a684170345025e010819d168e025c5a4802103822d441658b4b0a0216d44d28a47041e038c65682a101b210fc816827681c726942da840d041e32b4150917d01b1025e0108097036903760108655168a038c5a4865301ba2d3207dc0fb0369037602980210c9a037459a40e38042038c5a3855302361954326830f168a2d4472e8d0f1d3d046e01081ab0236038c5a38053134a13e42a98a470c16243402b80fd138e307a0d5c02101c62d1c3298b4d00a626942a9838b0caa11c42168399121a015c65440e38042067401080e3034719545a240e380a6008420b8b3501c6046c23889a5148e014c0dc890c833b194c5a64183871220f20bfc655004105de3298020814b03c413d4021814a2d443278020814b02943168021081a00645a340a5969e05dc052802082fb0204655917c82ef2d3c0108b350cae2d14338833f148e35f456c403190c20232017c7af00d100860108b4b005e05dc5a6402f80622d3c206802f020e058c729802100262d4428d80cc82ef2d3c01080130c3a1e8c76687ab0cd60b742f987391a56437c68b8a4706620a140d6886706921c040e74031969e00845a38b4b1c862cd2017ca47169a00bc5a88b0101b22d3c6ac83370ca2289a017c021169a2d3c51480d90e7100860108b47081a35843d783668043142c018802102fa142c2b180530042081c20687b3169e18740bb81811ca61eac335817f073216e46eb85810e4600ba0bfc053169e18743d2846f0632139c74d841114be05444db417d969e18743d2817d041e291a0bec98d076a27020bbc9ad041e2a02010c021169d04b6208805281c7344c0da40dd81f62d4206cc1ab1699030616e8182814703040e484d880c71634104405381b2195451f80a3160e018c06e80531606038c06c8b0f1602129457f86530259014e3e98053184104b60bb8b051616038c096806310ae2c3c2fe8c9d1612358c3e981eb1841037622d80dc82ef037406c80630c16374c42b838911e504b606c82071ba6067206ecb0302ee26740968b010fa603740be8b0b1ac605dc582812d03da068a06ec0d90ca61f4c2528d6301ba240406e917b00c630845858d7d01e205fc13c41eb8a0215e40788d7d04f22c2c2c0817f867e097a0bbc0a3160e036409680630aa6193423b830f1cba0d3c74f412d81b2193406c812d00c603746488177153a2824610412d8fa22c144cf8a3f161e25746108369040604b4584406380c61f4a04cc3891429018e42b80dd01b2182451f81eb03fa018c582855307120cc456880a709fe2b0a031cc2101ba07ac0fe8aa3147e0b240718b0f0bfe2c0c06c86531616018c58484f30b0a2bfc2548bb3231a1eec1dd87991ad205fa031c0dd03d607f455188571606038c06c850100c62c042be8aff077611c404c890683d728fc5518b0301c62c3c06e8c2103d62c1416485ff03fe07cc3bd8203160210ec37b8765184a144a101c0d90ca60da4585806d161107fe2ff81f30ed2188c612918883e713bc2798b0906d2349c2be8b010b020eec49f41ed8b1a2c220f5cc2108a228fc0718b0f19d603643298b0b020e1ebc69181a2833b309458240dd960e028e3e9817d014603740ce8b0881bb036432a80dc838f10ec31141a396122c045818d2515f503760be842d1616037406c80e3014614840be82ff0b56))) (q (q (ReplayFast.packedGroup 6 0x27401081d5140902764588079094a01244bf8045106e0c6c2688f1f1a221edc0a287a50f5a0fec19f858105261d2c3b090cf017e067c04e83bb090a1224221815d0d6e07442658802813b0e2c85f8083127101260248f1f0f4a1cec22c804502c625fc41b80d712610126022816312fe20dc024893301ae008404e805281af05b4809404992fe014c04e802103ce18b441b807909a202cc22282cd0092281204ec079008a134430a8f931a2226b404a8138810f01ac235407981e624d400e89a9134e195c4d68bd104c2194441b87af0c3a1e8c76687ab0cd61fec4d8800f1355011600e89a88077111422385e9087d0076285801d01b900c613b808704f500763a28031008a01e4491861d0f4a1d9c28586150a1a13bc00e831907ca0c8c2be401d808a01e4491801d007645540528965013a18544ee90611c12196427380da813b142c30a856313ba157a03cc61d013a1e92022c01d00f2011430e87a50ece463c0a889cd040e1ecc4a540b9870a29da03cc61d0f4a01e404ec207139901e600e87b3003a185c40240519c920312022c079003a142c02880e9013a03bc02880b9008a053c327844d0205011603c805101d203bc32780378042292430e87a50e9600dc022833f1afa201201bca7b006e035a077c65701d2014403c801d0a1602768b1809d100903a630e87a50ece04a400e40d792aa28f40ad8a7a817306fc00e409d94a218743d5866b0f4a1d9c00e82cd19ae30fc196878511b61bec764880f0b3213bc287820704ee0a842dd894517ed011630e87a31d9a0d8479188cd0b02027200ec01d008a337457783110042194405c4045808a337457782d901ae102c01040d797b2011457780b917ba328a05ccca701723c7a064c6571aed02e6577850b05b2024416680dc813b1b34010409983ba05f203ec16901ad01b603688db0cb22ce4326805316ce2d4c20b80ac80db2d8c031cb2f00da0134031846f0caa0c642b08edb00f9018e724804d00c621ac166809900fe182c672838b0e8e06ba04cc8db059a013403189971c9221ac04c851b19c9026607f84c70b56158476d883916d501fe46d865880fb014c08b84e708f901b666b895080c70b3410b89211a69013672482cd03ae2a6a01acd7d04f201fc500402d8ca610b2000c0010ca63074522833115ae00d459c802d167a2cfc0318b1313462e4c3b2876f013a2d0c2c2806d0f520082016c0630002195459b804d15ae0da40c08a45006a2ce459f82d900c62c4c4d18c3b005a0a843c68536806b0b6401a8c1d0f5e29aa01acc1d14d6018c5898b3f00fa2cdc2098b3d05b200044328035167613d42c188c70ada008402fc3bb00bd00d62a98dd314c2282404c803480c70b640318b39020e3072031c9a3148a02745a1800106620cdc19c802d15ae283c4b1878d010219543298b37167e16340318b3d1a1e09e417782a1167624042dd409d8c9a000203ec655000329146038a45013a000459c810704ad00065a080c9045a027405c87a50e762914000890b10ca0cdc50780810662337c56b8b3d024a01f448d810b011903265228b4100d603a4059409d948a2d04589809d016603245a180e98662078a064cb41013a000448580b90f5a1d843d587170f4a1c9c3b3805301922ce4102846f166d03263168b41013a02cc05c87ab0cd6014c00c8023167e098c59d409d948a2d04046806b1686220c19b8b39141e02744d140b98c3a2d0204eca4516820cc419c8ad712c600bc3d78b3f167a004c18e8023167500b63b380b918922cea000c02d16720004018406380e61e2c59f8063167901f666f8f9f013a2cf2000c02d00022ce2016c02d148a30741988ad7026e008c59d8a450c3a1e8c7668615066e283c3d78319167a0a0c07440018c2a0002016c137005900065228b41183a04dc43280c900020114507861d0f4a01f4093833101ea2b5c078818e81d329f45a140978f2a04ac29b8407050e025a064cb4101922cf430e87a50ece01f488d40c99682307443283370c3a283c3d287a30ece3b343288b430166043c68e40b981922cdc107833115ae1d2c3b3911b167a1404708857d16861b141dd85db0672460405c89628193032432a8b408193083c1988ad70ece142c88d8337167a283c63a8e111a4e2cfc5a1822d0b020d84230833f05422e1a03ec20f1345010e1448b8e803702cc04680dd0036004c28e80dd076e01f2019c043004100b6059801b040e00b447789890c3a1e9406480fd023e177a016c0e900a600b406e801b0066004c7148615016601ac18b861d0f5619ac077805708ca169c8c2858122de2422077c51d191503a600d80dd006600b4059806b0026081c5288acd122a2a3c0fb4033805a35dc059806b0c3a1eac36d801b040e014c046848701d20cdc47c8bd10066361a074c95f13cd02ce06e80b3003603a400984fb19ba201410b857d1c5e1b9a059c0dd00361474059838901d200b4237842d0c2a014c1d58313022d02ce06e80e9003600b430a80b3085a0c5c02983890a3a0eac08b40b381de037400980e900360e2410c80dd0036147430a831709f638a401681fb057a461421f8da31cde1604328895b136a0d8405940ef81ba004c30a895308f903a61c580dc8037004c00d802101ba058c48180e9020e0edc54a401b81ba13ec00d816281d3249c06e402d8026) (ReplayFast.packedGroup 6 0x14010809102b2018c018843b18c10246048832c81270b5469c409180d20b4c10e40898042016402a806d1b6101ce039865701120114017898122fa458c06f85d3012102260d980890126193c5d640938366022415b82b900ca3924055408980ca01140498351186209dc05080888127195c0d9809303d2030c13c4093a2c220ca048c12503ba3512044c18b20d5021e0228071810e02040328073098e1f5c038408780ca00c401b8001003e014c686802102da077a03fc6d5004100160028b6480f3001448b406d800a059a035c00516d901960028ae480c70014598405f800a220202dc00506790166002816080ab00141e0404f800a2ffa024c00518fd01160028970807b001444f403b800a2eda01bc00516b500ce0028b768063001458f4023800a294a00fc00516e500760028ab6803700145bd4013800a26ba007c4450041001601180050036003c009801e800b00740028bc4803700145774013800a2bbc03580b30046003c3278e530036004c2838509043a1ecc1c74013801e008c035864f1ca6006c00986150c1e194423e810b006240a43e385ed00760554875401b89f60332002c0490009006612383151515001601181790026003c002801d0c2a014c00c855f01ba18741668e490f561b6c00d826106d202940788d7d19ae081c34b82790542095412c8055009e1bf432b85650982172c7338fc11a31006e0f080198046004c00786150f5e006400d8973230a0a7c45e40238026003c30a8cdd00b638a4019892300460354024803c8047202c0114033801e016c66e8013071601ac0198657008900ce02d838b0695008e011801d1495008e0078cdd1c5200cc01180590cae280c852880501aa036401b40598066003c66e8013008b0194402403383e2008e00e8023100a003c27d803319ba004c30a80b50afa00841dd80a100ca004c01989230cc2001430a83130ca2000c52480e5011100f605080648067004c0078005003a02cc0358033007a2a444168a3515261e143378a3a807b261c007403399ba003c01e8e290066195c05e817280672924009800f007a19b4059806b000a18540198a3701762a5a019c033001d00f600e8023818228d2009c013003a028c01182cd003a004c5e24023801e45ec28086110bde004c30a8023044a21ac0a180e08047184437c40138046004a00dcecf1471004e30a83130035003e0078615008a02540078013008a026c4f9400f801e305c009c059002600f4022800f020e2fda009c03d008a003c009805900be01b457c405f801e018c01e86570c3a1e943bc8b7516f22dbc8bf8bf700be2be2031c013008a00f432b800f00462c84010861d0f4a1de45bc8b6f1aa22dd202cc03d001e329a01ec059007a337202cc03d100a004c022803d1e3e003c166806d02e900f60228657000a00f402c801300a601e457180631e3e1e9439d8f01000101e600980791e3e1eac335831d01262c64520806d07b101e60098f1f0f5619ac52783311636098c5b48ae100db01340a34059807a032478f87ab0cd60014029806d1432024c505403d800a00f402c806d951a34c202cc03d008a041c02c80051e3e1e8c766806d1a56357a036c06d00260b7401084b5096627d439c881713ce0ab41528331030901b678f87a31d9a17cc86f89f4807b011432b803c808b016c007801d16ce17cc02280130c3a1e8c76687ab0cd60b7400e800516c221bc5b187391a2e437c69582a5035a073c3808349003a2efa022c6570026003c03c804500da01fc30e82cd0f463b3404880870042159c0b6833f21822e02048c01d16cd021e3d3801d0122339c5ce83bd177101fe00982cd013101e600e833280db00745a9400f801e004c46d865101a1003e327806b0026003c011838b11b62b8c30e87ab0cd63e2c036833114822394526406d95be2394569400f80d6003c009801d0c9e292c036833115b901b65b084d108a201b202dc01d12d1011600e8bc4801f13444f9400597a2003c41b80450f5e001450d804980d6236c059400f808a20dc03c84d10c2a01a4007807f0165003e41b804500d226b4130800500f201ac4c988150672021c30e81070f561eb44df866b0ec2025c148400580f200142548049106e011402d80d900d226b40298417185e2722002c837008a012402d80d91e3e1e8c7668069135a003c31681451a5600144e2804d0165016e02280490be620dc03c8021094a00cc03489ad0de6014a019c021094a324c8c2400f808a012441b80791e3e003c27d80d90065003e02d8045001e058c10380791e3e1eb43b087ab0cd601242f9883700d226b404e880d149e26ec54781d2813b17cc03c8f1f0f463b340248837008a01a44d684ad001e1eac3358261159634ac68b90df0e722004257841d050a072a02dc045001e058c03c8f1f0f5619ac0248837067202fc3fc898b0042016c0348a4f159626b2007c0791e3e1e8c76687ab0cd60124130862d106e134404e83390fee02fc0108073124a26b40078a4e817f3c7c3d687610f4a1d2c39d88e8813b0114024810700f23c7c3d687610f463b343d2874b0e7620dc18d87e7013a008425288dd178e2a6468888a5219e3c8c20086b7034a0a4c05f81d0813b011402481070fce01e478f87a31d9a1eac33582610c5a20dc2688073124a26b40078942809320dc03c84d10092)) (q (ReplayFast.packedGroup 6 0x2540218a8309aa02b452685810eba293c842874b0091011e0008023008d01261dd8ec100e5011e5248a51012a02b45418945149d01160028655142d00de08c80368077015c609400b8442002c01d887280870254475403f800a11c4830800505e60284110815f1c42316404b8e24807b1934002403b80ea12943534039812a04b44dc403783ca05044e84033800a18242a98ac28063092412380a9004e04d2017c0050d96090c6e98e54805b320470982531cd100962ec8bf910a1004e7488da30a8e004a011c653000900860168004803f1954002401d81521332002c0050089006e5c48c3a802f11dc3ce8156800f0c3c32a860b026e19342388653191641847488013012e10b41ee8a5d07e2001c2a38e6f0036386400b88c10a36071400e85931b4615aa00ec0471e52014200dcd090036322a003c30f1916418474880130caa194c21683f11a120f742388137000e005c70c80431cde006e12982710f81005e0908390800f03843298655085a29743058dd311822bdc0038c228027026464540078ca60c3c32a842d00860fc413c400580ca012400288db000d001600d8565000e193c00f8357000a020431d801700ce0c948be8fbf171e004a00bc005010206544c080070ca2007c1ac8357003a27f43d9810901563bf400b401d800a02040ca8981000e007c320835906ae006c2b2805f015620cc0658c0d0042004e77483f2800b001c00f8641000e1944003801b0046193c009801d00de001401883bd006600dc046843b0efe1ca43b4873d08ae446a00ec013000a006c011807f003a00dc2518000803b13cc00e803100020b241de860512f1007e009832701a6001c32883270bce17b4195806702ca004c00f864f2052254200fc2990e32192a00dc0070c9e004c1308179003e384446d806102a6156c1898974800f0004003833f004a019c0ac8ccf0035001e0128067000e10f40004007800e00bc012806702b2168c32b8013000a0c9c54582c7059a01b405c803b003e087401c403b89e61df43a68ed3006100be193802500ce0154003802500ce056432b802f0e9a00ec00f807d0776424c046403b8f1e1d34769803122fa0a84019804d0916013c2de402f8026008c16680050076007c279802e80771da437780070026008c163802502ca195c0028039040e0b6c07a806301fa439403c806b03b63a2c02c40398b4606ec13d402f8036188c00e4025800e00942378013005e375c795800709d60642017c08113021ecc27681951dfa04244694025800e00940408981032a076c0498110804b004c1c94021804201740bd4007800e019c0124007800e00960178025065500be01985b50cb1001e32c8159010e00c4012801b0026001401b8007003e13cc017874d064e008c01f82cd00c6071c00e4007894a009463a878318aa35f403583bb0b02001c3a890b0805f0ef48588be70075004e01c8013005e1ebc00f8107007901360198585003500f60188033003604b40514039802600bc2d187af003e019c03784a10cb201c4272819300f602ac196832b02f617b42f383c3053602141dd81a700d6319400d401391b60c4c0098039009a09f201cc089007a004c01c87af020e023c0178e530ca201ec21980ab02ca016c04e8e94809b00bc04487af020e023c328801f226a00c41de80330f4200da01cc09f06ae09dc09f82990bce192a009c0890ca2041c01787af003e004c66b808f0071004e01780890ca21ebc00f8107011e004c01c804d08e900e61898031006e0ef40198413085a3a52009c21700d6091446d8313002600e400e403d8ca21ebc00f802f020e128405289fd016600f2052c02f094219443d7801f020e029401880b3877a00cc031906d0e9e00dc395877e814b19441c486411516029a044c7af020e019c0378641065217b43e5808480df019c044802100de0e040bd408980ce0222043c653004a201c545864f0b46021c0408c31014a07743eb82d5045e234c4478980814b193c2d180811862041c2148165032a26044198232810f194c01288070c9e021a051cd650d3a345a050ce031bfa025c629409d9d32120c6e1409b988610d204cc0971d35014e1cb8052812f0ecc029405780ae014a04ac41700a502461cf8052811f12041eb402189320082044c49b0041021624e802080e70f3c010407189860082033c16d00410176225802080b345ec02e405185a2263a027c409011d00fe327865700e10096327804f004a195c0434025807e39241a98025114609e2012c04f00a200fc166832d06a20d4c72480f11c4609cc02c817102d621dc2bf81fb004a17046d1801280b3193c028803f1c9203c471182cd00ce0d441a98c40807f195c3278051188600fc02c808506d246ac0d84059809e193c0288c3104f621642f583250afa0e6c0508a2080a3016402881b100de04940224059857243d2027c64f00b201141b4805918ea01ac02781a9000a13c413b82b722aa195c19f80a50112216202cc64f009e09dc15b82b922aa195c02c8a0110b200fc2f683250fae127a02cc6570c9e0164039801f009e09dc26383d70b92173c2534089858e0b34044801a809f193c0274069881e014a027c0730cae0cfc0348d71003631d4035800509e2081c2fd8513008a1d941b48ecd009e18d2034c069008a02440b6906a812301cc103801f00d2) (q (ReplayFast.packedGroup 6 0x40118063000600142f486ff0bb2006a002c0110012000c17d80010b3a0052001c00f001a004c00581e50012018c0018057188e20ec5e9820f2052315a001c00f002a0024000800300820034009800b03ca148403182dd1362398c0238c47009640a46ea81ef046e3cf42118d2920c203dc07c8005039a014c49d40158026002c0f2804d11210036000805f09f200440068018802723e4005810c8023012400581e50012018c23b8011002637e441d845b020a40a470c401383ca117a008c0230716117c00b400d80461764013400b8016003400080230022004c00a85d90d550056004806300360054830854e803711dc004806305f6089406d845b0b39006600480630dfd004e000800b002201240048063060e41842a2401180220004004800d0016008c0318889086a02c428080c700a23cac0cb40118012002c0318011060a0b3c0398cf5002a0c0c0068d3f009e000401186ff058611dc01990290a9a20941c281988023000429d854301b5002e00680010046002400c842d029a17640588363009234fc009823f003617a4005906100d9002e00c8001004600240098547047e0bf40068d3f029a17641b1842d0162031401a80c70432064c12d807500ce002c008401b801201c42818501014e0ba404140138002008c00c814d0bb20d8c00680090026323a00cc049004d004e0de86aa801f109c004400d800e0022000c0090002001e02480068003008c76d800d0002142c2ae80da801b11dc000850b0012018c76d80b1085a05342d882b307e2116c2ae85472052052c6ab868f1bde164c0cb894080030004011800d08ee003c04a847f009d003e00684770002008c1c58021009e01a458e400d88ee0004011800900c6003471484fb019e060c705400d804616ac03f890f134e015c646400196be0004494892f1256024425488ef001a3b6c747400d88ee00240318a65003a3b6c007814b2052320c8e3800280032d7c4d4800100ae024476d8c828013008c0248009001a006c76d801900d6004c01285d9026a03ac01e809b21e20cb44da8e86804b038c00dc019001a017400480610066006c01e90610a92152c28088870dba04d200dc00d00d6002400d81350bb2013c161805d0032016c2a680788037003402e801900661b7200cc00d00ba002400c8061003614d40128ddb015200ba012d1a50bde02a4075813480370024006814900d6006c0128027a0c2036a00dc009001a0064030805d01d603b42f784f90db900660188008801b00240988029026630e401380a9007a01dc4024009803200340118009003e269c015801b00660a74830806e805700ac016842d009e2d640968b14805700ac5ac402d81024184024807d002500ae15e82210d4e352c706401b80ea1b2c0194019803e00644ca8023005a2ad200cc01f0032023402e8001003600dc08e80571855006e02e8023003e23bc00d89ac8033003400f80190056012401189ad012a013c2ec8001007a26c426684a91d3d00ae01180010c0a012401c8095009e151c0a6802a807300f4000802316f212a401c803301ce10e4037403988a201545b1403780462454016c095009e151c0a680490057322c6d18e6f04a61b2c70c401b812a013c5fc804908bd006600f802314a20254000804f085a010c01e8a54801b007c0158023085a013c0068003007a0c5434d8dc50cc2006400d89ad005a01ec459402b803e008c01b802b134d00de00f803d005626b404a804f013605341248049003e151c0588d928057002400f80370492091c04f802b086a0ec402480da806f00dc08380491cda004c81683b0806f0af46d1812f0a99006e027809511661492006c00d003600e404a813d1741006e4d68ba704562af2006c069025a06244d640098046006c00f800d00ba079422e888b11de00dc01e83150d361984123802d04020c9c0044037802e0e141d8805d11de004c1c5855c8037003402e801f03ca006c01b845d111500de02e803300c200dc22d9028806f23bc0248e6c8037003422e8049001a007c011805d03ca222c00b838b006e151c00d8011844200440578e0c806f003400f802300ba0794445801707160184006801f00ba079422d803f052a063200bc05d085a07d4027400d8046255c00f801715d6008c01d8045001a00dc027854700ca0534124407f80fe2d72032cda30a9a01940b74037812a2272006c017003e00ec022800d010a00dc001804f012a24b4524404580c213e402f82f11aad00ee00f8017001a03d401d8033145a00ba01dc0f5003e00340428003006e013c04a8a49164e04044ac4037803e00340118bf902ad003600f801715d607940068023006e045401d88f91132355c02f8c13007623e40228023012a0cdc027813b0a8e351c0a980b6810b007c5168248802f2bac00f80230092322c36e89850226386400b82531cdd015610789851c310036006805480ff048c2c5862e80fb089c00d4039807210b4027407b80d2066a03cc9ad012a269a002c08b0009001e003800480eb374c002407390920012038cce5000901be5f9800480db25b4002406b88e60012032c6210009018e305800480c31824002405f8aa6001202ec4710009016e28e898480b318a4002404f809e001202ac2e511f1013e3128e9a809b015c64540498c4a0012023c0050caa011a021c4a914a2) (ReplayFast.packedGroup 0 0x2c803d003e002400380110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33056 : (runProg 6 (evenMask 217) (s33056,get4 s33056 0) p33056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h66 h68 h84 h85 h90 h96 h98 h100 h103 h107 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s33056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4145 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5226 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z6728 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7480,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z293,(R (R Z4464 u32 32) u96 96),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z5394 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,(R (R Z6839 u28 28) u68 68),Z2295,Z2295⟩,⟨Z3373,(R Z7734 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4800 u32 32) u96 96),Z459,Z459⟩,⟨Z1386,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1386,Z1386⟩,⟨(R u121 Z2544 121),Z6989,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩,⟨⟨Z657,(R (R Z5061 u84 84) u100 100),Z657,Z657⟩,⟨(R u65 Z1703 65),(R (R Z5672 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z7210,Z2825,Z2825⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4260 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z5266,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z2053,(R Z6747 u68 68),Z2053,Z2053⟩,⟨(R u108 Z3105 108),(R Z7550 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z324 71),Z4551,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5418 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2401,(R Z6869 u68 68),Z2401,Z2401⟩,⟨Z3422,(R (R Z7768 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z514,(R Z4846 u100 100),Z514,Z514⟩,⟨Z1461,(R (R Z5607 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2613,(R Z7051 u52 52),Z2613,Z2613⟩,Z3668⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,Z5733,Z1779,Z1779⟩,⟨Z2856,Z7262,Z2856,Z2856⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4366,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R (R Z5341 u32 32) u90 90) u96 96),Z961,Z961⟩,⟨(R u57 Z2099 57),(R Z6780 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 Z3247 128),Z7613,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4646,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u96 96),(R Z5479 u107 107),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2430,Z6892,Z2430,Z2430⟩,Z3472⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4916 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1564,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1564,Z1564⟩,⟨Z2649,(R Z7105 u52 52),Z2649,Z2649⟩,Z3713⟩,⟨⟨(R u71 Z751 71),(R Z5149 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1885,(R Z5816 u107 107),Z1885,Z1885⟩,⟨(R u128 Z2909 128),(R Z7355 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩,Z3885⟩⟩,⟨⟨⟨Z194,(R (R (R Z4434 u32 32) u96 96) u107 107),Z194,Z194⟩,⟨Z1076,(R Z5366 u90 90),Z1076,Z1076⟩,⟨Z2204,(R Z6809 u68 68),Z2204,Z2204⟩,⟨Z3321,(R (R Z7671 u52 52) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4727,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R (R Z5517 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u128 Z2488 128),Z6940,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3521⟩,⟨⟨Z625,(R (R Z4981 u32 32) u96 96),Z625,Z625⟩,⟨(R Z1602 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7157,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3762⟩,⟨⟨(R Z805 u96 96),(R Z5191 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5850,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7418,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4162 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,(R (R (R Z5235 u32 32) u96 96) u100 100),Z871,Z871⟩,⟨Z2030,(R Z6732 u68 68),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z7494,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4478 u100 100) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5399 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6845 u28 28) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,(R Z7740 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z473,(R (R Z4827 u32 32) u96 96),Z473,Z473⟩,⟨Z1391,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1391,Z1391⟩,⟨(R u121 Z2551 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨Z679,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z679,Z679⟩,⟨(R u98 Z1746 98),(R Z5686 u100 100),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2829,(R Z7225 u52 52),Z2829,Z2829⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,Z5288,Z922,Z922⟩,⟨Z2072,(R Z6753 u68 68),Z2072,Z2072⟩,⟨(R u128 (R u108 Z3116 108) 128),(R (R Z7576 u52 52) u85 85),(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4594 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,(R (R (R Z5434 u32 32) u96 96) u107 107),Z1195,Z1195⟩,⟨Z2407,(R (R Z6876 u52 52) u68 68),Z2407,Z2407⟩,⟨Z3428,(R Z7821 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z522,(R Z4870 u107 107),Z522,Z522⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5611 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2633,(R Z7072 u28 28),Z2633,Z2633⟩,Z3674⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,⟨Z2866,Z7278,Z2866,Z2866⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4374 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),(R Z6784 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3257,(R Z7621 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z368 71),Z4658,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5498,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6898,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3491⟩,⟨⟨(R u108 Z576 108),(R (R Z4924 u32 32) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1574 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2662,Z7121,Z2662,Z2662⟩,Z3733⟩,⟨⟨Z776,(R (R Z5161 u84 84) u107 107),Z776,Z776⟩,⟨Z1897,Z5827,Z1897,Z1897⟩,⟨(R u128 Z2913 128),Z7378,(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4439 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5374 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2210 u44 44),(R Z6815 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3328,(R Z7688 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),Z4748,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R Z5523 u100 100) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2498 108),Z6948,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3545⟩,⟨⟨Z631,(R (R Z4985 u32 32) u96 96),Z631,Z631⟩,⟨Z1659,(R (R Z5643 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2732,(R Z7165 u52 52),Z2732,Z2732⟩,Z3778⟩,⟨⟨(R Z809 u96 96),(R (R Z5196 u90 90) u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5871,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7434 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4178 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R (R Z5239 u32 32) u96 96),Z882,Z882⟩,⟨Z2042,(R Z6737 u68 68),Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z7517,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4506 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5403 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2334,(R Z6851 u68 68),Z2334,Z2334⟩,⟨Z3386,(R (R Z7752 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4832 u32 32) u96 96),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5598 u32 32) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R Z7020 u52 52),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3649⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5085 u84 84) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),(R Z5699 u100 100),(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R u98 (R Z1762 u66 66) 98) u100 100)⟩,⟨Z2838,(R Z7246 u52 52),Z2838,Z2838⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4317 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R (R (R Z5314 u32 32) u90 90) u96 96),Z935,Z935⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z6761 u68 68),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7586 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4610 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,(R (R Z5438 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2413,Z6884,Z2413,Z2413⟩,⟨Z3441,(R Z7832 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z543 u107 107),(R Z4904 u84 84),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5615 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2640,Z7084,Z2640,Z2640⟩,Z3690⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5793 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2876 u103 103),(R Z7292 u52 52),(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z3866⟩⟩,⟨⟨⟨Z158,(R (R (R Z4421 u32 32) u96 96) u100 100),Z158,Z158⟩,⟨Z976,(R (R (R Z5349 u32 32) u90 90) u96 96),Z976,Z976⟩,⟨Z2136,(R Z6790 u68 68),Z2136,Z2136⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7636 u85 85),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,Z6910,Z2454,Z2454⟩,Z3501⟩,⟨⟨(R u108 Z585 108),(R Z4946 u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1590,(R (R Z5631 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2693,(R Z7130 u28 28),Z2693,Z2693⟩,Z3739⟩,⟨⟨(R Z783 u32 32),(R Z5173 u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1914,Z5837,Z1914,Z1914⟩,⟨Z2923,(R Z7399 u85 85),Z2923,Z2923⟩,Z3974⟩⟩,⟨⟨⟨Z247,(R (R Z4447 u32 32) u96 96),Z247,Z247⟩,⟨Z1088,(R (R Z5383 u90 90) u107 107),Z1088,Z1088⟩,⟨(R u108 Z2284 108),(R (R Z6822 u68 68) u85 85),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3341,(R Z7696 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R Z4762 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z5556 u107 107),Z1374,Z1374⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨Z644,(R (R Z4989 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1680 u34 34),(R (R Z5647 u32 32) u96 96),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7179,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3786⟩,⟨⟨(R u1 Z817 1),(R Z5201 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1963 98),(R Z6716 u68 68),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3018,(R Z7444 u28 28),Z3018,Z3018⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4202 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5243 u32 32) u96 96),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2048,(R Z6742 u68 68),Z2048,Z2048⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7529 u28 28) u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4526,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5412 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6864 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3413,(R Z7760 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z499,(R (R Z4837 u32 32) u96 96),Z499,Z499⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5603 u32 32) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2590,(R Z7034 u52 52),Z2590,Z2590⟩,Z3658⟩,⟨⟨Z705,(R Z5104 u84 84),Z705,Z705⟩,⟨Z1768,(R Z5705 u100 100),Z1768,Z1768⟩,⟨Z2851,(R Z7254 u28 28),Z2851,Z2851⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R (R (R Z5327 u32 32) u90 90) u96 96),Z942,Z942⟩,⟨(R u57 Z2086 57),(R Z6772 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z3242 128),(R Z7592 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4622,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R (R Z5442 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2423,Z6888,Z2423,Z2423⟩,⟨Z3447,(R Z7846 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z547,(R Z4911 u84 84),Z547,Z547⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2645,Z7096,Z2645,Z2645⟩,Z3707⟩,⟨⟨(R u71 Z745 71),(R Z5141 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z5803 u107 107),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7325,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨Z162,(R (R Z4425 u32 32) u96 96),Z162,Z162⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5353 u90 90) u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R Z6804 u52 52) u68 68),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u128 (R Z3315 u96 96) 128),(R (R Z7647 u28 28) u85 85),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4686,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u30 Z1305 30),(R (R Z5513 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6932,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3508⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨Z1595,(R (R Z5635 u32 32) u96 96),Z1595,Z1595⟩,⟨(R Z2713 u100 100),Z7152,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3757⟩,⟨⟨Z795,(R Z5183 u84 84),Z795,Z795⟩,⟨Z1922,Z5846,Z1922,Z1922⟩,⟨(R u57 Z2940 57),Z7406,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨Z272,(R (R Z4455 u32 32) u96 96),Z272,Z272⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R Z5388 u90 90) u107 107),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u108 (R Z2291 u107 107) 108),(R Z6834 u68 68),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨Z3355,Z7718,Z3355,Z3355⟩⟩,⟨⟨Z452,(R (R (R Z4786 u32 32) u90 90) u96 96),Z452,Z452⟩,⟨Z1379,Z5585,Z1379,Z1379⟩,⟨(R u121 Z2535 121),(R Z6975 u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3603⟩,⟨⟨Z652,Z5018,Z652,Z652⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5651 u32 32) u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),Z7195,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z3803⟩,⟨⟨(R u1 Z830 1),(R (R Z5209 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1986 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4149 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5228,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R (R Z6729 u52 52) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7481 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z4466 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u7 Z1135 7),(R Z5395 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,(R (R Z6841 u28 28) u68 68),Z2310,Z2310⟩,⟨Z3375,(R Z7735 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z461,(R (R Z4813 u32 32) u96 96),Z461,Z461⟩,⟨Z1388,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1388,Z1388⟩,⟨(R u121 Z2547 121),(R Z6990 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨Z663,(R Z5063 u84 84),Z663,Z663⟩,⟨(R u65 Z1704 65),(R (R Z5673 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,(R Z7217 u28 28),Z2826,Z2826⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5276,Z917,Z917⟩,⟨Z2054,(R Z6749 u68 68),Z2054,Z2054⟩,⟨(R u108 Z3107 108),Z7558,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z325 71),Z4570,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1183,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1183,Z1183⟩,⟨Z2402,(R Z6871 u68 68),Z2402,Z2402⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩,⟨⟨Z515,Z4852,Z515,Z515⟩,⟨(R Z1473 u61 61),(R (R (R Z5608 u32 32) u96 96) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2625,Z7068,Z2625,Z2625⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨Z2858,Z7273,Z2858,Z2858⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4369 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R (R (R Z5342 u32 32) u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2102 57),(R (R Z6781 u68 68) u85 85),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3254,Z7615,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z362 71),Z4647,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5480 u107 107),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2431,Z6894,Z2431,Z2431⟩,Z3475⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4917 u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1566,(R (R (R Z5624 u32 32) u96 96) u107 107),Z1566,Z1566⟩,⟨Z2658,Z7106,Z2658,Z2658⟩,Z3716⟩,⟨⟨Z758,(R Z5152 u84 84),Z758,Z758⟩,⟨Z1888,Z5817,Z1888,Z1888⟩,⟨Z2910,(R Z7357 u28 28),Z2910,Z2910⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4435 u32 32) u96 96) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5370 u90 90),Z1077,Z1077⟩,⟨Z2207,(R Z6811 u68 68),Z2207,Z2207⟩,⟨Z3325,(R Z7672 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4738 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1361,(R (R Z5518 u32 32) u96 96),Z1361,Z1361⟩,⟨Z2489,Z6941,Z2489,Z2489⟩,Z3522⟩,⟨⟨Z626,(R (R (R Z4982 u32 32) u96 96) u107 107),Z626,Z626⟩,⟨(R Z1603 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7158,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3763⟩,⟨⟨Z806,(R Z5192 u84 84),Z806,Z806⟩,⟨(R (R Z1946 u34 34) u46 46),Z5851,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u121 Z2955 121),(R Z7421 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4170 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,(R (R Z5236 u32 32) u96 96),Z875,Z875⟩,⟨Z2035,(R Z6733 u68 68),Z2035,Z2035⟩,⟨(R u121 Z3048 121),Z7496,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4482 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5400 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z7748 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z479,(R (R (R Z4829 u32 32) u96 96) u107 107),Z479,Z479⟩,⟨Z1392,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1392,Z1392⟩,⟨Z2560,Z7004,Z2560,Z2560⟩,Z3644⟩,⟨⟨Z680,(R (R Z5077 u84 84) u90 90),Z680,Z680⟩,⟨(R u98 Z1755 98),(R Z5691 u100 100),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2830,(R Z7233 u85 85),Z2830,Z2830⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4266 u90 90) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z5292,Z926,Z926⟩,⟨Z2076,(R (R Z6754 u28 28) u68 68),Z2076,Z2076⟩,⟨(R u108 Z3117 108),(R Z7578 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4595 u107 107),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1198,(R (R Z5435 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2408,(R (R Z6881 u52 52) u68 68),Z2408,Z2408⟩,⟨Z3430,Z7822,Z3430,Z3430⟩⟩,⟨⟨Z531,Z4883,Z531,Z531⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R Z5612 u32 32) u96 96),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R Z2634 u52 52),Z7075,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3675⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5752,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R Z2872 u103 103),Z7284,(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3862⟩⟩,⟨⟨⟨Z155,(R Z4376 u100 100),Z155,Z155⟩,⟨Z969,(R (R (R Z5346 u32 32) u90 90) u96 96),Z969,Z969⟩,⟨(R u121 Z2126 121),(R Z6786 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3263 u125 125),Z7624,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4659,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z5502,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2451 u103 103),(R Z6899 u52 52),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3495⟩,⟨⟨Z578,Z4931,Z578,Z578⟩,⟨(R Z1577 u32 32),(R (R Z5628 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2663,Z7122,Z2663,Z2663⟩,Z3735⟩,⟨⟨(R Z779 u32 32),(R (R Z5163 u84 84) u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1902,Z5832,Z1902,Z1902⟩,⟨Z2914,Z7380,Z2914,Z2914⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4442 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5379 u90 90),Z1082,Z1082⟩,⟨(R Z2212 u44 44),(R (R Z6816 u52 52) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R Z7690 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),(R Z4751 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z5533 u107 107),Z1369,Z1369⟩,⟨(R u128 (R u108 Z2499 108) 128),Z6954,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3550⟩,⟨⟨Z632,(R (R Z4986 u32 32) u96 96),Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R Z5644 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7166,Z2735,Z2735⟩,Z3780⟩,⟨⟨(R Z810 u96 96),(R Z5197 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u98 Z1951 98),(R Z6713 u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2962 121),Z7437,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4182 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R (R Z5240 u32 32) u96 96),Z883,Z883⟩,⟨Z2044,(R (R Z6738 u28 28) u68 68),Z2044,Z2044⟩,⟨(R Z3069 u107 107),(R Z7522 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4510 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5407 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,(R Z6853 u68 68),Z2336,Z2336⟩,⟨Z3388,(R Z7753 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z4834 u32 32) u96 96),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5599 u32 32) u96 96) u107 107),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7028,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5087 u84 84) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u100 100),(R Z5701 u100 100),(R (R u98 (R Z1764 u66 66) 98) u100 100),(R (R u98 (R Z1764 u66 66) 98) u100 100)⟩,⟨Z2848,(R Z7250 u28 28),Z2848,Z2848⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4318 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5318 u90 90) u107 107),Z938,Z938⟩,⟨(R Z2080 u103 103),(R (R Z6762 u52 52) u68 68),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7588 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4614 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u32 32),(R (R Z5439 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2415,Z6885,Z2415,Z2415⟩,⟨Z3443,Z7834,Z3443,Z3443⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4905 u84 84) u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5616 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2642,(R Z7085 u28 28),Z2642,Z2642⟩,Z3691⟩,⟨⟨(R u71 Z739 71),(R (R Z5136 u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R Z5796 u107 107),Z1825,Z1825⟩,⟨(R Z2877 u103 103),(R Z7295 u85 85),(R Z2877 u103 103),(R Z2877 u103 103)⟩,Z3868⟩⟩,⟨⟨⟨Z159,(R (R (R Z4422 u32 32) u96 96) u100 100),Z159,Z159⟩,⟨Z982,(R (R (R Z5350 u32 32) u90 90) u96 96),Z982,Z982⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R Z6791 u52 52) u68 68),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R Z7641 u52 52) u85 85),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4670,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2463,Z6912,Z2463,Z2463⟩,Z3503⟩,⟨⟨(R u108 Z588 108),(R Z4949 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1591,(R (R Z5632 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2694,(R Z7132 u28 28),Z2694,Z2694⟩,Z3750⟩,⟨⟨(R Z784 u32 32),(R Z5175 u84 84),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1919 u103 103),Z5842,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u128 Z2924 128),Z7400,(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z4450 u32 32) u96 96),Z268,Z268⟩,⟨Z1114,(R (R Z5385 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u108 Z2287 108),(R (R Z6826 u68 68) u85 85),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3351,Z7713,Z3351,Z3351⟩⟩,⟨⟨Z436,(R Z4768 u90 90),Z436,Z436⟩,⟨Z1375,Z5559,Z1375,Z1375⟩,⟨(R u57 Z2512 57),Z6966,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3579⟩,⟨⟨Z646,(R (R Z4990 u32 32) u96 96),Z646,Z646⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5648 u32 32) u96 96),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7181,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3787⟩,⟨⟨(R u1 Z823 1),(R Z5202 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6717 u68 68),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R Z7446 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4203 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5244 u32 32) u96 96),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z2049,(R Z6743 u68 68),Z2049,Z2049⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7530 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4539,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5413 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6866 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3415,(R (R Z7761 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z500,(R Z4838 u100 100),Z500,Z500⟩,⟨Z1447,(R (R Z5604 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u98 Z2596 98),(R Z7043 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3661⟩,⟨⟨(R u7 Z707 7),(R Z5108 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z5706 u100 100),Z1770,Z1770⟩,⟨Z2852,(R (R Z7255 u28 28) u52 52),Z2852,Z2852⟩,Z3837⟩⟩,⟨⟨⟨Z88,(R Z4334 u107 107),Z88,Z88⟩,⟨Z943,(R Z5334 u90 90),Z943,Z943⟩,⟨(R u57 Z2089 57),(R Z6774 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3244 128),(R Z7594 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4623,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5457,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2425,(R Z6889 u85 85),Z2425,Z2425⟩,⟨Z3469,(R Z7848 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z548,(R (R Z4912 u84 84) u107 107),Z548,Z548⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2646,(R Z7097 u28 28),Z2646,Z2646⟩,Z3708⟩,⟨⟨(R u71 Z746 71),(R Z5144 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5806 u107 107),Z1871,Z1871⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7338 u85 85),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨Z163,(R (R Z4427 u32 32) u96 96),Z163,Z163⟩,⟨Z1044,(R (R Z5356 u90 90) u100 100),Z1044,Z1044⟩,⟨(R u108 (R u98 Z2164 98) 108),(R (R Z6806 u68 68) u85 85),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨Z3317,(R (R (R Z7650 u28 28) u52 52) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),Z4698,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5514 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2485 108),Z6933,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3512⟩,⟨⟨Z609,(R (R Z4966 u32 32) u96 96),Z609,Z609⟩,⟨Z1597,(R (R Z5636 u32 32) u96 96),Z1597,Z1597⟩,⟨(R Z2714 u84 84),Z7153,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3758⟩,⟨⟨Z797,(R Z5184 u84 84),Z797,Z797⟩,⟨(R Z1923 u103 103),Z5847,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u57 Z2945 57),Z7412,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨Z287,(R (R Z4458 u32 32) u96 96),Z287,Z287⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R Z5389 u90 90) u107 107),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),(R Z6836 u68 68),(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨Z3357,(R Z7721 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z453,(R (R Z4787 u90 90) u100 100),Z453,Z453⟩,⟨Z1381,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1381,Z1381⟩,⟨(R u121 Z2538 121),(R Z6982 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3606⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨(R u65 Z1698 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z7197,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,Z3805⟩,⟨⟨(R u65 Z840 65),(R (R Z5222 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),(R Z6724 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z7471,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z859 u85 85),Z5229,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u7 Z1996 7),(R Z6730 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R Z7486 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z4467 u32 32) u96 96),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u7 Z1137 7),(R Z5396 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6842 u28 28) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R Z7736 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z462,Z4821,Z462,Z462⟩,⟨Z1389,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1389,Z1389⟩,⟨(R u121 Z2548 121),(R Z6994 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R u30 Z664 30),(R Z5066 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 Z1743 98),(R (R Z5679 u100 100) u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2827,Z7220,Z2827,Z2827⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,(R Z5277 u107 107),Z919,Z919⟩,⟨Z2055,(R Z6750 u68 68),Z2055,Z2055⟩,⟨(R u128 (R u108 Z3114 108) 128),(R Z7559 u52 52),(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4578,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,(R (R Z5432 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2404,(R (R Z6872 u52 52) u68 68),Z2404,Z2404⟩,⟨Z3425,Z7788,Z3425,Z3425⟩⟩,⟨⟨Z518,Z4856,Z518,Z518⟩,⟨Z1485,(R (R Z5609 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2629,Z7069,Z2629,Z2629⟩,Z3671⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5737,Z1788,Z1788⟩,⟨Z2862,Z7275,Z2862,Z2862⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4370 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),(R Z6782 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,(R Z7616 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z363 71),Z4650,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5491,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2443,Z6895,Z2443,Z2443⟩,Z3488⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4920 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1571,(R (R Z5625 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2660,(R (R Z7116 u52 52) u85 85),Z2660,Z2660⟩,Z3719⟩,⟨⟨Z765,(R Z5153 u84 84),Z765,Z765⟩,⟨Z1893,Z5820,Z1893,Z1893⟩,⟨Z2911,Z7367,Z2911,Z2911⟩,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5372 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2208,(R Z6812 u68 68),Z2208,Z2208⟩,⟨Z3326,(R (R Z7680 u52 52) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R Z4739 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5519 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u128 Z2490 128),Z6943,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3524⟩,⟨⟨Z628,(R (R Z4983 u32 32) u96 96),Z628,Z628⟩,⟨(R Z1604 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2719,(R Z7161 u52 52),Z2719,Z2719⟩,Z3775⟩,⟨⟨(R Z807 u96 96),(R Z5193 u90 90),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5852,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7427 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4173 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R Z5237 u32 32) u96 96),Z877,Z877⟩,⟨Z2036,(R Z6734 u68 68),Z2036,Z2036⟩,⟨(R u121 Z3055 121),(R Z7512 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4486 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5401 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2321 u61 61),(R (R Z6847 u28 28) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,(R Z7749 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z4830 u32 32) u96 96),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1393,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1393,Z1393⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z7017,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3645⟩,⟨⟨Z683,(R (R Z5080 u84 84) u90 90),Z683,Z683⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),(R Z5692 u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100)⟩,⟨Z2833,Z7241,Z2833,Z2833⟩,Z3827⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4292 u90 90),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z928,Z5296,Z928,Z928⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6757 u68 68),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3211,Z7581,Z3211,Z3211⟩⟩,⟨⟨Z334,(R Z4602 u107 107),Z334,Z334⟩,⟨Z1201,(R (R Z5436 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2409,(R Z6882 u68 68),Z2409,Z2409⟩,⟨Z3437,(R Z7825 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z540,Z4886,Z540,Z540⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R Z5613 u32 32) u96 96),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R Z2635 u52 52),(R Z7080 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3677⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5759 u107 107),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2874 u103 103),(R Z7285 u52 52),(R Z2874 u103 103),(R Z2874 u103 103)⟩,Z3863⟩⟩,⟨⟨⟨Z156,Z4380,Z156,Z156⟩,⟨Z971,(R (R (R Z5347 u32 32) u90 90) u96 96),Z971,Z971⟩,⟨(R u121 Z2128 121),(R Z6787 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7625 u52 52),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4662,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5507,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2452 u103 103) u107 107),Z6900,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,Z3498⟩,⟨⟨(R u108 Z579 108),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1578 u32 32),(R (R Z5629 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2664,Z7123,Z2664,Z2664⟩,Z3737⟩,⟨⟨Z780,(R Z5165 u84 84),Z780,Z780⟩,⟨Z1903,Z5833,Z1903,Z1903⟩,⟨(R u128 Z2921 128),(R Z7381 u52 52),(R u128 Z2921 128),(R u128 Z2921 128)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4443 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5381 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u108 Z2280 108),(R Z6817 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3337,(R Z7692 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4752 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5541,Z1372,Z1372⟩,⟨(R u128 Z2500 128),(R Z6961 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3564⟩,⟨⟨Z635,(R (R Z4987 u32 32) u96 96),Z635,Z635⟩,⟨(R u1 Z1674 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7170 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3782⟩,⟨⟨Z811,(R (R Z5199 u90 90) u107 107),Z811,Z811⟩,⟨Z1954,(R Z6714 u68 68),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7439,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4185 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R (R Z5241 u32 32) u96 96),Z887,Z887⟩,⟨Z2045,(R Z6739 u68 68),Z2045,Z2045⟩,⟨Z3071,(R Z7524 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R Z4518 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5409 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2339,(R (R Z6854 u52 52) u68 68),Z2339,Z2339⟩,⟨Z3390,(R Z7754 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4835 u32 32) u96 96),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5601 u32 32) u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7029 u52 52),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3653⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5089 u32 32) u84 84) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,(R Z5702 u100 100),Z1765,Z1765⟩,⟨Z2849,(R Z7251 u28 28),Z2849,Z2849⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4319 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5321 u90 90),Z940,Z940⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6764 u68 68),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7590 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4618 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u32 32),(R (R Z5440 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2417,Z6886,Z2417,Z2417⟩,⟨Z3445,(R Z7835 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4908 u32 32) u84 84) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2643,Z7088,Z2643,Z2643⟩,Z3692⟩,⟨⟨(R u71 Z740 71),(R (R Z5137 u84 84) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z5799 u107 107),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2878,Z7300,Z2878,Z2878⟩,Z3875⟩⟩,⟨⟨⟨Z160,(R (R (R Z4423 u32 32) u96 96) u100 100),Z160,Z160⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5351 u32 32) u90 90) u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6792 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R (R Z7643 u28 28) u85 85),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4671,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6915 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R u108 Z591 108),(R Z4951 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1592,(R (R Z5633 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2697,(R Z7134 u28 28),Z2697,Z2697⟩,Z3754⟩,⟨⟨Z785,(R Z5176 u84 84),Z785,Z785⟩,⟨(R Z1920 u103 103),Z5843,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2927 u118 118),(R Z7401 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R (R Z3997 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z4451 u32 32) u96 96),Z269,Z269⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5386 u90 90) u107 107),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R (R (R Z6827 u52 52) u68 68) u85 85),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3352,Z7715,Z3352,Z3352⟩⟩,⟨⟨Z440,(R (R Z4771 u32 32) u96 96),Z440,Z440⟩,⟨Z1376,Z5563,Z1376,Z1376⟩,⟨(R u57 Z2518 57),(R Z6969 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3591⟩,⟨⟨Z647,(R Z4992 u100 100),Z647,Z647⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5649 u32 32) u96 96),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2757,Z7185,Z2757,Z2757⟩,Z3789⟩,⟨⟨(R u1 Z825 1),(R Z5204 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),(R Z6718 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7448 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4204 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5245 u32 32) u96 96),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2050,(R Z6745 u68 68),Z2050,Z2050⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7547,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4542,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5414 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6867 u52 52) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3417,(R Z7762 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z503,(R Z4841 u100 100),Z503,Z503⟩,⟨(R u30 Z1449 30),(R (R Z5605 u32 32) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u98 Z2602 98),Z7046,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3663⟩,⟨⟨(R u7 Z710 7),(R Z5112 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R Z5719 u107 107),Z1771,Z1771⟩,⟨Z2853,(R Z7256 u28 28),Z2853,Z2853⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,(R Z5339 u90 90),Z954,Z954⟩,⟨(R u57 Z2095 57),(R Z6776 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3245 128),(R (R Z7595 u28 28) u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4635,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5461,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2426,Z6890,Z2426,Z2426⟩,⟨Z3470,(R Z7852 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z551,(R Z4914 u84 84),Z551,Z551⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R (R Z5621 u32 32) u96 96) u107 107),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2647,Z7100,Z2647,Z2647⟩,Z3710⟩,⟨⟨(R u71 Z748 71),(R Z5145 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,(R Z5810 u107 107),Z1879,Z1879⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7340 u85 85),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨Z164,(R (R Z4429 u32 32) u96 96),Z164,Z164⟩,⟨Z1046,(R (R Z5360 u90 90) u100 100),Z1046,Z1046⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z6807 u68 68),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨Z3318,(R Z7667 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z401 1),Z4702,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R (R Z5515 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u128 (R u108 Z2486 108) 128),Z6935,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3517⟩,⟨⟨Z620,(R (R (R Z4979 u32 32) u96 96) u100 100),Z620,Z620⟩,⟨(R Z1600 u96 96),(R (R Z5637 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7155,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3759⟩,⟨⟨Z799,(R Z5186 u84 84),Z799,Z799⟩,⟨Z1924,Z5848,Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z7413 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨Z288,(R (R Z4459 u32 32) u96 96),Z288,Z288⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5390 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R (R Z6837 u52 52) u68 68),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨Z3359,(R Z7725 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z456,(R Z4793 u90 90),Z456,Z456⟩,⟨Z1384,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z6985,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩,⟨⟨Z654,(R Z5059 u84 84),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z5661 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7200 u52 52),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R Z5223 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),(R Z6725 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z7472 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4154 u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5230,Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z6731 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z7491 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4474 u100 100),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u7 Z1139 7),(R Z5397 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6843 u28 28) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,(R (R Z7739 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z467,(R (R (R Z4826 u32 32) u96 96) u100 100),Z467,Z467⟩,⟨Z1390,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1390,Z1390⟩,⟨(R u121 Z2550 121),(R Z6996 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3627⟩,⟨⟨(R u30 Z666 30),(R Z5072 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 Z1744 98),(R Z5680 u100 100),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2828,Z7222,Z2828,Z2828⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z5285,Z921,Z921⟩,⟨Z2070,(R Z6751 u68 68),Z2070,Z2070⟩,⟨(R u128 Z3115 128),(R (R Z7568 u28 28) u85 85),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1194,(R (R Z5433 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2406,(R Z6875 u68 68),Z2406,Z2406⟩,⟨Z3427,Z7820,Z3427,Z3427⟩⟩,⟨⟨Z519,Z4865,Z519,Z519⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z5610 u32 32) u96 96),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2632,Z7071,Z2632,Z2632⟩,Z3672⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,Z5744,Z1790,Z1790⟩,⟨Z2864,(R Z7276 u52 52),Z2864,Z2864⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4371 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3256,Z7618,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z364 71),Z4654,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z5493,Z1235,Z1235⟩,⟨(R (R Z2448 u103 103) u107 107),Z6896,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3489⟩,⟨⟨Z573,(R Z4921 u90 90),Z573,Z573⟩,⟨Z1572,(R (R Z5626 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2661,(R Z7118 u28 28),Z2661,Z2661⟩,Z3722⟩,⟨⟨Z771,(R (R Z5160 u84 84) u107 107),Z771,Z771⟩,⟨Z1894,Z5822,Z1894,Z1894⟩,⟨(R u128 Z2912 128),Z7377,(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4437 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z5373 u90 90) u107 107),Z1079,Z1079⟩,⟨Z2209,(R Z6813 u68 68),Z2209,Z2209⟩,⟨Z3327,(R (R Z7685 u52 52) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z422 65),Z4743,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5520 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z6944 u52 52),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3525⟩,⟨⟨Z629,(R (R Z4984 u32 32) u96 96),Z629,Z629⟩,⟨Z1605,(R (R Z5642 u32 32) u96 96),Z1605,Z1605⟩,⟨Z2731,Z7164,Z2731,Z2731⟩,Z3776⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5864,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R (R Z7432 u52 52) u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4049 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4176 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R (R (R Z5238 u32 32) u96 96) u107 107),Z879,Z879⟩,⟨Z2041,(R Z6735 u68 68),Z2041,Z2041⟩,⟨(R u121 Z3057 121),Z7515,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4500 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R Z5402 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2332,(R Z6849 u68 68),Z2332,Z2332⟩,⟨Z3385,(R Z7751 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z488 u66 66),(R (R Z4831 u32 32) u96 96),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1430,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1430,Z1430⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7019,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3647⟩,⟨⟨Z689,(R (R Z5081 u84 84) u90 90),Z689,Z689⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u100 100),(R Z5698 u100 100),(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R u98 (R Z1761 u66 66) 98) u100 100)⟩,⟨Z2836,Z7243,Z2836,Z2836⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4311 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z5302,Z932,Z932⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6759 u68 68),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3231,Z7583,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),(R Z4607 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u32 32),(R (R Z5437 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2411,(R (R Z6883 u52 52) u68 68),Z2411,Z2411⟩,⟨Z3439,(R Z7830 u52 52),Z3439,Z3439⟩⟩,⟨⟨(R Z541 u107 107),Z4893,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5614 u32 32) u96 96),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R Z2638 u52 52),Z7082,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3689⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5790 u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R Z2875 u103 103),(R Z7290 u52 52),(R Z2875 u103 103),(R Z2875 u103 103)⟩,Z3864⟩⟩,⟨⟨⟨Z157,Z4412,Z157,Z157⟩,⟨Z973,(R (R (R Z5348 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨(R Z2131 u107 107),(R Z6788 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7630 u52 52),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R Z386 u68 68),Z4663,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1276 121),Z5508,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2453 u103 103) u107 107),(R Z6907 u28 28),(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3500⟩,⟨⟨(R u108 Z582 108),(R (R Z4940 u90 90) u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1579,(R (R Z5630 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2665,(R Z7126 u52 52),Z2665,Z2665⟩,Z3738⟩,⟨⟨(R Z782 u32 32),(R Z5172 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1905,Z5836,Z1905,Z1905⟩,⟨(R u128 Z2922 128),Z7398,(R u128 Z2922 128),(R u128 Z2922 128)⟩,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4445 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1087 30),(R (R Z5382 u90 90) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u108 Z2281 108),(R (R (R Z6819 u28 28) u68 68) u85 85),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3339,(R (R Z7695 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5552 u107 107),Z1373,Z1373⟩,⟨Z2507,Z6964,Z2507,Z2507⟩,Z3566⟩,⟨⟨Z641,(R (R Z4988 u32 32) u96 96),Z641,Z641⟩,⟨(R u1 Z1675 1),(R (R Z5646 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7172 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3784⟩,⟨⟨(R u1 Z814 1),(R Z5200 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1957 98),(R Z6715 u68 68),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7442 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4201 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5242 u32 32) u96 96),Z897,Z897⟩,⟨Z2047,(R Z6741 u68 68),Z2047,Z2047⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7526 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4523,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5411 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6863 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3412,(R (R Z7757 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨Z496,(R (R Z4836 u32 32) u96 96),Z496,Z496⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5602 u32 32) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u98 Z2589 98),Z7030,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3656⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5102 u32 32) u84 84) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1767,(R Z5704 u100 100),Z1767,Z1767⟩,⟨Z2850,(R Z7252 u28 28),Z2850,Z2850⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4322 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R Z5326 u90 90),Z941,Z941⟩,⟨Z2083,(R (R Z6769 u28 28) u68 68),Z2083,Z2083⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7591 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4619 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R (R Z5441 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2418,Z6887,Z2418,Z2418⟩,⟨Z3446,(R Z7840 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z546,(R Z4910 u84 84),Z546,Z546⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2644,Z7090,Z2644,Z2644⟩,Z3696⟩,⟨⟨(R u71 Z742 71),(R Z5140 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R Z5800 u107 107),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨Z2888,(R Z7322 u28 28),Z2888,Z2888⟩,Z3880⟩⟩,⟨⟨⟨Z161,(R (R (R Z4424 u32 32) u96 96) u100 100),Z161,Z161⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5352 u90 90) u100 100),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R Z6796 u28 28) u68 68),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R (R Z7645 u28 28) u85 85),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4674,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5512 u32 32) u96 96) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6925,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3506⟩,⟨⟨(R Z593 u68 68),(R (R Z4953 u32 32) u96 96),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1594,(R (R Z5634 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2703,(R (R Z7135 u28 28) u52 52),Z2703,Z2703⟩,Z3756⟩,⟨⟨Z788,(R Z5182 u84 84),Z788,Z788⟩,⟨(R Z1921 u103 103),Z5844,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u57 Z2939 57),Z7404,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3998 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z4453 u32 32) u96 96),Z270,Z270⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R Z5387 u90 90) u107 107),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R (R Z6829 u28 28) u68 68),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3353,(R Z7716 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z443,Z4778,Z443,Z443⟩,⟨Z1378,Z5584,Z1378,Z1378⟩,⟨(R u57 Z2524 57),(R (R Z6972 u28 28) u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3598⟩,⟨⟨Z651,(R Z5012 u107 107),Z651,Z651⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5650 u32 32) u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7192 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3801⟩,⟨⟨(R u1 Z827 1),(R Z5207 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1984 7),(R Z6720 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z7450 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4226,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R Z5246 u32 32) u96 96),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z2052,(R (R Z6746 u52 52) u68 68),Z2052,Z2052⟩,⟨(R u128 (R u108 Z3103 108) 128),Z7549,(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5416 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2347 u125 125),(R Z6868 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3418,(R (R Z7766 u28 28) u52 52),Z3418,Z3418⟩⟩,⟨⟨Z506,(R Z4842 u100 100),Z506,Z506⟩,⟨(R u30 Z1455 30),(R (R Z5606 u32 32) u96 96),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7048,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3665⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,Z5725,Z1773,Z1773⟩,⟨Z2855,Z7260,Z2855,Z2855⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4350,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),Z958,Z958⟩,⟨(R u57 Z2097 57),(R Z6779 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z3246 128),(R Z7596 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4642,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1231 u84 84),(R Z5474 u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2427,(R Z6891 u28 28),Z2427,Z2427⟩,Z3471⟩,⟨⟨Z557,(R Z4915 u84 84),Z557,Z557⟩,⟨Z1553,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1553,Z1553⟩,⟨Z2648,Z7102,Z2648,Z2648⟩,Z3712⟩,⟨⟨(R u71 Z749 71),(R Z5147 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1883,(R Z5815 u107 107),Z1883,Z1883⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7346,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨Z166,(R (R Z4432 u32 32) u96 96),Z166,Z166⟩,⟨Z1049,(R Z5365 u90 90),Z1049,Z1049⟩,⟨Z2202,(R (R Z6808 u28 28) u68 68),Z2202,Z2202⟩,⟨Z3319,(R Z7668 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),Z4722,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1355,(R (R Z5516 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u108 Z2487 108),Z6939,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3519⟩,⟨⟨Z621,(R (R Z4980 u32 32) u96 96),Z621,Z621⟩,⟨(R Z1601 u96 96),(R (R Z5638 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7156 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3760⟩,⟨⟨Z802,(R Z5187 u84 84),Z802,Z802⟩,⟨Z1928,Z5849,Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z7416,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4022⟩⟩,⟨⟨⟨Z289,(R (R Z4463 u32 32) u96 96),Z289,Z289⟩,⟨Z1129,(R Z5393 u90 90),Z1129,Z1129⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6838 u68 68),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3372,(R Z7730 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z458,(R Z4796 u90 90),Z458,Z458⟩,⟨Z1385,(R (R (R (R Z5589 u32 32) u96 96) u100 100) u107 107),Z1385,Z1385⟩,⟨(R u121 Z2542 121),Z6987,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1701 65),(R Z5662 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z7205 u28 28),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩,Z3818⟩,⟨⟨(R u65 Z847 65),Z5224,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),(R Z6726 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z7474,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33056 ok33056)
