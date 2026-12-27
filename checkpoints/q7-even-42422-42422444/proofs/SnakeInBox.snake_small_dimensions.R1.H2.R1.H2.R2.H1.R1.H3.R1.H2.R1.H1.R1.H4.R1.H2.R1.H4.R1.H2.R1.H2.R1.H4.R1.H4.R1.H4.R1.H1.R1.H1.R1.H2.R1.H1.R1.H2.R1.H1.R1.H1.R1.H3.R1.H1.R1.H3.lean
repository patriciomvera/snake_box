import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28480 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12886007872) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 125358016593996) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 8486511196778003169364) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 882787995034877974) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269899) (lf 1026926274868150283) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 8265096202707324796972) (lf 1466531) (lf 1466531)) (node (lf 6241820741) (lf 7231790284410349322248) (lf 6241820741) (lf 6241820741)) (node (lf 141303956300009) (lf 7674701308757696561188) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013756563) (lf 9150359765465805717532) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 8486529194683838267446) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 114361557975110) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1026906484061798428) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 9150548936441364922432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1062977070777794724) (lf 8781695091172493295628) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424613))) (node (node (node (lf 1335431) (lf 1106026) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 14362214486) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1008923971792142422) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 7231889373497756303386) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 116555749425163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 855758700152094728) (lf 122609976631447) (lf 122609976631447)) (node (lf 1941725) (lf 7231979452087373643814) (lf 1941725) (lf 1941725))) (node (node (lf 118209782210711) (lf 963856087936090140) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187618913386528) (lf 1008916274136809530) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025162911) (lf 7010438364923710062604) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326257) (lf 8560226103384309628990) (lf 3326257) (lf 3326257))) (node (node (lf 1335331) (lf 11543593004) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 9150539933640156676168) (lf 4899528713) (lf 4899528713)) (node (lf 135805726941351) (lf 828753600833699860) (lf 135805726941351) (lf 135805726941351)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 963864887317676076) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 16643981424) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 123152819372128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 101166210138144) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 125351439925259) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712777) (lf 7231916385199915925512) (lf 712777) (lf 712777)) (node (lf 3449251) (lf 101166478835754) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 116555749425210) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668572) (lf 7453232280287582666764) (lf 140752589668572) (lf 140752589668572)) (lf 3506497)) (node (node (lf 1315075282931302404) (lf 13422362682) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 127557309112516) (lf 1117002666804592712) (lf 127557309112516) (lf 127557309112516)) (node (lf 66527500738633) (lf 8560226080294565445652) (lf 66527500738633) (lf 66527500738633)) (lf 3539321))) (node (node (node (lf 1122439) (lf 1008906378532012043) (lf 1122439) (lf 1122439)) (node (lf 62126769446929) (lf 8265006130714777223212) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229187940496) (lf 101166881873968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 999903577189629984) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 125354795368476) (lf 9731940489) (lf 9731940489)) (node (lf 11584834534455804051482) (lf 7896161326730020814902) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122060556353738) (lf 882780298453483528) (lf 122060556353738) (lf 122060556353738)) (node (lf 3260687) (lf 8781505959779352690736) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663781805736280076) (lf 8265096193911231774748) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 900825485704495168) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 882806691430170636) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391821)) (node (node (lf 100617059360931) (lf 126456722931776) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475786) (lf 6494019608349008805910) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 105562176487435)))) (node (node (node (node (lf 286731) (lf 13422911560) (lf 286731) (lf 286731)) (node (lf 33538124898341) (lf 136353133035596) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117504253868195217548) (lf 8486529211176512684116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 8560199059796312801302) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 963880280480464968) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416606373) (lf 9150539918246993887276) (lf 12416606373) (lf 12416606373)) (node (lf 121510330671253) (lf 6493929528659879837704) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477928) (lf 828755801064947750) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537312403) (lf 7527091322972686172188) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550638) (lf 1035927977370370102) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832803997) (lf 7231790286609372577804) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 936859785516154954) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 85769424027676) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821732469624815622) (lf 1026926275271098432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 7010438369321756573716) (lf 57731273252903) (lf 57731273252903)) (lf 3408231))) (node (node (node (lf 1597579) (lf 1138800) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 15033253984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 9150611998930776129622) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 8191120065332397817882) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385035) (lf 1008923973335646294) (lf 385035) (lf 385035)) (node (lf 105015777091735) (lf 1116987273641803820) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 1044909887320227848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640652382) (lf 8560145025396877279270) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 963870386419851398) (lf 85769020981276) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115624272048) (lf 1117002666804314170) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 999906875724578884) (lf 3522871) (lf 3522871))) (node (node (lf 3422904355) (lf 105565330604086) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 963880278534307912) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108013067185963174) (lf 7453250299084138692628) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 1035922481624170540) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 7896026213243641315372) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 9150621013826612281444) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 855780690384781344) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 9329049706) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 8412616117599299239990) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 882806691161735176) (lf 794709) (lf 794709)) (node (lf 3178761) (lf 7453340383171314171946) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 8265042150715703230492) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042021443) (lf 1117010363385823290) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 828755799320117260) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 15369281699) (lf 15033172026) (lf 15369281699) (lf 15369281699)) (node (lf 127557309112456) (lf 954875278302806092) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835916005) (lf 828747003898052630) (lf 136904835916005) (lf 136904835916005)) (lf 3391869))) (node (node (node (lf 79174032212100) (lf 1116992772475125814) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124835161333678096) (lf 7822320301741961707564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1745107) (lf 5460866824533992112136) (lf 1745107) (lf 1745107)) (node (lf 7986798679) (lf 127550328717344) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 136349911810076) (lf 14026940553) (lf 14026940553)) (node (lf 4362575931) (lf 954863183674900534) (lf 4362575931) (lf 4362575931)) (node (lf 122059885199514) (lf 8560172030501967134728) (lf 122059885199514) (lf 122059885199514)) (node (lf 3277079) (lf 8781587024572645507120) (lf 3277079) (lf 3277079))) (node (node (lf 86321998758028) (lf 954848890426392604) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304034852) (lf 7231979437793722482700) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211601)) (node (node (lf 1035923583015338118) (lf 112163608428616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 1035940071595622476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164155175485482) (lf 8781442895090918227990) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 864776894657298443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 126458065109076) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 1035944469642133588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 855768595756744730) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136398098442) (lf 963882476215304203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12349489316) (lf 9150548925446248644652) (lf 12349489316) (lf 12349489316)) (node (lf 990909030104334484) (lf 675614715594063880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200363192) (lf 855785095410728998) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 117108525670533) (lf 8412535038512355262492) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015575691422) (lf 963875879145439290) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690001951) (lf 8191020978444014092300) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309867) (lf 1071984267011932264) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 105564659515436) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 8265060189303468556360) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 7010456383720266088468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 15301689444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 117655261233238) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992432) (lf 936849887898239002) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187975) (lf 117656804786262) (lf 1187975) (lf 1187975)) (node (lf 135802102669463) (lf 963870381587251254) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 7231862342004387381256) (lf 6510272597) (lf 6510272597)) (node (lf 17249018049) (lf 8560199068592405823526) (lf 17249018049) (lf 17249018049))) (node (node (lf 188437) (lf 7527136358968959959068) (lf 188437) (lf 188437)) (node (lf 140750441873584) (lf 1035940071326974010) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510338129) (lf 765688905285763084) (lf 6510338129) (lf 6510338129)) (node (lf 3473723) (lf 1071967769371164742) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 117659958689846) (lf 15235063971) (lf 15235063971)) (node (lf 7047094345) (lf 9150593976835685220424) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 936849887495585812) (lf 62129454243941) (lf 62129454243941)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 94565516541963) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 963864884029112364) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 1117019159479009382) (lf 114912724066449) (lf 114912724066449)) (node (lf 135255098540210) (lf 104465953177632) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 7822338321638029361206) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967241) (lf 1044936277747367944) (lf 8120967241) (lf 8120967241)) (node (lf 3195149) (lf 936849889374634032) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 9150485866255372320796) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 125351842578490) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 8191120057635816423436) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 15369281669) (lf 917562) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 8412679180088710447180) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 82468069965846) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506557))) (node (node (node (lf 109960827576454) (lf 7114014731) (lf 109960827576454) (lf 109960827576454)) (node (lf 105564995961004) (lf 900814490588217388) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430134467) (lf 7231754255613330292744) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 828753601907441700) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 7379472334386467536924) (lf 1812127763) (lf 1812127763)) (node (lf 4362575901) (lf 8412679167994082541622) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 8191291192222633558024) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 936853188446388286) (lf 3375389) (lf 3375389))) (node (node (lf 120956816359564) (lf 963856089278496796) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 8265096213702441074752) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132933) (lf 8560145011103226118156) (lf 130307766132933) (lf 130307766132933)) (lf 3375445)) (node (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1117004865827897420) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742797) (lf 1044936278686892054) (lf 7315742797) (lf 7315742797)) (lf 11543830572)))) (node (node (node (node (lf 1335429) (lf 15301959780) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 123159664394326) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1117009263874359380) (lf 6376005711) (lf 6376005711)) (node (lf 16040902862) (lf 7010510430214329516058) (lf 16040902862) (lf 16040902862))) (node (node (lf 112710479093893) (lf 112157702848523) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349374612) (lf 9150593961442522431532) (lf 12349374612) (lf 12349374612)) (node (lf 6376054807) (lf 8781325793804024987656) (lf 6376054807) (lf 6376054807)) (node (lf 761917) (lf 936849888703545382) (lf 761917) (lf 761917))) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 35738221944865) (lf 105560632983610) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101321431) (lf 6051207673089068548108) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 999903577189695550) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 117659287601196) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416071) (lf 8265096218100487585864) (lf 5436416071) (lf 5436416071)) (node (lf 135805726957799) (lf 1044916484389994516) (lf 135805726957799) (lf 135805726957799)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 94567328596012) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 15435956326) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 1026943867859796064) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 8781505947684724785178) (lf 958563) (lf 958563))) (node (node (lf 1302667) (lf 123154631311456) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 7822284278442500816950) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272585) (lf 7231871349203642138632) (lf 6510272585) (lf 6510272585)) (node (lf 3195139) (lf 828759099868315690) (lf 3195139) (lf 3195139))) (node (node (lf 2214764553) (lf 8412580074508629049372) (lf 2214764553) (lf 2214764553)) (node (lf 5033746499) (lf 963886874261880890) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 7010501415318493364236) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 1071984262045827142) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 12214681654) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 1035937872572366920) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454243913) (lf 7674701299961603538964) (lf 62129454243913) (lf 62129454243913)) (lf 3408249))) (node (node (node (lf 73735) (lf 864791188308672523) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 1116987273641410604) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 666609718516678668) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 127555697704992) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 112160655638556) (lf 5435957257) (lf 5435957257)) (node (lf 34638576115755) (lf 8486421108292781178934) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967005387) (lf 7674701293364533772296) (lf 14967005387) (lf 14967005387)) (node (lf 3326221) (lf 855780690921766960) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 918820093004709916) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 7822320312737077985344) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 7453277316283856453644) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 10847144907794593103878) (lf 116561118134336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 7010501420816051503126) (lf 136355080093896) (lf 136355080093896)) (lf 3408255))) (node (node (node (lf 221195) (lf 918839882200645643) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 918828889097732140) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7010555471708161441828) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 8412490002516081475612) (lf 14161191059) (lf 14161191059)) (node (lf 4362592315) (lf 8486511180285328752694) (lf 4362592315) (lf 4362592315)) (node (lf 1843421) (lf 5682263784414951669772) (lf 1843421) (lf 1843421)) (node (lf 3522845) (lf 107764488126532) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 1008892085552283676) (lf 4228128799) (lf 4228128799)) (node (lf 7822338331541218279556) (lf 9150539929242110165056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070778040516) (lf 1071933684510670860) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3318163)) (node (node (lf 783720904639398026) (lf 136352864600136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 963886875604074580) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 7674701301061115166742) (lf 7584194605) (lf 7584194605)) (lf 475143))))) (node (node (node (node (node (lf 286725) (lf 12885426187) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 126457528238156) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1008922871877861460) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 936831191234428950) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 105560230330379) (lf 1400971) (lf 1400971)) (node (lf 1466515) (lf 8412670155297269645356) (lf 1466515) (lf 1466515)) (node (lf 5704818709) (lf 666607516339306504) (lf 5704818709) (lf 5704818709)) (node (lf 141303956299961) (lf 8560145024297365651492) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161240211) (lf 819740897981153308) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372719) (lf 1026920777712959542) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 6493920523659648335884) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 122058139484230) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 1026906484464451612) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 8486511185782886891584) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 5682272796012252938260) (lf 1892455) (lf 1892455)) (lf 3457381))) (node (node (node (lf 1597575) (lf 868363) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 136353804124246) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 9150593984532266614870) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 765696603746287642) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046280383705464964) (lf 116557561593940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 1035922479409578028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068439) (lf 882780298318970888) (lf 135804653068439) (lf 135804653068439)) (node (lf 17181802716) (lf 855775193363628070) (lf 17181802716) (lf 17181802716))) (node (node (lf 819742003734659206) (lf 1008892084880883740) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 1026930672914726970) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038159) (lf 7231799293808627335180) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 8781650082664010203198) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 11543642156) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 8265105225299742343240) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365787996386) (lf 7010510426915794632724) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 963864887586111532) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 819749694074175532) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 1117015860944126048) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13651122103079349665842) (lf 1044926379994693664) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695879) (lf 125351842578443) (lf 1695879) (lf 1695879)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 991319) (lf 792708305905909768) (lf 991319) (lf 991319)) (node (lf 3482023) (lf 936849888971980842) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 7527172387765978988572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1117009263874179130) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942032) (lf 8191102043237306908684) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881)) (node (node (lf 10773348923200854310916) (lf 13690830906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362699776136) (lf 1117002666804641864) (lf 114362699776136) (lf 114362699776136)) (node (lf 66528037642313) (lf 8781695095570539806740) (lf 66528037642313) (lf 66528037642313)) (lf 3187075))) (node (node (node (lf 1237127) (lf 1008906381418037302) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 855780694075883568) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 1044939574134423584) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 126454307012636) (lf 11879456909) (lf 11879456909)) (node (lf 11584834534455803985946) (lf 8265096208204882935862) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122060556353690) (lf 7453367386077380771848) (lf 122060556353690) (lf 122060556353690)) (node (lf 3293455) (lf 882802288686039088) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736230924) (lf 8412670146501176623132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 9150485886046581620800) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280612) (lf 909828289194442764) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457357)) (node (node (lf 127005875298467) (lf 12885770304) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 1026932872340865100) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535475754) (lf 828759098526138390) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 13690830855) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 117661971955796) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1026937270387376212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929895) (lf 8560226081394077073430) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 80999653353768227677749252) (lf 963880280748900424) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416606357) (lf 8265105209906579554348) (lf 12416606357) (lf 12416606357)) (node (lf 120960574963908) (lf 828744803935240200) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153058410315186360) (lf 828759099599880230) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550622) (lf 9150620988537844842550) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832738461) (lf 666609715362562060) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 1044946176573243466) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 1116978477548830748) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 1035933474525855808) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 56631493189671) (lf 675621312663830548) (lf 56631493189671) (lf 56631493189671)) (lf 3424615))) (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 15033303136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 1035945569153761366) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 8781415875692177211418) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 1026938369496236043) (lf 647215) (lf 647215)) (node (lf 135802505339063) (lf 1116987273641852972) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254360342678) (lf 6272631650169745866760) (lf 135254360342678) (lf 135254360342678)) (node (lf 210014640652350) (lf 8781505954281794551846) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7896026205551422750854) (lf 85769423634460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231119024) (lf 954875276826345530) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338141) (lf 828747003226963980) (lf 6510338141) (lf 6510338141)) (node (lf 3359035) (lf 1044942872669372484) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 963880278936961096) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365787996326) (lf 7010555462912068419604) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 94565113888779) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 8264961094718503436332) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 125351842627684) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 936845484885409824) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 136348770959466) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16711622839) (lf 900819988146356278) (lf 16711622839) (lf 16711622839)) (node (lf 8120868937) (lf 101164197134344) (lf 8120868937) (lf 8120868937)) (node (lf 3211529) (lf 8191210146121038413866) (lf 3211529) (lf 3211529))) (node (node (lf 10671595675) (lf 8412616103305648078876) (lf 10671595675) (lf 10671595675)) (node (lf 46734412161093) (lf 1026943867054456890) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 7010528436916257636364) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 11611185285) (lf 15301640250) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 954875278705459276) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 792716001010778134) (lf 128108608659657) (lf 128108608659657)) (lf 3416479))) (node (node (node (lf 900799099506311300) (lf 105557411708939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 7896107278036934131756) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 6051162634893771505672) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1044949469739221024) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 6715389547731715719196) (lf 14027202705) (lf 14027202705)) (node (lf 4094124077) (lf 954863184077553718) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 936823494653034504) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 8781695110963702595632) (lf 3195163) (lf 3195163))) (node (node (lf 120956816408724) (lf 9150539909450900865052) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111478853765) (lf 8412634137495366893632) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425541) (lf 855760899712466956) (lf 128108474425541) (lf 128108474425541)) (lf 3244369)) (node (node (lf 1035927981061849222) (lf 116561655005256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 1035940071998275660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 855785094336987158) (lf 1941613) (lf 1941613)) (lf 85769020735499)))) (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 14227947604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 1035944470044786772) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1044919782924877850) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136196747268) (lf 1008918473160097803) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12349489300) (lf 8412724198492798189612) (lf 12349489300) (lf 12349489300)) (node (lf 120960574849172) (lf 7674521149379438624776) (lf 120960574849172) (lf 120960574849172)) (node (lf 958557) (lf 882806693175001126) (lf 958557) (lf 958557))) (node (node (lf 14295474325) (lf 8486322014807327686684) (lf 14295474325) (lf 14295474325)) (node (lf 1581121) (lf 1008911876090232890) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 8559955859918876213260) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 882809985267433534) (lf 3375405) (lf 3375405))) (node (node (lf 4362346527) (lf 109962706092076) (lf 4362346527) (lf 4362346527)) (node (lf 4899528773) (lf 918844282260521032) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 765693303332274196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 15301738596) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1117010363385987158) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510795824) (lf 1044936278955327514) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302673) (lf 117655261069323) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 1008906378532044854) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839167561) (lf 738665110377365512) (lf 5839167561) (lf 5839167561)) (node (lf 17248821441) (lf 8781559997477323096102) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214780937) (lf 7822284264148849655836) (lf 2214780937) (lf 2214780937)) (node (lf 1597507) (lf 112157300195386) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 855760899175350284) (lf 6510338081) (lf 6510338081)) (node (lf 3522875) (lf 999913472794427462) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (node (lf 5436416009) (lf 8486529204579442917448) (lf 5436416009) (lf 5436416009)) (node (lf 66527500755045) (lf 7231979442191768993812) (lf 66527500755045) (lf 66527500755045)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 94567329038380) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 1008900880973905964) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 1117019159479058534) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 12348604448) (lf 991349) (lf 991349))) (node (node (lf 3288473613) (lf 10469457948) (lf 3288473613) (lf 3288473613)) (node (lf 34638710399027) (lf 7896125297933001785398) (lf 34638710399027) (lf 34638710399027)) (node (lf 794697) (lf 1071957875511640072) (lf 794697) (lf 794697)) (node (lf 3244301) (lf 1044936280431722544) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 7822338307344378200092) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 126450951569466) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 8560054939110678544396) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 1026915284114751620) (lf 16643981370) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 963882477557563468) (lf 13758980291) (lf 13758980291)) (node (lf 136355080093924) (lf 1044917583901622294) (lf 136355080093924) (lf 136355080093924)) (lf 3539325))) (node (node (node (lf 109960827576452) (lf 9329000506) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318457409680) (lf 900814490990870572) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 630578719320277000) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 7010528450110397169700) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 7822194192156302082076) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 963870382929657910) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 8560226073697495678984) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 999903583229689918) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 9150548916650155622428) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 8412670166292385923136) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132901) (lf 8781505939988143390732) (lf 130307766132901) (lf 130307766132901)) (lf 3391829)) (node (node (lf 58827831877675) (lf 126457259802696) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 8265105231896812109908) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 1071957876451164182) (lf 7315742765) (lf 7315742765)) (lf 11543863340)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 125358687682646) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1117009263874408532) (lf 7449747535) (lf 7449747535)) (node (lf 16040902830) (lf 8191102050933888303130) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552835717) (lf 1008922873824018516) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 8486529189186280128556) (lf 1499191) (lf 1499191)) (node (lf 5839052823) (lf 6272586614173472079880) (lf 5839052823) (lf 5839052823)) (node (lf 1711431637323710524) (lf 999900283486847014) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5838921751) (lf 864776894657544220) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 1116998268757737530) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321423) (lf 6272568601973985820684) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 1044939574134489150) (lf 3244337) (lf 3244337))) (node (node (lf 4362346513) (lf 123156845821996) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874311) (lf 8412670170690432434248) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 6272631656766815633428) (lf 131407277777063) (lf 131407277777063)) (lf 3539307))) (node (node (node (lf 2483134469) (lf 864785690750451723) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 9150612004428334268512) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 999883785980395546) (lf 958515) (lf 958515))) (node (node (lf 1433739) (lf 123152819290123) (lf 1433739) (lf 1433739)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967255) (lf 747672309632122888) (lf 8120967255) (lf 8120967255)) (node (lf 3227907) (lf 7010555475006696325162) (lf 3227907) (lf 3227907))) (node (node (lf 270357) (lf 8486367050803601473564) (lf 270357) (lf 270357)) (node (lf 6644359235) (lf 1008922871206674490) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 8560027917512914272268) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 8781695125257353756746) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 12214730806) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 1035937872975020104) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 8560145015501272629268) (lf 66527500755017) (lf 66527500755017)) (lf 3424633))) (node (node (node (lf 188423) (lf 954863185889493046) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 7379562415175108132908) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 765696606900404250) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991351) (lf 130854232637472) (lf 991351) (lf 991351))) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 918834386655871030) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005339) (lf 8191210127429340741640) (lf 14967005339) (lf 14967005339)) (node (lf 3162383) (lf 7453340386469849055280) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 918820093407363100) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 7896107289032050409536) (lf 125907571876035) (lf 125907571876035)) (node (lf 1035953273856082082) (lf 8560081960708442816524) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244363)) (node (node (lf 10847144912192639614982) (lf 117660629778496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132727140427) (lf 1008918473831350348) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080077512) (lf 8560027923010472411158) (lf 136355080077512) (lf 136355080077512)) (lf 3441023))) (node (node (node (lf 352267) (lf 963875882433953856) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 918828889500385324) (lf 3959873587) (lf 3959873587)) (node (lf 6241820755) (lf 666607513789169672) (lf 6241820755) (lf 6241820755)) (node (lf 1117028512710705334) (lf 8560081973902582349860) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403111059) (lf 8486276978811053899804) (lf 10403111059) (lf 10403111059)) (node (lf 4362592311) (lf 1008906379203444790) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 666609712812425228) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 909834889216999492) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 1008892085954936860) (lf 6375612447) (lf 6375612447)) (node (lf 8412634141899923931268) (lf 8265105220901695832128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070778040484) (lf 8781559983183671934988) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3514795)) (node (node (lf 95669055742090) (lf 116561923440716) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871693) (lf 963886876006727764) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 8191210135125922136086) (lf 7315693645) (lf 7315693645)) (lf 1105978))))) (node (node (node (node (node (lf 548869) (lf 12886040640) (lf 548869) (lf 548869)) (node (lf 33538393350187) (lf 13691076684) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886822541) (lf 1008922872280514644) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 999881586957139990) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 105562176880704) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 954857686116761644) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726246480931749908) (lf 8559955857719852957704) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775456441) (lf 8781505953182282924068) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 7084369465202851627036) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 1026920778115612726) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 828743704692031500) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 127555697705030) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 1035913683316555804) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1008911876761583680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 675621310113693716) (lf 61029942616135) (lf 61029942616135)) (lf 3506533))) (node (node (node (lf 1204363) (lf 1138794) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 125359358771296) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1026938369899003990) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946281) (lf 7453250302382673575962) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980775231620) (lf 1117009264881107028) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957911) (lf 1035922479812231212) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830145746) (lf 74771488571400) (lf 135254830145746) (lf 135254830145746)) (node (lf 7986864191) (lf 7674701309857208188966) (lf 7986864191) (lf 7986864191))) (node (node (lf 963857191810515078) (lf 1026906483658801180) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 141300197744825) (lf 109958276907066) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967038111) (lf 8781325796003048243212) (lf 14967038111) (lf 14967038111)) (node (lf 3408183) (lf 8781695118660283990078) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 136350985551916) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 8412679177889687191624) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 6494019607249497178132) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 7084369473998944649260) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1117015860944175200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 909820588183601184) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 126453166194790) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 7896107283534492270646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256201) (lf 8191147077034557440008) (lf 6510256201) (lf 6510256201)) (node (lf 3547567) (lf 1044936280029069354) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 7822320292945868685340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235375299) (lf 1008923970718318650) (lf 15235375299) (lf 15235375299)) (node (lf 140752589668560) (lf 8560036924712169029644) (lf 140752589668560) (lf 140752589668560)) (lf 3547567)) (node (node (lf 11611185315) (lf 14227767354) (lf 11611185315) (lf 11611185315)) (node (lf 1044949476249731208) (lf 8265096220299510841420) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 693636808134836246) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3219847))) (node (node (node (lf 1368199) (lf 100064887128118) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795126800) (lf 864785693971841068) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 104465953628222) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 1071961172301299744) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 10469851164) (lf 14026940557) (lf 14026940557)) (node (lf 11584825526706189451290) (lf 8412670160794827784246) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122060556288154) (lf 7674728314962298044424) (lf 122060556288154) (lf 122060556288154)) (node (lf 3326223) (lf 1071953475719970864) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 7822338327135587500096) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678058756990325784612) (lf 936849886958714892) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490125)) (node (node (lf 127005875364007) (lf 12885819456) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1026932872743518284) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535279146) (lf 7010555464011580047382) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 13691314252) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 123159530176596) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 1026937270790029396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211051) (lf 747682203089240090) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12013838485) (lf 8412679162496524402732) (lf 12013838485) (lf 12013838485)) (node (lf 120960574963860) (lf 7010438362724686807048) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200477880) (lf 7010555472807673069606) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295408787) (lf 7896026204447548293148) (lf 14295408787) (lf 14295408787)) (node (lf 105565935485086) (lf 900825483422728250) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 1044949475108126800) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 7822338331533634011208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 6125012668180596998164) (lf 61029808136231) (lf 61029808136231)) (lf 3228009))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 136354475212896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 1035945569556414550) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 828759098794573850) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723245044590002182) (lf 117654858416139) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 900819985864540214) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830145686) (lf 6493992579054663139336) (lf 135254830145686) (lf 135254830145686)) (node (lf 210014640521278) (lf 909818389160575014) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214780949) (lf 1116978477548388380) (lf 2214780949) (lf 2214780949)) (node (lf 140750441922744) (lf 1008918473160097850) (lf 140750441922744) (lf 140750441922744)) (node (lf 53332690051153) (lf 7010456379322219577356) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391803) (lf 8560226106682844512324) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 112162400469046) (lf 11476967587) (lf 11476967587)) (node (lf 4899512329) (lf 9150548940839411433544) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720846502) (lf 8560081965106489327636) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 94567328989228) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 864785690750566444) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 1117018059967430756) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 1044931877552914464) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 136348770959472) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 900819988549009462) (lf 136902151184567) (lf 136902151184567)) (node (lf 696393) (lf 936849886690279432) (lf 696393) (lf 696393)) (node (lf 3227913) (lf 8781505956480817807402) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 900805694495195164) (lf 10537361555) (lf 10537361555)) (node (lf 55530505183301) (lf 123152416636986) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 765688907164893196) (lf 7181475939) (lf 7181475939)) (lf 3211591)) (node (node (lf 15369347237) (lf 15435874362) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 9150539935839179931724) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835915977) (lf 101165136347158) (lf 136904835915977) (lf 136904835915977)) (lf 3441021))) (node (node (node (lf 900799099506311300) (lf 112155286781963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 6272523563778688778248) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 1071971067906097184) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 774704901707366428) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 9150539923744552026166) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 999873890375745544) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 882809992917844030) (lf 3277083) (lf 3277083))) (node (node (lf 120956816408716) (lf 8265105201110486532124) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907571875973) (lf 918839884214009920) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425509) (lf 7453340366678639755276) (lf 128108474425509) (lf 128108474425509)) (lf 3293521)) (node (node (lf 1035927981531652230) (lf 117661166649416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114897932) (lf 112157703094348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194667) (lf 101165136658454) (lf 7584194667) (lf 7584194667)) (lf 85771235967004)))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 1138821) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 14227996756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 6272640667264605274138) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293082253) (lf 112157300195339) (lf 95118293082253) (lf 95118293082253)) (node (lf 101167016476820) (lf 1008900881645305900) (lf 101167016476820) (lf 101167016476820)) (node (lf 1761367) (lf 8191029983444245594120) (lf 1761367) (lf 1761367)) (node (lf 893021) (lf 101166210400294) (lf 893021) (lf 893021))) (node (node (lf 14295408773) (lf 819740901202378780) (lf 14295408773) (lf 14295408773)) (node (lf 35738356260913) (lf 1026926274868150330) (lf 35738356260913) (lf 35738356260913)) (node (lf 6376054815) (lf 8781316788803793485836) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 8781532989073698357310) (lf 3391789) (lf 3391789))) (node (node (lf 4362346525) (lf 112161729380396) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 855765297221861396) (lf 131407277777123) (lf 131407277777123)) (lf 3441003))) (node (node (node (lf 2483101701) (lf 94561892663303) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1117010363386036310) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 855768596293861402) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1433745) (lf 1117010364392734806) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 1116992771199549494) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120885333) (lf 8560027915313891016712) (lf 8120885333) (lf 8120885333)) (node (lf 141303889002688) (lf 8560226090190170095654) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 270359) (lf 7896071240443822080028) (lf 270359) (lf 270359)) (node (lf 4765294659) (lf 112157702848570) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 909804095509102604) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 1044949469739221062) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1026930673720262728) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 855765297758978068) (lf 57731273498697) (lf 57731273498697)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 1035922479140782124) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 136347495825514) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 114361557975072) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 105563585773596) (lf 5435957261) (lf 5435957261)) (node (lf 34638710399019) (lf 8265060179407863906358) (lf 34638710399019) (lf 34638710399019)) (node (lf 991329) (lf 7231979435594699227144) (lf 991329) (lf 991329)) (node (lf 3260685) (lf 1071957878195994672) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 7517061178) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 828759097855049740) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 963882477960216652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108541542600) (lf 6272631657866327261206) (lf 128108541542600) (lf 128108541542600)) (lf 3359103))) (node (node (node (lf 1138699) (lf 7516667915) (lf 1138699) (lf 1138699)) (node (lf 105564995960976) (lf 8265060173910305767468) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728707) (lf 7453115184498247565320) (lf 1728707) (lf 1728707)) (node (lf 16577781975) (lf 8560054952304818077732) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 7895981168451274506268) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 9150548930943806783542) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 8781695088973470040072) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 1044939579503476798) (lf 3473693) (lf 3473693))) (node (node (lf 2214846491) (lf 8412724189696705167388) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 8486457142587358347328) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 909804095509413900) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)) (node (node (lf 90067113590792198824411146) (lf 13422641224) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 8412679184486756958292) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194661) (lf 7231979443291280621590) (lf 7584194661) (lf 7584194661)) (lf 12214255627)))) (node (node (node (node (lf 1138823) (lf 15435874315) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 126458199326806) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 8412724221582542372950) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 828755800259641370) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552966797) (lf 1008922874092453972) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 1026915280154820652) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 792708304429383688) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105581) (lf 1044936279760633894) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546408279781031942) (lf 900805692213379100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702560) (lf 954873077803057210) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101321375) (lf 6493929530858903093260) (lf 15101321375) (lf 15101321375)) (node (lf 3260721) (lf 1071961172301365310) (lf 3260721) (lf 3260721))) (node (node (lf 6510092321) (lf 125355869110316) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 954873079279550536) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288167) (lf 6493992585651732906004) (lf 135805324288167) (lf 135805324288167)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 917610) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1035951066711900256) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 8781650062872800903194) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 1117015861950873696) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794711) (lf 6494019600652427411464) (lf 794711) (lf 794711)) (node (lf 3252619) (lf 8560081977201117233194) (lf 3252619) (lf 3252619))) (node (node (lf 172041) (lf 864776897476165660) (lf 172041) (lf 172041)) (node (lf 13624713411) (lf 1026937269984591930) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 828753600296828940) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 8781695128555888640080) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 136351656640566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595131529) (lf 9150620998433449492552) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 8781505944386189901844) (lf 66528037642341) (lf 66528037642341)) (lf 3449251))) (node (node (node (lf 319495) (lf 963870381587218443) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 12348989472) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 909831583300042784) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 117658213859356) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 918834387058524214) (lf 32439015923739) (lf 32439015923739)) (node (lf 14966939803) (lf 8560145008904202862600) (lf 14966939803) (lf 14966939803)) (node (lf 3211535) (lf 7674701315354766327856) (lf 3211535) (lf 3211535))) (node (node (lf 85835946946058649289785356) (lf 9150503880653881835548) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 117111747289283) (lf 8265042170506912530496) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 8781442889593360089100) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 10847144912193109417990) (lf 123158187999296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 1008918474234003532) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 828753600967917590) (lf 59930564976683) (lf 59930564976683)) (lf 3473791))) (node (node (node (lf 614411) (lf 963875879145439243) (lf 614411) (lf 614411)) (node (lf 3959840787) (lf 9150503889449974857772) (lf 3959840787) (lf 3959840787)) (node (lf 5704933445) (lf 6493920521460625080328) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 7231979450987862016036) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 774704904928591900) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 1008906379606097974) (lf 4362592287) (lf 4362592287)) (node (lf 1810637) (lf 6051198665889813790732) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 936856486981271620) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 8412679173491640680512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1044961022799544484) (lf 8560226075896518934540) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375461)) (node (node (lf 94569476931722) (lf 117661435084876) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301381) (lf 9150548947436481200212) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 8560145016600784257046) (lf 7315693613) (lf 7315693613)) (lf 475147))))) (node (node (node (node (node (lf 155659) (lf 13422878792) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 13691125836) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 9150593983432754987092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 1044917583901933590) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1155085) (lf 105560632983563) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 954857686519414828) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 675614713043927048) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185273) (lf 8781695104366632828964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704491029) (lf 7379517370382741323804) (lf 5704491029) (lf 5704491029)) (node (lf 864796144030826654) (lf 1035927976967716918) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 7010429357724455305228) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 130854232637510) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 1035913683719208988) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 6493929535256949604372) (lf 61029942616103) (lf 61029942616103)) (lf 3359079))) (node (node (node (lf 1335435) (lf 1106032) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 126458870415456) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1026938370301657174) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 7674611231267590848538) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253963) (lf 1117009265149542484) (lf 253963) (lf 253963)) (node (lf 105015777091751) (lf 94565517049900) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060220809366) (lf 936823494652723208) (lf 122060220809366) (lf 122060220809366)) (node (lf 7449862207) (lf 8191210143922015158310) (lf 7449862207) (lf 7449862207))) (node (node (lf 963870385950048390) (lf 1035913683047759900) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197695665) (lf 109958679560250) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926440472734) (lf 6125012663782550487052) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 936856480001867844) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 12214288438) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 8486466154184659615816) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166999206) (lf 828755799856988180) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408241))) (node (node (node (lf 11074084997) (lf 1008900883859898412) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 7822239236948668891180) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461164236816) (lf 1035953266137808996) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 999892582073188384) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 7517061131) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967253) (lf 855785093397463048) (lf 8120967253) (lf 8120967253)) (node (lf 3383707) (lf 1071957877793341482) (lf 3383707) (lf 3383707))) (node (node (lf 10404224882845061103626) (lf 7896107269240841109532) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1613893) (lf 117654858416186) (lf 1613893) (lf 1613893)) (node (lf 140752589652176) (lf 8781397853597086302220) (lf 140752589652176) (lf 140752589652176)) (lf 3195205)) (node (node (lf 125905692565667) (lf 14362001466) (lf 125905692565667) (lf 125905692565667)) (node (lf 127556839309448) (lf 8412670172889455689804) (lf 127556839309448) (lf 127556839309448)) (node (lf 13282196226605860044872) (lf 6272586621870053474326) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375485))) (node (node (node (lf 9740205138888510980100) (lf 100063074762763) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91882494649641645491191824) (lf 9150449846254446313516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430150867) (lf 1071961172771455038) (lf 14430150867) (lf 14430150867)) (node (lf 974903) (lf 107756837699616) (lf 974903) (lf 974903))) (node (node (lf 11879456905) (lf 10469900316) (lf 11879456905) (lf 11879456905)) (node (lf 11584834533905444192282) (lf 8486457137089800208438) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120960373571738) (lf 8191237149027105013768) (lf 120960373571738) (lf 120960373571738)) (node (lf 3227927) (lf 8781560002974881234992) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 954848890023739420) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342661) (lf 7896125303430559924288) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076771388835266596) (lf 1044936278015803404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178833)) (node (node (lf 819750800901554310) (lf 136352327729216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140365) (lf 9150611993433217990732) (lf 51132727140365) (lf 51132727140365)) (node (lf 13355929156955920744490) (lf 8560081966206000955414) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 85765799510027)))) (node (node (node (node (lf 548899) (lf 14228185172) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 9150611997831264501844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 765696601867157530) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017446539126980612) (lf 109958276907019) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491669) (lf 963864885371519020) (lf 12416491669) (lf 12416491669)) (node (lf 117112082825364) (lf 7231799291609604079624) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905708339384) (lf 8781442903887011250214) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10537312389) (lf 8264961085922410414108) (lf 10537312389) (lf 10537312389)) (node (lf 864796144030826654) (lf 954868679756480570) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338135) (lf 7674512144379207122956) (lf 6510338135) (lf 6510338135)) (node (lf 3260715) (lf 1071978769453793374) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 11543199788) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 7896125307828606435400) (lf 1646665) (lf 1646665)) (node (lf 65427854647335) (lf 6272586620770541846548) (lf 65427854647335) (lf 65427854647335)) (lf 3309929))) (node (node (node (lf 1597603) (lf 16643981323) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 126459138850916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 9150621006130030886998) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992464) (lf 909828290133966874) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187979) (lf 117657073172566) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 954863182198292534) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 7010501413119470108680) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018081) (lf 936839987327451174) (lf 17249018081) (lf 17249018081))) (node (node (lf 1543675913) (lf 7379562406379015110684) (lf 1543675913) (lf 1543675913)) (node (lf 140750441922736) (lf 1026932871938015290) (lf 140750441922736) (lf 140750441922736)) (node (lf 53332690051105) (lf 7453178237092054122508) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440955) (lf 1044946171204288582) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 116560447045686) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 1008916275210747976) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 855785094202769428) (lf 1908841) (lf 1908841)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 94565516541959) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 954857684640153644) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 126451354255462) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 1071953475719790624) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 9150485880549023481910) (lf 16711688377) (lf 16711688377)) (node (lf 991317) (lf 999900281473581064) (lf 991317) (lf 991317)) (node (lf 3293449) (lf 855785096081817648) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 900805694897848348) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 1117015860944044090) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 7453250294686092181516) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 125905692565637) (lf 868410) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 8265105227498765598796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835899593) (lf 855766396733489174) (lf 136904835899593) (lf 136904835899593)) (lf 3473789))) (node (node (node (lf 109960357789828) (lf 117653516009483) (lf 109960357789828) (lf 109960357789828)) (node (lf 864788446912544912) (lf 8412616112101741101100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761491) (lf 6493884492663606050824) (lf 1761491) (lf 1761491)) (node (lf 16712130791) (lf 1071984262045827104) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 7084324429206577840156) (lf 1812111379) (lf 1812111379)) (node (lf 4362575917) (lf 8265105215404137693238) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1044909887320539144) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 104465953243198) (lf 3293467) (lf 3293467))) (node (node (lf 990878240020267148) (lf 8412679153700431380508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 7896161332227578953792) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7674701295563557027852) (lf 125909316706469) (lf 125909316706469)) (lf 3342673)) (node (node (lf 8486322024707295297670) (lf 123158724870216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1117004865827848268) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 936849887629803542) (lf 7315742821) (lf 7315742821)) (lf 85771236016156)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 116555749605460) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 828753601236353050) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 112159515033676) (lf 112711552868493) (lf 112711552868493)) (node (lf 11946721428) (lf 1008900882047959084) (lf 11946721428) (lf 11946721428)) (node (lf 6376054855) (lf 8559964864919107715080) (lf 6376054855) (lf 6376054855)) (node (lf 892989) (lf 909828290939273254) (lf 892989) (lf 892989))) (node (node (lf 954848892909928580) (lf 819740901605031964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356162593) (lf 105560230330426) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 5682272791614206427148) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457325) (lf 936853181466984510) (lf 3457325) (lf 3457325))) (node (node (lf 6509830173) (lf 116559775957036) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 7896161336625625464904) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 81368558338068) (lf 128108608643239) (lf 128108608643239)) (lf 3457387))) (node (node (node (lf 4630585349) (lf 94561892663307) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 15435907174) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 1026943867457142880) (lf 62127843434569) (lf 62127843434569)) (node (lf 974965) (lf 7453340374375221149722) (lf 974965) (lf 974965))) (node (node (lf 1695889) (lf 123152416636939) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 712789) (lf 828753600028393480) (lf 712789) (lf 712789)) (node (lf 3187075) (lf 8781587019075087368230) (lf 3187075) (lf 3187075))) (node (node (lf 188425) (lf 8265006121918684200988) (lf 188425) (lf 188425)) (node (lf 5033730115) (lf 1117004865827602490) (lf 5033730115) (lf 5033730115)) (node (lf 6510223393) (lf 1044912086343483404) (lf 6510223393) (lf 6510223393)) (node (lf 3350935) (lf 1071971067906097222) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 7047028745) (lf 9150611991234194735176) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642343) (lf 7453340371076686266388) (lf 66528037642343) (lf 66528037642343)) (lf 3375481))) (node (node (node (lf 1105927) (lf 100059450884107) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 94565114003500) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 74774642999304) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958549) (lf 122058139484192) (lf 958549) (lf 958549))) (node (node (lf 3288473609) (lf 109961632350236) (lf 3288473609) (lf 3288473609)) (node (lf 33539064422427) (lf 8412634131997808754742) (lf 33539064422427) (lf 33539064422427)) (node (lf 991305) (lf 855758700689211400) (lf 991305) (lf 991305)) (node (lf 3293453) (lf 7231979457584931782704) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521691) (lf 8412634117704157593628) (lf 51129505521691) (lf 51129505521691)) (node (lf 112713432342723) (lf 7527172407557188288576) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007363) (lf 7010555458514021908492) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 10846928735012479320070) (lf 112163071557696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 9150548943038434689100) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 6493992586751244533782) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3383707))) (node (node (node (lf 106507) (lf 136348770959418) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 8412634126500250615852) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 8559919828922833928200) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 828759099465662500) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 8264916049926136627228) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 8412724203990356328502) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 5534689831825006821388) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 1071961177267748926) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 8486511165991677591580) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 954868681233039424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 999876089399001100) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)) (node (node (lf 90068884478223274941366282) (lf 13422690376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 8486466160781729382484) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194637) (lf 855766397270605846) (lf 7584194637) (lf 7584194637)) (lf 12214951990)))) (node (node (node (node (lf 1204359) (lf 15436177510) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 14362165334) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 1008923971389489238) (lf 6375989323) (lf 6375989323)) (node (lf 16040706222) (lf 7010528444612839030810) (lf 16040706222) (lf 16040706222))) (node (node (lf 6346382602072256233604) (lf 116557561544788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 1026915280557473836) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 101164196823048) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105565) (lf 1071957877524906022) (lf 2105565) (lf 2105565))) (node (node (lf 118209782145171) (lf 954848888547131420) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047604256) (lf 963880277192015930) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025162959) (lf 828744804203675660) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 8191291221909447508030) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 126455380754476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047028807) (lf 954873079682203720) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526567) (lf 7010501419716539875348) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 954857688331354156) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 16643981418) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 1035951067114553440) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 1044925280483049504) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1117015862219309152) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885321) (lf 7010555456314998652936) (lf 8120885321) (lf 8120885321)) (node (lf 3318163) (lf 855785095679164458) (lf 3318163) (lf 3318163))) (node (node (lf 270345) (lf 864776897878818844) (lf 270345) (lf 270345)) (node (lf 14161584323) (lf 116555346772026) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095056) (lf 7010510422517748121612) (lf 123709958095056) (lf 123709958095056)) (lf 3473729)) (node (node (lf 1351717) (lf 12885426234) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 109958679838792) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 1044916484390305812) (lf 62129454227529) (lf 62129454227529)) (lf 3473785))) (node (node (node (lf 581639) (lf 963870385144250422) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 7896071249239915102252) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322158224) (lf 101166479220778) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 936853181466918944) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (node (lf 11584834534455804051498) (lf 9150503894947532996662) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14161633435) (lf 8781505937789120135176) (lf 14161633435) (lf 14161633435)) (node (lf 3244303) (lf 8560145030894435418160) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 7896161312436369653788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840311491) (lf 8412616123096857378880) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 855785093665898508) (lf 57731139018789) (lf 57731139018789)) (lf 3375437)) (node (node (lf 88859811120685952352403462) (lf 125357211287616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 9150593979034708475980) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076604459) (lf 7010510428015306260502) (lf 61030076604459) (lf 61030076604459)) (lf 3539327))) (node (node (node (lf 1155211) (lf 1008911876090232843) (lf 1155211) (lf 1155211)) (node (lf 1499315) (lf 7896161321232462676012) (lf 1499315) (lf 1499315)) (node (lf 51132995625029) (lf 7010429355525432049672) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583272) (lf 855774093852000292) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161207443) (lf 774704905331245084) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 9150593966940080570422) (lf 4228341815) (lf 4228341815)) (node (lf 1810589) (lf 6124985642184786214924) (lf 1810589) (lf 1810589)) (node (lf 3227941) (lf 1044942878038360132) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 8486529180390187106332) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 963875880487796800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062975421309026468) (lf 8781650055176219508748) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391845)) (node (node (lf 95668988559498) (lf 123158993305676) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323589) (lf 8412724220483030745172) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 8781505945485701529622) (lf 7315497005) (lf 7315497005)) (lf 1138746))))))
set_option maxRecDepth 524288 in
private def p28480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc05240a380fe028a0f3c06503cd0f5604283d483df01940f741eb80ca07aa0f4c06503d107b603281ec83ff020c0ff41f9810607e20fdc08303f507f604181fc8247018c091412980c604a2095c063025501c60308070814301fc050409f80fe027a093c063024d0496031812480db0184036414f8102053a813c083204d3da60238f689ff303a47fc509384b6402a7f6c0631fd91c5e3d68716a1231acc7a6508f8c0a08aa846c6710d11422e11c80db062e098a844c6b31e9d421e05a8620a10b181420350838a4e420623784e6a0ff1a7c195475d8e6e1d7283ec07701a6083c01d808aa0f700b41bf5079891a0dfa83bc1ab03a541ae101906a9eab020c7aa507584aa188a370c061008e01b2056c6e10159401e0218061200d41ce0238f96a0e303ac21580caa0df240c17d891a80e7012403944438c56110a836c43120ad41ae4c882f9131d41a63a586c8a0cf194c18547018e0202b27eec23d1fb9419627b8f568eb31f143ac506381060924065506185720c4282fca390c2a28f282ec0650496032a82dc43320ad1e4e3c987cb20b31f64354505784b2187a82ac0b704e9414e02c839d070d41463b38442a09f10c430f504d84aa187a372c6e50159412e05980c504e53d8e29a8f628d7b016435e504986be15fa36dc6db0159411e7f081d88f631f2c3d88642a08b0be44d34ab185f62ac2821c0c7018a187a820c5830c4540fe18b8268a07b14d422247018e02077239ac79f0e6940ee05980c504e91b7617f886a8d73004405686dd0d7140e607982928e231de43885033835a40ca3a4c7b50e9140de0798fe28eab1cdc3aa4f63815a11147b186daa03f020c80f503581c609ba819c083042e07f27f8c1ab1fe140c636686d283eb0b6c0fa4fd180ca3f42817c24d061940b603d81f4a057062416350178ca6405a814c2e905f20c6a813c24903fd40963ec872d8f961cb280ac06120291b5e38887790dad3fce03f80e304423fca811c7bb0e7940860df8296a03f06cc12881fea03b092c0f3501b8cfe1a6c3dc87cb0f91406605980bf1fed3f461258fd0a02f196c33f4fc7844205c2395d00f0e561f5c7e347bb8f7a1eea371c6e301591dce3e58772a02b039c7fb50138cca143c35650118b663d4a807c27b05fe0b82806c42d0c3d01a60238068a01710b4065500984b6187a034c06100d202dc30f4fe380c606347f147058f6a1c12366c7b50d99401e07080688dcf016c05686e7023940163eb872aa007031c18846d18f8a1b427eccfd904c93d5e321869b1eae1eba800c7d50d593fee3298fc50fab1a6c7ab87d49feb3d1c3be4ff3809a027a3a7c07b00ba069c7fd81f70e1b1c0c384c7c50e191c067fa87048d7f01747fd46b78e021c2435b86bf0d921d4c7f946df8dbe02b235ec0ad0db61b7c35b86bd0d921d3c7f9cff300cd3ffe3da874e9ffb1c243bc87529ff7069c0ec438d8672127c1c64ff9808e3dba133c26701593fde02280688dcf1b9c7fac7b50dbd099e37182670e3f1afc38f4ff3800a0e1a7f8c25700ca0a9c0f346ed8f3e1bb27f5cfeb0e011bae3e286ea9fdf08b4118808304a606b40ff474b8f861d2a36ec7c50db93fb607981228dd31ba43cf87069fd71f0c3644fdf81063f7a7f4c6bf0e113f9e3ec8fe58f961e4a7f1c2a902453f8638480ad0d7e1b8a7efc25303f53f760d381d69fb7098c7ecc0ad0e321f0c36d4fd781663f5605a83109fa7019412b8fd18356079a037c06100dd3d260328257035607a23d5c6310d871b0c3d5406b809201aa185c65b1e910c2618580c506113f3e063830c9f9b0d8c394c50709151b1636287289f9706d40db86509f9317343444fc78e720c72363c7b70d8e1f547e2c65b0d593f0e13f82929f8319cc165868c9f7f19cc35882cd0d193ef60d780309f771ce436387d51f6d3ee60d6804d03a53ec62338fb09f6f199c3564fb588ce3ece2848fb1822612327d7c7390e471f5c3914fad89fa1a8a7d5c11b05451ece3d986429f5301440e946c18d821c9c1514261805600b42ad419b84c2066c1904fa784a207e27d2c5070c020dbc2034fa38d5e1a227d0c6a90c5e11863ea87d70f49115e22b80b708c13e7e2bc8f9d8d42122a7cdc017005a0de27ccc25303f13e5e03080e700d13e5635786909f273e34679839f19d53e461328f8f8e021f0c38c4f8d87620e646774f8b8ea23e263cf86e89f0f02f406180309f0b17d47c1c6550ad23e0634d87810f7a1f320d7c1af036219427bfc43301953df6281840c9ef7191432584a89ef31ac43484f778cde1a3a7bac06100d13dce07981169ee3140c2084f6f80c20efc0364f6d8c0a1a8a7b5c5db0baa19bc3284f6980c2039c0364f6780c20ef40364f658e963d8e3e187669ec3093c31044ad895a191c2534f5f8a7614e4351406b80c203a41dd806a9ebb1a6c18d87c90f961cea7adc1d1039200c2690c1351a413d6628586a29eaf1f5c3e34f5584aa07ea7a9c6530cfe158c7a8c7b90eff1f2c3bf4f4f8c0a3d3628186a29e97113422a80ca9e9319fc35587b71e8f1f5c3ea4b198c96191c2d485a304b2079a49fc93f180a12d4610493f8976131c5fd492b927e0ba4178892a927f24fc1768b189e8b11ac23680309e8717cc51e4f418bf2097c31a4f2384f60bdc17482de9d4f3c8c78c858d1d4d3cfe21d843f17bd) (q (ReplayFast.packedGroup 6 0x8ba8d8c2a3236219fa8d3c7d50d55468617591a0908f021486d88469193193414b485390a623242fc884c90a717b42f988529c2316f44144d9180fe0204699cd91234e36540ac8d328d831b043ed4d919b2238428dac5f70f9946ce1118272a3631b143e051af88be10328d6c085010242028d5c0250172048a8d4c0bb015e09ca6c8cd9102b634b28d3c15302aa341a8d2c251036607a28d1c24b23390d3650789fb069a27aa8d0c5f303e61f1c80282de837306e40dd8650a33f01ec11a86e2a33b06ac0f4519b8a4e02cc22e51998b1a0e2a8cbc3d5232b13f48aa5193856a048a8c8c6630d55463e01691731e8a045a8c6c5c10b7a2eea8c5c5f522b946262db85bb0b662ed28c3c5bd0ad23d467a8867ea30b0bbc18e518380c612b27d8c5051f61159e2a68566a3030154853517f87ba0f64684517d85de097c7ae517b8c6245e636187be871b105c1ce838d07151b5e103808b0dae40b28bbc08304a6032a8bac055006145ce2ab91718cee19428b7c235034a080c0fb516d884a16141c3516b8c5609a28b4c18701f604aa8b3c18904a60c1a13bc0e3014509c613b80b504e145960f9860d1d99458e285809d02e145861268310a16b0cc485a8546a2bf247c1788b0ea2bb152c2b147878b261e1c3be515b8d621a8a8acc50121e9455e280848aa2ab11bc271515381ea053a8a8c60d0d55453e1b18492a29b122c8a5c64b0af145262348fcca28f11a4245513585d244d28a2c0e508b9450e2b083818f021e521bbc37700360e028a0c0e5014544fe34486450af544f6326857ea2771abc351513989f611a424650ff8bde43fa88cc5ed223144de2348490a26b0be41715133839a0a5a898c36f092144be33c84aea25b19e4160512b86d244a6233848ea24f0da424951258d6614f2891c7af0f2e179a890c4670919447e13f8294a23b14347e2511b86de15fa88cc60d0bc9445e359832ca22b1e443af4f9f86d23e7a889c55500614446129830ca21f1d1c3b4510d887a442e2fb83e8a21315542a98030a1f313c487c510788d21382882d0230639440e08982968427097c1095101835a07e287dc07d00ee43ea87fc07d00f643da87ec7bb0f2943ee21e83e8a1f301e403b82f10332058287bc54d0bcd43d635986a285cf09ec17f82e6a1e701743a98fff1fd21b7c00481d8a1e313f427350ef809e0282876c6d10e9943ae19c83a320d30e1c1c6d06900cd016e02d849f071a3e2c08e50e982b6022a873c50502e13b8e1d083ad1dc535d66bd858d1ae91876216861c8a47148c23784e0a1cb061c07d814ea1c7181420750e1816e02d430f45458c4e161430b453f8a8a1a7c29f41018202053a7b3c0e700923d9a86fc187024543762ba837f09f6123286dc46f09f2146427050d983a60a0414950d781aa00f41f2808ea1ab09cc064845aa1a7064429350d1806a019a867c55b0ca1433628486a2a1970cfc1bc50c988ce122a3ebc2250fad431e19386a29fd73fac0eb4ffd9ffa076a862c27f0521430e0758274a183106436d50bf831e048a85ecfaf063542ee00b8f74a173141c35150b7849a09d285ac24d032241c27bfc1911efd42ce08b80f7052142c62338fcca15f14dc22050ad866a0e12855c495024942a6079812aa12706340319092a14f0cfc1be50a589e61a6a851c1d9001e0e1a7c9c4331f253dfe12d8f7e9ffb3ff41c550a18ada19427b7c0e91edd427e1de806ea13b141c246509b81d23dd237fc6ff0da542661448650a0a702d4059830c844f089c3515051a00a1f1a823c02f06f540fe0d781d29f2308dc2c386291f22076281ec49f02393fde36d90509f27096c3104f8d866a0e1a3ebc40301451f4e3a1869a8fa317d43bd47cf8ece11023e5cf810acd1f26072840101451f1634d87c38e860c7219fc341067e19423dec04d044e101405146ff8dfe070239ac0451ee90b160928679057d0af615e864905891c3e7fe838686031c3c39a83008f6b0174823470180ba1c0235bc05f0d6d07d603d81f48f67106481e441f847240fa1c6c41f07191eb62d78f928f47105c829474f847a1d3a3d0c3b31f19019e02c80668acb19542b245678caa159a0a1c0790285075e02e81d6811f01dc047409380ee024a0fbc07b03ed051603c8144828f01e40a3438980be0e221c3c05f070d022e03b808a870b017c1c2438b80be0e2a0edc05d03b5077e02e81de83b301740ec41dd80ba077208ec05b02390f3603e83cc811b01dc046409180ee0242242c65709090f3e03e83ce8cff194c33f45698caa15a22b0c6550ac1158e32a85628f3f018c7fb478d8f7a1eca3c5c7bd0f151c9e3de87268f031ef43c0477b8f961f223b0c7cb0ec11c563e587148de71f2c37940118f6a00423abc7b50f191bfe3da86fe8db71f0c36d47458f861d5a3a1c7450e851cce3a287328df31d1437c47758ef61dd23b2c77b0ec91bde3bd86f68f2f1eb43cb47638f5a1d8a3c1c7ad0f05190e3eb86428f231f5c3c847878fae1e1a39bc7370f451dbe39b876e8ef31de43d0478f8ef21e3a3bbc79f0eed1bee3cf86fa8e8f1f143a346fd8f8a1bf234dc7d30d351f363e8869a8f931f2434d47c78f8e1a6a3d7c7cf0d351aee3e6869a8c871ebc32140118d7600427eec05d1fb94076032901ca12f19bc7e450958ce21a327d3c0831f4d3e660418f98814b) (ReplayFast.packedGroup 6 0x362c641838f00c601840ef87ad07e231c44548ceb19220e94670828f1966068c45886b30d5e48046528cc301ba0c2c18b8057086e2212185c0612402330c62b8827105a18ac1854057846e05dc02b829f062e075c3f08fe098e301840318399192604d465346c78d8e405a458c5470046004c244887b8a060de21f8c06119960e6466641df83be0e3c06180b107e2116a420ccef072633a21f8cd8b19062104458828f0a7614e41f88f5f00c2030405880210c0a100c13981f918e6330c43d87f087e30e3c06080b100ca018c0308393073e32e46478ca3196233a40d181770d460fc430086050806338c2ea827318e201f420e8583198203448fc48b199060ffc6c58f5f108121ee103820f195521061c780c3018202c40308ccf19da460c9038399072633c4673828f244e489434e86b3218621ec22d88b1198a100412f82311081489e011801307fa12241bc522580c233b41c98ce7073233c41c780c30162488e3518eaf87fe116a1f8c0c301620fc422d48a980ca22a4757522187660edc79a4d8b89a62052641c0612442320c03181371b1548861d0806100c631e663c813518f5487e1ca8ce4a43b15342f78562a43715442bd52198c96191425552178bb617642a8857ea417152c2b045ab8cea482a2d3c5ab0c8a169a90ac5072241484e1d08f049b2f018c6e8812f1b2d44c623385072261484632d86a8a41f0be47e2520d86720f32834c4fb0d45000e007800320d13c3e364874b070932ee876808c859b19cc166884898fb180c35148a980ca01841cc83b3197502fe05f8f0e911b32240988c7c9113223445484d31111223625e84c11119482e031920988ce12aa787cf0f097a2052903c06300c2325424d8cec9e1f018c2568812817f030c05f80630a4e19c4645c46f0955077e0ef806300c21ba609a8c8a83bf018464f411d83be1ba408e4f039e06163478752058636480e3a187dea40303040588274a3ff180c0e6913d052147f63018580a3f715442d451f9846e1ed235bc6b703b147de7d7831ca3db192c32781bca10f13fc0b85061866a0e4c1c2475b848a076236bc04323d91b561e683550e921d6a0a1c25720c1022e05b9086801b3f2c0f3400185b6081c04581430002003436b408b8dde1bb438886d503ea000c04546d7846a1b5a078c17d01e204728fac47123e70d1432851f1816202bc19e8053006147be11e81de8a4713f41e88522a3db038403651eb88620d141ea51e98f5e1e5c2f051e780c6049401280caa3cb1ee43bf8560a3c7119c8f0c6790ca1477e022806ea3bb15342b045438a0a150a8edc46f095d1e4e3c985e0a39f0bcc8e74c5b8aa2316a8e7c5ff01121ebc3b183eca36f19e425251438bea18342a691430bc14616141810d052d459630685670a9a1df43c885e0a0f7182c2a785e09d7f181404e822c9b4f0d6c1b680309b1f005c83d48bf85f64612453c32b04ba18c244ec7810f51217e3ff8153017602e41888829017a02ec3fb82ff104a187c3068ef6909b19bc424c6b10d150c8e19187fe908f3b146b382071da50c8e0a987f7108e1acc191885f0d1a213405e80bb017219bc42486230622185417f8ef690bf054c35982ff10be07cc84a88af1b0612dc44f485f817602e404183111d7d0c8e3fb8323017a02ec05c808310aa2334188861f113a232a423cd830646217c42a88bf0fee211c4534c5b8b9615e2423c8cb09da195c42348a38af619341484863887618ba42fc6b11b1d216e05e80af08bd210e05e80b9010a0204323852709d11fbe32782928647021426a832310c6360c42d90db096a217a191cd83064613540a988430fde02ec05c91b718b60c4417f80bd0176020c451861f22c9211e13d884698b707cc2f9827b05d601fc0128015010613d462d8d4902b2045c6d351b7899e227a6c9c44f0a8d349e7a386aa913b0bfc8b2484785fe4682421d1d5238e133c44e483f8a1610323f7c0bd017602e404183110c3e1fbc17f91650fd90c8e6c1883f098e211c25a884282a746ac16788311b261ffc3f987f723b602ec01381e70646349c3f291cf02a5345e03f80830c0646da0a9c1531b220b6c68b51db80fe020c11682290bd6180c41481bf104a20643fb854d0b7a19847a94d279a4e0a3c8ecc07f010205a28ebc6a10459364e6c987fea3ab01fc0408509022605ba8e3c07f0102471a8e9c675095547462809120a39b194c17f830a9a2f01fc0408d171b21471610582031aad364e1678831238a364c8e687e502a6473e6c18dc4a39b07cc45c51ad817a02e40428081235a149c27248b989aa22e273ccd39040e39e28e5c54d0ac547260f981529b271acc1008d8f817602e405782731a630c4419741538106363c0a9815502b2364a0a9cd8f00fe020c68081531a61471603f8081238a471e282816ca38b471c28491c4a38f01fc040816f0226471626784d51139360e042808109f6360a7d5c66d1f5537160128015022d360e23484e69a4f01fc0418081045e1a840b64d179a4e0a7c6c18dc502b6345a706c7271b1b04641514d2780fe02047068d8d02b6349a8e1c7af0d8618ba62dc08301020b9462d9050a38317cc0f982e50bc646fe3cb87308f571eac3d74e0f8f5e1e0c2b04d8f80fe020c0408d291c1e056c6c751bd8f2e178a8ddc22d237302ec0578274a1d7107487551b7839a))) (q (q (ReplayFast.packedGroup 6 0x481690286aaa55b118c24552aba2f6405a954c60f0b6e18ba953c1e30b51316e3008c5aa54b18342f092a38c7a1aaa190c77b0e760c821f4c43d01120fa2554cc550bf22aa294fd29f17da17fc55352a189e213bc4ac529f8bee17e453c4c4b88ce490a54ecc4b0bf217d454e4c4b989617f455344af824612ba0afc19702bd4a7633b85590ca14a6e325864703c616b21d5c3b107560e7c7935299868e124294bc3471ea14a56029837aa5272e1c2788940a52319d4328528fa51e2574277897ca51f13dc2788bde9f773eec18e528ba51613bc2788956926324c45b484f7126d24c627784f112614a3627b88dea5172f6427b8974a5130bec7ae4fe78c2a49fc7f391909ea317bc7a891dca50f17f43bd46a98a1e1aa2808c54b0cba4042889c5810af60dcc8895285a40a495a941c67705854a0623791b6a4db197493651f3868647ca93dc5ef24f549fe2a786150bc149f693e85fd0bf629e293eca9d0bfe2f8a93dc5f30be229da4aac0890f9a1d941f5495392aa49ec4a984ef12c149ee27884f71789255627984ed09ea25524b5c96b09ee2f3293cc1990f8949de17d831ca4eb09741155273885214f2938c5f10bde2f62937c0e5014149b62d9867ea4d717ec3ad52698cea168a933c3c100920f223e1c7c30fbd49962a685ef24c73e042b151e98a9a17bc8f452618cde16b292fc6750b5949762de85c1129d496e063830e8f2b1e543c091dca4b3094c0c4830c88a3114406550f78bde43da92bc66705f61aaa92ac4350c5d494e33a84a4a4a31dd43c2524f8b6e4914926d22f0fb5492e32586450949316e1b28c5aa4933f94923c7a70c5d4916331860f0d5148fe91f8c16a48719c425252418cde168a91fc60f18212eee3068615177530fe3068615187d48f63068615182548ee25d84d1172d1eb623986508f431eb43d0512f88e6047c8974591870616422f4c54f0c2a17a291cc44f0a7948de7a3922ca46b0d942bf436786ce1042919c7970fba1aaa918c373039e15fa917c7bb202d48b63079190a4571dec3dc9016a45317d434d52258a9a4892913c3810ac5489632d8f52a44743f488c51238caa448a262c4c5098e12c45d652218c1a473290fd0250d5548562f685ef1819448e2f79122a39f0a7c74f51238a9a448a000c2390001471627b91cea1bb015486e47878b621e1a3adc5b30eb51afe33186bea2cb17bc8b24e79a38a39e28e0c2eb238145ae06f916aa33710ac8cd438d81b20e3202dc18300b5151621285449df317bc77c4e05886a3812047c03b011d22261d1888883bf0e840ef52078302051a8ccc425233146362d9918ca1d300e487450fb8bee43ea0fac23f03e91ece06e87b2883f036c20f4ccf882a333a452c0391149210e33888428acf17bc2b34143831a050a83dc5ed20f5462e2d8918aa3f30bec7db50df81f6437a3ebc0e50fad47d63579094a3df163400151e588660954065519f8356079a8c4c46922ad457e12581eca21f06ac0f550758bea1582818c0cf011a40c40334fe18c9a16a27d3c33507111ade21890748007000c35b4f5f834e47ba799d15f05d20bb44994f2985d20bb449a4ef986a2159a5f2cbe51df217dc2fa8be29df32f9462585fb17d92f962f685f10bde2f92757ca850bf2305a733c5010919365e2df8d9697d317d48c585630a9a2fa2624c5bf0b72170c6244e05873a31ca5dcc60f0c1a2ee2701c6770aa2168a700c9f90b6e27ca3d6ce010f591e8670087a119e538061d092209ba327c46cbc5c31469362e1a8834f13d12ef62d885bf0b7a2ef25d9cbb723122eca678c0451ee533b60d681d299cf11a42714ce38ab200c2667c33707b20f3264ac1b31f4d324e07d8fe2991f09fc8fa4c718b4e168c15d86750255186e0c6830e8c331864064861a8f0f152c8c5860f0f0d22f612581e88e8f0e941f2803d01aa105c19a88bd20c21d347ff87470ed60d542648440917b0e941f2803d01aa12dc25e8355221e110245ac4b7097a130c603487b8bf615823adc65d0a96479433f430b8bf63d4a02bc58d0eb5008e02b8c71117a0e840318061020a0e3c1cc83931926323c185802310f63d7c8c18c95092e135c89d88b4998b142c0b84cb98aea32ce13f82969963141c248489b8bea18ba29cd02d0e22467a011c539071e008c009889b22720de245ec13100ad226e90a80bf1136131426588bc994f18047ac4ca587de116a648c25f05de0c82639cc7307520ebc79a4c739e4e0ed47954c7180ae31c463981051b2d320e27e840c98e731c409c8056914b056c068808c9137226c26888a490f7008c009850110f531c602b806100c632440968ca498af192c24848b180ca22a633a85a891130e6c90f408f841e023a442c1a303ad1afe30785908a7714ec66583ad1df114ee1d083931991015e29d83a10a76018c02b813f1ba1015e02b850d23061afa29dc53b00ad1f861cf83ab19c114ee286918300c6018429d8c910d7f1264409453b8a1a460c24b88128a730e3c44441df875a0edc795405780ae0e840ef4437834e1ed20efc05700c6077c1d981371c050fc611e86be8617030c0588eae83bf015c1d681df1cce018c0998e0083bf02c41c780c308b6362c6418057061614e40ef83ff0d450c2e0ef838f018602c41d683b31e523ccc913922283bf0e8409b80631c0a0ecc29d8e0280af) (ReplayFast.packedGroup 6 0xde60298378a7c30a0c14953df837e15a2882d1050cfd2fbe9ef8c550bee2fba9efc5ed0be22fc29eec231045e09ac0ff53db810201fc0b653d985f248129ebc07f010a103a9eac11f09554e4e9c49392a7a7038405153d18aa60d842bc400181a60002445c4c309ae222a9e7c5a10ca14f3633b85a8a7030dd49c053cba22206240b653c98aaa071c2bd52e58cf24b929cec1d127392f7e0b8816d02122f7a9e3c27f22e52f1626a8bc4a78b0ac432852b98a32455275dd2b9153139ce1b0846b09211eb633a87ac97bf02040184bcd97be301c2778bcc97bf13b42798bde9a9739e475d8d4b041e39ca268c08509a14f0e17d82f914854f069c491e0a77f29742768a60a77b10ac29353bb89da13bc5b2426f815e02ec13753b9821205340b7524d829a49329dbc24903f5478623791e0a76b012403753b385ea419a9d8c18702494ebe1779204a75b06b40fe44d1867a00c2265c4d11642132c59d44d1898e13429d5c25303fd4ea617f8b1c8bbf177c0fb53a385860afc0c68124a5eb4e8c9c992f4a74f095c0f44149829205aa9d2c2e905f20c729d1c27f23c14e861e98406858b0b1415e537189fe11dc0a693712596139a9b8c4ff26e2138c1ea814d1f0d4e7e0a584e2a73b3d6c9c6939c957f19dc9c48650956b2ad455f539d82120a4a9cdc2f9155941169c3904513513c7e26a8f1e89a3134458e539985864e5e07f8650a72b0e6c1da8ccaa72719e43d653918af619342a98555052e4e3e0848030a71b0a041418030a7030d849c05389850a4e223e4c04f0f914e2e2379370a7130a1c018538785f60bfc4df53858046201a9c1c25903d14e06089937c957f2c6c17f8abea5f33bc429b8e50a35f46bc97c8c06a6ff0be417486ad204a0b8a9bed185052e0a04018535b82260a625bcd35b16f14dee2848f450062042c246537985320a5c13f82d0a6ef0734118483f813a20fa558c2f915614bfe26492fe95732c3c17f8ab8956b0bec17c8ab4a277141489d537581ee03e432853338cb64cca9b9c50b21c5380670089f6a6e313fc270536f81fa12aa9b6c2f924594dae21d910aa49b11dc2715211a49a48425c0c50521e92dbe5b784cd26d52dbe5b784c116b12de65c08b78a6b7133c9ad536b896e2d6a9b4c65b1ea1120632d86551ea212049155361899e4d829adc4c316dd4d669ad9358a6af4d5c26684b717594d9e60d84b718692e0625b8b80a6cb1abc7e05363899e135c5ce4a7f899e130c53f536189862fe25d4d361099612d45d45361973a12fc5fc535f9e8e495a9aec6750b494d6e26684b717514d665fc84c117394d5e5fe84c117414d5654484b71521129625590bf0949499e1e492671ee94d3e0f8934ea6a7191c245535187fe151a9a7c3cb0bcd4d3605a80b3061d4d2e2a685e0a69316d462953478b8216f44fb53458cee16929a1c1bf26694d061a3875a8b23182c2c8533b8d664cea923c77f248d4cfe359933d8a0a151a99bc66705f64cda99dc6070d454ce62868540a66f183412f9204a66b0b4414853338cca199c57a5331859e0cb2048c6d101214cbe90186aaa65b1a6417d87c324ad3f2633786af1f914cae3578d92a6530bec3ea922ca64f450487353258a121232991c62d1fb14c8633a865119c7155c671531fa53a00c2956c34725594c761ae8490a63701541bd802f03a54ace2de924d256508263068208a633015481f526584ae169a8e5c4710aae4a4254fc47122e508262de85fd0caa08243bd87c724ca1e9c3c8863104064c32104ca9f0f4e1dfc7f291cb04124c323cac795261914e611a8538a4a30b441494ef9a4a23be2693cd270f49489e1659226a50b0bec3069284a62f0b2c98ac5cd1eed331604c8cc4a6271e048c54ba397462832988c5cd21194c3e35882cf21292f4625e8bd0a44f044c14947d385de1f4c45f4a9f8a9a18c4102820d244e4c3254eca9d0bda17cc2f78a9ea46748cc986c54d0bc54c2e7c091dca6134bdc18d489d913a18d2983c11b1bcd46f63d7854d2379453e2858113229d11462248450a60b121492891dca4fb0cfc1bd527ba4f649f2981c65524c94c0612c800ca5ff134c25e8b96a5fb14343634ba3899a12dc5d152fb816e149a97cc4d317414bde361873ea5eb11c47ad52f38b9e4232978c0ff024d4bbe063845ca5db097c4ec52eb898e284a974c2cb0d1d4b962388650a5c74b9497152e78c1a4aaa972c4c709a227aa971c4cf14194b861e58347080d1eae12f87aaa5bf0b2c7e152dd821e074414b52db8d620b3c3484ba78cc62e9a96cc25f0c614b5e1b6857ca5ab13cc5ee52d393364b4612f89dca59f06ac2d452cd8d3a0cc282cc77b20b14b2e21783d4a593183412f92aaa4d3154493452c784b2079a962c5510af94b0e00c802f06f14b062a8917094eb4b042f885f314e94b065ed85ff15293abe75785ed0be62a1a91dc6670d5546be26484cd1761131603f8085015e02f48d744b9a582131491d84b8a5834b1496192c0a58b2fcc60384bf17314b0e25a84cb17454b065d884b3184512e65fe84b917414afe2a7860b0bc54af608992bb8a12124a95cc4bd15213c7e26184d71745398695c8f1f0a6e398295cc5330a62397a95bc65f0cc22bba95ac33d07a94ace3069210a53f4a7c2f885f30bda29ea554caa90be617b455552b18d3a1a22957c6470d11)) (q (ReplayFast.packedGroup 6 0x2a065409414a73f13fc9cf549b882e14dc1cc8444a7c701541bf4ab385f20bec559539b89da13c446d5291a52206740cb88d4a52327740ca88dea39303a49f1495fa392257c2668946a393130425b894499d30bec9cd491d85e20ba448e4a69a0522702478ca6909ea23c25d3c665174d209617782f111e11ffe1ce839119d11fce0738070860f119c948401d803a0c1c68b87e58ffe01fc04081690fca1fcc8e48824a3d318048f4514b86d2452c8ab51e98a0e0dbc9eb517d86d24322708c501224d206634d874327490c1e40c8e11060d00766c1801d00fe00a40128015004e045c27f8bde9dcb0b2c7bb4d9d8416081c6ce4d918caa47a2656c6051eb132ae324864d0b4531ce2fc917c98df39440998dea908704bc6d747f78b5e0e8c6394307860e20c2272c673017602bc03f8083059609d4655868a860f0c1c33985af0596139434543078ffe31bc4218ee50fca1fdc40280bb01720bdc1838cad051e3642656c0bb18de02e418388050fee0bdc0578cac9dcb1fdc40280bb017202bc8ec828f060e1ffc17b8cad84ea3b949fe48438b5e1394421868a89cb02f405c808501021392637c5af059a217a636c0bb01720c32635cc6d195a31ac1018c6e995b081c1058cac9dcb01fc0418d4a9d1f3a3c2c48ee49fc319247f0549999fa157c6844843810a0204323884309f2139a798cfff070d32f63aa8f3099571a741164c6d98da32ac1078cbc89cb1a7c357908309c9444e3009112a92f192414854958c0215e262bc50706de315c069543d8be213dc3bd50f1805a11d48789143a87a1382208c411081a0d1c1e59142a92708bca48c0e30141523e2aa81c701a54cbe17c932f2749523617984f10ef5522e1a8911aa91341cc19851878bea461a9fcc23703b132ee20090ee81ab035481e83dd1975383e2fa854b1c1d4c2e2f7930aa20b19848824c0189aa300201fc03f27f1521e33b82c6a90b199c17f82ed234d520e8a88ff5243949d617482f71e460c6c0f892749ebb0ba47ae478384ba1e0aa40d36f094951fe9ba8030a7330afc161818d2732478c092547d838a181a823c019208d029602580a4a8f70bbc18d547985020a42a3bc603039a486aa3ac6030af551ce283836f09154e4e9c98030913b22742b445918b721642a05c50928154f4e02193d2a8e301348a0546fa3a21404a36c053091551ae17f827b05bd51a630685e2a8cf10cc80441c18e061bf40e054658c021602a31c0f501f2138aa30c509092147be2d8860f0cc63e8260acc2f096e305279dc42523dd3cc60bc80dd0dc93cbe12a81fe8fab17b479787970bc24a9431c87d49e5f1f743d786370d553ace28384929d63195c27a877a9d5b3ab47588f2f0b1a3cea756cf311d5a16147594f318b12161c798545f9a1233fc685842503460cd41c9870ea8bb516c51a8a410b6228ea8bcd1790c69516ea2d8a330b6e28baa2dc5b30b7a28e238ec19f0df61c72374c13f0dd1322609f8135191151660f681e9055e3f2aa2bc02906f500ce019803b196937060dc81f89b7f37041ce8dbea8ab14042a054538366166c0f454518622513e05a845aa89b1a8c1ff944b81d6116aa24c339083a0e1a537c5f90bea29baa23c0b3018e116aa22c0ff0255510e21492b4a8830f2c270543f8a02151a4bbc01712ed0b8613d82e0a87b062c0a7543b831e04a2a1cc07b00f234a24bbc02d06f524ee4bb819d127550de3578546a86b15442e4857a84a306cc12881e6a86703cc80c8122a33f467c0239431816a3dd2a17c0c502454ec607d93b0a85b41dca15c27f0592014414950f3a1e60e1c005800f0f6942be1cc90aea85317e42f98616a84f0d1427384e30afa509619e92ca999f18bc667934aa84703cc093542184b207b2a0fc18d025149ce28d927309c15076357908ca83719c4347541982263f0a1a2c64b09c6139c1a292caa4ef0bc493b5417822644e2a0aca8909922a62540c4d5099e2a029aaca7f26a9504e30785b72399504630692472439229e307915d27de1dfc17a87a7114d489e13f9226a7db2d2c17f8af6a557419c9f692aaa81f4fb48a8540d8c1a3d449a583d90c5d4fb617a93eca8173d142455409860a0ca2a03c2f503aa0afaa02c47309554fbe9168ff523154ece1648fc2a05b0bb43bd43018ca60bb427b922a85b30b2486241a985b206a4180902c9fb7037c20c8fda8f0715343c1879727de158a924c60d27660cbc12e92aaa28b49242f043f387e645128dec6552379500e4f989f50c1627daa00c58d0b0e3c12360c6670d823eda9ffc60504e1110e06f8442a7fb020c03f82290fe54fee20b849b20c140f620e83390709060e0c1903ca7f30cd41c9848306a9339e27d8ce6a7ef480c9d253f589de1dea77bcef70b1a3bba9f9c3971e593e067c0887aa2f345e433f53f184f60bdc15053efa61a06fc0f8822aa7db097419553eb84aa4f260dc81fea473140c91c47878cc61e1a8b5c23b22d54ee627f93b8a6e702749b9532b8a064caa9a5c5ef26954c362f7930ca4631acc2a151dd8c0a48c288dc5ef23b9034e300911a811f034c04750e981a243a287dc4ef21f54ae627c92b8a49b13fc926518f8c064f228a3c4fb228d102e017918e8813102c35084088e1f16343878056a7d3011c7de52878caa4a1a9f3c26d04d6032a9f2c0531f36045a9f1c04500d9) (ReplayFast.packedGroup 6 0x341c2c681791e621b82366c4350785177e21784350006093c39b83c283bb0a1c07f93c4836b093c805418f8482177a0b9c0e900e102ae001823304761cdc681400981ba33ea001cd0b036a33fc0048cf7031a341c12180ab1a1e33ec06e817318d20e7420b80030b1a345406380c5208105ce0b981dc830f0e4485641738156343c20b800919ee061c67c807902e606d467f805d19f603740c68d0704861b7c7ff818f1a22031c062838f092e0e2c8cc85830d9902ae67d80ab0dfb04d467b40ab8156340c3678c691f323dfc68981b519fe06348398d0719fa090c0d186fd03b13e6638587551f8a3dfc68986cf18d206d467f838f0776342c68485891f4e125c24d8f991a2102ae7bf8d130d9e31a467d81b519fe05cc11b80db1f8a0e3c1dd8d0b1a12162419a90f30156108c3858d110eaa063c1c4849b19ed3f1636781dd18d13e660c78cf69eff1b3c63483bf03bb02cc03840ab815606d467f858908460774688818f032233dc14f8d06836b144c28881b4886f10dc68347219a0233f468182290406263a37ec5891a151b3e09f8cfa836b03140da81e6842f085c1394021836634040138021048234543678f7f1a22127c68546cf846a3f1468146cb84a2144428946c9885e3442289c00919ed0e361ce851284cb010419a80dd082e017c3b5876f1ffe4fec830838719ee125424b85831a2246940c78d0100f6069412080110dca03b4033812a83870ce41c3411d853e3f74385875509363e9a004c13519f5001e00380090239019e0bb817919ee0ae468340359a16166c68980cd016e02cc05a80af006a31a407487371a1e33ec681862d046a080c13287210ede526a01ac1a5037e342c2cd8d130b06033405b80350746019c87586c90d961b3c686838d0dfa1c7c68182350406070c13294990c5a0cf468783ef07a90e360758d0f1f3233ec0758d0f019a02cc01a858300f6342c1c684951fb208fc1208d071a2a167c2d08ff9026633da7fcc2b902563fde07e93969fb3016409986db19ee05d40bc8cf91a0e0ae48b44fc599f6039c0998c689f33105c6854f6382f633ea3cec4191ec51e3e6828ff119f91de600a8085015e00746868d1300da0efc687875780e6342a39bc06101ce032a387c14f19f11b8603d823f0dbd105619f917480e7171c06e805f082a01f403086e11a06185c039876b0dbe05e40bd81751a0e344467c949b010218ac68a90e11efd1b863708d111ece45fc68480e701ba10547ba8017215e1dac7ff903d27f6125467b818f02491b867b3917f01ba105429a84410ed63ffc24b903c8d9b188468a40739ffe40f424a807302ee05d467b93b119f101ce30b805f00fa105406e86db0ece0ce47ff83870b06037420a90af293645fc31583bd00e6022c68a4617846608d411b823b1a0233fca298d148b8f0e446848049071e01ba0dac1ab036a0a5a2e2cd0119fa340c1148203133914e682e945e8a270364033444581be18b42224511855a341221bc2a71a090e5e03d843681af03a406b838f0dc1035e28a8ff91a2618a412284250b1a003c38d80e900c20974879826902e60bf468385130a723444387842b067245dc06b8d0c840b163421280df0c5633eca4d83990ed63ffc1c3838b0672081424b8d0d06770cec688400f8b1a10947ff8705070e003c02b40d79a06340411e851118d2035c79d83971a1215161f794428a23340c680823d034e16340ec87050e361c2c7fc8d130c521444683841f19f514463aa858d084a14446888497073e0e2a288c511067633ea288c58900f618a421285110a2b036c67d4513846e161c29c81d90e161d5421385130a2a0e2c68545398c5208dc0d0800f034e340412981f90402099438d8fff22da342a289c6290b0e144403d80091a023e44129820103f5144611b805d0f6a3f640d081a704023e64680433b82ea137467c426799f205d467d42058672343419a8d0900160ccc2218d13047618ac06f841700be1b943718ff70ede1cdc38883d7088a081430b85830b1a33fc1338d1109b2437467e916f234a3402133c0df0c5614c4222420589de0ce419a833b001e002c06f841700be31642f883eb0ebe1d8c3c887af0bce081413382e90a71110e965916b259616141cd823b0c56037c20b805f18b209941778511070e1d4c7ff878f0ef21dac2e285c70a8a50a4221844509de4a1c3e387d90f2243fc36f82fd0a263f12288c62b0476037c965826505de16141cd841700be002c288838b0ea63ffc3c787790ed61b7c2e394290886111417e851309de3fea288c00b0c5608ec06f92cb04ca0bbc2c2839b082e017c62c86cd0ed61e7436f8443088a50a427785110cca0bf480046cd866a342400780050c5608ec06f92cb04ca08042c2839b0d9a1c143ab806703b217146348cff0aba012483b8cfd0406325468052cb8b0a0e6c31580df082e1c6c3908fff0ede45b41c58443088a0ccc19c850f07ae34349658d10a93f0634091801707320e841cf8d0f18d23dbc689549d99f605d486f8cf8a1171a9c688471da1160c5c0bc871ca5c7172c3019216812b02540b851afa5c646baa0ac2911f864f0e028811697ff133c26a8bfe9baf0be44e24a45a786291417f8a4c993f327c09b8dcc9b0b2af417f8b129a3b04dc09e813f1b090fd61fa90c69a33346410582031a39346668c82071bad)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4687418f80e6344c68585890156345467d825504b6340468383f11f1e107a0c1cd0b00e6344c0338cff0b1202ac68a801d00c2003c00180091a0618b4687842d00d6032c684825504b60e546808d0707e21c2c08e875519ee42ac7d340099a1602ac68a80731a26007467d8061000600d4127819f1a1e032c6868009082e0e6c21983391a220e1c29a8fff0ed611048bf80d780923dd2033c0ab1a2a33ec12c9421234a4e0c8ce80671a02006467e8f7500f6342c02f80731a26033407380e91a06343c11a8203082e4c8a055c0731a2602ac2c28d0a815702ac687806b0306035ca2f8cfc81af02ac6878d0b084a01cc689806b1a120e5419a83870ea63fa40c18cff01d2035c681818f07e234020c7c249042d060e0c7881d1a1610940398d130156343c0358d09072a0cd41c3875501d2017c67d91a51a0209040d280670dca1454681824b234607a40c1918f04e506968d28d0122be443c681822919fa080c4cf418f9a1610940398d130156343c0358d09072a0cd41c38fff00be182400e8cfb00c2003c00185a7031e011c0d580310aae168c638867719ee3f441288fd302ee340c6808d070a2a1b820c7c60900e6169c0558d0f00d64b14365818380e6344c0558d0f00d6526467e8d0b084a34241ca8335070e1d3438480e9003a000c68085c5034a417412584291a1a09cc100818e815706d440e8d0b00e6344c1cd86270012109402f801d19f6526c3b5876f1ffe0e1c1c58339092e34346888183085e02ac37241b59a1601cc68984431a06039c1cd862700121094304801d19f6000c2d3905d29361dac7ff838707160ce424b86c91a1905d611b841707361624222876b1ffe1c14851407399f61bf40398d0f028b0efc0b9407399f605140bd81751a2233e4685807309ba34320a2ccfb000605146818f6701ce1de40ec819f036a3454688842f0bbe14e47b48cfc83b333ec3ab8d0c836b05146818cfb0ef2000c0cf8d15028a340c7b38d0901ce33ec1328070833f10c41278736830733ec0bd833a828b342c0a28d090303012484f41478a6e33ea0a2c335072233ec20b8617001214dc682805f19f6003c00181251fc612546838385062e1d447ff86fb0dbe067c03c81510e1d050e20b83911f1903ee67d8417086210cc6868d1100e6171c29a84451a2502b66858cff046e017c0048413040a345421884331a1a344403e833907323d8c36f8fff092e0e1202dc6cf18d1015e22d850308bd00d607581b4801f144c685805b001e345412c8cff00ae09546808fdd0536000c094805b001e345412c8cff00ae095468081a7006a005c1278d0303b21624689805d01f633e412d8d0705b6145407e814500f203fc076802b0e42051c37786ed0e2202b40fa8423040234440e984a32141015e02d800f1a2a03ec67c825b1a0e095468082db028a03b40a18702801f0604381805b001e340c1258cff0492015a0c0c0fb19f2016c0078d03049a341c1248d0105b6051407681438dd6051a007cd0b001e33fc28a818118d2341407d8cf901fa03fc01a802b055a050c0f5418180b602d485d400f8eee017428a814500b603ec67c8079006a005c371871f1fd20604683800f18d233ec20f86290c56344c7b78d0e801f051402e80fb19f201e401a86df1a160e84007418184a6015e68081a700ae342a0a2c0fb04cd016e68581ef1a2a009400f8003028a032c06681831a0e016c67f80fb19f200d42c6842519f605d40c041ef828a187a0c0c0790e0243cc14d949e828b342c2748d0f00b633fc21b8f991a02069c209805d01f633e403c803501da31640f78d15086610c46888d0d03020e6419c80ad0dbe1b943da86ed1ffe1d742c5858f240e051481e83cf079a0b5c16e849d0bba41920f7c1a7082603ec67c8035002e015c2c6870b072e1d540c081ef1a220ce42178d0c89d310dc7cc8d01082602dc0c18d0700b633fc07d8cf9006a0094849842b1a163454688858d03020e5a21bc0fb01fe0024687842b085213a20f7c413016e0e1c3d18c69071e01b20c1c1830dda03ec67c802b03de05fc07682db028d060e0c180fb19f205fc03c803500b633fc02e8437015a104c383802b0c42160c1f881ee886f007c0128003019a0024065842d1a1d060e00f8025000634540c180cd0012032c687842b211507be0ff8d008307345407d8cf902fe016c67f805d00f200d4076802b03fe340416d8777015a1bb40a3405b8a22016a0a1cfd91a2a10942c18079000604a433a86510b2e344c1d1949d0d79016e01581e6806b3f14119802b03ce3f1401a8d15048e10da01acfc5046603b40158035085a10cc2188d0f1a163444686805b03de0a6c1cc814319ee127c0c18f8b2079050e0158fc50466016c0f780ff05760ae468393eb0a2d016e01a8583086234342198d111a163f1411980ed0056000c0ff8d01047e341c18881430536016c67b40359f8a08cc00f80250056000c06581ff1a0208fc68381e9006a1e3a7ecc59f279d3f1667f823d1a0208cc7ccc02b03fd1e760bd879c9eff0a1494d929c8eef10946854517847e3402132cd0b071e145c2c1858d19fe468c67e82650c1e1eca28bc53502f6342c19a8417071e0e1c3a88777092e145a2efcd091a160cd420b805f010a0e3c0048003085e177c68a8cfb0d9a0184073873720ba418c1268cff1a02) (ReplayFast.packedGroup 6 0xbe417f89049e4f119c8ab4f0f89e249e275ec2f70f8939b613a82289bc311bc95c85191bc1393e0ce93a49c97393c72586291cd9393e31686271c9d39ee59584c716592f162678bc496eb2dd430a8b769ceb143408c86c09bc343942544dd59b5e39440968dea98ab31545c2819512f1129e237915521ca129a6e4c5190a81364e324864f2791362e8a184e69ab70bfc8094d5385fe3eda43dc5f925b11ffe27d887a89d316e427446a98cca1aa21cdc39b0ffd34ee1e990f09a3317b4a344d158bea47ba689c4f924e533fe0158cfe800305fc0004d11883a483245ac6b31169061e20b81869a1f18147d6421b84363ee2214c50726390fce21483f29a1b1abc91c4d0b89f6441a684c0772871341e233946e9977039465d440b8052102a240c5ef0901323e33c8c8e9a0b01849f44d038bde48ca680c5ed25490fa627883e899ff005c9b84cfd89fa4e8267dc72126ad33e62818d9299ef13bc88647958bde1e52672c285253932c62988ef0994b01447de4c9f8a06151c34e840698e310a46524c6f98de0e841cc839319c931be63783ad074a33aa637cf2707663382085c1110216338a634c5030c02113c1b284068e0f1ac43834c59a04215a262ac197033a24f2629c2f71555314628787b498930ff48634c01835a3cba5f9c50921912ef63078736909b17344264bb38c1248423dac1990f69110e2fb8442974715448fd905b0b452e5e0f181bc955709ec7d54955a88a42a4246491b8d66141485a911691df45ec33f48ed832a4e92319c6ab08c218ca464c653245522d6282854090f7451c2a29106907f0bcc2fc86ba8f6b47e490192768f67046c68f47a38f46314c30a8c548f4718343078c508f1f31bc663477989fa18041e9835f081d0706216845e8077068c107803b03810b1616281228a4b14949cf47778caa195c5cd476d8ab207fa3abc1cd26f11d4e2ff948c8e9717d4306924722351cde693862e8e43135c38fc4c3099e2e5a38cd2ff17451b2e3658d191a3509ce25580f30949002616082c304ae0022126c24d04e602cc8b0471186123b3a387c2cb21891c262b885d48e0f0b3c14886490d191c0691b877c8dfb152c20f46fb84fe4bd2377c27b0f611bb617c90128dd71ac499846e386ca519236fc6df11de0ba447646df85de0bac48d46cf85e60bc453045df85e60bb452c434b8bbe0d2c50046cb810e34646ea820f1bc11b2600c802b022d0d36015802f2586444c1be434b869a177c1a589f08d7b043c0848ce28c2f014c85345df9b160d322eec60d26190e361c684171e1d171e0f981d88b8b0d4498245c18bc646fc16f45a184fe4f1c98f458fa21207340da4567839a4df229cc04b24dd028602580a08a6b0a0c09342058d42081489e82968a2f42643454515a71a1942289cab11575144628885b10b7227c2288c9f30b7e28ba274c5b5146500860108c4909d217042dd8c4689d33124626855d18924d22268c02f03f9128e015801703a51276023806e888710f431744378bde46f2212d38d052d108e464857c883f0d4443d441386e232c21f8c5510b964b5a1e7d42b05b10e5e0e58395821e0a5a1c5c27f052244b40e5811f00610e260ca831d0e8613dc34d42db9dea3b1416d8e32870f4c24318433b84be51ea16ecaab153210f453e4267916a099c26784d517e50b5e2678c0080e701cc6ad8d3b0406354a159c69d0655099e45a8267184509a62278f7084cf22d42648bfc84cb03140f442418c0a116a10bc6e9193d081e2339472840b0d841ba848926f907d61418109226507be17985ff12a907662f692be836b180c2bf41a58c8a191c7cf419f868e0f2c9b9418f83e609ec17f82eb05bd060e14b834727bd05de0df856682cf0bbc94341478396045414b411d81ca027a07dc605107d03de3268645057d02b6148829901ee012c0b380a10a0e045a055cdc902aa347a039c0731d7a082c73d4073841e081c73a40678d3e05c202dc0dd218100865d9918d177a2f0a007c1ab0829002e14484148007000c02d40099f9607a2001c0670b06002c00180091a05000e00580670b06342c0558d1500e6344c00e8061001e000c0108d0f085a01ac0658d0904b2095412d8395066a33fc6808d0707e21c2c08e875519ee42ac1c440218016019c2c18d0b015634540398d13003a01840018417073618b40568259019610c407d8d0d0ed60ce4798400b80ce02ac68a818319fe16842cf80731a26039c68180e91a1e18b4685839b082e160c67d8003001633dc0a384450ed61db47ff871f0716107c24a8ff91a0d002e0c18cff00e6344c0738d0301d2343c3168d0b0736105c06680670b06017c67d8061001e05dc0c784450ed61db43b38fff0e3e0e1c0a1838b083e002c19c8d091a0e1b6c6868049004213420c7c067015634540c18cff0b3e03a468780e71a06033405b85831a1601cc6898cfb000614a429a8d11031e08d411c8d011a0e094415991e10a4d063e0bb839b082e017c0c7874b0db6002c1c3418f8c5a1c640ce82688307342c039818f1a25019e68580731a26019c67f8183031f039c0748d031a1e051c0ba41839a1601cc689806719fe16240558d15003a33ec0308003030602b46818035049e067c68780cb1a1a105c1cd8433067234441c38f650f6502b667f80ab1a2a01cc689801d00c2000c0c780cb085a)) (q (ReplayFast.packedGroup 6 0x16c4413431780ca390a030c0c1016209d41c0880100c601849c2882719120f24331860f0b6217d418b8f8e87031fc41c0882c87b7321c0988c7a87034e141c0932b017d0e069c2880d1d56205c41388010b5e20841c082e90ff50e062fa865500c2182c49f87a70c5e10d41e183471c1e0f6c1c04eab8fe2008c75588070b9e20b2755c7f1105a4e1403083c706d20d941e480b101861174a0e880f096e204a734cf251d56162478e47f1a402197441385b70cfe1f043a187b91fca3c6473487f1039a180c11581f103b22082734ce69102d3c66400806300c2097c6448c909cd3209c011880724da1ee43bf854b0b6641d41a3855d0cfa160c03085d3078d37ee2f68f5684a309446fd4e138c9e440a704c09d0c0a08c2703c603227538162fd854b1f0137a608987ef28c1007e337868c8027007c009913b022d378e280853c97670194458925f0b5e2eca6e8c54b0b6215826ccc2eb05da24021cdc39b19e64fcc79a4d978f463c926c9c64d0c92193c2d49301195533be02a90d89487094c6c9439b9c0a0e6c677490394860bcc4814d8f8b9e0da4344869d0d3e453269bc6890c8a15f21f1c3e30c5d218e2fb88629a5f15540d5857a8703446c1c0934a9907189c86247d58d661502373c6e7268e374451946e79482365c4fc4627801e12722cfc07700fa34ba048c60d0fa9003e8cf80471eea02d48ce8677015e003c0d580610122165c14681c282fb19e425592190c9e0a1a007c1ab001e05f22cec6550cae303a223c07b00ee01f46a743f98cfa099a1a1c25f119d0ade280849284d33d14248400f808e3dd4074800f078209a402381ab00c216742cb82891eea02bc0e14287a5ca4e4a134c29304fe467a128c49909363c620fbc4971bd9070e32880ab88ee02aa0adc4c7142903561a193c6815711d40184091808e3dd4074800f078101a63028268801f0e3c0238061077a01ac034801d20e6467c7ba9007016a03348ce867704fe003c15b80d501e64dd407a85510b3e486483b828f040204347bb8d8f07ae37bc0ad85291b9a378c31684471a3e02ac048876882b709446f4862703ed03568cf827f05260ef4034801d008e3dd405a919d0386467c33b806104fe41cc007900700d63fc489c80d507f2380c14390771b1e087464140d5877a01a400e80471eea02d48ce81c3233e01840d59073200e41b40ff8286807300e40ad80d487f311dc7ec42b7a33e011c7ba80b5233a0ef4034801d00c209fc839900702320adc1fc859f05263fc43b6828687f30ef40238f75016a46740348061003a467c13f8677001e11dc32842bb899e258215bd19f008e3dd405a919d0cee401c839801d00c2003c9ba855120ee04346c786050eda08b2143c6771956380c2d182c1001e41dc325828f23ae123411686051b1d094631681f684670bec17887c48387467c79d8fc282fb011c15b40ed9482269412f89e680d301ac14380691c1601ac79d8f0c80d303b412c806881db011c0d5817d20e609441c780ed050e0aec88781c319560a4a0e1d10f0b0606ac0f382331fa6105c02f8f3b1ba638246fe807d197a070a128c1ab008e0cf48368d3704a2079c06486e720ee0f541fc83f704591b9e19e86e69a6f06ac023817d82fa0ada373c36507a90aee7038f3b1e090adea1881e8850f04d407681311b3105f633b80ed008e380c7e285a320ee1a84302864b0aae41e2076c17d026a03b20bed19f00c205f43cf80f3056e0aec057800e82fb0a3c6f840f981e6406409240ed9cd201ac7358417008e06ac0309073233e3dd48038e4d053602bc05a80cd1a6e467403b86771fba03b414380f301ea03e46e98e131fb2126c0be8e6f04761b9a7eec28d08293f1670181ab008e41dc0f29073200e07fc1164f3b855a467a721ce6f1cd216347214c1b89f21abc6e448ef8cfe1ee47f288ef0406178a49fc77f1fca1dec88d83df20f508f6277928c83ef24fc6228c350962306a0d3c1a7047a07da421c843198d3b0e2e7941a988330fc6204e318ca6406a6d8c5cb1c0510c621883d49b3b061c87690d695c33dec9ae496b81064792080c189020125760678f3a8bc302cc063845e87c70f8c1ec85e08da70184022947e82b30d2c77f40ef89ee13cc4a2409f92d613d4279895c80bb017425b84cf15e9017657084c315d900466ce8002800336c47e2902121ca38c407780791f860a6414991ab050600047688ff320663f446b28ec31d32069c02e80112096048a008c03900c608040e5938d0666004436990e91ca90006149828320423f0c0008ef1031a048a000c29305060a647e18db11f8a40848728e311fba027c6b2815900023b0ca1791009fbb0a4c14182991f8640846d881cb024602cc7ba8fdc813f3f140268fe9013d40866d88def025a39527e2cfc52017401c8434fc59caa3f146d84ff99f860c227f4cdb101c23f7672a8fc58272333267ec35719f93ef624a8f1f097a2ec26a6c07b00ee35327ddc64f09551f0e3e1922c9f733c7c5d684d318452a8624b84991bed29f653e8be70bfe2a8253ec5fd0bf629f27d3c5fd1f3317ec4ca4f8f886a1cda7c6d4730c96034a7c5c6550bea40b27b8c1f105c53dbe32a930a8e570bdc3954635887a18d27b4c01528ad3d9e17c8f629ecb31fc09b8d889ec70c7481190169e6318342f691c29e5f0bec7dd4905a0de) (ReplayFast.packedGroup 6 0x285282ecf590b7a40f626a8a2aa0433d642de8fe9898628827ecc2c928313d8e26a84c318413d6633e945d0cfa1b9c5cc8b9f0cf200742d78d0f1a0f14048648d0724120d6408f803119c62e6a687c4cf141d2edea0a86c9176b047c0be4bb38a324a025d6c4c3184d2e9608680309743338c9e64b9f8986286a5ced15114612e6e0f193cc815702ac2d04b9989aa28925c6c0f305852d8e18280ca9653241c27b8ac0964b0bc47584b2388e23f4a58fcc7b1019250e46b84f713d103be4a180ef17192c767dd88f0959f196c28286b3159e23c412e9179086a151a567c2f510012b0e21e91c4955b072c018495d868e3c9a4a8c4f921e922c617992868e57044c7ec8e668d830274285816c8903046c13d82ff09023eaa170c2ff1e8e40141708fb689031c944a886c085c31434170415782ae27e21f0cf2f0e56143445841578dce0f844e0848102ae0bfc80b86c70f722546286872d05c30b84458c14119cd0f861f0848102ae2b24458903d09aa2b1c28086b31b91252e0f985dc9163241c458905b156e06547b143e182ae044c284894b2576408489083e1080a43d4407494b82ae251608985091fb21232265c6b51eb112062658481128a0bb44a7894b24ba41b48e6494582ae12043308b2312ba13542618b21163e3c9c1a38f51164923c6359832e8997055c28484810cc2044c26589c105d616ac95d902107c206fc1a3809d230e29ca265c1130a12130c8908ba48903055c55685090226448481e41578eee25440ab8bb717862b3c5948ba10cce0bfc26587330901132e3ef906489030bfc333900f028212042768bb125722eb45e0846522a2153437787d8890317d43e38f4720c9055e3738bb312a21ddc32d84cb09022e6c5618b9f128a0bfc2fa815711e21ccc3ef8fe891e32514a358b1d01de13c45c68b990d662e7468781f311e12c765cf94850c1a2e720abcac305fe2d6488288a702ae2d8c80744cb963a132c25a84f9163e129e28c84a697671b9c5da448192a2120483a4b63a45e1cba240c48126c525465b18bb316520bb44a84bb396c641c23c1c60d0f052d8e5d98b2905d22d8c8d788b50a3233ea5d9c6e720de2ecc83182ff20b941d62678b9aa0e341bc17684cf128941be2678b1ca0db18344a64aad955a0bb4483491ba38e246c45a5065a2a22f025dacbb520c6133c9d45063899e2b0a5dacbb520bb4bf445a91ae900320043634fe9a2a22e725dad05b06121b9c2ed82d11de92ece5d984cf1fd12ece58e82e916b129be5d98a6f17693d8e5678f63156d416e6748ab719d20bfc58647b3837207f2044c0890f65410602a8c7aa07b2b3c2618ac4a0470d1c8c34f0988ce3f4a77dc64f22ad359663d848c9ac3254426a8948964f1244032846d08d6072c0e28030923b24745938b0c8b37166c2ca939887c314240b843d987c235941ee83d91ac1359677d83e51ac50f866b28f0907c23bf2810c509091a124c235837b009e05c280dd1410a8d3fde5db84c317492e3e2618b8e9fe30bdc0ce91f715553fa659482e916c53f660898fd892bb25745944fdd8c9616b27ecc64f24a109a636482968027004c134496b802625aa0bec01302f9070e00981c28157004c055428780260a1a652c0131949042e009810a9237004c48d45678026159a212c0130849163e009858e869b004c1a6438b80260e2a671c01319c53f4e00993208d7b004c35e42058026081228ac0130a29168600985a0882b004c20a400b8026002a01ac01300692afe0098abe9f8b004c8844fbd8026502a7ddc01327cd3ee600993909f1f004c9e04bdf80262f7a7c0c01327391bee00986fa9eef004c9bd4f5b80264e327abc01327013d2e009937c9e8b004c9c444518026114279dc0132225369e0098da69e33004c831440b8026102a755c01320e1383e0098f5a8197004c0654c8980263d2a018c013006131ee0098f449633004c58c438985e20e22635c5ef0bea2efa412c825125e0bcc52d4bb38bfa17d45394b2785d20bb4497494389ea13cc4a14acd8c0a456a4aecb230b7a2c9a49fc605013a08ba3c1c6c30bea1e0c31848b1959a16f456748a78cc238c2416c4350a1a48c2413c0e508b520862ec857a903713ec1a2481784be264a409cc9125ee21ea407cfbd1f7120361ae87288b23004c087938e86ab078c9a2406381e60492011cff70249004e03180130e0e008a009c02300c60b3c00940bf8b62229a009c013017e018a058c54f0b21004e01180630d621a34324802300c61ac414980b10d4214040094245848a2572060c33506a9018e416880d105a018c9c280c1099e203a060c82d0a020304261881280c7018c41384c31026460c90c850d1162493c40d48158c024242406c4d51029201e35983309003143445a406580ca0a5a3fdc1132206193ca3045ab8226440c327848c818345f42d585d28163008c06080b10d4646cc1984325864a1a8a3f8c7f1052d1e563329482844f0a3c11390e68f0b07cc3ca41638f0a022437b81628fe3193c73346cb89f644da1c0cc6b026e1b2a18bcfa30c8e399a061cfbb058d0196327849080c3180c866402380460184032881b062e030c032802300c2206c2618317905a173440340c39026018c8c192190a1a2eca032c317018201942d380c30c3d0c5e40d80619d56205c03083810182160c0618621062e))) (q (q (ReplayFast.packedGroup 6 0x16dc12c81e70b7a2e622dbc1e70b6e096428085bd001e516c2928b9e8b6f09640f385bd1a1d096612c85b6a3df45549639268a30f133c26a8a0ca26f437c25650dd821a170e2358e0e8b6f170c2d790f304ee16da610c50d24a51ef661084ef17a9079e0f391bd0f7a142408991211ec53e7e08987fb28c2074489b47bda37a079c007867d012b1424089872b0b560adc35990e7225e1a8c04a87bc9633231c87f88c284ef49a48c390e124cd088611082768207040c707802f1631079e8f781e704b3170c1b490dd0392074400e8c7b0b5e0da42478f9f0aa62e920f3c5b723de003c2d784b522aa49a412c81e7035609a28f7d1bd207a19f4a2e800f0a0214947f447ff8a321ffc29f51e5824e508c2368e669a27451c8a484691a26341c1ac83d4a38317ac85c8be4a37b133c50a51b3899e2baa8cfd2ed132d0fc60e883f0a3334dbc328518d88de14649294a6389aa298a896d12d12ce13cc4ac512d89ea13dc5e44ae3a25a2b8a8c3d26922aa460e12c900ca147238427b8a00980b003c4dd4bc789862bc24bdc97b12d213c4602497b89da13d44bd4ae3979613dc4b4495784f64702493c957124d298e2678ae294ab272c2d989cc924f2f1c4b148fba146298c49c4189831223ec1768a5483130bcc1758926820304040c49153052545fe0898de9052645ee1b583591eb5149633a846704e64482257c52508de4934257447188e212928bcc64f290145de1488299021e3d6a8bac591052d45be2c88f5b0525242648484f109ee2b5211ec23d13fe13c446c495789ea13cc4ab516b852245ac149516d89862d128b5c4a3278509a61408268a2c34b3c58c4909921213bc48750eda54225e2568d0ed15a213dc48550ed89ea13cc48450a9a1da13d485451558cea47ea8a6ca0509ee239288bd117273628322e1c5c307f1452e47184f71405170e007867d0b5e135c2e1947702ad44f633a846704e6474289bc1c918f5250e1ba83610061170e4a185c309ae003c33e8157003a338628481131ce616ac246846d1c1d250e2d785c309ae003c33e815719c2250c26b913d226e29c432987c7200a135c4c989f5031e270289ec99305e6235a5c9c4f7172544de26b91369a0f424c89c4ceb898627b256ec6052171245e56e84f7122d33862a88d0691130d841408ba48fef1fdc4448ce1074e33aa780d395199a0e8c7804a6385e6298a7d6c65b0d55170e26789eb099e170c50a4bbf8c023eb2539c8e705e6268a538ca71177e17cc5395137801e26aa897d33d0f92439a538c5ed0bf229c2896c4f509e6256a88bc4f509da237a889c2ed05d6233a2d2cce30b4944362d78d92a2130d7ca4a40e3845e08ac07180a0849746941255107a6ea045a860c04d00a205c285dc0311f8a4b92627c2ef05d2263a551caa3189d41b623990aca0af0d848604d0786de52525d1cc7b09152a8e2f685f915450f161e28c0509de2f2a1e2c4ed25a9003e68385af078a003c2808ba307f2452c70883690d3a0f1c701c54708aa1cd25d1cd07001e007413f92c108d611b4707906c8e3f1434a20400f801e16de26785b6801f003c68383c50d3a1a842d7867703ca42ec5d1853c801f341c1e2871f001e43ca38fcd070b5e486c00e85510df612d42e1871e896b285425a8a20801f19dc2d7800f1c0647ec22690568b6f28442db8a14a203436c68983d4a1e7133c2618a0aa1e3133c26b89eaa1db27ec27b88daa15313cc46c43c59a0e0f141fc90ed06d243740e8801d039231ec85490eb851e123a854c3c507f2341c876836921ba07448758f7501d241cc30c941921524a4472d8e4b20bd42a600e85af21520cc434e93d0a1df180c9bb50ed878a43a2875c3c507f2341c2d790e906d20f1a7cec57d0b02192c7ce50e982b616dc16b415b82b628aa86ec01d0b5e15f42118b2f8aa62cba86bc0b521dd092e0f4824b0455433651384ed142142d651584ed14293d0e7a189a2989f313c2f98aa48b7702d4064845c87f30fe433e8e0087f3170c2dd8a38878b341c2d786770aa243341fc83690afa435c68390b5219a0fe42d7836907890fe668390b5219a003c1fc50d7808e3dd431390e10b49003e2a88677003a16bc8fd81e3001e369c5d1912e801f003c2be50cda19a3c7a836c5510cee00742d792c506ea0d84953906ca19b341c2a8827f23c1079633b81e4a18315441ba906c83cb380c0f291faa16b42d468350bb885a380a85ac6770b5e380c8fd842d03cb079430f41c1a1c207022b3cba50acd12465d28490a0f341e427684ef13f541e683c8a0ca15b19e49ea50ab832a24ea854c2d9276604347074be381e6383a597c55517490986130937494ef49ec5f08a7717c618542a785e303e62cba5fac4c3099e2fd2851c2ef05e223e25fbc4cf09862fda850c3591eed40862fd93f48dbf1b7c81082ed05e6293284fc02f0036074a5e3c4f7178d10be673842f212514962378524a13309fc16482d9285a0afa849c46909f642466c5908b81ea139a843d039058541e627684f313fd41d605992faa0e30bc4490506f88d21942836cc7b157d4196178943c801f003c1e2440b8036102a81cc27f055240e409250638c96155c2468ba5822a2e9282ec5270316139a085c10b0919408617886de9eb351b42464d078cfa517481086791eb216f433e801d0b5e417437384cf1a0e) (ReplayFast.packedGroup 6 0x17bc29290c926822be213cc1e7123a09e45ba88a70cc219fc3e08743099e23cc0f386610cfe1f043a187b71e8e0bec45f9151032a25a2479c4cf253223ca453c4cf04f22762395d1e91f1a51cc1b790dd1d65197e33e894484f324740f384c309ae135413c865f05ee229c3ff891d0986135c26a82790cbe079c17b88a70cc219fc3e087430cfa23d4535872b128e06546488baa91eb1b3c13c48a783ce2d141038a7516420da48be8bf309d6229c17882ef11ed197e13c84d509ae130c48e866103ce197c28088f522fa296c33f87b90e5a063c58648f596b61b3e1b491468cbf079c53093050be613ac28486cf1c6109e632f87ff0cfa251433081e7123e19fc3e087430986247413c8a8d12de06546488c2684f319f432f866103ce09e232fc67d128a19840f3891f0cfe1f043a184d509ae130c48e865f11ea29b49768d6091eb079c858927b11ea23ec945923891eb198433f87b91ea20d1c86484eb02ce229c17888f68cbf2a2c78f88f50be6197c8a3491f89aa135c261891d0cc2079c33e86530cfe1ee43bf8fe5123e251449a89211e4e0d1c88d88fb16be50f4858913d14ed248652f8b5a923f2d745bd90b11f6a2da4367943d126d2476490891d099e2dd433081e70cfe1ee449782f70cc219fc3e08743123d24be33e865312662d64799943d16ca0d9416891fe9243079c49082f70cc219fc3e08743123a133c5ba891fa532247a490c91d099e19f45bc8b0f16e5247633081e7123a19fc3e087432532248213cc5ef0a9a4bfc7a98279268524860f3891d05ee24c42618b750ffe248248ec4d716ea19840f386530cfe1ee449c81cd1f1a30845ab892f123a50f249cc4d71fe2079c3308b75098624c449a867f0f721dfc3298939287a257479390b1068e446c5b5495d9262130c33081e716fa4bfc13d8b109273079c49a867f0f721dfc1768b111e4e0d1c88d8b14926b24d44ae8938926313542678b7512622dc426784d512c20bc40ca81e712930bec882493189aa135c2618b750cc2079c329893105ee19fc3dc91cd039a3e346108b9120ca25228e6c6610cfe1f043a191cd253225228e6c661239a2d148589271114e13ac94592972191473617889229263135426b84c316ea19840f38b7b12622d72610c1cd06d24a92498d0b112622da42f88b131c612dd63308b7503ce0bdc267867f0f6e3d1c33e894505f645445a04b758cfa251426789d8961f19840f3867f0f72194c2a68b0f15721bbc8e686c708c630845ba47238be2232217bc6610cfe1edc39182e904f60bdc151813522094c165bd917d16b925764ae8f50a5ff19fc3dc86530a9a3d443d892cf868e4b3a97ec42905254bee51885f514794bde6f48ceea5eb3d6c14852ed832a22fa972c551060d064e0c9831ea5b312748ef9378a5af072499a52d5839a4a9c1484de99bd247541b08f809e53130c79452cf88c6455a965c3611eb533be9ad811319de37a2963c1f30c2a4c3295fd29913094aee5e484ef180509861308116a56f182c22152a78c9245e27dccd170c0615ec3268fb8a2d345a4a11816a9f734b747dc4b678be6523252fc93514be50f48a48b6690a7214c94f80d3165e315a952d1850b1e06d432681468acf345c30193d1231e16041ba85668827193c2094ff18cfa055a054c2e91fe1029e01380a6800f02a4003423f81ba08fa79dd1091e753d5e7ab8f9fa3aa3e7a934c5cb24d145fe8ea917ea2ab172c8aa4ce1a3aa33821aac55906a937462fa8dd08b5714242d541a58b9e069269dc4fd1a7533fe0168cfea213154c884459f80f2167a2cec6530b39451611890afa04e08ba667c5f5199d17162fd85c483df13dc0f744e584fe5052166c2cd09c90e362f69144869b0e741c640a780320d32003c0a7000d016e0bd805a8e3b036c38e4c1597ee305211fc417215d06a611f81a8a54317d4a0843e98bfe0fa22c7cd170b1d02c633480b09f033e048bb529d927e4d3c9b950b380a642ca52bd42327c2049a494ca5705e60bac494507185da23aa52bca5705da23f2794cf2920e24a725acc4cf09ae2d6252ed2a114ba0bac58752a185de0ba452748f591ea130c52f46cf8d9e24da52fca5f05e624d2589c93705da2c4a94ecf2916213d5e8ea8f5691eb0bbc17884c311e92c5e26784c3167124f694e8b1705da24f27eec6471fb94a7617882e912514a6e4ac8adb2533065493b442fa1260f540639153085d0dfe029837ea4fb051c93e528d8cea4a0623384a486f3194419f848706f149e69069156a4e7194c2a68f5108fe190a57ecafd09da2baa937d1d522f71fec8bd9102a4db300c2788966a4bb06fc14792990ad149463068d028853193c2148412a48f2b942768af6a473229c57b4471805a11c2209c281174a104c7ad52378a8e099a919c25f20512aae17f8aaaa45f18343d387d9281e18c248ac91509ea2ba2915ce3109aa4ada32fc1e7068e0d8c32f8909251619847a890eda54243b427b8bdaa41b0dac1ac8ba518f6399a578c1e71191197e32986bb1c621e0431e865f0cc2158457852078916481c24952098cea119c1399128a40f11ac5d25203899e2842900c3c723ef426c1e0511391b60bcc4cb4a83a226234c179898e94f70254687497592b60bcc53d496392ea0bcc54945b795060bcc4b1425984b224941788b1484b30ba4176893883cf)) (q (ReplayFast.packedGroup 6 0x2b4205896101a6212402a8501263643640e9828d090e06c47b58f9521ea0ffc56b440b909225840698501081615dc87a440b92c202b406988490d663f042ed8501263650b43fb861921ea0ffc3d0840a9093451c4b047958c320e6ca018e011e21102ea018a4687b33fcc19840d381a6070205cc1c906c20e9a056c96101720b6405683d90d66140463e85d51092203c0ab43d98e0e17641ec40ad92c202e414880ad0c060b6438382238bb6364a069c67d12c20c4c49a88c4815b0a4414093dd015a08ac5218328815b0a441408299022a193416c826d203a52440568fe101a62b342ed40b992c2102c05c81cd037e17547ca802122b2088c15982f50f2a203e26b8ac0881702e40e685d507b34b6c0e0c40b101d02e605c8961038a072c04283a7067a07044b081c5039602141d3833d07b10e9e7ad8a6a83831b2c13581c50396021463d8557039a0a348278f6b0b46169c33b8fd0817302e41d392cd03811e563ca89f48383201c0e281cd12c2007c2ed81c1003e1e844074a7589120d742628ba48383115c1fe81c114e90e9e05c92cd12c2456405c81cb038a258456d83a700fe0f6663d848b0d3e0cc21d3c1cd003e176c37381cb038a06fc207822d010631ec245907f05ea0f641d3879495b7258422b850727ae2e8a05cc1cb038a09ac13680b894eb0d742628cab14d502e605c8a57042d102e78f8a74817325849d9827f081604345d28f870172479c10b440f8a0e103a00fc6b1003d091656d81371bda347c1228df295b704dc6ee425584aa07e256bc7a102ad2126167949710912b56029910695a7014c1be4acb80a206bc3288ca50aa6074a562cba9186630642598bc092c325849ac4a05958a0ca21ecc3d914092b26016801b022d2b1e35985470a820ea4a23842b28a20cba562c9450bc23f5422f485b88ae216c32f47f784fe19dc15f830504fe19dc843479593ee27b43ca89f087371fdc1cd484183be2102560c4c114452af6359944d157710ac2a04ab78a02176c2b890f494ef484c66843b58592054a1d7c64b0c8e45821d4c0eb21a901968ef849d276a01921d3c3af07520ed41d38cc8875333441d48efe873b3c041ce47378c1a1cda53ac4d30982308a536d1df093a0a62530c36f08ad253e14b864f091d24d616786b11f821c1c3468f7914ae191c324866f126a0a4c30c91df14da253c5dc8a6094db0a4c8ef85d50aea51cc22b8c6e929f2ebc4a781971776396a1ceccd11e1a0e7478245578c9a155c2ac8a6b974a0a4a4b0c7190d6633ec7e082cf14ae1a34324866f052618648ef8961177629866f9813719a5258652f896119a5297e306923d0c2a12cc6164a5b937a046c5114a4b8b7228ea523c0210ba23c424bcc1f3151125be21c8bf092c30e8478349458192400a462c9e3118a25124aec291052601447b948c5947e28f4167884d0d6242543838f790b9e1a3432388c51f7e06fc4b08fcd2382257425e8a290a02455c87a8607038a217c90649618c92284c8b584c9145242245f284b712bb02fc61248c59856231425b84bd182230f47e691570a024834a3e90f492933c1c74f85891e2125164f18a3f059e1ac47df8707212a295c24e821692733bec14843af9e1a33341d78efc926f47fc0e690b3053124d616786b10d1a19bc3238f790a02455c38486a2849b0cc4126832c8003115c00049338a02119c890867104e524c627f8c7c925f3f147a291e292431dfc7f2911b25c24d2a36ad17319c62afa210ce09127e09249e44337a1ee4c3419b84210da9247e26a84cf16e1247652384ed1495243e93684ed09ea25e2486d2bb09e613b45ed4773810601fc8dd46418efe1dcc2b086410909004e62b836f291e073c0094909810601fc1174907839a181414b89070c9a4122483c1cd1a2e0a5c212864d23b923ee2e591ee894f13e425348f3a572146489b48bf9ce601941ba8f4a914f02d40ff44ef89de2caa391c1c50849190e2a68561255a190a32fd1091c1e3cea292c2b7241a07143f842f78c02485ca32427984f20bdc26184d7099e13545798acb15d22bec85885011e4e44f456d917d068e2c1c9358b0285ef09e40f384cf05ee14945bb8967032a0bc44a4452585ee149426a84d704f219840f3865f0cfe1f043a18723114e4a644a648a79e4e0d1c280866103ce19fc3e08743216244f48be929b257e49ac94c89808e4719840f3867f0f821d0c62a927712f1197e13c8b61170a42c489e85011e4e2db45c5917d068e1c8a17bc4cf04f2079c32f8b7705ee2cfa391d26b1711149626784c304f219840f3867d16fe2fe433f87c10e86251494c897084f309e40f3867d099e149402e8a6311e614642379253117e2b9a292c8a709aa135c261827903ce149447d890d040e2424280917d120e2ca456082f10e452426103890f158e242456a82f106d217c49048e310cba2be2486c4d709861b3c56248fb95762adc55e88f58a0245f2292c8a709aa135c261827903ce23d447d85251e4e0d1c48693691591243679383470ca642c432d867f1ea21ee4488906515ad149657b890f0a4a17bc17884eb1ede38c41a3865d24122be247dc4d70986243456288fb09ee452456948fb85e22f1c47bc5ef119123d655d87ff1579229e267865f114d23ce2f691b2917f405c3dc8fe524fe0f2c86d48a784f226ba292caf715de) (ReplayFast.packedGroup 6 0x15c35983a902020cac05681590cf209fc1e793b305b2088c16181ab065a4e9c2a88307220d0cb60ac82d9015a19e41d4827f00ae088ca1682c2844702b416c867904fe0f3c4ae84671e4e478c0d7856f03a504060ac80570d660ea4056832d060a040433c827f079e4ecc16c84e5220e257401282c3234615447bd85570a3e3eea080c5011e4e04049a886a282b3015c35983a90662015c35982231e9e0ea405691f5020224dc1d485db0dce0ddc0ac42238752015c359824c820314044104057875202b416e822305b210240e681010c0a02b433c827f079e4ecc1d485df214e0fd403f80570989177e11182d9081207140808605015a4ecc2338a750e5110260568223079e4ecc16c8101075219e413f840912ba4864883440988ce04340d78acb23d2074a02bc085015e02f402b84088aaf09fc8b542999b32177c4964223a35e04041d4885f25fa0ea4080822310be1764086865f1091088e28380ad08ce19d411181af0532176c6c98293060e04542ab81d30c0a131214cd131051b0a34972422385223e34111410185320f3c9d983a9015a1b2c14c80ad0f2a09fc8f182d9015a19e413f83a91082040440d4841857e468c1944795815a0a641e793b307521b2c13f8a9f085d1b2e08b802507e90a661d480ad05320b7635890948417082c16e4299a35e0ea43ca86cb10be0a642ec82930506210447981568d970ea452382931b260a642ed85750d95291e086928d015923ce22b839c9083383c9e886a11ce51e563ca8649015a1f8608692808f2b0ea41488795039a21223cac3a90522043408a80ad06463c242ec8457156e383c1b0879487eb09fc5db43a987ea0ea43f080ad0d66142c6e448218a8e1504075842b08b50fd61d483f50fc214143598c7d0592141456347e187520b3c0568fb5235d1eb687889f887eb0ea456d82cf0bb62c321d4c841059e0ea43d688f307ea20847d287e0904321041d487ad11e6208416782c915ad0fd61fb83f491e70ffc62447ad875221041938bbf11e510fe89981cd0c9a51d21d4c821076a0b3c0568ac1075210fc14481d1039207343d68a46887f0ea45738ac11042210419383b5059e0b240568af90d42180c2a38abd087e46ba55ec28b27ca4b9452343a995ce2b044108841059202b455e86a115f207341d44af995f215ea573cac1104221041da82cf059202b45738289051e07440e487ad160e0e6c587853f0a3e3d8470094031b8604f467a4b0f904202b41648ac115ce0a3c89482cf235d2c1e05682c910422b0457381cd07522102573caf90af92b0641082cf059202b4573828f11e60ddc8e88ac095cf0b240568ae716074a9c14b4ae79042210416782c911e60ddc2448ad7157b2af422b48f3961a20861da82cf015a20841448b0290430b2441082970c9245e40564821960e0ed416780ad051623cc1348821160e02b41678841064e0a2c47993e50bb2485c97186a10752151c8d748f3a5ca1762139c67504e5210657388f3051e0b3c0568b0f22621f8640a91ae83bf077c3f08840961b0b3c16486e71082055a573c8f3161e073405682cf051207441da81c90f5a2b9c5238b0d0d660cbc1648b149497292c5204b15a88e0c444a2944e95cf02b41da88f305122c3c0e881c90f5a2b9a587cb0d11e60b2414780ad23a20b3c0ab84d7099a285a586c2cf161a46ba3d6c5510f59291e3d08a46956f4c6c55b4b0d91e60a3c89c4b03960e07440e4856d16052c1e16785da960717643d6c7ad164600c2523c9f907f2291a573c2cf0bb12ade2eb845715cd23ce0568ab7059223ca573c39b02ad2ade1678ab715ce3e348d748218c020bdc1af83731eb600c414b80f324321eb44104af98c9619343228273052d2b9e16782c9109321240ab48bf8bde17b4519443f840a22fa21ccae7087210fc5034ae7945610ec4ff4ab7859e46bc0568ab7052e0a0c327848d0d3e0cbc324864f1fc612aa55bcae7156d2bce24586a10afd2b9e14583b5059e0b24056869d08ae46bc2339185022a3f4c2ec8ae71f8a15ea573c5d915ad2ade16791af065e0b2455b8fd701412ade08a9185015a119c197903705160ed416782c91fa6176455b8ac124323e748778361174a3f7c0de4ac188ae2b5a55bc25728b1212626b84d3145902b60568849059e1ac4346891b0c920a4c0898718909302b45608ae7156e2124056828f03821acc8b1912e95cf02b42d58cfa956f21240568ab715b7034c1bb8f69208e044c2d5904109192b0648d81c0956f338467d49618afa108c2aa85530b21231628789ee909302b495e8cfa8fef2f0c5ca843d1761034e284850b06ed02b63fb8849118a258405682c901a60b3c0ab918f06de291c535c1e713f1291e53889428fef212446280ad059e25843fb8a4393f213544f7494393d2264c4fc88d709ee24e617988c88fef0b3c55b40d392c202b41da80d3118a24e402a8c7b051e1fda49cc961015a0ed416782c9230a250c0ab48c5815a0b3c40747f7859e399c0e040d3815a25841da80d3118a1fda49ac4f711612316327846b174a0a5a3fbc0ad059e25848ab81c0881704545d140d3815a0b3c4b0828f092613e40e040b998f6123a056ca6d01720b6414c8961015a0c8c148840b1112034c28090f5022a0a041d3835d0c0d102e0698961127202e605689611092015420583230172))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c58d875b2295075630485af04f60a8415181d50b0e0464570920287eb196c80b8e310f722b1c9438f9887d3027c13c83e917b90fc61f89107052d0fa602b846706d246148958b1b15e60fd43228b5a813f19ec334894307d22bd432782990b3a29f404f869b0e661b149998a6716da0bfc80790010282143452d826695eb2d0c25b8b4894b713e427149438cd219ec1f482810c9e250c02b927914fa0a6452d86551651296e94787c714b60b8457a4a5b969212f45a749438cf60fa41418ab50612049c1688a5a8cd319ec4a1809f05320fa45fd805716ee19a256bc2ff234d250e33d83e912862fea563c99d0bfe280233dcac70cf60fa4563827900ae193c140927915ad2b1e1f4827917ba250e32682830502015c6d3864f15e50fa61f4894307d22f72533cbfd15562bb24a1ca23096e285a33dd0a924f62a0c56388c887d30a5c33d894317ea274c53e8299162a0f2c5fd8607251e299c1f48bb694cf299c48c43e995ea0b843af87c70caa30ec5f383e918992bd657a84bd15fd2fee18482d104e22fea5fac67b052e250c99a860715af49ec541823d15ad181e35986069287250c5fa4bfb81da2ad476749438b9616bc94f880f12852fd69628bf386c210ba52dca5b1bd519ee33d829716962f7414c809f0cd12f7694f865b03ce2d7e8548b5e96b7045499a8fc500ae0da42bf869d0ca22d6c63d91ed276e3f7c19740d5821209fc0e28591082a03549b94bcb81664bba5e3d0c31783137c07d4a87952e13b45434bb9933613b44cb48bf867e2e8a453c8bf25f508a6041801d00fe2ee2071c6030d9208a481380e284531b2487782290143229c05042618c02154456a857e845308ac1148603009609825dec08300fe02bc05d8e6c8b8751cc7c691e90b852eee55891de977301cc9fe4ba98c022ea42bd4bb795163aea386c0c707a90dfe19f837e834f1c340d34b5d96ba288c25e8a2c97630bc47874baf948228ec2dc89f8975348d42ec4ba3835e433a5cac28125ad2e465fd811b15d52e2e8ea8113164e0dac1ac82218e4600c2026c04d04412e264e284c713910dfe1bf93e3052d0aee26a82ba970f198413d91b0970b2fac2fd8c469207240c17590708acf073461085d90acd2df62e594769597360c8a38acb22712dee26a916c96ef172c6c94b758bf217d44ce4b739b06154454f906e886f07cc21b4b67931e27244e78b6711a52db625b8af496d715342a78a2e96cb27444e489cf139a4adc4e146698cd228fc51d89bd13a6288c50b8a410a9e09ec23286571bf524de168893696c307ac88794788cdb13543364b0b9912151a4b6c5fb17950e9e1a88e04828f051c14881c5074d19b6261896c8cd319b457a8669161519b6335866d185d2d7e5418e30951713542618a8a96bb13542618a188c0f181c8344b5ba2be07b412b832e826738fc6ed813319692ac65588f7496b3130c60f4b2b822a3c22257c675095d2c6e8c2928c92832cac4a082ed16351eae2fc87aa96af4c4c35d47cb8caa1f2a5a5c42f23e6424a5a2c34722ad2cee68b8fc496570bc4174892c965330ec25e8c2896470a2c1bc4b218022366a58fc115163e2e923c3c67d09ae3fda205c10d022a00c419f840a8b274fbca03878688c319f458b8b7926aa12d460a936d0c1e11821a0c3410ab50ea631e83a8880f152c2c9411d823a101a490c43512412c5623484fb02264242588c4ed16952ace2798b3a94cf12044b9497d95663612394c729162206744be47959b7e32121d5c79514ce1e541d54b118e522502230c46110f52c3e174877b0d361cec3999274961b43a433f47ab85de1eaa583c09d06ae01a257ccaf9027e04d46464af9994204dc6e74ae79dae120c6d54ad79ec62e642de922a95970d645d24ac797ea16f425a4ac1896a4d9a55ec1331bf9297e1d08f38948f297c5234ab995922b4a55bd0c903812ac622a8546955f045428f4a7594ea3c4c1d08cd4953f0dd49654a75875a0e4c66b4a5f85d60bbc58d4a598192496a523ca5905d2299a1d1cf251e3a0e8c66f4331940a13b46208c3f066125e660c89791685281691e923e91e7161c2c28ea28bbf177c4798c4c8037006c01780850385144e28982ff15622c42259ca5f247e12cc615860f18610eae1788900874b0eac1d28f2d07323caa1d2c3a507263cd2479c5f50bf62fc2424d493045521062e880211b2d208655c82f905f62aba40dc85503e621da3fbcf3f0fed1e5617982ef12811ca60cb8195170d1b2e2fa93288bbf17dc2fa8be68a3f31ec93c44c5826a37aa204c6af0d190fd6326864f11122bca1d4c65524c50cc63078c3c865b2f742638bca85bb198c5de42238d3e05b2032c4c309aa2f3a02bc05700ca1acc5368071059202d405980e71a6105668ef8296815b3f5c197406580ca02b2080d3c904510196164805700e202cc07380b51a62015c167869f00ca46ba056ca6d00af0ea402b891b015a015c1d494191f7e46ba056c0570752246c1d480ad02024b541d480ad05ba055c0ac85db04450c1e8bb81c5039645ba111c3a9140a0e720acc10100ae0ea48d7850902263f1c9ad410182021ac405683a9212904060808057075237a48d7410182020ea405682dd235d040602b83a919dd015e02b86b3075202b40ac82d9020219e413f8f4f039a088c272895d2809088e93e8f268203) (ReplayFast.packedGroup 6 0x2034477809f001e275c4e181951ecd23be488823d11dd244648888ef101a003c80b87b90efe09fc2fd89250eb615842a4906f0cee452a492c34723112446488880c91df23bc4064911a15223be2fd800f1191218e2de8a06901b027c13c432d8bf617d419646bfa48a125c35f4641820a1902391c0190e45200613f910c875309fc953418d831a0ea2142c55905091e760e68fb88ec3073495245dd88d620320d2c1a51b1d17162f988ee8b3719dc2cd45218bda492205fc5f5017d12be2379100894f03743ce444d862642aa1d4d039283d0b562ac9062857713cc2e2409f83ce015c1d481d5057649bc04f844d202e1ee43bf911b0a9a2f943db8f470f7e1b0c7f2865b20f223240ad85dd22a212bc16a89c2889b0ea415d809f00ae49bc3a9409f80ae49bc0ea8be5202e1ee43bf82d9013e1acc2539249089a1484a4584c317a914865a08aeb17220bfc5c3444da38e4cfc40088b5089a0bd42908b1c894f015c93781d517ca2b3c2678c16857707541d484a70cd20aea31ac4d516b10aee5f290170f6e3d1c3df86c30f723f943bf865b0c6a254c46482bb0a9a446c8a885dd095e0b5473d42bb92a6405c3dc82bb1f162d342638b3e8ea74bac51444a78d66015c68981d517ca18d435984a724924d8231ad0170f721dfc3298ae30c6a1d4c1808b5529162d023a9c989291625a231ac95b205a2cd2257c60d07c50ea60f382d9075207545cc43f58a1a12ba1d4c3a903aa28021d4c1d50cfa0c8c1d4809507ea272c1808911244226021fac98306022d421d4c32303aa0ea45678a5516090ea619181d507520fd44888983244224921fac30113950ea62678c0a864707545f24211875238c204fc2d9013d08363078862813f079c106809f00ae0844191917b16360fd432990170f7218d42fe8753291a19b23a9c9ff126a237a31acb1b15150fd632d81d50ca619fc3dc83f50c6a2f443a988e08c6b4a2c5ec8963126d0fd654984bd1519084604f821120f207541fa86350b6f0bac5c44211813e41e40ea899d07ea0bac4e5409f8cfa0c8c1088095013d08460ea927b0b6e18d44938211159e281a108c1d5124e405c3dc877f24f61d841088a7f0ad11d862798a668423075449390170f721d8493d83f50422256453fc35114cf2b3c50a495987da10d499f4927a1520fd426791128c6b075493d89950c6a265a2dbc95903aa133c5728a550b6e249c4644a5590020bfc5678b508c6b405c3dc835109e6190453f8105160508360ea867d28ba29540ea8a6700ae0c8c8bd823d24f6405c1fa87bf0d862a8c17988e111be23644719011041a18d45394aa389aa266a541ccbd0709299e52a867d012a0c8c04f4a5583aa19f4a2e918703aa49ec80b87bf0d8629542678a11142a493c41692a894ab0c8c33e809e907f236441f899492b3075493d49479b0611a455f4009823e00224a1cabb0a8d02868768959205a2cca025c04b014124de2ff88c8925f03247e7485383c60b1a40ac5ed25cd19ee23390ad06ea0d8449746699a0e44e48a3833d085d0a161428b968bc707f47aa8f7e8b67135c26189468b0f135c5c74567877214f2230c5cb25890fa607382308543180c118424b89ae130c5d541ff8316032a0eac1e703aa345c0718f571f720fc40da81ff00ae0b645be83b906ca196c99f8b0d0f7e1b0c531815b05ae504c5b241ff83aa345c07183f1036a3ee47ab867d04f209fc96e81ff0496172c33b90ca84970754071827904fe345c1f88f5703ce405c3db8f4723c20a820ffc27f25ba345c1f881f50a1602747048ba9127e05b412490c317821682050c0a11091038e0ea81ff036a155432682970cfa180c2a88645254a079c12593dd0096163c07184cf140a484428684fd28c5092e301824b052e24dc07183e9058e03cc08b804b215e43ba130d0e52056454a0ffc1d504c2015c61082690c060db41b2884927ba435c0ff42618cfa07549bc80530c06098432686450aa22cec2aa856701e609e412580e3058e0fa682993ab216e423a130c67d03aa4de4a3a83e90b9609847c68bf284c34de449b93e50cee09821f4c1d50cfa4de40298d1703ce159c49b8269022e03cc0be865b0cfe1edc7a382a18cfa2c5c5fb8ac126da2de20eac1d505420b647ab81e707d2133c5098a1513b24b244cb43f18c9a154c2aa9174854307547ab81e70cb619fc3dc872d099e26bc4cb89c5031e284a0eac4610aa2075433b82a104fe0fc40ea82a108c2154413f867d23c233ea230c1d505b21b7c15081e708c219e42c38de1222d161e46483e9899e3aba150c1d504fe0a8433b855120dd0a861f4867d03aa0a8442982d904fe0a5c7c681e70dbe161c2bf86451695161e34e88c91a2608f2150c27f052e045408682a11b063f121f4c1d507d219dc5b943e986d2079c80b87b71e8e1ee47f281d505b21b7c7c6867d04e2214c2ec86191192452c8a6854f0c2a46442f18e8720d63baa150c5d90af907560ea867d03ce027c7c6827900ae316c32d88150cfe1ee43298a83222e2d9c4648f43154617e4a09898c83ab0c8c13c409f813e0fa43298a8305420fd493d87c70b0e16cc2de866913a23014329869b0d8a196c17f8ffb03aa469a334cb1b14aa0b844db45878ca61a6c36287c70cb6272c4da88e105fe52147fd82e103ab14340ea42a18d2a13ac85490a32192)) (q (ReplayFast.packedGroup 6 0x15c16882970c9a15fc350853883f3015c168828f23be249c0fc8113194e042408783f10b1e15fc3508539228224a44a9c309126f29d42668820925309c430c940313260c2482d8ee11d0a083c6b94539a86e1c620fcc05705a20a3c49381f90a722efc22b49278d3a1a1c2c0453983f20a3c8ef805705a231bc29c87610e3114e669b85af00ae249a0fcd423051e015c16886af126e24f40fc85390c0643bc1178249218507e6357893d00ae451c36491df04e2029449484f90a8210ac22d80b5269a07e453a8381148924a6357893d0c32500c4948992927b18047a649298d92029427c85410856116c05a934d03f224a249bc05705a224d627c94369253416c73c8ecc924f4a44a018812840b081424941b5a266073432681b487b72dbc68e895f032a0f6a409c9f713aa204c4c9492593de26ac4ea89c1015227b202cc05900be332a465c00f20cd206e40d88ca92473f0c02881c900121bea490c5d7004201ca48bd111205e08b248ac99d04be28ca488ce4b1cd639bc3158e4c901f203c4fc490f839a4312481c27f0ce609947e1810d0eba4312480c09b228923fe6dc8db3000636746da40098c96154c33c8f45001200c2065d40906523fbc18180ca91fb06bc20748ef89fa2b32475c50d1f4122c62808b0a90cb0da48ab48638ce61abc34545b98ce61022106c5b9041914b6954852d24891e4e2868792906b51742e980ed04e220d241fc10d165520d630c87a31dd5203647482ed13a51fde32a90208e971f7c809438d983213b46214295945a13b450b426584fe0a547e18265038a43120cfc74b033e0e32065c09701951f3e331866514391e264ec84ed13b90a5613f87530e8a0a54251875da7463d248ce82c1018a04923a9c27f218a3f0c087810920ee4e8a3a2c6c904cb09949d38b8d2745099616082bf04ca018a38fc5f50bfa268a380d3ef142100460018011041e3692372ca99032e240235fc35726e519862a584eb1a2a1c7c1c646079df212121d3c65509e60e9a1b8c7011ba104462ee8f7706e2044424945c5a13a0dec24745659a4e21ea263cff51ba1104e3fb8c4512de2f0a207c1b910910476283811d081d0b0e33c827f052207147e18ac912ba0e2c7a482c281ef31b42cb80f687eb078c9d14029802a00a41be93d686cf13cc5b8432d8f121f6435f42d78c9e0a1a126d0a11f7908ae2ae85650ad2152c2fa8b84844f0df45698cc4815b028c13c40998a1602641b340a383ce010416b809f014602b40adc6b30a0a089c48d40ad85ae027c05181cb038a010405691d50a12044c6b240ad85ae027c0df832d0cb6405c7a987b90a9a1dfc0df832d0ad202b426a8c02815b131c1a88bda81470b5c04f804102b6013628290c10d66093414790e701460134056415b85ae0104a0b855d24f62f140ad822b0ea50b5e02b82d7066f1acc67c42d7a02e1edc0208057229e01047a3867d02b6298c1338b8928260bfc16b83f51f6d0c2e30691510e6e24843ec4035a08600d482780fa85c31a74197422ba02e1efc36187b91fca196ca0640dfa06e324c0b54041808209e2050cf1b0b1a3aa2020c1e70142037c32d82e11ea20c2c80b87b90efe487402081bf1fca18141a3850727ae11e402b838f07ae34ec19b841303e20a44863822a8617028406f82e1202e1efc30287830616405c3dc85ef0caa25444bd902d13a10c2e05080df05c2405c3df86050f06239a170c0a101be2394844830b00ae405c3db85c521620b845a684bd168d0b8617682e08b8b243c80b87b9139e3e2c51e430ba112135457d40df81420f5c2ae8a9d0616015c1c785c50c0e268c95990170f7e1b0c306862f0832196c3db8f4722a20614973823901be1ee47f290ff1ea219543308ccf09e21d7481688350dc9198632d8f51202e1efc36187b91fca183495992e70c5e333c06f84190e8a1f3a303c9a10b8b015c185855d153a405c3dc877f01420bcc75886070a9a48742e291491429181e18590170f7222c42ae8a9d05e63ac432a948d00ae1edc05086070cc2300c1708afa8cc313ac02b86b3089e198417f86c70a1a4492330cd131229181e8a48b3e8b8b196c30685c48617405c3dc872d11a60c2c472818f11a10c2e47e88eb244223fa050c55d0616218c19181bf0cc21a5c2ae830b0c0e195432d90171ea61ee42a680a08cc3157419181bf0c0e20343308210901b15745f24661864606fc91290ec8617079c19181bf0bf6181c32d830b0a9a239418084d5169912ee25d8bf88c0f1984431827900ae0c8c30381c51596198419181bf17ca196c7a9854d099e2f22303c6070cc2194c80b87bb101a1a6441f8974901b0c8c0df927b21520842330c27903ce203433080570bf60c8c0df830b0cfe15343dc877f0ad20d1c1a88865042224a40e28acb12ce0bb459f4865a31244b2406c0570bf60c8c0df880d0422240c0e281cb0bf6196c80b830b0f7215343bf88650ad2147c1a88ae8901b0c8c0df891715a2451c32d902286470c8c04f81d5101a0962191c1d5101a428c04f8279001e0c8c46448d9825a0a8a406c8d9101a027c794480d91b22034007809f122223bc23382f105d224f432d8f51168a135449149119222027c46c84d51625012e02591449223203446c800f013e23bc793834726d224f2477c8d9013e133c799448586a2121246cc8ef11b2) (ReplayFast.packedGroup 6 0x37646cf9433195d07e614e820313de07e434784bd0ce227b20fcc20313de12f44f6832d10120e0484a84670d3e122c24685d503f23d649da835d042e03cc784828100610e0626489ea865b17244f989f70c1e186472d41f993de07e44fb429d8406290a13ac4d513f1080e13a829d040614048fa86af0b7227b42a08e53093650ec6e6427584a227e46758275227a080a13ac9f9040620240078e5919d6119c7938ce520ae176a101c20313d609d414ec5d91c02396213ac9f713e631748fa8f950b7227b45d385af1356183c2328e5b28423904729858b092e0cb43d88e57053a3e4c728420384061c844fc82518cde1022101d1f50f5907e64f48457087a39520a4c1270252005c0598f7481a7347406981310276321a069cd1d18f102e6069810f28461a1c00a85cd059e02e439a83bf016a022c0f6810320ea0c248228e61144e28645508ea68207141455840ef95420942069cdc50d922b24a118685002a173c2e682cf0172156c36940b98612411457c401580ae0b4400a866f017204448ec80d30aa21724077828903f2194434f810302d503be2e484b281a702e402b82d10222005407785ab02924764337820300aa034c0e99077036216a20a4c5090d0e1a8c2d59325257a11ac02a838106f503be07780b902221c642828275024e0524094427580ae12743bb849d04e90e06202817083f319bc1d78516822302e402b82d1002a19bc07781110d121a7c0fc83af091907e602b82d1002a19bc0fc8111817244e438c805705a21a1c00a85c901de02e40888e67056e11ac28080550d460dec1ff943e850726644ed825f144109d6184905b0b1d0446077849d0172044486f943b25e2296a088c05707b503be05c805705a2005433780ef0d121a7c35782970c9e123438c40ef81de02e489c871881df015c16880ef04ea02e43f8811100ae0a0c093877684eb02e414b4241a8761502114d1b9045102e68ef9423051e015c05c80bb015e01fc0418bbd04ea0e0440440eb84e2430c075824081730a2c02b82d1002a19bc05c86890d3e14e416a906e8a73005402b82d10cde07e205cc05705a20054145828f017219bc8c2811519c641ba05cc05705a2005414580b88983032482a40b98b9219bc088861723be015c18484c114e9005602b80b9002a476414791b9045202e402b82d1002a475405e80af0d0e1754653871908b6141429c40158172015c00a806f1b0600940938015022e0f6a054c99b133226344c880a9131d1dde184858f09831304289438189820e044cc458f9eca04f40988c8c825f0bec1c4411193d612dc4f640ef828a24d205cc0b900ae0b442ea80ef0eee4ed4097828f01a61e5449440d3851201540e280d315b604446568683214d04be07780b90eee4ed42ea805705a2163c1b98925052e0a0c093893722c60ddc18b812e926f17549da89250f2b034c49b412f8872115c6798e0b025e1e5249bc7a10f9205c2492c0d30516044c30b83770d061a8c1ff87a08b1f175402b82d1126e0a5c14181270b1e458c1bb83171249163e138858e926f034c02b82d10516508c089861706ee1a0c3518cad27fe163a3bbc0ef017217543bb849d03be03bc05c87771253015c0df89f113ee26ac4ea89f305f64fba120c0c904811dde3bb88250baa077a3bbc7fb00ae0b443bb905b06121c6438486192806249e1a58f14904b477c805477780ae09c43bb82970506049c2c7477780ae09c4a11858f932617544fb89ab13aa27b4288825f260d08164fb89d50f8627ca077c0b90b1e081407747098d5e3d3a102c5d5276a0dcc30c820514be33d22c7c05711ae27dc4d589d513e61456178819505f61f0a274c6550cae283a1b9c4e90a2228e207fc9b302362862077c0b90baa015c16880ef040624a402b82d10baa03fc10183730e323d3c24e805707b650ec09494470a7d0dce24e80570946249a101c48f0926191c34f868883f324a434440ff929e015c16887190baa1abc3448649052d03be05c805705a203fc8a3892923be17540ef87190eee015c7a780ef17ca235c4fb89ab13aa27cc178932881ff015c8a391df0baa077c3bb882514de235c4fb89eb135627544f984f5265102e60fc80ff19c202e402b82d106e612cc2bb820289670fc414b857b0c924ac21b9cce100ae0b443848203a2761c620fcc0ff19c202e402b82d1051e080c3ce93b5014e07f41b981f88407014c14586850d0e329c86541f9861209c430c940320b6264c7428ecd04063b8207fc057017207e489c93b50b1e03fc1b9c3090c3212cc82283a281ff02e402b81f905a244e4342856b00ae4ed449b837306be145449e803101fe0f6a49ec02b124d24de9da8f9b124f049c1ed458f86121864a01858e840b417c260860d143d07e602b828f051602e416881f90d3a1abc34386830af60cfc2aa8ba50e3107e6029828f00ae0b440fc93e50c0244fc342856b220d07e61b0836f085d02e605c8f9f03f2015c1688205124e24a40da8ca708ae51c48734927893a18646379403124d24a63578718924f127402b83090b1f416c6de813d19bd02e60fc820503a2072405c849d00ae254c30c805703f206d410281d1039202e4168940314e22094184905b18ce1c643e791a70d5e24f4854420583f2015c21182050612163c0a289370c320c24a01905b1b7a3c5424189ea8b1f))) (q (q (ReplayFast.packedGroup 6 0xfc67048c011d7d0d7e54a84ed1509099652784ed14a506ce33982cb212a099207fccad06be458c36080f50102027407f8e0904921b040d981f5178e4f220d9d1630d8203d404083f11e761a040d943f1a2c61b0407a8081013a03fa1afd1630d8203d4040809d127e03fe3bc80fe83eb1e740fa81b30b9e015a0fac085015e02f48e380fb26e60d9422f41b3813a180c0e6890703ea1e74877893f07e215fc087836506be015c2ec803109822e540d9904d1fba2afa29fc50902262c9a29bcc631eb9114622880fa83af199c0eb41ad85920b640d6903327560ca2262c4b1141d0fbe1f78c71208e0ddc4bb91f12271125e77984971ddd00460088b20891f079c83343bd85be1ccc3ef92a30b810dfe02b8308854b015c35a429fa7ee1bb2131c1cd03a908de1658014841f1d147e1420385fe17020ebc18f05fe487a0e7c5ed03ce4b9a0e3c0150d15065e48a89de8207193c323885281ff073c0e3803081f3347c14f8d3c81a304947c78122817327543da88d68153015c168403b93ce0be44e9400da00e02a405c810301a2003414d868f0f2a0ab42c58237110a1c0c38286d10e36075c09d8002801b034405c80a9008e3dd434780b3054a0ac4006864b23c2008a006d007032e05140238f75017202a4068868f05620a94057803b001a125408f86511a0a15b43d6909e801b03440cb803b091e401c0a280471eea02e4054868f05620a9405980b5020609740068125005619442b681d301f21db411691d70d3a48da07cc0a901a2065c34780b905620a94328856d001a174a068c197028a00ec054900701f20a3c06840c38cf2030a07cc197028a00ec08180b90536401c07f8237110a1c0c38587050da21d5438d81d71ad635bc6b48d21082e418424a80f883af036c107907d032a098a07fc197028a00ec08180b90152401c0eb80ff06fe0ef41f28202877b3a9415681351bf10dfe7508135055a37d2101c08f0db21dbc11f40ff81fe34820ebcea3055a04d46fb4197807602e4006819701d23dd439a804704061b4c29b8794832f075c01d81970989075e01d81030172003421a81d70da6065e1e091de8077040c05c800d276a01ac1de803b098a075c369403b80923dd405793b5077a01ac05c80a9001a00ec7908f17026a003c6fc82ad01e63a942c48ba1147500ee08180b9001a065c01d81d78c5a003c520403ba76a0ef408180b9053602a48038e831ae214fc0d1803b046e075a0cbc28f0151040e05c829b0152065c02493b500d60ef47ba838f015e039c0818edd1dbe3b6415282b1055a04ec20b833f1d1a36ac2c480f301f200c424a81a11ff9065e05c800d032e4054073907300e21e54101837f098a0efc3698537801e157c2118a34898b04ec6dc437f8406401c09d80030e8e36d2101c13b1b65065e8038d571dae04ec6d5873501d23b743a38ed881ff0ab469f40b9817203fca1981030152003407f828f05a2015c0cb926f01720cbc803869d046250cc35982031a42083c54041978152003416880b9065e1a7480380ff051e08c4a1986b304063484081820f0dca010407188f9032e2a4a081c1351bc903fe054800d05a202e4197900700ce1acc34790df029234cc1d48297008e3dd407488df027614dc6dc40b9a02a41cc14b868f07520522054d007027604d46d78deb23be40647f6879f01ce03a47678ef125f202a477783bd1dea05d46418e90801b401c00680ff01d2131409d8daf01f202e4a0d40ff801a3dd4022813b1b5d02e60c080a99abe3bc477687471ddd003605c800d093a3f242e6866f200e1a243589291051e019a006c1030b5e02e433790070d121a7434f86af0d624a44033816d0e6a405405a80e9046203fc16590df001a136c8ed8e61015103fe08185af017219bc34490070d5e1ac494880670e6a02dc05a869f02da03d4022801d0c3e1692054ca2b01fe02a49688de4820702e42c1900706fe173435191df00e21a3c07382ad0b1604ec0018dab0206367a2c5c13b1b450dfe05c8583200e35c4741837f1dbe040c29fcea90b1604d41568dfc86ff40543694103834600ec9fc40b9859602e2068ce811cfe34e43a38e7c81730dfc80386a30a7e50cc0228735202a02d407481ed01a2040c05c86710d0a41d42c58e61026a37e46ef8de502ea37da05cc37f200e14fc068811328661a2464580b881a3401c1bf853f202a0a2c3518735016a03a40f694331a420344022828f0d3e1a1c341808b0b160f0419f813504062f7c6ef8de51bfe083c0d08f908a7f1a3c86f816886ff401c38c86af0eee011c24e8f75265602bc05a80b301d222c429f8fc1051e0a24347943b0246125433892f306fe128c3d6c201027623fa3bbc7190d5e1ddc344941d0ce61a8c0a4868f008a13e455847778e321abc0a285470a021a143bb868f008a441c165921901711dde35781450a8e140429f8cf11f821dda3cac13b1b3d1dde85f80fd052d1c6637592908da704ec6dd444d927611340cb8b828d9304ec09f8c7e8d4701c403791df0166005c091868f826a04ec6c4458b827e04ec09a8cdd1b7650cc6fe45398d3a09c481d8f19045d145e70684a8809f01540279144881b01fc042840c898f04d409b8ca8896717d45ab440995da13b457f43db898e49121aecb7d00ad0cb61b48f9e853b461c28c84f90fa9080e09a813b027e) (ReplayFast.packedGroup 6 0x11848fe8555270622f49d382b3007d002601c9007006e1b8c0ea802307760db406b80e705423254004869d0d424b342a380ed1da239dc75c820b1aa900262bd921b1a5e00240f54039806e0754011915500723dd406b8045084500e602f8a3a806f011c7ba803701d20f0201bc037008e3dd4057835b1c1d00de3139155008e008c01e803700723dd4168805f8116030201cc047007a09e451d4037806e0da41b283bb0c4e4554011838f00720a7451d4039808e3dd404580b7016602d48399007007a00b4313849507aa00e4756403d804a00ac5da4039807a0a3c02f81e70072133c502405f8f4600e4504808d00be3a3c1ee85291af205d46a340399c86023c79c8dc300723602060c05b0009023e75a8f3d0b1a3cd2046ca2d1412017c21e8a4080bf3adc2c48f3680b750044a440498c1e183451b403f8f4603b476a403d86220ca201bc04723ed008e3388023002e11cca0280f301fa194414b856f2401008e3388c8b2836423434e8023006e011c7ba80b30596048a01bc5810af60db406b80af1f89008ea0e8671211a1a7401183c706da0d941e4842b08ba02bc6458da71f8a12840d7857a80470f1c1ad908d0d3a506c92584ad0af60b2c8d58e0e80370ff422c850106ed00167208005027e32dc00d8ddd025a1cd46d0401b803604ec6d0401b827e32dc3cf80059c820014059801b1d22008c09a8ddc8037006c74d86a721c23a7a011c0fd2325006e720801b000a193432480b3026a008c6ee401b806e3a5400d8e9301c234f401e81f51d320f9424a81870e9a1d64368805a806f125400d8e9303ea3a6465b8e95006e0cd41a6401b83ea3a6400d803f000a192432784ab000a192432782b501fa129201fce411d2204fc65b8049027e32dc0738e8b04720cc469e8077092a001416f81f51d3202cc057813b026a36846ee8fed1d2a3d1402f83331505006e20b8e94800b39041858e9501c234f400d81f51d3200fc749800507ae0f74a128e96800b07d474c84171c82038469e801b05be02cc11f876b0ed23ffc3ac86d1114a368402d8005070a125424d829480b7038469e805b1c8100fe72080e11a7a0b7c0fa8e99019a0f9401e823f0ed61da47ff87490da24fec060803f011a377423c8da102a233c202dc0cd011a34440aa401b83ea3a6474d85311d363a541988d3d1c8201dc02f81f51d32106416f80cd016e006c02d876708820f5c1ee83e51d2e4ad4749401b833e07d474c8419027e32dc0738e8b046a3a2400d87690eb21b440478e9706720f741e6408f83ea3a6419e808f180239c219ec3d707ca0cf200dc2df03ea3a640668441088a0f5c1ee8e9d00363a5a19ece93067a10c20cfce9f071a3a2c073819e871b01dc02f81f51d320b7c11d862b094e390200dd1eb08621adc2cc801a86633904070830b827e32da16fc1f51d320e6474a41559d2e055426e8e16852b018c6ee41f581d2067e65b813f1c81063e32a85f50f8d05de2a6809d082210d40cf40cb8196063c34a8699216a05dc3c481f504be0be40f9860d077a18fc90242658cd60bec3079204831f41e418582df031e19dc27591ad222e032c10082c904fe3f0c35e91e10ea5063e14a80a304ca0c2c0c7924686170c2c16f4265852a028c16f82650617316c02b426584ca18341f842df852a0b7c0bb90b52826433216fc58b052a003c065869502ee42d4866865d0cfe1ee43df87b71fca1b0c7a385c70a5a28a20c7c0cb078a0bfc14a8fad0fb20994396818e852b0a5483c82cf1f7e05dc0fa8057109a2d84275915b0c024c3c52b80cb0d2a1a640f982df07e22bf42a6827b0c320cc46f991cf0b810b7e06581f300ae2134275915b0c021a5434c858b219a2dac13d860b0b820bd437542738c1a1a5434c82df0b821ccc31e87df22a1099661b84ed181507d651484ed142505de4e484ed1389032e2759117177241e48d6826501960324063852307a2114425c40cb89d6445c0bb8bb920f207d416491ad0c0a1b04065814b1f7507d6132817703ea028c1c6854d0616099420482ff04f6199c349869904e60504807872f0e661e343ef847b1f6e14ac6034273a22e41e45dc809d04ca13ac34a816f04ce11bc840827307963f9c51d41f582ee445c83c8bb903ea09945ff85a4878b2c4459e426584ca2ee21b3c2cf003d099683c88ef02ef05dc13284ef0c5a1a043db8f4706ce2f3422f890d0cb60be48a883c48d03405c5e6462d82ee099430284cb222d187e80b82f90f721f0439687430d820c6c12e81411ee23afa2d2cc0f09da30ea277d11703ce2f341afc60509950c2e5a184ed169d09960bb830b04ca4efc17c847f123a232c1af860d150d11fe14d827886172a242768a9882ef2ee488b907901fe05dc18584ed141d0c2e07f8a2482ef187c88b907909d646b427786950d261a6485a9045061613b44e4827b0cce28a42a6860d22a20ef43ec81f10efe1bbc49f847f02ed0c2e88b907909d646b42779045216a187c04e93b90c0a1a5434c89c50cce09ec01a8a130c1a0c2c1de85af0b6207c4866893f1d7e19bc0e58fd10b49187e88b907909d646b4277858b935e13b44d944ef813a4ee4339870f04fe0b2c0e28415060e0f4c9b94367a7760d9c5b4445f88be2acc596445f89da13ba1f8cc0d09da30e2127c54d0d2a1a64681863f0b8100d61f8824f0069)) (q (ReplayFast.packedGroup 6 0x28aa0cfd30f02ef12dc510403d85d600f205cc0b90d15035601186710536035451589331f9228540bb804924ad05de7e48a390ce23e8c2d7802314661f643bf86fd2656281a06ac2fb053603543da88e71f6a05562648a1481ab28cc32a850d08de476c86f84e3232a13fc5038be50712239a05cc2cb1f92507400a403f83d6015c4ea815513e205dc0df89f701aa26ac6748667033e005401f941d0b5e520c4fa403f817203540cf80151f6a00fa0cfc05713aa03546748177017212740cf89eb022614247da8ff9108645a46f5419f88f200fc0f58177037e05544fb89f100ae275406a8ce927de09444f940d593ee05dc0df815513e202e40f588090ce6489c165827f25be27ac2c98105021e04244f986d508c6067c3a980d513d213cc30389f4833f07ac16580b9244e47d401f417793ee07ac387819f13d205dc0aa89f10bea26ac333805713aa33a40f789f50c1a469c17489c0833f067c4c98155017207ac38789ab0cce015c4ea8ce913e224fc0f8925113e9067e0f5870f1356015c4ea82ef04be4a144fa4177817213cc2d589ea82ab015c4ea81eb02ee1c3c4fb89ab038e27cc0cf899302aa0bbc132419f83d602e40bb870f135627dc0cf89eb00ae27540f780ff0c0627a427985f7161e27020bbc1eb0172067c02b89d503de07344c981770b5e15cc2e489f72276032ca0187aa82ef20240e480b903a205dc8b7805713aa07344c982ef03d6067c4f581ef221227a427985ff0d361d0c0aa8a6882ef07344c981eb0172067c165801502ee507406589f700ae27540f78ce918e505de0f582cb038e27cc4d581cd1326015c4ea85af02ee27da0f7c0b903d6195432b89f113d6067e7cf8f571bd215d410140b9817226ac0cf870f03d502e602b89d511ae07bc4f7819903d6199c17d81f913d608144f6867108ce07cc05c92771762143439e863b0a2d081646b81ef13de015c4ea88c50f6907e602b89d511ae07bc4f7819909e2195c11981f380ae275417d829b11ae07bc4f7819905e207ac4fb82050bea071c4f841ef83de27ac28081eb00ae235c4ea81950d5e0bc42a0850d1e5e3f044d541ef83d612dc60d89ec833f067c0f78c6b13e107be0e68a70833f235c0f5819f0b5e07cc0f789eb03f2080e165828f002a07d6890869f211907ce02b819513a907be02b89d5033e16bc46b8b250e7607ac93b805b1355067e02b89d511ae065402b89d511ae0bc40df81eb033e07344f889f5260613c427b89ef0e1227a20cfc9f7033e204a0f5c9f903b227a402b89d513ea17c40f588d705e213dc57841eb83b227a44fa85f113f2079c02b827903d606fc0bf87b90efe48744f8826302aa4b9c4fb41eb83b227d44fc81e703aa27c432d8f51068e1fec1a541d980ae27e40ec8a6b132627dc0aa81ea83b327540f788d705e209d44f789f904c607644f841ef93f207bc30280ff13e202b4007817f0f7e27dc3c189f483df264c4fc815503ce27dc0f5c5f925ce27d20ecc05713f2157437389f70bea23240f589eb09ea076446b41eb93f21ffc67541d99382275480b87c10e86187c0aa9028838f17240ec94350d3a42342e4866f03b250d434e81c683b326ac33389f7033e015c0e689d502aa264c17d93ae833f18344fa418784e23b3a0bfc00f202d05de335860f05f615920bac36f0a0e31ec248415f934a135c4c9415593ee205c4ea414187f22eba096c4c1289502f617980bc81e31724a3b40138a0e004a074c63126be1e92073c54d0f95038699f88b5086a23aa011c5cf0045035e3068784819f015c9bc40cd9dde0e8466340c18aa615fa05ec4f70bfe1aea05bc36f06c6175a047c65f06f90236306850b0c0a05da043c1f304e64682042c525022a2abc01781c525e901ce3f78e6680bf079c7a8405b8ce64ba2024c04920bd016666e8abd1cc5011e17c88ca807b153c30a803c807f0e044f7403d8be607cc13d8202807300e48aa8037124600e48aa881f000a016c05e80bb007245543114039806e002424a838f035600e42c188fb0536016401e8081010601fc042801d1ace33447628f0b1e0a38cc0679449083a1d447ff8f8901e237c415c8ef502fe1b8201ec0390aa200dc0d586fb11f500e601b910f233a02ec49140378dc60754011803d0b021a848be8a170d3a15f42a9864b148200dc01c84af284e28b40a0896103aa28242798657134a23a417991b508461bdc082815e807b008c37181d5147e290413b8a3b0c16153c01b89a5141200e41a3836d06d20d6c50b8657007a23a452081ef0796436c5618a2c807b11bc0ea8a3f19fe13fc7e294271f1e05044de895713a500de01186e303aa47f4a3a8603068e0db41b48551147600dc01e879d109100f60438bef03e228fc5208a09142e076427987990eca0fac1f683cb087a436c51640378c06463c8a24009804600dc0ea80090073020c03f80390c0608ba01cc01d00fe020c8d4807310a9002601b90070012035c07382a106b61b8c05b83d50776075401190e124d200e407682d90752035c07380b3016a0a5ca1992190af61a7469840398f4635747748ee707ba2822004c009006e008c2be84610c961934322855500724de416880450e6a42ec08f80b528b2414c1634039806e160434e80390e6a108a01cc0b50166039c19782d90621002601b81d5004600e4004857d0b02) (ReplayFast.packedGroup 6 0x29626380a48107007403f808301020b6c423883881c319d423840bf8b9e44fa052cc97027e374a02fc467094a017c255401f859e007a02fc0fd08e600b400b805f225102262399198810b15d48c0405f8ca215ac2e2401f8d621a4402b85cf0d1a192432380a51236017c8b58fcd003d017e358805f1f7e1a4402b85cf0e0e05d4052885f0d1a1924149891b01c252242d781471e9e4f8c5f286eb05ea1b3416e401f8d62425402f801f1f7e2d8434880570b9e1c1c0df8175017e02240528a1b2912295c48d860f071e1a3442f85af0c8e0214280915707b249ec2b3850d248a1f74361863104ba0cac7c9811b048a3262070c02f056a2b22052c707037e017c3588175017e1a4402b85cf212a286c38381bf00be1ac40ba80bf0c1e1a4402b85cf0d1a19647df80a50d524fb435540a58e0e06fc02f86b102ea02fc34880570b9e1a342d78647212a02942628a24814b183c02b8fcd144a1f74361844317a1022638381bf00be1ac40ba80bf0d22015c2e78fbf136901961a384eb0916032a02fc6b10d2216bc00f806500ae1c1c2e781bf00be3024044921d1821022602f801f00ca1ac43488c130b5e1a3432c877f033e304202fc707037e1ac434880570b9e1a3432482931f7e007c42f80e11236017c2d786590c8e455c28081a9010a3f341a3856724f60294286818901f22c044bf8a9b01122f8207cc22b0efa3d1c07c418996122fac4c38089154903e65b086ad05ea0cac12e8189113a3e0c07c8ad909ee244a07ccd5301f20f9c59841a98d6242547df91e481c3007c51384bd00bd019625b805f8d62425400f8a1c808f011c0f3867d21e6019402f80e117323384131866d176e17cc49c40e1835243cc07081d50a02017c6708263039207440e3848d224e222c63d41c78d2e079c1478a730dbe183435992aa835343cc070805f008e079c46485ed04960da48ab846d04c6170c94f40e180be019402381e701c223242f68bac81c3019487980e1282e0962070c1e700ca017c35985211759017e879863509ae33ac032805f06d2455c236846b03aa130c4578e0e80cb011c0f3806501c2130c46485f51861038603284d719d618d487984c30d2e079c80b87b90efe03845bf82f1030625c2070c8af0d2e02b40f382d903060ad44b881c505e62a3a032c209040243cc032850101c21534056829b008e079c32988f70cb6405c306881525661ee43db848f0efe3f940e38185062a06a468c420981c2011c10481e7008e43cc07080650a0217bc46484c303ce194c32d90170c1a1ee43db848f14a21dfc16981c680cb0384023867d00ca08245db406581c215342f7804703ce196c80b8af10c1a3d443dc87bf06663f94361808d07c60192199c66d05da2dea070c54d0bde02b487981e701c2196c7a981bf0b560b6449540e18bde011c578405f89863092023c3350666017c34a81e70cfa4d8432d84b50c1a038413c8b79008e2c5a19ad41700bf19f419c805f158a451c19a833d097e30944b8836f09ee2f4a19ec9f1129a0dbc5c94335808219f419c805f158a451c1a3913900a61a540f3865b02fe1ee43bf85610ad215240df83230bba130c19a405f86720cf432d805f068e451c390433d86721c848a385b309ee161c1b787868673130c15088dd09ea282a19ac6950082017c4a3875b18550cce199867d03820a840654333a82e032a198c1cd05210c461748ebc8617265412f89d685bf475429f42b98caa1f4215ac501241a481a159c5fb0efe13cc1a8864118b10a862348fcd0cd10a7e0e28230853b0734387429585fe48ea144c347257909de2fa8176830749bc8bf92bd02260a240c142758b7a05da139c50518f9094633785c91f4508fe1658902846b067414f417782ea27940268177137505d60ba8a41261e08d4510404d846a013451041559246154437d404d82ea290433982cb04fe013451588290d1a1c3c34f92df02aa08e623381af081508d602684bd145505d681e804d809a05d2109c38f06e5082e2798484840b16f444d40959fb20252101c5091715038e17780e283f315645cd4013a3d2004a0f9c0270e45071e2f78642833f17b4917411d8c322102022c0451775038e2fc821281ab17b439b404d809a4d94071404d809a279408e819f142a03544dd81c70b7229020e3d1bd033f047402689e502ee50644dd411d823a05d64dd804d02ee279208ec2cb148204748de4163838a359208ec2cb1f623fa4520404d823a246c16481631482047435980a3015228cc67c81d504c601320b1c11d059e246a08ec8e70d6620a407181c7020a4c3c167836700ae28e47df8f950e0e1a3452b85af0b9e06fca448647033e1ba45198a150a9602147e689a30e3e29cc503856309ee058a071ca41237a29047f48a4101c628cc020817f0f721dfc007865b147a48747a881bf068e0c8c793850721622ada071ca4101c6079c80b40e384c6268c07181c903a2194c47388290f7602f4503860106de05d41e9811c838f067c1678073142905de06a81c71429035606a817683d7133401f41c7838e28844e882e90901071e0e3819511ce06747d88a2a838f07ac0e38a1513a20ba41f041eb83d6143479782e913a107ae0f98a2103d6285406ac4cf1482133406a803e83d70c4c14d94550d5e07aa0f9c9d103df4e947d78c5283d709e452041c78992)))) (q (q (q (ReplayFast.packedGroup 6 0x38c3898f470f22340443841af824a052c0a6807900f60bac171872d0e761cc43cb87170e6608440d78218843b01e403d82eb05c61cc438b807701c605da10cc07700f6231c0718882842301f403d852f063a221c88c8882835f01f403d85f30bce18e434d414d821e049c0d7814d02de07f60b292de829b06bc0a6816e835f0bec36e416f90b20be442b414d80ee01ec1658d48821f049c0928077192a3d5492c81fb018a053426f87b30ce219cc337812b103a05bc08781af0d4e34fc2c68d6a835f35cc6bc8d25093e144a0b7c12502ca05ba0b8c60f02ed049e09281711eaa04940b88c9500f207ec0fe80c9005e06ec8cb9261103a06bc1088fdf00f238e4093850f047108467ef8c9500f208442c686a71c3108467ef80790d4e38d20d7ce3d1c36163471d417180f201ec7148d09024a0fcc7138531029701e403b807b10fe272442291350e621c5c07188ba824f01e403e807b10fe272442288b7226a17cc8df85e4824b04940b886c100ea00d49dc8605195a052c48b812709be0f4c1838683084206bc556412780fa01dc6b68d7b0d4e1a94093860d043e221a093c07900f621c49bf8882824b084427f817100f201dc03d821d048a049c69493cb024a34b2093c211043a09140b8807d00ee01ec0a582191a9e44446b68125824a049c10f4245819601e403d88931392283445d85f705d244d432b9050843b221c10e887e847321f417c886e84570a3c183421182e23ed4115814b08d213fc03e807700f608446a78d0b203e41d44b5905d1a8235d4064881d0cde4f22115c4ff02d9084610c8210843f0be443a421d824e21e20b8c07900fa01ec0b8809d024a049c443887500f201ec89a87310e661d8c3ef86ed043a43ec4598fb50992228210ec09d0249086609284dd00f201ec26f8127110e21d4921913505f222cc399874a842301e403e807b02e321fc45b88bb22321e6c39991351391049e03c807d00ee01ec67b875f200a06a443891351105049603c807d00f621e444c889522321e6c399913510d9000e0ec807900fa01ec001913b024e087c0928e2502ca36a409d8e44824b1abc656913b043e381c03c807b19fe05c426c84dd284a147428c81251b8e388c03d80791c4208447e49157103a1864715849b140a16144558891115a120c23e82ba842301e403d86d7026e326a0b8c5050d5e1502093ce0700fa01dc03d81271a12111c6a684df09ba490c6a893b11a36127c43e88ab10de22cc45682e905f20244306824e824f1abc282854100ee01f4093859f2276087410c8d59040214a40a881711ada1c7469a417189b6094c8b386730201049e282816d0d5e141426e8540821f350c6bf858d1aed000e89d810f0006049c87383fb0806101464f416fa75a07f41408296824f043c28281710a0a1abca1b8943104d000e08785050d5e000c87387c90a8d000e9959417021e4b7c2828077024e05bc00190df00ee08440988d228423120c40841278a0a50dc9e992df228251c400b83950752049c069410f8d5e043c67c8210821f08ac089810f227601f403b807b04720ddc1be83f7080a13446a742398d5e15c42bb941d046e525c345422b822608ac01f84cd102108be1d6803e845714143578e030422113c1e142118d5e1414701810f203605b42a084dd00fa01dc69a813f18e90826419866726fd076600f882e838f46fc88c41a980fa01dc03d8cf7222a4462012c025005a051c25141759e461d3c9f8415785d2271207cc15702ea028c7ec80f902ea028c0bf87b90efe003c0ab85fd064606fc0c4c569068e451a07cc17502ae03e40c48057216219b20c4c17501463f640ab417582ae17f433e81890352003c0bf87b90efe044c9bc81bf02e906a60c48157040219f416892f6831301042fe865b001e080436f8e3101f22354020817f0f6e3d1c07c88df11a614ac9074175851215a20abc175014616dc0ab4175815a055c177891e82af003c06580fd8bfa232207cc151008217f407c82f3001e06fc464815109e20b6494889dd02fe1f043a18c9102ed03e60a88041001e0bcc2fe821109e2405c3dc877f243a28a206ac6510682122a066c30316c502de02582d12272013c025827902ae0c2455a8eef019a0e648e48ef080db199c06a404f9f6a0a82025c04b04fe03f48a3867908ce06bc45f91d3023e360c20a404b9f6a01b416c90b104fe119c191804b1eb2013c5de80b6809f013c07e86190f46174ca2e8bb30e5239ba025c06d01f242c433c84670d42012a07cd0b101fa09fc33c8467224203e489491e3264a1a841b5906d12123c240c4406d84fe0a5c07e804f04fe19e4233806d0c0a478c0ba8fcb038e17442ad833f1e4e115c8ef81a8838f015c13f8bbd107d06a61cd803e82eb09fc03691e30cf21814350811304c20d12036c06d04fe48648f140b788ce41b436a406d921203f4027827f0cf2119c08f817500a601b419f86d506f600c40dc893f045e32ec05b87a103b105d616f8f27009e19e4233804b054a2b72025c175009503f613f913304fe478c30181cd12122cba027c04f0c0603f413f91e30ade242433d404f809e09fc89086790e1e360c11c404f81fa09fc33c84670d421a7c28385090912478c19f818919ca4c4402785c48313156c5d181758032103a07ed0c90d3e3f02036c6d707d201b207cc3592251) (ReplayFast.packedGroup 6 0x2c77281f90cee4ed400c827f0dce29dc15693cd0b4e43843d0842d201a006c05d80e305aa023c8c080a6811f192c13f80c28017002c2ea808f0596506c481408f84fe023c14b827f0016006404882b1067e023c02a9181021e0dec283816300aa015c09240919f86023e00585d504264ed453b8019001617549da827f00ae0ac4147833f0c2e4a54089848709121e841ff90b919761ad4225845301aa14e40dc829f011d002e9da801900ae03c408180910552002c147812680174ed40788019020602441548057001615bc093c1d50c321e8c01d83a2801703c4048827f052e4ed400c810303ba015c3ab82b103921f940054091a76a03c400c8103012229da081c2cb10c60e7442d80f325bd03c62ec85750e1d030e98c8296803303c416580190bb2006409380f1059609fc02b867701864de4081948703c6165c0a540e3867e038a0a5c05304fe015c5de81c282070b2c02b8677054e176c4978551201216b2071cba50c2d030e0a680f1024e0064061827f220619dc2d782cb00ae0cfc30b92c103aa20c452385911efe040c30482f501da05dc4f38aa9070d030e029867700ae030c55c81170aa24dd2061c0530cee09fc086848701860b1c63686d4818719dc13f85970ca1006600c93b50149029e19f805728ee4de430b9295174a18144844019803219dc09380f105960534373921b0aa218045914019824e03c416593b504fe015c00c8c6d0556030c0538cfb02fa014c06940c3a0de015c636829700a604347e2814a80334ed43d0812701e20b2c13f814d00320b1c061864502be009c015815d016a0324071814a82bf33ec02b910304522c7c191880e82bb06f40a5918f03f5052e9da814a803303c413f82af02ba07a4013802f036e41bc00c415d81e205341578053059609fc05d81e102fa0cfc5d28cfa829b049c659414b80420292093d3b501e20a3c0694125a07e119c0238834821f015402b80271ed2074c302877281e34ed410b40e38cbe116a048c00f1495023e490815e803300ac00c808f258501f626b80ec80f729648694079885607fa03bc6572149001e1a382de800701f40018077062609e4003800300ee0c4c13c807900f605fc3dc872d012101f60018077062609e403e88c102fe1ee438a821904c6212a03ec00300ee0c4c13c80e3000601dc189827902fe1ee439680f080ef000c03b807d0cfe079c001407d8cb6000a03bc8030f723f9403e8b1910ea000c3dc810f0e2a01dc03d826305b206fc42882eb042a17cc463410f8006098c3968875024a043c419412580f201ec17582e504f6219a087c07900f60b9a03ec7b91fca01f403d91191045038e001807d00f6488c0bf400782fe43f487f400383b2200c0018007021e0bc403c8077032a038c41992770e761bcc0b0815d09ea041489c883c81c7001c001882f0596038c2dc884481c7001c001810f00f201ec87c86f1200a44d441b4003821e065408782f100f201dc001816102ba13d408291391021000e37b874100061fd493b810e8007043c1788007105e000c0ec807900ee01ec339817704be038c13887170e7e0c6c17a82cb04fe38b487282c0821f000c3f14013a126004a03ac6552451001e00388c7000e076403a80f180f201ec43a9135110d01d6003807d00f61cc43cb90ff0bd2207441780f11185001e001807d00f6001c03a87eb038e049a03ac07900fa01ec278807521f21bd43788797200a4464048d13510e101d60ec882f00fa01ec435888305da024489182ff02de0a74440400780fa01ec08791190f361be43998125024e01d400341278006076403c807b0fce44d43f44125824a20bc0ec88790e1221fa092c07d00f644643cd8733105e01e489a89c90e1221b2087c1d9105e000c03c807b0fd621c444188b7226a1cc439987630fbe4db440e8fc9111e043c3848894821f01f403b84f726d501d603c807705e213dc0ca8160800f076400187e909ee17c4417807d00ee01ec88c860d03521e6443f87650d5e13e460d910b18fa21f421a88810cca14f42a68792800720bc0ec800300ea0b2c03a800700f201f403b8d6303fa38ba03ac007024a01f403b807b0612043c03a883710ae0bec7648d6d10ea097c76d8249206901d60928007021e0c2403c807d00ee01ec89a82f90e621ccc71b8d6d0e2e1f7c0b28db71cba052c6a9812700e9052e03c807b226a1ccc3ef850d02962184376938b10b9052e03c807b226a1cbc39382f90cce09ec46c410f80f220ec435887f10b20bac17f900f0e661f7c7db8d5b0a1a4e2c43e4007824a01e4087850d000e052c41d886b10b20bac80790251aa5052e003810f0a1a049403c807700f601d43fe913526fe1cc43338717024f038c433407580f201ec1048836800f001c08784dd0ce601d403c807725be0424165827f0e1e34ac8f98e0f0435001e08784dd00f201ec003812705963872093c86b00f201ec184885905fe387a003c10f09ba1ff4286807900f64dfc17c86630cce199470f830903220c3412b8e1d1c2a0aa40038dc6821f04940a5807b021e05347238127033a21aa093c07b029a043c09380771aa205940d792df0612216417f8eca835f04940a6807b021e391c0d782f9043906be422819d10750536092807900f60534422883b106e44d4396873b1c9d05360a6807d00ee01ec0d7886b10ea)) (q (ReplayFast.packedGroup 6 0x9c0a6817f0f723f943bf800f0aba194c3fb877b141a01b467f8a13223648741ef81bf21ee4d2c5de81f1140a0a140554033804e05340bf87b90efe003c3298323037e4874019912d0ef500ce0138323001e05fc3dc877f037e487434c8062805340548038230804f02b401380852292000c007817f0f721dfc7f2827f06ae00a42f7854d243a06fc14b929d159100a62678a12804f021400191490cfa02b40078029006601f404d8027000501f60018085229219f4056800f005200cc0c98605228a000c0e58027804e011a019c38f04fe0a6c30283d7040215740a8850b013a0c1c1cb82c90176113c7be93b9044200c414781a1053e24fc7cb903b2796407c0dd816d09be034467285d30266026403e80330dfe024a05dc2c906bd02666be8cf3006640c203ecd7118ee351412180d9017500a60429149000605fc3dc877f001e18142ae8909005206fc90e88b880c72cfc4b38f8b182d009e83681170441000e00180a302fe1ee43bf800f004e026490e402781b617d40138003014605fc3dc877f001e0a6c2ae867d05b24ecc1e782c9037e50b40e98ced231615a400281a1036201f476285d30cee057c84c830501ba1c2c3aa80df0c12497c03140df82fe1efc361820502863b0206ec17f0f721dfc8c5829b03b5036e0138003014605fc3dc877f001e026490e8aa6813306fc16c402781f2000c051817f0f6e3d1c2ae808505b20f3c01284a303a60bd41828303004e322488e804185921acc9188de309c9009635982d9059209fc195942d09460af482582c48007000c0208275015a05fc3df86c3004a21ec0bb4025815a05fc3e087430f7e1b0c00180f90a5203741eb8085071e09d402080df032205dc7a0825f0c2618440cd8441021e1d9c3fc80248083000c056817f0f723f944f18177129626fa001c0df0aba194c04280030a5202b40bf87b90fee26548a480cb02b5000e4c88041131e09d406f901705f21f043a1831b0132000c06e4099a5a62a5a001c0df131e0be413a90170f821d0c18d80852292265c2ae906704763d9c06d86c7084e05ec28687b71e8e1ee43bf865b04ee113c2a188c90d3a02640148cfd249a00c40d080fd154e446c939834906a609f4427800281fb45444d040dd808202b4a0b817f0f821d0c3df86c30f7209d413f80dd13b20acc4eb40dd84ea05dc042838f01fa265443d8f410676324420d80dd0882091c0bc87671016009207ec2b3132e375c19d40418082021407e9149064606fc7d3817f0f721dfc007818881fb03f446a80fd119e01040c888d281fb01040bf87b901fa060c0b384f5138a06460bf87c10e860be419d804c830701040c184f5132d060e0bf87b901be1574329815b953a1dea07ec17f0f72276427a80fd149a3e2c53240fd801e03f406fc0df099e297206fc65b04ea021434b867f0f721dfc0c186de814b098c4cf40798d6624c4036c6b30a0a01b4803804521cd01b603c88f1116a015c00f82f52112471c05285af02b6027c99f8435085611540668177137a01b451f40a580f223c445a819100ae007ca3391c7014a517499f92651911029603c88f10a0a201c06f80a480f309ac13691c70a0a43d4112816d267e01e445a41a7805e07ca0d1d0bd1f5504460058110832707141344185943a286c4fe83a7141505f6196808482e73f2450e416fa292002a0b1c1311b9d0586067823e82bf09fc1e782d9059241dc941415d922205da0acc64b05ad05362fa896c829719cc345412d801a394205cc66f0d5e02e2093c113040611b4992412589a600fa087c2fd0325040e005801481ef10ec01f40f1869e00fa075c6550d95038e32a8657146a285c06ac6cf0015033e98b800a8177068c7f590d0814f0ba440c40a1832a07ba048cd8d15f1014e30786630d76469c15c91c320b21e2c3d38185080e18c41218052811f097c9ec408580ae002c13c40298a0600a4227840c810710e401f405580aa39a203ec1a71ebd015647980a08013172c004400380061ae2029c0031fb5009600186da803743142e58db1003610b40f2401b8aa2172c9e6862707910066084875c801700fc00c82cb00ae4b6400c800b059631bc0ef805500360094640813b19450096147921700ae1a7435080eb004a330200dc00b03be31bc00c82cb00ae006c14792170d3a1a840758ee3004b176c0ea8c7d01d9006e00c801b00160b2c1d080528037002c0ef802500320b2c281801b0bb615cc2b6872b0105015600581df004a0064165839300aa0adc067807d0a06176c2b9856d01074f5c37d8cfa80fb006400582cb07260154029c1df18de015c2ed812d036a01f4029405583be31bc02b828f0036485c2ed812d0c06075407680539dc6330a012c0190596002c012828f038244a48d74025801609fc012815918dd009600c82cb001605cc0ef845700370bdc2ed4019801614ec24e90c48017006413f8057001619dc00d8551004a0b2c15691fb0aea4b0419f81d500a60de42438ad501fe20c42c885e30509014e00d800b0cee006402b8025055a32e48fd40258aa219dc13f92c11f8609fc19f890f090e2b548628f810aea31b413780828037002c33b801904fe015c00d802500aa447c02980f30c2e121c32880f70da9015602a801a804b009402ac2cb0bb5009602a867704fe0cfc042859b004a3dfc08780308037) (ReplayFast.packedGroup 6 0xc0bb80950a020074292810d090e362a06bc05b0dce01541b5835916ba00742d784670cea474c27d912101e6338c0188fcb115102ae27d84e0813f00742d7824d24de3ecc0fc83ae80ab01540a0836928b9016e1b48a6080ab05dc2d78055013e16c402d89b6813f16bc02a809f06d2035c02d80aa81af016c580409f813e035a02ac09f00aa035e22b836f0a21015604f83bb06d201542d8801f053645245e585bb061e007406b862913c20a6c17d80df23f21f7c3a180fd027e0c7a07eccdb1d5632fa06fc50d1896287407784fb12a9035e33385f50b62007c14d8bcb0b760c3c30e843513c20bec3198cdf01ae0c6473240d7a4ae3d1c0c7813f2659015600f829b22922f2c2dd830f13be187414d81ed145e16bc17d8054813f027c1b480d728ba007c0bb80df13be505c517851511c1037e00f86550b6217d44f09149282e280c09788e281af027c1b480b18b5e51747d18673136e02ae0bb85b11369027e2d78141283a08dc7ca406b80d6028404f80ab19950286050806b19a200fc78240a19e1a29b40508cd0807f0e8401f40ad876200fa055c39f007d02961c9803e81430ecc01f409f876e00fa04ac5bf007d024e0ac91b6811f007c04a40878caa12ca030c22706ed011e04782f90c6e18fc04340218016057a00ac35d035d004e010801501f213dc08780ab00261a6402381170902027a023c4690016339456540218156452402b800b002a026c07c808500da0284031401581561ffc02340138156011c3ff80130132004c0238015014a02ac2348865007e06bc27b8061041a1ea43c580b1004d00560d78003002602ac0238695014a11a42d89157068e482c1ed877d0a1a1e4468583cb20f6009a009c0ab008e1ffc05680ab229200fc0d78015000616d40098469004e059c0108383012604cc330839101ad02b600a80ab229200fc0d78143070600860b386190041005600a80aa804317440108f38814b037c27b80fc802702ac0098668813f029427b809e8027011c055860522b202b4184815f229206bc34a8027023a3f9c1e58012815b05bc055c0f909ea00da00ad1490016081c1b7914900ae1d8400a830901da057c0c34047815a009c306815b0196452402b800b037205f49968047015502b606f84f10159011e27880468373015c0d841b7893637f20dac3c1074a00fa003c3c7000d000e0018a3481c7000c07141b180061ca20d7c003147500ee001803a8353000c40d41a1800620320cdc0031281064600183aa8313000c20941838006177a0bfc00312f10476001811c82fb000c949417b8006291a0bcc003053103b600180ec82db000c53e416780061e8a0afc0031569056e001928e82af000c434414d800623320a3c00317f9050e0018c348267000c5a4411780062b7a087c00317ad03f60018bf081f3000c47440df8006262a06ec00315d9036e0018a2c81b3000c41840d1800620aa05dc003151102b60018c448157000c57f40a580062cda051c00310ed027e001892c8137000c4e9409980062822049c003152102160018a2280fb000c4d2406d8006279a031c003137901860018972808f000c48c40378006285a019c5cb006d009e0018a3e801f01841398a0c801323ec0d59154800f077c01f400389aa000c0038009144a098c0bb92d3039e28a2004c279010a009c0bb81d503920744131865302fe1ee47f28009100a26444df851f0bf20bac4ec877b09e6275c6348c5b13c60f2c83d89e0801305fc3e087430f7e1b0c007808502ee098c019806318b6011c2e5926900124a7c30492550791018e0529233139900ce0bf87b71e8e1efc361800f26da183c43d898e804f000c01388e10cfa00cc0bf8a7a806705dc001865b13be1edc7a389cb05f22e72013c00313be0214178847f136a05fc3dc80272292283c4538eb0804f000c3298a01287a28c2003c085000605dc0038a2504c6196c4cd85f9004e00cc46f823d05e6079c7184033800e000c512817d230d009e8a49186800f000c0038263173e000c1318085009e343a003c04703ce02140bb8003000e26745ba90170f721eec01388e11f62343a013c0030ca60bcc05e8eb114024524507400783aa07440428337000e246c99f828f264d001e32d808511ea4a7c5af400380da018c2fd80ad001e05fc3dc877f004e001c19181bf243a00cc03e846b0c9e000c04987ed060221ca049c2c9028d001e00381bf0125001e03180ad02fe00cc00187b90efe003c2fd80070ad1024e03e8e13006501f605680630bf600cc013855d0cfa003c0bf87b90efe01f4042827f01260c8c0df856322ba15a42a4834722ae02648b8844d0ba6396204cc03300c617ec007817f0f721dfc0428093004e0c8c0df8569068e43aa049c50924de4974a0c407d80663f6403185fb001e05fc3dc877f004e027c0df921d0ac615248ae800f00fa26141808b5280fb09fc8b84063806601b40518fd900da028c01993b3021a009c1e780630646000c0e285bd02fe1ee43bf81bf243a2fa444b80aa80db00cc2ae867d000602dc023406384ea405c3dc877f004e00cc0018bed223648741a381bf05be0c8a019c0ad099e00cc01389fa806700cc013806304fe000c1cb814d02fe1ee43bf800f0aba01f403682d9141a06fc0e2921d0ac6152444f8287097501f60ab89d880c709fc0198003072e))) (q (q (ReplayFast.packedGroup 6 0x18c412e83288067002401a8057059200c42d780370072012a018c035001209fc1648015005a45aa004c06302ee026c00a802d02f20094004800305721f6433382ff22a2009a004c177012a026c01982ff006a005401881af00ae0024999802d02f200940398295234e1f6c32b87271556051a019c035006206bc02b800900b900c60bb860f007500b6016809b02ee009400a80270c1a00cc01e8031000500f601a81ad05920b6402b80150036186476381a902a900ce0bb80270c1a00b401a8057007606bc01e800300130024019403d82ee009c306809b004a0054018c03100f900ee331809b004a0054039807d006e018c175865715ad00c61758436805b099c01a86b30a0a009c99c804b02ee183404d8025002a00d403980bb02fe051c0eb82eb0cca037482c82c9035a317a012c0350196028419b8056802b005401a803d01b646340124015806a02140168003002a010c133402d806e00d401d84b101b5005601b8465005a018c00a80990142014c01a807304161dc43ba8f470f9a068404d80791ab6036a016c037002a026401a82d9039a000c1a881bf014201cc03581a1099201e406d401580a600541e5805f032613f403480a700fe0204018802d08ea362a018c031084a11dc845408180be13f400a83cb002601cc0df81cd000602048428347013902060e68003037e029c04b807f006a017c0c9860512a2009c009805702ee10d422492a10136517407c80371002020406d806309620b24066808523960e2a053c4fd002a0f2c01a805f0326004c302807327ba438c0df81cd068e000c04ec1a100d501a630281cb120100560bb805f002600d40398069004e183404d82ed0f5e36443cb800320f60052040c17700e60bb417f80a880d303e402fc605006a015c656809d0a16017c0408069060d0206040822280eb494c73a91d280d30f4c35f405f864a0c9c033828f00bd00ee1ae8024806b00dc01a80f900da01cc592873b00760bc40ca831c806b01b401a82e9013500d601a80a100da05dc03980370cae1dec3ec809b014e4db40ce81af01b612dc8c68084806b026c0bb8075004e00d405580ff000651740464035804e002c62d8003015a181404e808d0ee616bc01a8355228a132c0df844f00d203ec1a383cb22c902b601380ab82f601b403e860d008d01d604d807500d902a633391a7012b1834013407580c601d404a80a1813213cc01b409584f60ba4184815f00e60b44632877b0f8a1c9400686671b1a1e3a03ac30902be01cc04a807501da09c429b407585d201cc10080ff000616743338177057201d48d393290e4a1ccc3068174812b0c240af80cb012a181407f877305a20c1c58385db0dce3bd204ac0ed02ee0ba4942802680e705dc2f6802680bf0b84118404f80022d72025c4b70109000602f80010006013c025809502ed01ae0738026809703040358001009e017c02580570bb603b413880a91da501ae000805f016d00ae7288cc70f1e04e47f68dae8003017c027804b0152013c02f802b23a244c40c480008057081c089805f00d6013c0558361051e028401580c3015a01ca061c01d17c502ae02f804f00963c9c22b818900ae030a050c575051e0282035c0c100d602aa061c2d103623952060c04f00ad02f607a91430e1a454a055c05f00960b44184815f013f37ac09a8e5080e737bc09a8e5480d7012c027805f01520a44035804b23562222035d0c90096119c350848900d601cc57980c10aaa46ac5d2407380d603cc24486a100960144039857923563f12039c28d009e017c2ec406b809e486424486a10afe0a3c536821680bf012c33887e10ce2012c0fa804f00bd016e48488fd0061012e06a86790096119c02d811500d640fc16c800300963ed4233867900b60454035819108ce012c33c805b00160454086806b229205b401380d90b4206bc32a8fb500261f1c3c8807d258e026a035d03f0e1d016e33c804b08ce09fc061912880a7195c01b404188d2339c27391570a364ad201ec4c9006d0096012860312a10096020908928ba174c0d7802702ce0094031807d007a026a020c18300065174020807902ee034400982010caa06bc18981a100a50106a2e85d3030606bc001854b0caa1acc0bb8171013201f40208dd1083e0d1c01b8501056e011400340418efa1dfc3c08f470f4e02f4922862f105a03e2012c2d9004a0b2425183031e2218747c980408087007c02d8037003e010c08380f8808722d408286b300d60cbc873933f0a0a05ac5c087d70086034c28c93b080d7439c99f80e50d6614144a1816b031601e48e380cd00d6113c9e99141002e146409580d280d7246c00f80a880b704140398501020a015c1da91491c22149499d40558b5e0154015866f1f46016c015806b244e01ac04f850900aa0074085802b013e16bc02a866f0b464c042d4409f80aa00ac33785af0c96168c8c185a880d701ac0158055212e1a7c8a485af0cde3e8c2dd801d201a0b54920406b80d610ac2d7802b00aa19bc7d186890bc20fbc34f85272106454c0fa406b8056312c2d7802b00aa19bc7d185e108d20fbc9de80aa805700ac1b583750dcd00ae015836900ae002c2d782d100d500ae2a280030caa015421a834702ee02548a4802b013201f48e2809f01f100ae0018177012a0d6400e80d71eee00ac10140d781ae) (ReplayFast.packedGroup 6 0x17c0148001056e455ca11864700fe02bc1df8af8815f4724012407380b6017c000800900e641d4053d1390e6a2be2039c0010012017c077405ba87e00a6017869f00fa00a424983c7036a045484d4029800201ec03e802f2292029c039836b06b244e401480bd021a121c02d8650814f466c83a926680b715646718f87015e11749334029805244e4089805300f6342c0208545018500a6017869f0d3a029c014836b00b6069c6b2405b805e0d641b58127229201cc34e8043021a121c02d4029805e1a7c03e869d09260f1c02180288187186403e815c8183067457b40bf82ee18344dc407980de4cbc4e5400580f20012039c073000902f614580048177005c1bf4019932e26bc00c84e90fa502de03580b7132d02e64cf804f016f097c0bb406586e20194075407d80fa0012010c00b12c9007e010801e800702e400140b580420a0a059c021233d02b6010830a8047008c00140ab8042065a054c7090005029e0108772814b00844be40a38042144a050c3170005027e7038002813b0084522409ba83a000a04cc021270d025e0108820812b44ec00140939f92000a047d2af0005021684680028103425c001407f8d12000a03ec687000501ee357800280f31a1400140738d06000a038c671000501be01089de80db00844ed406b80422762034c02113ad018e01088d480bf0084184405d8b92000a02bc5cd0005014e010827080a300844ee404f80422782026c5cf0005012e0108990808b00844df4043851e0012020c021252100fe0018023283a289201ec003283a05ca01dc00b12d100e600588da806f002c48540358042005c18440338042005c18490451cbe04fc0068cd8806307ac0928a0c805f0004016c103000900ae01089a8801700844ec800b002e00ac5068c51135d00ae00b89af0042000c015865513b20bec005849505e20014081819504ee3cbc3e2850d1a1a42a2015c0030042002c24a89d905e2283c0bb82510036467c1328a108037000c30186af000a040c0e680be8017002c065802b1415005e00182cb0009002e50580030036005c5078023001626ba00dc017141e05dc5058021000627640ca82f105f649dc3e1873914223d1c2e49257283a182450692690249005e010800313b2195400d8a0d002e0b2c4d7819504ee08ca015cc1b0005006e010800313b2066432a855d000a0b2c00d8aeb005608ca00dc02113b2066432a85f5003500ae90a8c16803708cc4d74019932e17f4507400580060014005801b283617343878019005600b402681bf00461324013c701141d006e001800504fe009c3878fc300a2042400586730eba0fd400d85cd1f520b3411584750da9009e0018005019e00bc0018005004e243c01681b30d3a1dcc161823e805f000c0168005001609fc339802f00623b0c1074031800a00b42ab402f8006033c002402d800600140058001034a0582015c003000a013400b802b144a006438781bf27de033c513402b8006005c002802713ba01340058019053a0694138899b25a6032c6308c72803f27849f789de800b007c0028017144e00ac00084c9142100ae00b801f000a287425e8a26803f000c98a801906fe3bbc1bf8019002200fc66340058006007c98783090b06186401581ed000a006477b401f8006160c0158019005e007c016862114b210cc24b402d805e000c00f802b0b0607b40028019002e3bdc30d807b005900be2c1802f000600ac00c8017003e188450c861d14b210cc018402f805e000c015858303da001400c8017003e01ec77b403199623bca017c02b0b0607b400280171e06286400285331ca6163472d402d800a3c0c24c81f68057008418480c5003204b401540198006007c00c40279f7e000a00cc003208a033c001904504fe0bd433982c1057e000c8d28019002e08fc0009095023e0484387869d0d3e13948d181ab233a4f6c96f80c900a23ea42c88093045a323c0b290828033000c005827f0ce6006c76185cf034a052c34e88a325be00644ae401d8042411200bc0170042007482240178042005a012c025014a08bc66b402599aa00fc7894021803e000a00bc01d0612005c00ed3650005005e00191f5002e0a4c29a8dd4802f000c8fa9423013d005600186af0089004653680030dae002c02b83090206127441291df00de01c43f980010ce2005c05a80b3029e0a5c32781011b8200446998d4b119d00464108905148a041c0084013833a26ca004c4fb28464bc424640038012000400180131a2e1b3c3b08a9f02060cc2009c00900061b3c06a801501da09c4168801d0e21000e0098003282e0022009c013004200248a48001003a1b9c2ed81111de9004e00a80092292004a010c009229200048ea81130852040c149401380160c22001c02101f2026c00a819b0306000c32a80130d361d0c4764021802a01b200ec021002b0054164800900ae1b3c00e846b278e51742e9861902ce3c4200ec01505920024a0c93b300ae45242174015802a013c00440158012015c8a4808f0a02009c0128015056a14940178469017a010200ac6b30012000499980570d9e000c00e814d0146054c0ab8015033d009602b85010d9e452499d40158a9a19543bf86ef259e446a004c00901c600cc0bb8009006a015c1648031003606bc3078663002a00b40bc802500e61dec8d387a705ea)) (q (ReplayFast.packedGroup 6 0x18a000c035002e0074005800500a60004724813f197d00060008007002e3fb406380c5000a000c05b81eb00ae188405c81710011002e36480211b29001e00b801d000600d4003805700222be2003c001001e001c01a800b02e200140298177009e02e4508899f1bca13240218137144e13ac00a8cbe801f005c001800f0176251412d80570c41003e0038af90006004439a80570115001e0028053002e001c0df81770006017c00e858f200e00440c08145001a015c019800f00260a5c00b801d00be0a041d487cf04aa352c025932f131d003e00081710c562b9c50840058006001402b80490c32002400740139bfe04c46de400f802e00d400e800b9bfe04d47324009802e00d400e80091fda406466f813f1cc9002601a8dbd02763992002c0030022005c1bf801d00122be401680050016165482180890245002e0f58001000600b400b800901c2017400e837f02ee16bc01c8a0f14260234030860d124d0026000800300fa17540f58125001e00e2003c001000e002417d81770006004c0a8800b032a0bc427a86570f861f142f688a700ba28da009c0070536017c00482fb0cce05dc00180130032006c00f8171245a4fbc3ed807913961c9c006827b0121007e17d80570cce16bc5179483146d006e0008003002200b42ea80e100c2009200cc2fb0cce16bc470948311c9004e0008003009a004c0f5803880270004003800905f6000c026805d0cce05dc03e85af194e004c50889cd1406195c17484f30bee01dc07b8c730d8a1ccc79881748027000c03e8ca7000e002417d817700261a5c2f585f70f8602540ce89fe802705c4001804d000e002417d81770b5e0b74074808301ee027c0564009800e05dc001807d0b5e004c031809900120064026805d009e0b7465380f700d10066000806b003e015c0f54013800201ac27a86570cce001404c804505da09ec004869b200212dc362850d00da0a8c237811909510026000806b0bea0024037400782ee004c0038699002e00ac4c689a7017e011c4dc40138002000c03e800709d6005c4d784f31eda26b2003c00102ee000c00b89af000e26d4004c04d03d5001e00b802b000e0ba44d34007800226bc2d780871f0a26dc02b80f08007000c00380190136004a001c017003a0024003810702ee005c00d90df006a0464082800302d2401c09d8021827a3282001c01711a2234c333827b05461b1439387df0e7a48b49d288e30006010200dc009020a034c00b8035003a00240068162800f00040048105000e10fc00b817709d2283c00085f500d626bc4e2813b03de0c44505809b0195001e00080170012041402980b7000e026c00180230036401c873800100d6444c01b803b04ca0082011c00100f6005c12085050071006e0828028800f000405b805300d6005c0048a0d033a008c00d8071004e001a014c13d1119001e0008a0d002e025c0034027829204c46e5401b80460024082801b200e019c03f4023800200e200dc00100d628340ce80b700a6002409e8c9c80270004014400780120414069818d276250ec09481691cc22f2c2008006801300c4000801702ee0024009809b0006006c054801d004600f425b80271422283c2af83708047000404d8023096e01b40c282e9138d008e000805f012e18645028f2480270004028801700262724052800902ee008c0008a0d096e2862011c001141a195c17480cb002e021434e89b3007e09ec07585f5144e2c3c1d78074802700040658177033a13240098023000200bc17493a50e760ae4507402f80022712009c001002612f459c4013800208d4505400982ee0024018801700a6004c04d8093005e0154058803d023612dc0008053002e01646c3818d012e36aa02cc00100d6024c0588053002e508c01a82fb1bc900f604d803d0b62286a02acdad2846379c09a8e4c805f0004009809b005e02da009c01300020146035801989920142009c0010196005c00480190cae01542fa805904be0bbc19092890025016600c84c91335015632b80ab133a000406585f905de4a240608320803300040658017001228340ce801880630004018400980020024018c02d013600c2021c25f18c631ca004c0090002008c014c06d096e01aa004c0010046005c0bb8c4f005217e412f800900864cdc132803d01964a2432b8bf88087008c4d84009800205dc0148c4f00a6005c00484b7135d0026000825f00460bec0d1863b18e613ac065807b04820022014c001004605dc01480b3005f12dc05a4029989e008c029801702ee00bc5248667005100be0bb801700a6313c33280298002017c04e831b1dbe36ac63192050e76010c30686250ef61b8c54284f314f10026000805f0236379425b80968003005c00e800100aa14a40049139284641d402f80a6801300bc02a805f0002002402c8e6100522be202cc00100aa12f4051402989f600a41df83bb26a601fa02ac01d000200b4000807300da00a436780812292287402a805b139230745778bcf05d219542fd866702e2469c23480650f79015627d800100be01541dc83bf0926508c57c405589f600a4000807f0c8e1234245942300aa0eec02c407380be00a40008073014200bc27d80af2846124c24683b9011d02be8a48001233603ba050c05f000202bc02a80a1077200b2050c00101423c6ca1181b6815f) (ReplayFast.packedGroup 0 0x5dc00b800500a6001c86f8035003a0004803800d286634cc0b48e490686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28480 : (runProg 6 (evenMask 217) (s28480,get4 s28480 0) p28480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h80 h84 h90 h93 h94 h99 h108 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28480 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4138 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R (R Z5142 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1963,Z5769,Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R Z7265 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4447,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5270,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2147 44),Z6740,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3102,Z7534,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z430 65),Z4935,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,Z5494,Z1574,Z1574⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R (R Z7749 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z5043 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,Z5623,Z1764,Z1764⟩,⟨(R Z2612 u122 122),Z7036,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5799 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7335,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z295,(R Z4579 u120 120),Z295,Z295⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,(R Z6784 u80 80),Z2228,Z2228⟩,⟨(R u126 Z3207 126),Z7597,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z538,(R Z4970 u93 93),Z538,Z538⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5525 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2434,Z6908,Z2434,Z2434⟩,⟨Z3551,Z7789,Z3551,Z3551⟩⟩,⟨⟨Z811,(R (R (R Z5069 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨(R u44 Z1827 44),Z5670,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2657,(R Z7097 u28 28),Z2657,Z2657⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4218,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R (R Z5847 u117 117) u120 120),Z2052,Z2052⟩,⟨(R u57 Z2945 57),(R (R Z7413 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4679 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6831,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3333,(R (R Z7645 u28 28) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5548 u93 93) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6965,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3618⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5703 u117 117),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2680,Z7165,Z2680,Z2680⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4343,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1202,Z5240,Z1202,Z1202⟩,⟨(R Z2082 u120 120),(R Z6493 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3022 57),(R Z7458 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4915 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1470 u61 61),Z5464,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6856 u99 99),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3386,Z7704,Z3386,Z3386⟩⟩,⟨⟨Z676,Z5014,Z676,Z676⟩,⟨Z1746,(R Z5594 u117 117),Z1746,Z1746⟩,⟨Z2581,(R Z6993 u28 28),Z2581,Z2581⟩,Z3672⟩,⟨⟨Z954,(R (R Z5122 u20 20) u84 84),Z954,Z954⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨(R Z2740 u61 61),Z7227,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4144 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1081,(R (R Z5146 u20 20) u84 84),Z1081,Z1081⟩,⟨Z1972,Z5774,Z1972,Z1972⟩,⟨Z2825,Z7281,Z2825,Z2825⟩⟩,⟨⟨Z267,Z4478,Z267,Z267⟩,⟨(R u90 Z1316 90),Z5275,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2180,Z6753,Z2180,Z2180⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7568 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z472 90),Z4955,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5500 u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z6893,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z7754 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5051 u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1789,(R Z5639 u117 117),Z1789,Z1789⟩,⟨Z2623,Z7044,Z2623,Z2623⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),Z5805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z7340,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z309 7),Z4594,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1373,(R Z5308 u117 117),Z1373,Z1373⟩,⟨(R Z2238 u108 108),(R Z6791 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7603,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4975 u93 93) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5530 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2454,Z6920,Z2454,Z2454⟩,⟨Z3579,(R Z7800 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5089 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,(R Z5676 u117 117),Z1831,Z1831⟩,⟨(R Z2663 u99 99),Z7112,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z5213,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,Z5855,Z2057,Z2057⟩,⟨(R u121 Z2957 121),(R Z7435 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4712 u117 117) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1421 90),Z5448,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6840 u28 28),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3351,Z7654,Z3351,Z3351⟩⟩,⟨⟨Z626,Z4995,Z626,Z626⟩,⟨Z1720,(R Z5557 u93 93),Z1720,Z1720⟩,⟨Z2507,(R Z6972 u28 28),Z2507,Z2507⟩,Z3635⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5713 u117 117),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2694,(R Z7178 u28 28),Z2694,Z2694⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4364,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1207 u20 20),Z5248,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6713,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3032 57),(R (R Z7472 u80 80) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4919 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1504 62),(R Z5469 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6861,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3427,Z7726,Z3427,Z3427⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5018 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨Z2586,Z7001,Z2586,Z2586⟩,Z3690⟩,⟨⟨(R Z966 u84 84),(R (R Z5127 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1948,(R Z5743 u117 117),Z1948,Z1948⟩,⟨(R Z2745 u61 61),Z7247,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4151 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R (R Z5152 u20 20) u84 84),Z1093,Z1093⟩,⟨Z1976,(R Z5779 u117 117),Z1976,Z1976⟩,⟨(R u63 Z2833 63),(R Z7298 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z271,Z4519,Z271,Z271⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5283,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),(R Z6757 u99 99),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7588 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5512 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2408,Z6898,Z2408,Z2408⟩,⟨Z3524,(R Z7768 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5060 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨Z2634,Z7059,Z2634,Z2634⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4184 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5811 u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2900 u64 64),(R Z7357 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4610 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1377,(R Z5422 u93 93),Z1377,Z1377⟩,⟨(R u44 Z2243 44),Z6798,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3303 126),Z7621,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4980,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5537 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u44 Z2459 44),(R Z6934 u80 80),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3594,(R Z7822 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5093 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1835 44),Z5691,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2667,(R Z7132 u28 28),Z2667,Z2667⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4243 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R Z5226 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z5864 u117 117),Z2069,Z2069⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7444 u28 28) u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4906 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5454,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2259 44),(R Z6846 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3373,(R Z7692 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,Z5000,Z652,Z652⟩,⟨Z1729,(R (R Z5574 u93 93) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6979,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R u90 Z910 90),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u109 Z1899 109),Z5719,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2713 u120 120),(R (R Z7195 u80 80) u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4407 u93 93) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5254 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),Z6723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z7491 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4925,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1516 62),Z5475,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2364 62),Z6875,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,(R Z7736 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5025 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,Z5610,Z1756,Z1756⟩,⟨Z2598,Z7007,Z2598,Z2598⟩,Z3707⟩,⟨⟨Z1023,(R (R Z5132 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1953,(R Z5750 u120 120),Z1953,Z1953⟩,⟨(R u62 Z2780 62),(R Z7255 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4168 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R (R Z5158 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z5784 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7323,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z291,(R Z4543 u120 120),Z291,Z291⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5296,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 Z2196 44),Z6763,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u62 Z3193 62),(R Z7592 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨Z1620,(R (R Z5518 u93 93) u120 120),Z1620,Z1620⟩,⟨(R u109 Z2428 109),Z6903,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3545,(R Z7779 u99 99),Z3545,Z3545⟩⟩,⟨⟨Z774,(R (R Z5064 u20 20) u84 84),Z774,Z774⟩,⟨(R u44 Z1823 44),Z5665,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2644,(R Z7080 u80 80),Z2644,Z2644⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4200 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,(R Z5840 u120 120),Z2041,Z2041⟩,⟨(R u57 Z2935 57),Z7369,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4660 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z5433,Z1384,Z1384⟩,⟨(R u44 Z2247 44),Z6810,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3319,(R Z7633 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z557 12),Z4985,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1672 1),(R Z5542 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6950,Z2482,Z2482⟩,⟨Z3614,(R Z7832 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,(R Z5698 u117 117),Z1856,Z1856⟩,⟨Z2672,Z7140,Z2672,Z2672⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5233 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,Z6029,Z2078,Z2078⟩,⟨Z3018,(R (R Z7451 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4910 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1458,Z5459,Z1458,Z1458⟩,⟨(R u109 Z2332 109),Z6851,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3380,(R Z7698 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z657,(R Z5008 u117 117),Z657,Z657⟩,⟨Z1740,Z5588,Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z6986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R Z940 u20 20),(R (R Z5117 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z5732,Z1925,Z1925⟩,⟨(R (R Z2717 u84 84) u120 120),Z7206,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4427,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R Z5264 u117 117),Z1235,Z1235⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z7513,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4931,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1557 63),Z5489,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6885,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3458,(R (R Z7741 u28 28) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R Z5038 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨(R Z2607 u122 122),(R Z7021 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3756⟩,⟨⟨(R Z1072 u117 117),(R (R Z5136 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,(R Z5757 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z7260,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R (R Z4133 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4139 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R Z5143 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1966,(R Z5770 u117 117),Z1966,Z1966⟩,⟨(R u126 Z2816 126),(R Z7273 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5271,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2151 44),(R Z6741 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3104,Z7537,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z431 65),(R Z4952 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1584,(R Z5495 u117 117),Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z6890,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R (R Z7751 u28 28) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R Z5044 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,Z5633,Z1773,Z1773⟩,⟨Z2613,Z7037,Z2613,Z2613⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,(R (R Z5163 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z5800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7336 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z296,(R Z4580 u120 120),Z296,Z296⟩,⟨(R Z1364 u28 28),(R Z5303 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2234,(R Z6785 u80 80),Z2234,Z2234⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7598 u99 99),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4972 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,(R Z5526 u93 93),Z1637,Z1637⟩,⟨(R u109 Z2438 109),Z6909,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3572,Z7795,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z5673,Z1828,Z1828⟩,⟨(R Z2660 u99 99),Z7098,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z5208 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,(R Z5848 u117 117),Z2053,Z2053⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7421 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4683 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6832 u99 99),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3335,(R Z7647 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z620,Z4991,Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5549 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u80 80),Z6968,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3619⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5705 u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2683,Z7172,Z2683,Z2683⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4344,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u20 20),Z5241,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z6497,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7459 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4916 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1471 u61 61),Z5466,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6857,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3388,(R Z7705 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z678,Z5015,Z678,Z678⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨Z2582,(R Z6995 u28 28),Z2582,Z2582⟩,Z3675⟩,⟨⟨Z958,(R (R (R Z5123 u20 20) u84 84) u117 117),Z958,Z958⟩,⟨Z1936,(R Z5739 u117 117),Z1936,Z1936⟩,⟨(R Z2741 u61 61),(R Z7238 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4145 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R (R Z5148 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1973,(R Z5775 u117 117),Z1973,Z1973⟩,⟨Z2826,Z7285,Z2826,Z2826⟩⟩,⟨⟨Z268,Z4480,Z268,Z268⟩,⟨(R u90 Z1317 90),Z5278,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6754 u28 28),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3119 u122 122),(R Z7578 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨(R (R Z1602 u93 93) u127 127),Z5501,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),(R Z6894 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z7757 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R Z5054 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,(R Z5643 u117 117),Z1790,Z1790⟩,⟨Z2629,(R Z7046 u99 99),Z2629,Z2629⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4181 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5807 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,Z7342,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),Z4599,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1374,(R Z5310 u120 120),Z1374,Z1374⟩,⟨(R (R Z2239 u99 99) u108 108),Z6794,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7604,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4976 u93 93) u120 120),Z545,Z545⟩,⟨(R Z1654 u94 94),(R Z5532 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u44 Z2455 44),(R Z6922 u28 28),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3589,(R Z7801 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5090 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1832 44),(R Z5677 u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2664 u99 99),Z7119,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4239 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),Z5215,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R (R Z5857 u117 117) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2961 121),(R Z7439 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4716 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1424 90),(R Z5450 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2256 44),(R (R Z6841 u28 28) u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3352,Z7657,Z3352,Z3352⟩⟩,⟨⟨(R u109 Z629 109),Z4996,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1723,(R Z5566 u93 93),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6973,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,(R Z5714 u120 120),Z1871,Z1871⟩,⟨Z2695,(R Z7191 u80 80),Z2695,Z2695⟩,Z3875⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4371 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1210,Z5249,Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z6717,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z7481 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4922,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1509 62),(R Z5470 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2348,(R Z6864 u99 99),Z2348,Z2348⟩,⟨Z3443,Z7732,Z3443,Z3443⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5019,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1753,Z5602,Z1753,Z1753⟩,⟨Z2589,(R Z7002 u99 99),Z2589,Z2589⟩,Z3691⟩,⟨⟨(R Z967 u84 84),(R (R Z5128 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,(R Z5744 u120 120),Z1949,Z1949⟩,⟨Z2772,(R Z7248 u28 28),Z2772,Z2772⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4154 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1100,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1100,Z1100⟩,⟨Z1977,(R Z5780 u120 120),Z1977,Z1977⟩,⟨(R u63 Z2834 63),(R Z7305 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z272,Z4527,Z272,Z272⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5292,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6759,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 Z3189 62),(R Z7589 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4961,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1606,(R Z5514 u93 93),Z1606,Z1606⟩,⟨(R u63 Z2411 63),Z6899,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3527,(R Z7769 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5061 u20 20) u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u44 Z1820 44),(R Z5659 u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2635,(R Z7070 u80 80),Z2635,Z2635⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5812 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2902 u64 64),(R Z7360 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4611 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,(R Z5424 u93 93),Z1378,Z1378⟩,⟨(R u44 Z2244 44),(R Z6799 u99 99),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3306 126),Z7622,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4981,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1659,(R (R Z5538 u93 93) u117 117),Z1659,Z1659⟩,⟨(R u44 Z2461 44),(R Z6937 u80 80),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3596,(R Z7824 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5095 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1836 44),Z5693,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z7137,Z2668,Z2668⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4244 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z5228 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z5866 u120 120),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1448,Z5455,Z1448,Z1448⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6847 u28 28),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3375,(R Z7695 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z653,Z5002,Z653,Z653⟩,⟨Z1732,(R (R Z5577 u93 93) u117 117),Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z6980,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u109 Z1902 109),(R Z5721 u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7200 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4408 u93 93) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5255 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2125 121),(R Z6724 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),Z7503,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4927,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1520 62),(R Z5477 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2365 62),Z6876,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3452,(R Z7738 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z705,Z5027,Z705,Z705⟩,⟨Z1757,Z5611,Z1757,Z1757⟩,⟨Z2599,Z7008,Z2599,Z2599⟩,Z3708⟩,⟨⟨Z1032,(R (R Z5133 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1954,Z5754,Z1954,Z1954⟩,⟨(R u62 Z2781 62),(R Z7256 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4170 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5159 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5786 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7329,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4562,Z292,Z292⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨(R u44 Z2198 44),Z6767,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7594 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4966 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5519 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2429 109),Z6905,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3547,(R Z7780 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5066 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨Z2646,Z7083,Z2646,Z2646⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z5841,Z2042,Z2042⟩,⟨(R u57 Z2937 57),(R Z7380 u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4663 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1387,Z5434,Z1387,Z1387⟩,⟨(R u44 Z2248 44),(R Z6811 u99 99),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3321,Z7634,Z3321,Z3321⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4986,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u1 Z1675 1),(R Z5544 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,Z6957,Z2488,Z2488⟩,⟨Z3615,Z7842,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z5699 u120 120),Z1857,Z1857⟩,⟨Z2674,Z7143,Z2674,Z2674⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4332,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z5235,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),Z6245,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7452 u28 28) u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4911 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R Z5460 u117 117),Z1461,Z1461⟩,⟨(R u109 Z2334 109),Z6853,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩,⟨⟨Z663,(R Z5009 u120 120),Z663,Z663⟩,⟨Z1741,Z5589,Z1741,Z1741⟩,⟨(R Z2556 u117 117),Z6990,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3665⟩,⟨⟨(R Z941 u20 20),(R (R Z5118 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1926,(R Z5734 u117 117),Z1926,Z1926⟩,⟨(R (R Z2718 u84 84) u120 120),Z7213,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4434,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5265 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2137 44),(R Z6733 u80 80),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3069 u127 127),Z7520,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4932,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1560 63),(R Z5490 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6886 u80 80),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3472,(R Z7742 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R Z5039 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1761,Z5618,Z1761,Z1761⟩,⟨(R Z2608 u122 122),Z7026,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3763⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5138 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1960,(R Z5758 u120 120),Z1960,Z1960⟩,⟨(R u62 Z2789 62),Z7262,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4140 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1078,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1078,Z1078⟩,⟨Z1969,(R Z5771 u120 120),Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R Z7275 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4458 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5273 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2161,Z6746,Z2161,Z2161⟩,⟨Z3106,Z7538,Z3106,Z3106⟩⟩,⟨⟨Z440,Z4953,Z440,Z440⟩,⟨Z1585,(R Z5496 u120 120),Z1585,Z1585⟩,⟨(R u126 Z2390 126),(R Z6891 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R (R Z7752 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R Z5047 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5634 u117 117),Z1787,Z1787⟩,⟨Z2619,(R Z7038 u80 80),Z2619,Z2619⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R (R Z5172 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5803 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2879,Z7337,Z2879,Z2879⟩⟩,⟨⟨Z298,Z4582,Z298,Z298⟩,⟨Z1370,(R Z5304 u120 120),Z1370,Z1370⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z6786 u80 80) u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u63 Z3229 63),Z7600,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4973 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1639,(R (R Z5528 u93 93) u117 117),Z1639,Z1639⟩,⟨(R u109 Z2440 109),Z6916,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3574,Z7796,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5071 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1829 44),Z5674,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2661,Z7107,Z2661,Z2661⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z5209,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5850 u120 120),Z2055,Z2055⟩,⟨(R u121 Z2955 121),(R Z7428 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4696 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,Z5445,Z1392,Z1392⟩,⟨(R u44 Z2253 44),Z6836,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3339,(R Z7650 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z621 u45 45),Z4992,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1704 65),(R Z5552 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6969,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3620⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1867 u99 99),Z5710,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2689 u20 20),(R Z7173 u80 80),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5244 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),(R Z6533 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7460 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u61 61),Z5467,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6858,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3390,(R Z7717 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨Z2584,(R Z6996 u28 28),Z2584,Z2584⟩,Z3677⟩,⟨⟨Z961,(R (R (R Z5124 u20 20) u84 84) u120 120),Z961,Z961⟩,⟨Z1937,(R Z5740 u120 120),Z1937,Z1937⟩,⟨(R Z2743 u61 61),Z7239,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4146 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1087,(R (R Z5150 u20 20) u84 84),Z1087,Z1087⟩,⟨Z1974,(R Z5776 u120 120),Z1974,Z1974⟩,⟨(R u63 Z2827 63),(R Z7294 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z269,Z4486,Z269,Z269⟩,⟨(R u90 Z1322 90),Z5279,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6755,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7579,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),Z4957,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5509 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,⟨Z3519,(R Z7761 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5058 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z5653,Z1791,Z1791⟩,⟨Z2632,Z7055,Z2632,Z2632⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4182 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R (R Z5176 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),(R Z5808 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,(R Z7343 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z317 7),(R Z4607 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,(R Z5419 u93 93),Z1375,Z1375⟩,⟨(R (R Z2240 u99 99) u108 108),Z6795,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7612 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4977 u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5535 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2456,Z6923,Z2456,Z2456⟩,⟨Z3591,Z7810,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5091 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1833 44),Z5678,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2665 u99 99),Z7126,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z5222 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,(R Z5860 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2962 121),(R Z7442 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4724 u120 120),Z334,Z334⟩,⟨Z1427,(R Z5451 u120 120),Z1427,Z1427⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6843 u28 28),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3353,Z7659,Z3353,Z3353⟩⟩,⟨⟨(R u109 Z632 109),(R Z4998 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1724,(R (R Z5568 u93 93) u117 117),Z1724,Z1724⟩,⟨(R u57 Z2512 57),(R Z6975 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1893 u45 45),Z5715,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2700,(R (R Z7192 u28 28) u80 80),Z2700,Z2700⟩,Z3876⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4379 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6719,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),(R Z7482 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4923 u93 93),Z387,Z387⟩,⟨(R u62 Z1510 62),Z5471,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2360 62),(R Z6866 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7733 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5022,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1754,(R Z5604 u117 117),Z1754,Z1754⟩,⟨Z2590,Z7003,Z2590,Z2590⟩,Z3694⟩,⟨⟨(R Z968 u84 84),(R (R Z5129 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1950,(R (R Z5747 u117 117) u120 120),Z1950,Z1950⟩,⟨(R u62 Z2774 62),(R (R Z7250 u28 28) u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4162 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1101,Z1101⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),Z7320,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z287,(R Z4539 u117 117),Z287,Z287⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5294 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2189,Z6761,Z2189,Z2189⟩,⟨(R u62 Z3191 62),(R (R Z7590 u28 28) u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4962 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1608,(R Z5515 u93 93),Z1608,Z1608⟩,⟨(R u63 Z2420 63),Z6900,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3528,Z7775,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5062 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨Z2640,(R Z7073 u80 80),Z2640,Z2640⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4197 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5814 u120 120),Z2030,Z2030⟩,⟨(R Z2904 u64 64),(R Z7363 u99 99),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4614,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,(R Z5429 u93 93),Z1379,Z1379⟩,⟨(R u44 Z2245 44),Z6804,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7625,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z4982,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u1 Z1663 1),(R (R Z5539 u93 93) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z6940 u80 80),Z2463,Z2463⟩,⟨Z3610,(R Z7825 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5096 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5695 u120 120),Z1837,Z1837⟩,⟨Z2669,(R Z7138 u99 99),Z2669,Z2669⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z5230 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z5869 u117 117) u120 120),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7448 u28 28) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4908 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1449,Z5457,Z1449,Z1449⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6848,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3376,(R Z7696 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨Z1734,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z6982 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨Z917,(R (R Z5115 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z5722 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7203,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R (R Z4411 u93 93) u120 120),Z194,Z194⟩,⟨(R (R Z1233 u84 84) u120 120),Z5261,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6725,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3058 121),Z7510,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4928,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨(R u62 Z2367 62),Z6883,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3455,(R Z7739 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z707 7),Z5036,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5612,Z1758,Z1758⟩,⟨Z2602,(R Z7016 u99 99),Z2602,Z2602⟩,Z3713⟩,⟨⟨Z1044,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1044,Z1044⟩,⟨Z1955,Z5755,Z1955,Z1955⟩,⟨(R u62 Z2783 62),Z7257,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4171 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1109,(R (R Z5160 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z5796,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7333 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z293,Z4564,Z293,Z293⟩,⟨Z1352,(R Z5299 u117 117),Z1352,Z1352⟩,⟨Z2200,(R Z6782 u80 80),Z2200,Z2200⟩,⟨(R u126 Z3201 126),(R Z7595 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z519,(R Z4967 u93 93),Z519,Z519⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5522 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u109 Z2431 109),Z6906,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3548,(R Z7781 u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5067 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1825,(R Z5668 u117 117),Z1825,Z1825⟩,⟨Z2648,Z7084,Z2648,Z2648⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R Z5843 u117 117),Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z7396,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4666,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6818,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3322,Z7641,Z3322,Z3322⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R Z4987 u117 117),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u65 Z1692 65),(R Z5545 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),(R Z6961 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3616,Z7848,Z3616,Z3616⟩⟩,⟨⟨Z859,(R (R Z5100 u20 20) u84 84),Z859,Z859⟩,⟨Z1860,Z5700,Z1860,Z1860⟩,⟨Z2677,Z7144,Z2677,Z2677⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨(R Z2080 u120 120),(R (R Z6309 u28 28) u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),(R Z7455 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4912 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,(R Z5461 u120 120),Z1464,Z1464⟩,⟨(R u109 Z2336 109),Z6854,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3384,Z7700,Z3384,Z3384⟩⟩,⟨⟨Z673,Z5010,Z673,Z673⟩,⟨Z1743,Z5591,Z1743,Z1743⟩,⟨Z2560,Z6991,Z2560,Z2560⟩,Z3670⟩,⟨⟨(R Z942 u20 20),(R (R Z5120 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,(R Z5735 u120 120),Z1928,Z1928⟩,⟨Z2729,(R Z7217 u28 28),Z2729,Z2729⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4435,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1254 57),Z5266,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2138 44),Z6737,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3071,Z7531,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R Z4933 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1563 63),(R Z5491 u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6887,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3489,(R Z7743 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,Z5619,Z1762,Z1762⟩,⟨(R Z2610 u122 122),Z7029,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3775⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5139 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1961,Z5759,Z1961,Z1961⟩,⟨(R u62 Z2790 62),Z7263,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4142 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1079,Z1079⟩,⟨Z1971,Z5772,Z1971,Z1971⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7276 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z247,(R Z4459 u120 120),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5274 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z6749 u80 80),Z2171,Z2171⟩,⟨Z3115,Z7566,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z453 12),Z4954,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1600 u93 93),(R Z5499 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2391 126),Z6892,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R (R Z7753 u28 28) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),(R Z5048 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨Z2620,Z7042,Z2620,Z2620⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,(R (R Z5173 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z5804 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,Z7338,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z308 7),Z4584,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1372,(R (R Z5307 u117 117) u120 120),Z1372,Z1372⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6788 u80 80),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u63 Z3231 63),Z7602,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4974 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1650,(R (R Z5529 u93 93) u120 120),Z1650,Z1650⟩,⟨(R Z2452 u127 127),Z6919,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3575,(R Z7798 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z5675,Z1830,Z1830⟩,⟨(R Z2662 u99 99),(R Z7108 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4228,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z5212,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2056,(R Z5854 u120 120),Z2056,Z2056⟩,⟨(R u121 Z2956 121),(R Z7431 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4711 u117 117) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,Z5447,Z1393,Z1393⟩,⟨(R u44 Z2254 44),(R Z6839 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3341,(R Z7651 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z625 u45 45),Z4993,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1712,(R (R Z5555 u93 93) u117 117),Z1712,Z1712⟩,⟨(R (R Z2506 u80 80) u108 108),Z6970,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3633⟩,⟨⟨Z897,(R (R (R Z5106 u20 20) u84 84) u93 93),Z897,Z897⟩,⟨(R (R Z1868 u99 99) u108 108),Z5711,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2691 u20 20),Z7176,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4359 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1206,Z5245,Z1206,Z1206⟩,⟨(R u121 Z2112 121),Z6597,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7461 u80 80) u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1473 u61 61),Z5468,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6860,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3425,Z7722,Z3425,Z3425⟩⟩,⟨⟨Z696,(R Z5017 u117 117),Z696,Z696⟩,⟨Z1751,Z5599,Z1751,Z1751⟩,⟨Z2585,(R Z6999 u28 28),Z2585,Z2585⟩,Z3689⟩,⟨⟨(R Z964 u84 84),(R (R Z5125 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1939,Z5741,Z1939,Z1939⟩,⟨(R Z2744 u61 61),Z7246,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4150 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R (R Z5151 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1975,Z5777,Z1975,Z1975⟩,⟨(R u63 Z2830 63),(R Z7295 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z270,(R Z4499 u117 117),Z270,Z270⟩,⟨(R u90 Z1328 90),(R Z5281 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6756,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7587,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),Z4959,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1604 u127 127),(R Z5511 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2407 63),Z6896,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3522,(R Z7767 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨Z2633,Z7056,Z2633,Z2633⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4183 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R (R Z5178 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z5809,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2899 u64 64),(R Z7356 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4608 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,(R Z5421 u93 93),Z1376,Z1376⟩,⟨(R Z2241 u99 99),Z6797,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3302 126),(R Z7613 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4979,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5536 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2458,Z6926,Z2458,Z2458⟩,⟨Z3593,(R Z7821 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5092 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R Z5690 u120 120),Z1834,Z1834⟩,⟨Z2666,(R Z7128 u28 28),Z2666,Z2666⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4241 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R Z5225 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,(R (R Z5863 u117 117) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2963 121),(R Z7443 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4904 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1433 90),Z5452,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6845 u28 28),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3357,(R Z7688 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z646 u93 93),(R Z4999 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,(R Z5570 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z6976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨Z909,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z909,Z909⟩,⟨(R Z1897 u45 45),Z5718,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2706,(R Z7193 u80 80),Z2706,Z2706⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4387 u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z5252,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6720,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3046 121),(R Z7488 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4924,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1515 62),Z5474,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2362 62),(R Z6867 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R (R Z7734 u28 28) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z703 u94 94),Z5023,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,Z5608,Z1755,Z1755⟩,⟨Z2596,Z7004,Z2596,Z2596⟩,Z3696⟩,⟨⟨Z969,(R (R Z5131 u20 20) u84 84),Z969,Z969⟩,⟨Z1951,(R Z5748 u117 117),Z1951,Z1951⟩,⟨(R u62 Z2777 62),(R Z7252 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4166 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5155 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R (R Z5783 u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R Z7322 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z289,(R Z4540 u117 117),Z289,Z289⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5295 u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2194 44),Z6762,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 Z3192 62),(R Z7591 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4963 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1614,(R (R Z5517 u93 93) u117 117),Z1614,Z1614⟩,⟨(R Z2423 u45 45),Z6901,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3531,(R Z7777 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5063 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1822,Z5663,Z1822,Z1822⟩,⟨Z2643,(R (R Z7075 u80 80) u99 99),Z2643,Z2643⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4199 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R Z5839 u117 117),Z2036,Z2036⟩,⟨(R u57 Z2933 57),Z7364,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4659 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,Z5431,Z1381,Z1381⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6808 u28 28),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3318,Z7626,Z3318,Z3318⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4984,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u1 Z1666 1),(R Z5540 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u44 Z2472 44),(R Z6944 u80 80),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3613,(R Z7826 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5097 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1838 44),Z5696,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2671,Z7139,Z2671,Z2671⟩,Z3858⟩⟩,⟨⟨⟨Z88,(R Z4315 u93 93),Z88,Z88⟩,⟨(R u71 Z1172 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),(R Z6001 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7450 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4909 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1455,Z5458,Z1455,Z1455⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6849 u99 99),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3378,Z7697,Z3378,Z3378⟩⟩,⟨⟨Z656,Z5006,Z656,Z656⟩,⟨Z1739,Z5587,Z1739,Z1739⟩,⟨(R u121 Z2547 121),Z6983,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨(R Z938 u20 20),(R (R Z5116 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R Z2716 u84 84),Z7204,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5262,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6729,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3059 121),(R Z7512 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4930,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,Z5488,Z1554,Z1554⟩,⟨(R u62 Z2368 62),Z6884,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z7740 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),Z5037,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1759,(R Z5613 u117 117),Z1759,Z1759⟩,⟨Z2605,(R Z7019 u99 99),Z2605,Z2605⟩,Z3754⟩,⟨⟨Z1046,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1046,Z1046⟩,⟨Z1956,Z5756,Z1956,Z1956⟩,⟨(R u62 Z2786 62),(R Z7258 u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4172 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R Z5798 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7334,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z294,(R Z4576 u117 117),Z294,Z294⟩,⟨Z1358,(R Z5300 u120 120),Z1358,Z1358⟩,⟨Z2207,(R (R Z6783 u28 28) u80 80),Z2207,Z2207⟩,⟨(R u126 Z3202 126),(R Z7596 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z535,(R Z4969 u93 93),Z535,Z535⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5523 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2432,(R Z6907 u28 28),Z2432,Z2432⟩,⟨Z3550,Z7788,Z3550,Z3550⟩⟩,⟨⟨Z782,(R (R Z5068 u20 20) u84 84),Z782,Z782⟩,⟨(R u44 Z1826 44),(R Z5669 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2652,Z7086,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,(R Z5844 u120 120),Z2047,Z2047⟩,⟨(R u57 Z2941 57),(R Z7409 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4668,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨(R u44 Z2250 44),Z6830,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3326,(R Z7643 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R Z4988 u120 120),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u65 Z1694 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6962,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3617⟩,⟨⟨Z864,(R (R (R Z5102 u20 20) u84 84) u93 93),Z864,Z864⟩,⟨Z1863,(R (R Z5702 u117 117) u120 120),Z1863,Z1863⟩,⟨Z2678,(R Z7156 u99 99),Z2678,Z2678⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4336,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,Z5238,Z1197,Z1197⟩,⟨(R Z2081 u120 120),(R Z6453 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3021 57),(R Z7456 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4914 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1469 u61 61),Z5462,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u109 Z2339 109),Z6855,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3385,Z7703,Z3385,Z3385⟩⟩,⟨⟨Z675,Z5012,Z675,Z675⟩,⟨Z1744,Z5592,Z1744,Z1744⟩,⟨Z2576,(R Z6992 u28 28),Z2576,Z2576⟩,Z3671⟩,⟨⟨Z943,(R (R Z5121 u20 20) u84 84),Z943,Z943⟩,⟨Z1929,Z5736,Z1929,Z1929⟩,⟨Z2735,Z7218,Z2735,Z2735⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4443,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5268,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2141,Z6739,Z2141,Z2141⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7532 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4934 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1566 63),Z5492,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6888,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3491,(R Z7746 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),Z5042,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5621 u117 117),Z1763,Z1763⟩,⟨(R Z2611 u122 122),Z7035,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3776⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5141 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1962,Z5768,Z1962,Z1962⟩,⟨(R u62 Z2792 62),Z7264,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28480 ok28480)
